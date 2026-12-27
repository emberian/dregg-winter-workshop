import PanZk.Zkvm.SemDsl
import PanZk.Zkvm.SemVmBookDigest
import PanZk.Pool.Pool5SpendSlabEmit
import PanZk.Authmesh.UniformBlindVcSlabEmit
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# `PanZk.Bushel.DefeasibleReasonsAndIntention` — defeasible policies, standing intentions, partial fills

Reasons, standing intentions, carried titles and partial fills over 64-bit words, tied to `SemDsl` regions and pool
notes.

* **Policies (`gammaBits`, `wfBits`).** The well-founded semantics of rules with defeaters over 64 atoms, as the
  alternating fixpoint `Γ ∘ Γ` on bit masks: an atom is supported, undefined or unsupported.
  `no_conclusion_from_positive_cycles`, `defeat_blocks_authorization`, and `paradox_undefined_fails_closed`
  (`p :- not p` is undefined, and undefined is refused). `defeasiblePolicySrc` compiles one fixed program, the six rules
  of `policyRules`: the rules are constants of its circuit and a run supplies only the facts and the window. It
  evaluates `wfBits` for them, traps unless the conclusion is supported, and commits its result to a port; its
  specification goes through `SemM.compiled_region_wp`.
* **Intentions (`ShieldedIntention`).** The signed part (`IntentionRef`: note, capability, policy digest, expiry)
  is apart from the roots it is checked against (`IntentionPin`). A pin is admissible only when its policy digest is
  one the world admits (`unadmitted_policy_not_admissible`). `renewPin` moves to newer roots without a new
  signature (`renew_preserves_maker_auth_without_resign`). A spent nullifier, a passed expiry or a revoked
  capability blocks it for good (`permanent_block_irreversible`).
* **Carried titles (`CheckedCarry`).** Whether a grant is still current is a membership witness in the registry
  (`QuadMemberAt`), not a flag. `copied_slot_grant_violates_noNewMeaning`,
  `translated_slot_grant_preserves_noNewMeaning`, `translated_edit64_exact`; recovery from the `Origin` journal is
  idempotent.
* **Partial fills (`stepFill64`).** Overflow-checked steps on 64-bit amounts conserve value and keep the cumulative
  pro-rata ceiling (`stepFill64_conserves_and_preserves_phi_min`, `runFillChain64_conserves_total`).
-/

namespace PanZk.Bushel.DefeasibleReasonsAndIntention

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Pool.PoolSpend
  (QuadStep StepWF pathRoot pathIdx treeNode treeNode_length pathRoot_extract
   Pool poolLeaf poolLeaf_length SpongeQuery TraceCollision TraceCollision.pair
   TraceCollision.mono pathQueries emptyLeaf)
open PanZk.Pool.Pool5Spend (QuadMemberAt pool5Root)
open PanZk.Authmesh.UniformBlindVc (vcRegLeaf vcRegLeafTag vcRegLeaf_msg_bytes)

set_option autoImplicit false

/-! ## 1. 64-Bit Bitmask 3-Valued Well-Founded Semantics (`gammaBits`, `wfBits`) -/

/-- A defeasible rule over 64 atoms encoded as `BitVec 64` masks:
`conclBit` fires when every bit of `posMask` holds in `I` and no bit of `negMask` holds in `J`. -/
structure BitRule where
  posMask  : BitVec 64
  negMask  : BitVec 64
  conclBit : BitVec 64
  deriving DecidableEq, Repr, Inhabited

/-- A 64-atom normal logic program: ground facts mask + defeasible rule list. -/
structure BitProgram where
  facts : BitVec 64
  rules : List BitRule
  deriving DecidableEq, Repr, Inhabited

/-- Pointwise bit-subset order on 64-bit atom masks (`a ⊆ b`). -/
def SubMask (a b : BitVec 64) : Prop :=
  ∀ i, i < 64 → a.getLsbD i = true → b.getLsbD i = true

theorem SubMask.refl (a : BitVec 64) : SubMask a a :=
  fun _ _ h => h

theorem SubMask.trans {a b c : BitVec 64} (hab : SubMask a b) (hbc : SubMask b c) : SubMask a c :=
  fun i hi h => hbc i hi (hab i hi h)

theorem SubMask.antisymm {a b : BitVec 64} (hab : SubMask a b) (hba : SubMask b a) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i
  · rfl
  · exact absurd (hba i hi hb) (by simp [ha])
  · exact absurd (hab i hi ha) (by simp [hb])
  · rfl

theorem subMask_zero (a : BitVec 64) : SubMask 0#64 a := by
  intro i _ h; simp at h

theorem subMask_or_left (a b : BitVec 64) : SubMask a (a ||| b) := by
  intro i _ h; simp [BitVec.getLsbD_or, h]

theorem subMask_or_right (a b : BitVec 64) : SubMask b (a ||| b) := by
  intro i _ h; simp [BitVec.getLsbD_or, h]

theorem subMask_or_mono {a a' b b' : BitVec 64} (ha : SubMask a a') (hb : SubMask b b') :
    SubMask (a ||| b) (a' ||| b') := by
  intro i hi h
  simp only [BitVec.getLsbD_or, Bool.or_eq_true] at h ⊢
  rcases h with h1 | h2
  · exact Or.inl (ha i hi h1)
  · exact Or.inr (hb i hi h2)

theorem subMask_and_eq_iff (a b : BitVec 64) : (a &&& b = b) ↔ SubMask b a := by
  constructor
  · intro h i hi hb
    have hbit := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_and, hb, Bool.and_true] at hbit
    exact hbit
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and]
    cases hb : b.getLsbD i
    · simp
    · simp [h i hi hb]

theorem disjoint_and_zero_iff (a b : BitVec 64) :
    (a &&& b = 0#64) ↔ ∀ i, i < 64 → b.getLsbD i = true → a.getLsbD i = false := by
  constructor
  · intro h i _ hb
    have hbit := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hb, Bool.and_true] at hbit
    exact hbit
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases hb : b.getLsbD i
    · simp
    · simp [h i hi hb]

/-- Whether rule `r` fires at positive set `I` against defeater set `J`. -/
def firesRule (J I : BitVec 64) (r : BitRule) : Bool :=
  decide (I &&& r.posMask = r.posMask) && decide (J &&& r.negMask = 0#64)

theorem firesRule_eq_true_iff (J I : BitVec 64) (r : BitRule) :
    firesRule J I r = true ↔ SubMask r.posMask I ∧ (J &&& r.negMask = 0#64) := by
  simp only [firesRule, Bool.and_eq_true, decide_eq_true_eq, subMask_and_eq_iff]

theorem firesRule_mono {J J' I I' : BitVec 64} (hJ : SubMask J' J) (hI : SubMask I I')
    {r : BitRule} (hf : firesRule J I r = true) : firesRule J' I' r = true := by
  rw [firesRule_eq_true_iff] at hf ⊢
  refine ⟨hf.1.trans hI, ?_⟩
  rw [disjoint_and_zero_iff] at hf ⊢
  intro i hi hneg
  cases hji : J'.getLsbD i
  · rfl
  · have hJtrue := hJ i hi hji
    have hJfalse := hf.2 i hi hneg
    rw [hJtrue] at hJfalse; cases hJfalse

/-- Immediate consequence operator `T_P(J, I)` of the Gelfond–Lifschitz reduct against `J`. -/
def stepT (P : BitProgram) (J I : BitVec 64) : BitVec 64 :=
  P.rules.foldl (fun acc r => if firesRule J I r then acc ||| r.conclBit else acc) P.facts

private theorem foldl_rules_getLsbD (J I : BitVec 64) :
    ∀ (rs : List BitRule) (acc : BitVec 64) (i : Nat), i < 64 →
      ((rs.foldl (fun a r => if firesRule J I r then a ||| r.conclBit else a) acc).getLsbD i = true ↔
        acc.getLsbD i = true ∨ ∃ r ∈ rs, firesRule J I r = true ∧ r.conclBit.getLsbD i = true)
  | [], acc, i, _ => by simp
  | r :: rs, acc, i, hi => by
    simp only [List.foldl_cons]
    rw [foldl_rules_getLsbD J I rs _ i hi]
    by_cases hf : firesRule J I r = true
    · simp only [hf, ↓reduceIte, BitVec.getLsbD_or, Bool.or_eq_true, List.mem_cons]
      constructor
      · rintro ((hacc | hrc) | ⟨q, hq, hfq, hqc⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨r, Or.inl rfl, hf, hrc⟩
        · exact Or.inr ⟨q, Or.inr hq, hfq, hqc⟩
      · rintro (hacc | ⟨q, rfl | hq, hfq, hqc⟩)
        · exact Or.inl (Or.inl hacc)
        · exact Or.inl (Or.inr hqc)
        · exact Or.inr ⟨q, hq, hfq, hqc⟩
    · simp only [hf, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (hacc | ⟨q, hq, hfq, hqc⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨q, Or.inr hq, hfq, hqc⟩
      · rintro (hacc | ⟨q, rfl | hq, hfq, hqc⟩)
        · exact Or.inl hacc
        · exact absurd hfq hf
        · exact Or.inr ⟨q, hq, hfq, hqc⟩

theorem stepT_getLsbD (P : BitProgram) (J I : BitVec 64) {i : Nat} (hi : i < 64) :
    (stepT P J I).getLsbD i = true ↔
      P.facts.getLsbD i = true ∨ ∃ r ∈ P.rules, firesRule J I r = true ∧ r.conclBit.getLsbD i = true :=
  foldl_rules_getLsbD J I P.rules P.facts i hi

theorem stepT_mono (P : BitProgram) {J J' I I' : BitVec 64}
    (hJ : SubMask J' J) (hI : SubMask I I') :
    SubMask (stepT P J I) (stepT P J' I') := by
  intro i hi h
  rw [stepT_getLsbD P J I hi] at h
  rw [stepT_getLsbD P J' I' hi]
  rcases h with hf | ⟨r, hr, hfire, hc⟩
  · exact Or.inl hf
  · exact Or.inr ⟨r, hr, firesRule_mono hJ hI hfire, hc⟩

theorem facts_sub_stepT (P : BitProgram) (J I : BitVec 64) : SubMask P.facts (stepT P J I) := by
  intro i hi hf
  exact (stepT_getLsbD P J I hi).2 (Or.inl hf)

/-- Stages of `T_P(J, -)` from `0#64`. -/
def stageBits (P : BitProgram) (J : BitVec 64) : Nat → BitVec 64
  | 0 => 0#64
  | n + 1 => stepT P J (stageBits P J n)

/-- **Gelfond–Lifschitz reduct least fixpoint `Γ_P(J)`** over 64-bit atom bitmasks. -/
def gammaBits (P : BitProgram) (J : BitVec 64) : BitVec 64 :=
  stageBits P J 64

/-- **Alternating fixpoint rounds** `t₀ = 0`, `t_{k+1} = Γ(Γ(t_k))`. -/
def roundsBits (P : BitProgram) : Nat → BitVec 64
  | 0 => 0#64
  | k + 1 => gammaBits P (gammaBits P (roundsBits P k))

/-- **Van Gelder–Ross–Schlipf 3-valued well-founded model** `(supported, possible)`. -/
def wfBits (P : BitProgram) : BitVec 64 × BitVec 64 :=
  let t := roundsBits P 64
  (t, gammaBits P t)

theorem wfBits_snd (P : BitProgram) : (wfBits P).2 = gammaBits P (wfBits P).1 := rfl

private theorem roundsBits_zero_eq (P : BitProgram) : roundsBits P 0 = 0#64 := rfl

private theorem roundsBits_one_eq (P : BitProgram) :
    roundsBits P 1 = gammaBits P (gammaBits P 0#64) := rfl

private theorem stageBits_one_eq (P : BitProgram) (J : BitVec 64) :
    stageBits P J 1 = stepT P J 0#64 := rfl

private theorem stageBits_two_eq (P : BitProgram) (J : BitVec 64) :
    stageBits P J 2 = stepT P J (stageBits P J 1) := rfl

/-- 3-valued well-founded status of an atom (`supported`, `undefined`, `unsupported`). -/
inductive WfStatus where
  | supported
  | undefined
  | unsupported
  deriving DecidableEq, Repr, Inhabited

/-- Read the 3-valued status of atom index `a` from `(supported, possible)`. -/
def statusBits (m : BitVec 64 × BitVec 64) (a : Nat) : WfStatus :=
  if m.1.getLsbD a then .supported
  else if m.2.getLsbD a then .undefined
  else .unsupported

/-- Fail-closed authorization decision: an action atom is admitted strictly when `.supported`
(both `.undefined` and `.unsupported` are refused). -/
def admitsAtom (P : BitProgram) (a : Nat) : Bool :=
  statusBits (wfBits P) a == .supported

private theorem status_admits_of_wf_eq {P : BitProgram} {s u : BitVec 64} {a : Nat}
    (h1 : (wfBits P).1 = s) (h2 : (wfBits P).2 = u) :
    statusBits (wfBits P) a = statusBits (s, u) a ∧
    admitsAtom P a = (statusBits (s, u) a == .supported) := by
  have hpair : wfBits P = (s, u) := Prod.ext h1 h2
  simp [admitsAtom, hpair]

private theorem admitsAtom_eq_of_wf_eq {P : BitProgram} {m : BitVec 64 × BitVec 64} {a : Nat}
    (h : wfBits P = m) :
    admitsAtom P a = (statusBits m a == .supported) := by
  unfold admitsAtom
  rw [h]

/-! ### 64-Bit Popcount Stabilization & VGRS Fixpoint Soundness -/

/-- Exact popcount of a 64-bit mask (`≤ 64`). -/
def popcount64 (v : BitVec 64) : Nat :=
  ((List.range 64).filter fun i => v.getLsbD i).length

private theorem filter_len_le {L : List Nat} {p q : Nat → Bool}
    (h : ∀ x ∈ L, p x = true → q x = true) :
    (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    have ha := h a List.mem_cons_self
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

private theorem filter_len_lt {L : List Nat} {p q : Nat → Bool}
    (h : ∀ x ∈ L, p x = true → q x = true)
    {y : Nat} (hy : y ∈ L) (hq : q y = true) (hp : p y = false) :
    (L.filter p).length < (L.filter q).length := by
  induction L with
  | nil => simp at hy
  | cons a L ih =>
    have hL : ∀ x ∈ L, p x = true → q x = true := fun x hx => h x (List.mem_cons_of_mem a hx)
    have ha := h a List.mem_cons_self
    rcases List.mem_cons.1 hy with rfl | hy'
    · have := filter_len_le hL; simp_all; omega
    · have := ih hL hy'
      cases hpa : p a <;> cases hqa : q a <;> simp_all <;> omega

theorem popcount64_le (v : BitVec 64) : popcount64 v ≤ 64 := by
  unfold popcount64
  have h := List.length_filter_le (fun i => v.getLsbD i) (List.range 64)
  simpa using h

theorem popcount64_lt_of_sub_ne {a b : BitVec 64} (hsub : SubMask a b) (hne : a ≠ b) :
    popcount64 a < popcount64 b := by
  have hex : ∃ i, i < 64 ∧ b.getLsbD i = true ∧ a.getLsbD i = false := by
    apply Classical.byContradiction
    intro hno
    apply hne
    apply SubMask.antisymm hsub
    intro i hi hbi
    cases hai : a.getLsbD i
    · exact absurd ⟨i, hi, hbi, hai⟩ hno
    · rfl
  obtain ⟨y, hy, hby, hay⟩ := hex
  exact filter_len_lt (fun i hi h => hsub i (List.mem_range.1 hi) h) (List.mem_range.2 hy) hby hay

/-- 64-bit monotone stabilization:
Any rising sequence `seq : Nat → BitVec 64` with `seq (n+1) = F (seq n)` reaches a fixpoint by
step `64` and stays constant thereafter. -/
theorem bitvec64_stabilizes (F : BitVec 64 → BitVec 64) (seq : Nat → BitVec 64)
    (hF : ∀ n, seq (n + 1) = F (seq n))
    (hrise : ∀ n, SubMask (seq n) (seq (n + 1))) :
    ∀ m, 64 ≤ m → seq m = seq 64 := by
  have hflat : ∃ n, n ≤ 64 ∧ seq (n + 1) = seq n := by
    refine Classical.byContradiction fun hno => ?_
    have hgrow : ∀ n, n ≤ 65 → n ≤ popcount64 (seq n) := by
      intro n
      induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
        intro hn
        have ih' := ih (by omega)
        have hne : seq n ≠ seq (n + 1) := fun heq => hno ⟨n, by omega, heq.symm⟩
        have hlt := popcount64_lt_of_sub_ne (hrise n) hne
        omega
    have h65 := hgrow 65 (Nat.le_refl _)
    have hcap := popcount64_le (seq 65)
    omega
  obtain ⟨n, hn, hs⟩ := hflat
  have hconst : ∀ j, seq (n + j) = seq n := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rcases j with _ | j
      · exact hs
      · rw [show n + (j + 1 + 1) = (n + (j + 1)) + 1 by omega, hF, ih, ← hF n, hs]
  intro m hm
  have h1 := hconst (m - n)
  have h2 := hconst (64 - n)
  rw [show n + (m - n) = m by omega] at h1
  rw [show n + (64 - n) = 64 by omega] at h2
  exact h1.trans h2.symm

theorem stageBits_step (P : BitProgram) (J : BitVec 64) :
    ∀ n, SubMask (stageBits P J n) (stageBits P J (n + 1))
  | 0 => subMask_zero _
  | n + 1 => stepT_mono P (SubMask.refl J) (stageBits_step P J n)

theorem stageBits_anti (P : BitProgram) {J J' : BitVec 64} (hJ : SubMask J' J) :
    ∀ n, SubMask (stageBits P J n) (stageBits P J' n)
  | 0 => SubMask.refl _
  | n + 1 => stepT_mono P hJ (stageBits_anti P hJ n)

theorem stageBits_stable (P : BitProgram) (J : BitVec 64) :
    ∀ m, 64 ≤ m → stageBits P J m = gammaBits P J :=
  bitvec64_stabilizes (stepT P J) (stageBits P J) (fun _ => rfl) (stageBits_step P J)

theorem stage_const_eq_gamma (P : BitProgram) (J : BitVec 64) {n : Nat}
    (hs : stageBits P J (n + 1) = stageBits P J n) :
    stageBits P J n = gammaBits P J := by
  have hconst : ∀ k, stageBits P J (n + k) = stageBits P J n := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rcases k with _ | k
      · exact hs
      · rw [show n + (k + 1 + 1) = (n + (k + 1)) + 1 by omega]
        show stepT P J (stageBits P J (n + (k + 1))) = stageBits P J n
        rw [ih]; exact hs
  have hbig := hconst 64
  rw [← stageBits_stable P J (n + 64) (by omega), hbig]

/-- **`Γ_P(J)` is a fixpoint of `T_P(J, -)`.** -/
theorem gammaBits_fix (P : BitProgram) (J : BitVec 64) :
    stepT P J (gammaBits P J) = gammaBits P J :=
  stageBits_stable P J 65 (by decide)

/-- **`Γ_P(J)` is the least pre-fixpoint of `T_P(J, -)`.** -/
theorem gammaBits_least (P : BitProgram) (J I : BitVec 64) (h : SubMask (stepT P J I) I) :
    SubMask (gammaBits P J) I := by
  have hall : ∀ n, SubMask (stageBits P J n) I := by
    intro n
    induction n with
    | zero => exact subMask_zero I
    | succ n ih => exact (stepT_mono P (SubMask.refl J) ih).trans h
  exact hall 64

/-- **`Γ_P` is antitone in its defeater set `J`.** -/
theorem gammaBits_anti (P : BitProgram) {J J' : BitVec 64} (hJ : SubMask J' J) :
    SubMask (gammaBits P J) (gammaBits P J') :=
  stageBits_anti P hJ 64

theorem roundsBits_step (P : BitProgram) :
    ∀ k, SubMask (roundsBits P k) (roundsBits P (k + 1))
  | 0 => subMask_zero _
  | k + 1 => gammaBits_anti P (gammaBits_anti P (roundsBits_step P k))

theorem roundsBits_stable (P : BitProgram) :
    ∀ m, 64 ≤ m → roundsBits P m = (wfBits P).1 :=
  bitvec64_stabilizes (fun X => gammaBits P (gammaBits P X)) (roundsBits P)
    (fun _ => rfl) (roundsBits_step P)

theorem rounds_const_eq_wf (P : BitProgram) {k : Nat}
    (hs : roundsBits P (k + 1) = roundsBits P k) :
    roundsBits P k = (wfBits P).1 := by
  have hconst : ∀ j, roundsBits P (k + j) = roundsBits P k := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rcases j with _ | j
      · exact hs
      · rw [show k + (j + 1 + 1) = (k + (j + 1)) + 1 by omega]
        show gammaBits P (gammaBits P (roundsBits P (k + (j + 1)))) = roundsBits P k
        rw [ih]; exact hs
  have hbig := hconst 64
  rw [← roundsBits_stable P (k + 64) (by omega), hbig]

/-- **Supported atoms are a fixpoint of `Γ ∘ Γ`.** -/
theorem roundsBits_fix (P : BitProgram) :
    gammaBits P (gammaBits P (wfBits P).1) = (wfBits P).1 :=
  roundsBits_stable P 65 (by decide)

/-- **Supported atoms are the least fixpoint of `Γ ∘ Γ`.** -/
theorem roundsBits_least (P : BitProgram) (X : BitVec 64)
    (h : SubMask (gammaBits P (gammaBits P X)) X) :
    SubMask (wfBits P).1 X := by
  have hall : ∀ k, SubMask (roundsBits P k) X := by
    intro k
    induction k with
    | zero => exact subMask_zero X
    | succ k ih => exact (gammaBits_anti P (gammaBits_anti P ih)).trans h
  exact hall 64

/-- **Consistency of the 3-valued partition (`supported ⊆ possible`).** -/
theorem supported_sub_possible (P : BitProgram) : SubMask (wfBits P).1 (wfBits P).2 := by
  have hall : ∀ k, SubMask (roundsBits P k) (gammaBits P (roundsBits P k)) := by
    intro k
    induction k with
    | zero => exact subMask_zero _
    | succ k ih =>
      have h1 : SubMask (roundsBits P (k + 1)) (gammaBits P (roundsBits P k)) :=
        gammaBits_anti P ih
      exact gammaBits_anti P h1
  exact hall 64

/-! ### Properties of the well-founded semantics -/

/-- An unfounded set `U : BitVec 64` of `P`: no bit of `U` is a ground fact, and every rule whose
conclusion touches `U` requires at least one positive premise inside `U`. -/
def UnfoundedSet (P : BitProgram) (U : BitVec 64) : Prop :=
  (P.facts &&& U = 0#64) ∧
  ∀ r ∈ P.rules, (r.conclBit &&& U ≠ 0#64) → (r.posMask &&& U ≠ 0#64)

/-- `no_conclusion_from_positive_cycles`:
No atom in an unfounded set `U` (including any self-cycle `p :- p` or mutual positive cycle
`p :- q, q :- p` without an external well-founded base) can ever become supported OR even possible
in the 3-valued well-founded model (`statusBits (wfBits P) a = .unsupported`, `admitsAtom P a = false`). -/
theorem no_conclusion_from_positive_cycles (P : BitProgram) (U : BitVec 64)
    (hU : UnfoundedSet P U) {a : Nat} (ha : a < 64) (haU : U.getLsbD a = true) :
    statusBits (wfBits P) a = .unsupported ∧ admitsAtom P a = false := by
  have hgammaDisj : ∀ J : BitVec 64, SubMask (gammaBits P J) (~~~U) := by
    intro J
    apply gammaBits_least
    intro i hi hstep
    rw [stepT_getLsbD P J (~~~U) hi] at hstep
    rw [BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and]
    cases hUi : U.getLsbD i
    · rfl
    · rcases hstep with hfact | ⟨r, hr, hfire, hrc⟩
      · have hf0 := (disjoint_and_zero_iff P.facts U).1 hU.1 i hi hUi
        rw [hfact] at hf0; cases hf0
      · have hconclNz : r.conclBit &&& U ≠ 0#64 := by
          intro hz
          have := (disjoint_and_zero_iff r.conclBit U).1 hz i hi hUi
          rw [hrc] at this; cases this
        have hposNz := hU.2 r hr hconclNz
        have hsubPos : SubMask r.posMask (~~~U) := (firesRule_eq_true_iff J (~~~U) r).1 hfire |>.1
        have hposDisj : r.posMask &&& U = 0#64 := by
          rw [disjoint_and_zero_iff]
          intro j hj hUj
          cases hpj : r.posMask.getLsbD j
          · rfl
          · have hnot := hsubPos j hj hpj
            rw [BitVec.getLsbD_not, decide_eq_true hj, Bool.true_and, hUj] at hnot
            simp at hnot
        exact absurd hposDisj hposNz
  have hpossSub : SubMask (wfBits P).2 (~~~U) := hgammaDisj (wfBits P).1
  have hsuppSub : SubMask (wfBits P).1 (~~~U) := (supported_sub_possible P).trans hpossSub
  have hnotPos : (wfBits P).2.getLsbD a = false := by
    cases hp : (wfBits P).2.getLsbD a
    · rfl
    · have := hpossSub a ha hp
      rw [BitVec.getLsbD_not, decide_eq_true ha, Bool.true_and, haU] at this; simp at this
  have hnotSup : (wfBits P).1.getLsbD a = false := by
    cases hs : (wfBits P).1.getLsbD a
    · rfl
    · have := hsuppSub a ha hs
      rw [BitVec.getLsbD_not, decide_eq_true ha, Bool.true_and, haU] at this; simp at this
  exact ⟨by simp [statusBits, hnotSup, hnotPos], by simp [admitsAtom, statusBits, hnotSup, hnotPos]⟩

/-- The first positive closure allows every negative premise. Its complement
is unfounded even for rules whose conclusion sets several bits. -/
theorem outside_closure_unfounded (P : BitProgram) : UnfoundedSet P (~~~(gammaBits P 0#64)) := by
  let I := gammaBits P 0#64
  have disjoint (m : BitVec 64) : m &&& (~~~I) = 0#64 ↔ SubMask m I := by
    rw [disjoint_and_zero_iff]
    constructor
    · intro h i hi hm
      cases hi' : I.getLsbD i with
      | true => rfl
      | false =>
        have := h i hi (by rw [BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and, hi'] <;> rfl)
        simp [hm] at this
    · intro h i hi hn
      cases hm : m.getLsbD i with
      | false => rfl
      | true =>
        rw [BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and, h i hi hm] at hn
        contradiction
  have fixed : stepT P 0#64 I = I := gammaBits_fix P _
  refine ⟨(disjoint _).mpr ?_, fun r hr touches miss => touches ((disjoint _).mpr ?_)⟩
  · exact fixed ▸ facts_sub_stepT P 0#64 I
  · have fired := (firesRule_eq_true_iff 0#64 I r).mpr ⟨(disjoint _).mp miss, by simp⟩
    intro i hi hm
    have h := (stepT_getLsbD P 0#64 I hi).mpr (.inr ⟨r, hr, fired, hm⟩)
    rwa [fixed] at h

/-- A miss in this one closure suffices to refuse an atom without computing
all the alternating rounds. -/
theorem refused_outside_closure (P : BitProgram) {a : Nat} (ha : a < 64)
    (miss : (gammaBits P 0#64).getLsbD a = false) :
    statusBits (wfBits P) a = .unsupported ∧ admitsAtom P a = false :=
  no_conclusion_from_positive_cycles P _ (outside_closure_unfounded P) ha
    (by rw [BitVec.getLsbD_not, decide_eq_true ha, Bool.true_and, miss] <;> rfl)

/-- `defeat_blocks_authorization`:
If defeater atom `d` is supported (`(wfBits P).1.getLsbD d = true`), `auth` is not a ground fact,
and every rule concluding `auth` lists `d` in `negMask`, then `auth` is `.unsupported` and
strictly refused (`admitsAtom P auth = false`). -/
theorem defeat_blocks_authorization (P : BitProgram) {d auth : Nat}
    (hd : d < 64) (hauth : auth < 64)
    (hDefSupported : (wfBits P).1.getLsbD d = true)
    (hNotFact : P.facts.getLsbD auth = false)
    (hAllDefeated : ∀ r ∈ P.rules, r.conclBit.getLsbD auth = true → r.negMask.getLsbD d = true) :
    statusBits (wfBits P) auth = .unsupported ∧ admitsAtom P auth = false := by
  have hnotPos : (wfBits P).2.getLsbD auth = false := by
    cases hp : (wfBits P).2.getLsbD auth
    · rfl
    · have hp' : (stepT P (wfBits P).1 (wfBits P).2).getLsbD auth = true := by
        show (stepT P (wfBits P).1 (gammaBits P (wfBits P).1)).getLsbD auth = true
        rw [gammaBits_fix]; exact hp
      rw [stepT_getLsbD P _ _ hauth] at hp'
      rcases hp' with hf | ⟨r, hr, hfire, hrc⟩
      · rw [hNotFact] at hf; cases hf
      · have hneg := hAllDefeated r hr hrc
        have hdisj := (firesRule_eq_true_iff _ _ r).1 hfire |>.2
        have hdf := (disjoint_and_zero_iff _ _).1 hdisj d hd hneg
        rw [hDefSupported] at hdf; cases hdf
  have hnotSup : (wfBits P).1.getLsbD auth = false := by
    cases hs : (wfBits P).1.getLsbD auth
    · rfl
    · have := supported_sub_possible P auth hauth hs
      rw [hnotPos] at this; cases this
  exact ⟨by simp [statusBits, hnotSup, hnotPos], by simp [admitsAtom, statusBits, hnotSup, hnotPos]⟩

/-- Canonical paradoxical 1-rule program `p :- not p` over atom `p < 64`. -/
def paradoxProgram (p : Nat) : BitProgram where
  facts := 0#64
  rules := [{ posMask := 0#64, negMask := 1#64 <<< p, conclBit := 1#64 <<< p }]

private theorem single_bit_getLsbD (p i : Nat) (hp : p < 64) (hi : i < 64) :
    ((1#64 : BitVec 64) <<< p).getLsbD i = decide (i = p) := by
  rw [BitVec.getLsbD_shiftLeft, decide_eq_true hi, Bool.true_and]
  by_cases hlt : i < p
  · have hne : i ≠ p := by omega
    simp [hlt, hne]
  · by_cases heq : i = p
    · subst heq; simp
    · have h1 : (1#64 : BitVec 64).getLsbD (i - p) = false := by
        simp only [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
        have : 1 / 2 ^ (i - p) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
        simp [this]
      simp [hlt, heq, h1]

/-- `paradox_undefined_fails_closed`:
For any atom `p < 64`, the self-defeating rule `p :- not p` (`paradoxProgram p`) has VGRS status
`.undefined` and is strictly refused (`admitsAtom = false`). -/
theorem paradox_undefined_fails_closed (p : Nat) (hp : p < 64) :
    statusBits (wfBits (paradoxProgram p)) p = .undefined ∧
    admitsAtom (paradoxProgram p) p = false := by
  let bit : BitVec 64 := 1#64 <<< p
  have hbit_p : bit.getLsbD p = true := by
    rw [single_bit_getLsbD p p hp hp]; simp
  have hbit_ne0 : bit ≠ 0#64 := by
    intro h0
    have := congrArg (fun v => v.getLsbD p) h0
    rw [hbit_p] at this; simp at this
  have hstep : ∀ J I : BitVec 64,
      stepT (paradoxProgram p) J I = if J &&& bit = 0#64 then bit else 0#64 := by
    intro J I
    simp only [stepT, paradoxProgram, List.foldl_cons, List.foldl_nil, firesRule,
      BitVec.and_zero, decide_true, Bool.true_and, BitVec.zero_or]
    by_cases hz : J &&& bit = 0#64 <;> simp [hz, bit]
  have hgamma : ∀ J : BitVec 64,
      gammaBits (paradoxProgram p) J = if J &&& bit = 0#64 then bit else 0#64 := by
    intro J
    have h1 : stageBits (paradoxProgram p) J 1 = if J &&& bit = 0#64 then bit else 0#64 :=
      (stageBits_one_eq _ J).trans (hstep J 0#64)
    have h2 : stageBits (paradoxProgram p) J 2 = stageBits (paradoxProgram p) J 1 :=
      (stageBits_two_eq _ J).trans ((hstep J _).trans h1.symm)
    exact (stage_const_eq_gamma (paradoxProgram p) J h2).symm.trans h1
  have hgg0 : gammaBits (paradoxProgram p) (gammaBits (paradoxProgram p) 0#64) = 0#64 := by
    rw [hgamma 0#64]
    have hz : (0#64 : BitVec 64) &&& bit = 0#64 := by simp
    simp only [hz, ↓reduceIte]
    rw [hgamma bit, BitVec.and_self]
    simp [hbit_ne0]
  have hfix : roundsBits (paradoxProgram p) 1 = roundsBits (paradoxProgram p) 0 :=
    (roundsBits_one_eq _).trans (hgg0.trans (roundsBits_zero_eq _).symm)
  have hwf1 : (wfBits (paradoxProgram p)).1 = 0#64 :=
    (rounds_const_eq_wf (paradoxProgram p) hfix).symm.trans (roundsBits_zero_eq _)
  have hwf2 : (wfBits (paradoxProgram p)).2 = bit := by
    rw [wfBits_snd, hwf1, hgamma 0#64, BitVec.zero_and]
    simp
  obtain ⟨hsEq, haEq⟩ := status_admits_of_wf_eq (a := p) hwf1 hwf2
  have hs0 : statusBits (0#64, bit) p = .undefined := by
    unfold statusBits
    simp [hbit_p]
  exact ⟨hsEq.trans hs0, haEq.trans (by rw [hs0]; rfl)⟩

/-! ## 2. The policy book in `SemDsl` (`defeasiblePolicySrc`) -/

/-- Packed 64-bit policy fact & market-slippage word (`arg0` of `defeasiblePolicySrc`). -/
sem_packed PolicyFactInput where
  baseFacts           : 8
  observedSlippageBps : 16
  maxSlippageBps      : 16
  nowSlotLow          : 16
  reserved            : 8

/-- Packed 64-bit policy window & lot-cap word (`arg1` of `defeasiblePolicySrc`). -/
sem_packed PolicyWindowInput where
  expirySlotLow : 16
  fillAmount    : 16
  maxFillAmount : 16
  reserved      : 16

-- Atom bit indices for the Bushel / CoReceipt defeasible policy book:
def atomKycTier2       : Nat := 0
def atomQuoteFresh     : Nat := 1
def atomHaltSignal     : Nat := 2
def atomSanctionHit    : Nat := 3
def atomParadoxEnable  : Nat := 4
def atomOverrideExempt : Nat := 5
def atomCycleSeed      : Nat := 6
def atomMerkleAnchorOk : Nat := 7
def atomSlippageOk     : Nat := 8
def atomNotExpired     : Nat := 9
def atomLotOk          : Nat := 10
def atomEligible       : Nat := 11
def atomHaltActive     : Nat := 12
def atomSanctionActive : Nat := 13
def atomParadox        : Nat := 14
def atomFillAuthorized : Nat := 15

def bitOf (a : Nat) : BitVec 64 := 1#64 <<< a

@[simp] theorem bitOf_getLsbD (a i : Nat) (ha : a < 64) (hi : i < 64) :
    (bitOf a).getLsbD i = decide (i = a) :=
  single_bit_getLsbD a i ha hi

/-- Canonical `DRGLINK/BUS/v1` domain words matching `PanZk.ZkLean.SemVmBook`. -/
def domDrgLinkA : BitVec 64 := 0x2F4B_4E49_4C47_5244#64
def domDrgLinkB : BitVec 64 := 0x0000_3176_2F53_5542#64
/-- Schema identifier `"DFPOL1"` for defeasible policy certificates on `DRGLINK/BUS/v1`. -/
def schemaDefeasiblePolicyV1 : BitVec 64 := 0x0000_4446_504F_4C31#64

/-- Canonical 6-rule defeasible policy rule book over atoms `0..15`. -/
def policyRules : List BitRule :=
  [ { posMask  := bitOf atomKycTier2 ||| bitOf atomQuoteFresh ||| bitOf atomMerkleAnchorOk ||| bitOf atomNotExpired
    , negMask  := 0#64
    , conclBit := bitOf atomEligible }
  , { posMask  := bitOf atomHaltSignal
    , negMask  := bitOf atomOverrideExempt
    , conclBit := bitOf atomHaltActive }
  , { posMask  := bitOf atomSanctionHit
    , negMask  := 0#64
    , conclBit := bitOf atomSanctionActive }
  , { posMask  := bitOf atomParadoxEnable
    , negMask  := bitOf atomParadox
    , conclBit := bitOf atomParadox }
  , { posMask  := bitOf atomEligible ||| bitOf atomSlippageOk ||| bitOf atomLotOk
    , negMask  := bitOf atomHaltActive ||| bitOf atomSanctionActive ||| bitOf atomParadox
    , conclBit := bitOf atomFillAuthorized }
  , { posMask  := bitOf atomFillAuthorized ||| bitOf atomCycleSeed
    , negMask  := 0#64
    , conclBit := bitOf atomFillAuthorized } ]

/-- Ground fact bitmask computed from `(a0, a1)` by verified 64-bit slippage / expiry / lot comparators. -/
def policyFactsMask (a0 a1 : BitVec 64) : BitVec 64 :=
  let f := PolicyFactInput.unpack a0
  let w := PolicyWindowInput.unpack a1
  let slipBit := if f.observedSlippageBps.toNat ≤ f.maxSlippageBps.toNat then bitOf atomSlippageOk else 0#64
  let timeBit := if f.nowSlotLow.toNat ≤ w.expirySlotLow.toNat then bitOf atomNotExpired else 0#64
  let lotBit  := if (0 < w.fillAmount.toNat) && (w.fillAmount.toNat ≤ w.maxFillAmount.toNat)
                 then bitOf atomLotOk else 0#64
  f.baseFacts ||| slipBit ||| timeBit ||| lotBit

/-- Complete 64-atom defeasible policy program derived from `(a0, a1)`. -/
def policyProgram (a0 a1 : BitVec 64) : BitProgram :=
  { facts := policyFactsMask a0 a1, rules := policyRules }

/-- Closed-form 3-step `Γ` evaluation (`stepT^2(facts) = stageBits 3 = gammaBits`). -/
def fastGammaPolicy (facts J : BitVec 64) : BitVec 64 :=
  stepT { facts, rules := policyRules } J (stepT { facts, rules := policyRules } J facts)

/-- Closed-form 2-round alternating fixpoint `(t2, u2)` matching `wfBits (policyProgram a0 a1)`
across all governance overrides, defeaters, paradoxes, and positive cycles. -/
def fastWfPolicy (facts : BitVec 64) : BitVec 64 × BitVec 64 :=
  let u0 := fastGammaPolicy facts 0#64
  let t1 := fastGammaPolicy facts u0
  let u1 := fastGammaPolicy facts t1
  let t2 := fastGammaPolicy facts u1
  let u2 := fastGammaPolicy facts t2
  (t2, u2)

theorem policyFactsMask_high_zero (a0 a1 : BitVec 64) {i : Nat} (hi11 : 11 ≤ i) (hi64 : i < 64) :
    (policyFactsMask a0 a1).getLsbD i = false := by
  unfold policyFactsMask PolicyFactInput.unpack
  dsimp only
  simp only [BitVec.getLsbD_or]
  have hbase : (extractField64 0 8 a0).getLsbD i = false := by
    rw [extractField64_getLsbD 0 8 a0 (by decide) i hi64]
    have hnot : ¬ (i < 8) := by omega
    simp [hnot]
  have h8 : (bitOf atomSlippageOk).getLsbD i = false := by
    rw [bitOf_getLsbD atomSlippageOk i (by decide) hi64]
    have : i ≠ atomSlippageOk := by unfold atomSlippageOk; omega
    simp [this]
  have h9 : (bitOf atomNotExpired).getLsbD i = false := by
    rw [bitOf_getLsbD atomNotExpired i (by decide) hi64]
    have : i ≠ atomNotExpired := by unfold atomNotExpired; omega
    simp [this]
  have h10 : (bitOf atomLotOk).getLsbD i = false := by
    rw [bitOf_getLsbD atomLotOk i (by decide) hi64]
    have : i ≠ atomLotOk := by unfold atomLotOk; omega
    simp [this]
  rw [hbase]
  split <;> split <;> split <;> simp [h8, h9, h10]

private theorem stepT_policy_stage1 (facts J : BitVec 64) :
    stageBits { facts, rules := policyRules } J 1 = facts := by
  show stepT { facts, rules := policyRules } J 0#64 = facts
  simp only [stepT, policyRules, List.foldl_cons, List.foldl_nil, firesRule, BitVec.zero_and]
  have h0 : (0#64 = bitOf atomKycTier2 ||| bitOf atomQuoteFresh ||| bitOf atomMerkleAnchorOk ||| bitOf atomNotExpired) = False := by decide
  have h1 : (0#64 = bitOf atomHaltSignal) = False := by decide
  have h2 : (0#64 = bitOf atomSanctionHit) = False := by decide
  have h3 : (0#64 = bitOf atomParadoxEnable) = False := by decide
  have h4 : (0#64 = bitOf atomEligible ||| bitOf atomSlippageOk ||| bitOf atomLotOk) = False := by decide
  have h5 : (0#64 = bitOf atomFillAuthorized ||| bitOf atomCycleSeed) = False := by decide
  simp [h0, h1, h2, h3, h4, h5]

private theorem and_low_eq_of_eq_below {I₁ I₂ mask : BitVec 64} (k : Nat)
    (hmask : ∀ i, k ≤ i → i < 64 → mask.getLsbD i = false)
    (heq : ∀ i, i < k → I₁.getLsbD i = I₂.getLsbD i) :
    I₁ &&& mask = I₂ &&& mask := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
  by_cases hlt : i < k
  · rw [heq i hlt]
  · rw [hmask i (by omega) hi]; simp

/-- Exact inner-loop convergence: `fastGammaPolicy (policyFactsMask a0 a1) J = gammaBits (policyProgram a0 a1) J`. -/
theorem fastGammaPolicy_eq_gammaBits (a0 a1 J : BitVec 64) :
    fastGammaPolicy (policyFactsMask a0 a1) J = gammaBits (policyProgram a0 a1) J := by
  let P := policyProgram a0 a1
  change fastGammaPolicy P.facts J = gammaBits P J
  have h1 : stageBits P J 1 = P.facts := stepT_policy_stage1 P.facts J
  have h3_eq : stageBits P J 3 = fastGammaPolicy P.facts J := by
    change stepT P J (stepT P J (stageBits P J 1)) = fastGammaPolicy P.facts J
    rw [h1]; rfl
  suffices hfix : stageBits P J 4 = stageBits P J 3 by
    rw [← h3_eq]
    exact stage_const_eq_gamma P J hfix
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hsub34 : SubMask (stageBits P J 3) (stageBits P J 4) := stageBits_step P J 3
  have h23_lt12 : ∀ j, j < 12 → (stageBits P J 2).getLsbD j = (stageBits P J 3).getLsbD j := by
    intro j hj
    cases h2j : (stageBits P J 2).getLsbD j
    · cases h3j : (stageBits P J 3).getLsbD j
      · rfl
      · exfalso
        have h3j' : (stepT P J (stageBits P J 2)).getLsbD j = true := h3j
        rw [stepT_getLsbD P J _ (by omega)] at h3j'
        rcases h3j' with hf | ⟨r, hr, hfire, hrc⟩
        · have hsub12 := (facts_sub_stepT P J (stageBits P J 1)) j (by omega) hf
          change (stageBits P J 2).getLsbD j = true at hsub12
          rw [h2j] at hsub12; cases hsub12
        · simp only [P, policyProgram, policyRules, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
          · have h12 : ∀ m, m < 11 → (stageBits P J 1).getLsbD m = (stageBits P J 2).getLsbD m := by
              intro m hm
              cases h1m : (stageBits P J 1).getLsbD m
              · cases h2m : (stageBits P J 2).getLsbD m
                · rfl
                · exfalso
                  rw [show stageBits P J 2 = stepT P J (stageBits P J 1) from rfl,
                      stepT_getLsbD P J _ (by omega)] at h2m
                  rcases h2m with hfm | ⟨q, hq, _, hqc⟩
                  · rw [h1] at h1m; rw [hfm] at h1m; cases h1m
                  · simp only [P, policyProgram, policyRules, List.mem_cons, List.not_mem_nil, or_false] at hq
                    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
                      (dsimp only at hqc; rw [bitOf_getLsbD _ m (by decide) (by omega)] at hqc;
                       have hmEq := of_decide_eq_true hqc;
                       simp only [atomEligible, atomHaltActive, atomSanctionActive, atomParadox, atomFillAuthorized] at hmEq;
                       omega)
              · exact (stageBits_step P J 1 m (by omega) h1m).symm
            have hmask0 : ∀ m, 11 ≤ m → m < 64 →
                (bitOf atomKycTier2 ||| bitOf atomQuoteFresh ||| bitOf atomMerkleAnchorOk ||| bitOf atomNotExpired).getLsbD m = false := by
              intro m hm11 hm64
              simp only [BitVec.getLsbD_or,
                bitOf_getLsbD atomKycTier2 m (by decide) hm64,
                bitOf_getLsbD atomQuoteFresh m (by decide) hm64,
                bitOf_getLsbD atomMerkleAnchorOk m (by decide) hm64,
                bitOf_getLsbD atomNotExpired m (by decide) hm64]
              have c0 : m ≠ atomKycTier2 := by unfold atomKycTier2; omega
              have c1 : m ≠ atomQuoteFresh := by unfold atomQuoteFresh; omega
              have c7 : m ≠ atomMerkleAnchorOk := by unfold atomMerkleAnchorOk; omega
              have c9 : m ≠ atomNotExpired := by unfold atomNotExpired; omega
              simp [c0, c1, c7, c9]
            have hand := and_low_eq_of_eq_below 11 hmask0 h12
            have hf1 : firesRule J (stageBits P J 1)
                { posMask := bitOf atomKycTier2 ||| bitOf atomQuoteFresh ||| bitOf atomMerkleAnchorOk ||| bitOf atomNotExpired
                , negMask := 0#64, conclBit := bitOf atomEligible } = true := by
              simpa [firesRule, hand] using hfire
            have h2t : (stageBits P J 2).getLsbD j = true :=
              (stepT_getLsbD P J (stageBits P J 1) (by omega)).2 (Or.inr ⟨_, by simp [P, policyProgram, policyRules], hf1, hrc⟩)
            rw [h2j] at h2t; cases h2t
          · dsimp only at hrc; rw [bitOf_getLsbD atomHaltActive j (by decide) (by omega)] at hrc
            have := of_decide_eq_true hrc; unfold atomHaltActive at this; omega
          · dsimp only at hrc; rw [bitOf_getLsbD atomSanctionActive j (by decide) (by omega)] at hrc
            have := of_decide_eq_true hrc; unfold atomSanctionActive at this; omega
          · dsimp only at hrc; rw [bitOf_getLsbD atomParadox j (by decide) (by omega)] at hrc
            have := of_decide_eq_true hrc; unfold atomParadox at this; omega
          · dsimp only at hrc; rw [bitOf_getLsbD atomFillAuthorized j (by decide) (by omega)] at hrc
            have := of_decide_eq_true hrc; unfold atomFillAuthorized at this; omega
          · dsimp only at hrc; rw [bitOf_getLsbD atomFillAuthorized j (by decide) (by omega)] at hrc
            have := of_decide_eq_true hrc; unfold atomFillAuthorized at this; omega
    · exact (stageBits_step P J 2 j (by omega) h2j).symm
  cases h3i : (stageBits P J 3).getLsbD i
  · cases h4i : (stageBits P J 4).getLsbD i
    · rfl
    · exfalso
      have h4i' : (stepT P J (stageBits P J 3)).getLsbD i = true := h4i
      rw [stepT_getLsbD P J _ hi] at h4i'
      rcases h4i' with hf | ⟨r, hr, hfire, hrc⟩
      · have hsub23 := (facts_sub_stepT P J (stageBits P J 2)) i hi hf
        change (stageBits P J 3).getLsbD i = true at hsub23
        rw [h3i] at hsub23; cases hsub23
      · simp only [P, policyProgram, policyRules, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · have hmask : ∀ m, 12 ≤ m → m < 64 →
              (bitOf atomKycTier2 ||| bitOf atomQuoteFresh ||| bitOf atomMerkleAnchorOk ||| bitOf atomNotExpired).getLsbD m = false := by
            intro m hm12 hm64
            simp only [BitVec.getLsbD_or,
              bitOf_getLsbD atomKycTier2 m (by decide) hm64,
              bitOf_getLsbD atomQuoteFresh m (by decide) hm64,
              bitOf_getLsbD atomMerkleAnchorOk m (by decide) hm64,
              bitOf_getLsbD atomNotExpired m (by decide) hm64]
            have c0 : m ≠ atomKycTier2 := by unfold atomKycTier2; omega
            have c1 : m ≠ atomQuoteFresh := by unfold atomQuoteFresh; omega
            have c7 : m ≠ atomMerkleAnchorOk := by unfold atomMerkleAnchorOk; omega
            have c9 : m ≠ atomNotExpired := by unfold atomNotExpired; omega
            simp [c0, c1, c7, c9]
          have hand := and_low_eq_of_eq_below 12 hmask h23_lt12
          have hf2 : firesRule J (stageBits P J 2)
              { posMask := bitOf atomKycTier2 ||| bitOf atomQuoteFresh ||| bitOf atomMerkleAnchorOk ||| bitOf atomNotExpired
              , negMask := 0#64, conclBit := bitOf atomEligible } = true := by simpa [firesRule, ← hand] using hfire
          have h3t := (stepT_getLsbD P J (stageBits P J 2) hi).2 (Or.inr ⟨_, by simp [P, policyProgram, policyRules], hf2, hrc⟩)
          change (stageBits P J 3).getLsbD i = true at h3t
          rw [h3i] at h3t; cases h3t
        · have hmask : ∀ m, 12 ≤ m → m < 64 → (bitOf atomHaltSignal).getLsbD m = false := by
            intro m hm12 hm64; rw [bitOf_getLsbD atomHaltSignal m (by decide) hm64]
            have : m ≠ atomHaltSignal := by unfold atomHaltSignal; omega
            simp [this]
          have hand := and_low_eq_of_eq_below 12 hmask h23_lt12
          have hf2 : firesRule J (stageBits P J 2)
              { posMask := bitOf atomHaltSignal, negMask := bitOf atomOverrideExempt, conclBit := bitOf atomHaltActive } = true := by
            simpa [firesRule, ← hand] using hfire
          have h3t := (stepT_getLsbD P J (stageBits P J 2) hi).2 (Or.inr ⟨_, by simp [P, policyProgram, policyRules], hf2, hrc⟩)
          change (stageBits P J 3).getLsbD i = true at h3t
          rw [h3i] at h3t; cases h3t
        · have hmask : ∀ m, 12 ≤ m → m < 64 → (bitOf atomSanctionHit).getLsbD m = false := by
            intro m hm12 hm64; rw [bitOf_getLsbD atomSanctionHit m (by decide) hm64]
            have : m ≠ atomSanctionHit := by unfold atomSanctionHit; omega
            simp [this]
          have hand := and_low_eq_of_eq_below 12 hmask h23_lt12
          have hf2 : firesRule J (stageBits P J 2)
              { posMask := bitOf atomSanctionHit, negMask := 0#64, conclBit := bitOf atomSanctionActive } = true := by
            simpa [firesRule, ← hand] using hfire
          have h3t := (stepT_getLsbD P J (stageBits P J 2) hi).2 (Or.inr ⟨_, by simp [P, policyProgram, policyRules], hf2, hrc⟩)
          change (stageBits P J 3).getLsbD i = true at h3t
          rw [h3i] at h3t; cases h3t
        · have hmask : ∀ m, 12 ≤ m → m < 64 → (bitOf atomParadoxEnable).getLsbD m = false := by
            intro m hm12 hm64; rw [bitOf_getLsbD atomParadoxEnable m (by decide) hm64]
            have : m ≠ atomParadoxEnable := by unfold atomParadoxEnable; omega
            simp [this]
          have hand := and_low_eq_of_eq_below 12 hmask h23_lt12
          have hf2 : firesRule J (stageBits P J 2)
              { posMask := bitOf atomParadoxEnable, negMask := bitOf atomParadox, conclBit := bitOf atomParadox } = true := by
            simpa [firesRule, ← hand] using hfire
          have h3t := (stepT_getLsbD P J (stageBits P J 2) hi).2 (Or.inr ⟨_, by simp [P, policyProgram, policyRules], hf2, hrc⟩)
          change (stageBits P J 3).getLsbD i = true at h3t
          rw [h3i] at h3t; cases h3t
        · have hmask : ∀ m, 12 ≤ m → m < 64 →
              (bitOf atomEligible ||| bitOf atomSlippageOk ||| bitOf atomLotOk).getLsbD m = false := by
            intro m hm12 hm64
            simp only [BitVec.getLsbD_or,
              bitOf_getLsbD atomEligible m (by decide) hm64,
              bitOf_getLsbD atomSlippageOk m (by decide) hm64,
              bitOf_getLsbD atomLotOk m (by decide) hm64]
            have c11 : m ≠ atomEligible := by unfold atomEligible; omega
            have c8  : m ≠ atomSlippageOk := by unfold atomSlippageOk; omega
            have c10 : m ≠ atomLotOk := by unfold atomLotOk; omega
            simp [c11, c8, c10]
          have hand := and_low_eq_of_eq_below 12 hmask h23_lt12
          have hf2 : firesRule J (stageBits P J 2)
              { posMask := bitOf atomEligible ||| bitOf atomSlippageOk ||| bitOf atomLotOk
              , negMask := bitOf atomHaltActive ||| bitOf atomSanctionActive ||| bitOf atomParadox
              , conclBit := bitOf atomFillAuthorized } = true := by simpa [firesRule, ← hand] using hfire
          have h3t := (stepT_getLsbD P J (stageBits P J 2) hi).2 (Or.inr ⟨_, by simp [P, policyProgram, policyRules], hf2, hrc⟩)
          change (stageBits P J 3).getLsbD i = true at h3t
          rw [h3i] at h3t; cases h3t
        · dsimp only at hrc
          rw [bitOf_getLsbD atomFillAuthorized i (by decide) hi] at hrc
          have hi15 : i = atomFillAuthorized := of_decide_eq_true hrc
          subst hi15
          have hpos := (firesRule_eq_true_iff _ _ _).1 hfire |>.1
          have h15 : (stageBits P J 3).getLsbD atomFillAuthorized = true :=
            hpos atomFillAuthorized (by decide) (by decide)
          rw [h3i] at h15; cases h15
  · exact hsub34 i hi h3i

/-- Two defeater sets `J₁, J₂` that agree on `{5, 12, 13, 14}` yield the exact same `stepT` on `policyRules`. -/
private theorem stepT_policy_congr_defeaters (facts I J₁ J₂ : BitVec 64)
    (h5  : J₁.getLsbD atomOverrideExempt = J₂.getLsbD atomOverrideExempt)
    (h12 : J₁.getLsbD atomHaltActive = J₂.getLsbD atomHaltActive)
    (h13 : J₁.getLsbD atomSanctionActive = J₂.getLsbD atomSanctionActive)
    (h14 : J₁.getLsbD atomParadox = J₂.getLsbD atomParadox) :
    stepT { facts, rules := policyRules } J₁ I = stepT { facts, rules := policyRules } J₂ I := by
  have heq5 : J₁ &&& bitOf atomOverrideExempt = J₂ &&& bitOf atomOverrideExempt := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and, bitOf_getLsbD atomOverrideExempt k (by decide) hk]
    by_cases h : k = atomOverrideExempt
    · subst h; simp [h5]
    · simp [h]
  have heq14 : J₁ &&& bitOf atomParadox = J₂ &&& bitOf atomParadox := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and, bitOf_getLsbD atomParadox k (by decide) hk]
    by_cases h : k = atomParadox
    · subst h; simp [h14]
    · simp [h]
  have heq1234 : J₁ &&& (bitOf atomHaltActive ||| bitOf atomSanctionActive ||| bitOf atomParadox) =
      J₂ &&& (bitOf atomHaltActive ||| bitOf atomSanctionActive ||| bitOf atomParadox) := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_or,
      bitOf_getLsbD atomHaltActive k (by decide) hk,
      bitOf_getLsbD atomSanctionActive k (by decide) hk,
      bitOf_getLsbD atomParadox k (by decide) hk]
    by_cases c12 : k = atomHaltActive
    · subst c12; simp [h12]
    · by_cases c13 : k = atomSanctionActive
      · subst c13; simp [c12, h13]
      · by_cases c14 : k = atomParadox
        · subst c14; simp [c12, c13, h14]
        · simp [c12, c13, c14]
  simp only [stepT, policyRules, List.foldl_cons, List.foldl_nil, firesRule, BitVec.and_zero,
    heq5, heq14, heq1234]
  rfl

private theorem gamma_policy_congr_defeaters (a0 a1 J₁ J₂ : BitVec 64)
    (h5  : J₁.getLsbD atomOverrideExempt = J₂.getLsbD atomOverrideExempt)
    (h12 : J₁.getLsbD atomHaltActive = J₂.getLsbD atomHaltActive)
    (h13 : J₁.getLsbD atomSanctionActive = J₂.getLsbD atomSanctionActive)
    (h14 : J₁.getLsbD atomParadox = J₂.getLsbD atomParadox) :
    gammaBits (policyProgram a0 a1) J₁ = gammaBits (policyProgram a0 a1) J₂ := by
  rw [← fastGammaPolicy_eq_gammaBits, ← fastGammaPolicy_eq_gammaBits]
  unfold fastGammaPolicy
  rw [stepT_policy_congr_defeaters _ _ J₁ J₂ h5 h12 h13 h14,
      stepT_policy_congr_defeaters _ _ J₁ J₂ h5 h12 h13 h14]

/-- Exact 2-round alternating fixpoint theorem:
For every packed `(a0, a1 : BitVec 64)`, `fastWfPolicy (policyFactsMask a0 a1)` equals the
full 64-step VGRS well-founded model `wfBits (policyProgram a0 a1)`. -/
theorem fastWfPolicy_eq_wfBits (a0 a1 : BitVec 64) :
    fastWfPolicy (policyFactsMask a0 a1) = wfBits (policyProgram a0 a1) := by
  let P := policyProgram a0 a1
  have hg : ∀ J, fastGammaPolicy P.facts J = gammaBits P J := fastGammaPolicy_eq_gammaBits a0 a1
  have hgammaBit : ∀ (J : BitVec 64) (k : Nat) (hk : k < 64),
      (gammaBits P J).getLsbD k = true ↔
        P.facts.getLsbD k = true ∨ ∃ r ∈ P.rules, firesRule J (gammaBits P J) r = true ∧ r.conclBit.getLsbD k = true := by
    intro J k hk
    have h := stepT_getLsbD P J (gammaBits P J) hk
    rwa [gammaBits_fix P J] at h
  have hbit_below11 : ∀ (J : BitVec 64) (k : Nat), k < 11 →
      (gammaBits P J).getLsbD k = P.facts.getLsbD k := by
    intro J k hk
    cases hfk : P.facts.getLsbD k
    · cases hgk : (gammaBits P J).getLsbD k
      · rfl
      · exfalso
        rw [hgammaBit J k (by omega)] at hgk
        rcases hgk with hf | ⟨r, hr, _, hrc⟩
        · rw [hfk] at hf; cases hf
        · simp only [P, policyProgram, policyRules, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
            (dsimp only at hrc; rw [bitOf_getLsbD _ k (by decide) (by omega)] at hrc;
             have hkEq := of_decide_eq_true hrc;
             simp only [atomEligible, atomHaltActive, atomSanctionActive, atomParadox, atomFillAuthorized] at hkEq; omega)
    · exact (hgammaBit J k (by omega)).2 (Or.inl hfk)
  have h12 : ∀ J : BitVec 64, (gammaBits P J).getLsbD atomHaltActive =
      (P.facts.getLsbD atomHaltSignal && !(J.getLsbD atomOverrideExempt)) := by
    intro J
    apply Bool.eq_iff_iff.2
    rw [hgammaBit J atomHaltActive (by decide), Bool.and_eq_true, Bool.not_eq_true']
    have hnf : P.facts.getLsbD atomHaltActive = false := policyFactsMask_high_zero a0 a1 (by decide) (by decide)
    constructor
    · rintro (hf | ⟨r, hr, hfire, hrc⟩)
      · rw [hnf] at hf; cases hf
      · simp only [P, policyProgram, policyRules, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only at hrc; rw [bitOf_getLsbD atomEligible atomHaltActive (by decide) (by decide)] at hrc; simp [atomEligible, atomHaltActive] at hrc
        · obtain ⟨hp, hn⟩ := (firesRule_eq_true_iff _ _ _).1 hfire
          have h2 := hp atomHaltSignal (by decide) (by decide)
          rw [hbit_below11 J atomHaltSignal (by decide)] at h2
          exact ⟨h2, (disjoint_and_zero_iff _ _).1 hn atomOverrideExempt (by decide) (by decide)⟩
        · dsimp only at hrc; rw [bitOf_getLsbD atomSanctionActive atomHaltActive (by decide) (by decide)] at hrc; simp [atomSanctionActive, atomHaltActive] at hrc
        · dsimp only at hrc; rw [bitOf_getLsbD atomParadox atomHaltActive (by decide) (by decide)] at hrc; simp [atomParadox, atomHaltActive] at hrc
        · dsimp only at hrc; rw [bitOf_getLsbD atomFillAuthorized atomHaltActive (by decide) (by decide)] at hrc; simp [atomFillAuthorized, atomHaltActive] at hrc
        · dsimp only at hrc; rw [bitOf_getLsbD atomFillAuthorized atomHaltActive (by decide) (by decide)] at hrc; simp [atomFillAuthorized, atomHaltActive] at hrc
    · rintro ⟨h2, h5⟩
      refine Or.inr ⟨{ posMask := bitOf atomHaltSignal, negMask := bitOf atomOverrideExempt, conclBit := bitOf atomHaltActive },
        by simp [P, policyProgram, policyRules], ?_, by decide⟩
      rw [firesRule_eq_true_iff]
      refine ⟨?_, ?_⟩
      · intro m hm hbm
        dsimp only at hbm; rw [bitOf_getLsbD atomHaltSignal m (by decide) hm] at hbm
        have hmEq : m = atomHaltSignal := of_decide_eq_true hbm
        subst hmEq; rw [hbit_below11 J atomHaltSignal (by decide)]; exact h2
      · rw [disjoint_and_zero_iff]
        intro m hm hbm
        dsimp only at hbm; rw [bitOf_getLsbD atomOverrideExempt m (by decide) hm] at hbm
        have hmEq : m = atomOverrideExempt := of_decide_eq_true hbm
        subst hmEq; exact h5
  have h13 : ∀ J : BitVec 64, (gammaBits P J).getLsbD atomSanctionActive = P.facts.getLsbD atomSanctionHit := by
    intro J
    apply Bool.eq_iff_iff.2
    rw [hgammaBit J atomSanctionActive (by decide)]
    have hnf : P.facts.getLsbD atomSanctionActive = false := policyFactsMask_high_zero a0 a1 (by decide) (by decide)
    constructor
    · rintro (hf | ⟨r, hr, hfire, hrc⟩)
      · rw [hnf] at hf; cases hf
      · simp only [P, policyProgram, policyRules, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only at hrc; rw [bitOf_getLsbD atomEligible atomSanctionActive (by decide) (by decide)] at hrc; simp [atomEligible, atomSanctionActive] at hrc
        · dsimp only at hrc; rw [bitOf_getLsbD atomHaltActive atomSanctionActive (by decide) (by decide)] at hrc; simp [atomHaltActive, atomSanctionActive] at hrc
        · obtain ⟨hp, _⟩ := (firesRule_eq_true_iff _ _ _).1 hfire
          have h3 := hp atomSanctionHit (by decide) (by decide)
          rwa [hbit_below11 J atomSanctionHit (by decide)] at h3
        · dsimp only at hrc; rw [bitOf_getLsbD atomParadox atomSanctionActive (by decide) (by decide)] at hrc; simp [atomParadox, atomSanctionActive] at hrc
        · dsimp only at hrc; rw [bitOf_getLsbD atomFillAuthorized atomSanctionActive (by decide) (by decide)] at hrc; simp [atomFillAuthorized, atomSanctionActive] at hrc
        · dsimp only at hrc; rw [bitOf_getLsbD atomFillAuthorized atomSanctionActive (by decide) (by decide)] at hrc; simp [atomFillAuthorized, atomSanctionActive] at hrc
    · intro h3
      refine Or.inr ⟨{ posMask := bitOf atomSanctionHit, negMask := 0#64, conclBit := bitOf atomSanctionActive },
        by simp [P, policyProgram, policyRules], ?_, by decide⟩
      rw [firesRule_eq_true_iff]
      refine ⟨?_, by simp⟩
      intro m hm hbm
      dsimp only at hbm; rw [bitOf_getLsbD atomSanctionHit m (by decide) hm] at hbm
      have hmEq : m = atomSanctionHit := of_decide_eq_true hbm
      subst hmEq; rw [hbit_below11 J atomSanctionHit (by decide)]; exact h3
  have h14 : ∀ J : BitVec 64, (gammaBits P J).getLsbD atomParadox =
      (P.facts.getLsbD atomParadoxEnable && !(J.getLsbD atomParadox)) := by
    intro J
    apply Bool.eq_iff_iff.2
    rw [hgammaBit J atomParadox (by decide), Bool.and_eq_true, Bool.not_eq_true']
    have hnf : P.facts.getLsbD atomParadox = false := policyFactsMask_high_zero a0 a1 (by decide) (by decide)
    constructor
    · rintro (hf | ⟨r, hr, hfire, hrc⟩)
      · rw [hnf] at hf; cases hf
      · simp only [P, policyProgram, policyRules, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only at hrc; rw [bitOf_getLsbD atomEligible atomParadox (by decide) (by decide)] at hrc; simp [atomEligible, atomParadox] at hrc
        · dsimp only at hrc; rw [bitOf_getLsbD atomHaltActive atomParadox (by decide) (by decide)] at hrc; simp [atomHaltActive, atomParadox] at hrc
        · dsimp only at hrc; rw [bitOf_getLsbD atomSanctionActive atomParadox (by decide) (by decide)] at hrc; simp [atomSanctionActive, atomParadox] at hrc
        · obtain ⟨hp, hn⟩ := (firesRule_eq_true_iff _ _ _).1 hfire
          have h4 := hp atomParadoxEnable (by decide) (by decide)
          rw [hbit_below11 J atomParadoxEnable (by decide)] at h4
          exact ⟨h4, (disjoint_and_zero_iff _ _).1 hn atomParadox (by decide) (by decide)⟩
        · dsimp only at hrc; rw [bitOf_getLsbD atomFillAuthorized atomParadox (by decide) (by decide)] at hrc; simp [atomFillAuthorized, atomParadox] at hrc
        · dsimp only at hrc; rw [bitOf_getLsbD atomFillAuthorized atomParadox (by decide) (by decide)] at hrc; simp [atomFillAuthorized, atomParadox] at hrc
    · rintro ⟨h4, h14f⟩
      refine Or.inr ⟨{ posMask := bitOf atomParadoxEnable, negMask := bitOf atomParadox, conclBit := bitOf atomParadox },
        by simp [P, policyProgram, policyRules], ?_, by decide⟩
      rw [firesRule_eq_true_iff]
      refine ⟨?_, ?_⟩
      · intro m hm hbm
        dsimp only at hbm; rw [bitOf_getLsbD atomParadoxEnable m (by decide) hm] at hbm
        have hmEq : m = atomParadoxEnable := of_decide_eq_true hbm
        subst hmEq; rw [hbit_below11 J atomParadoxEnable (by decide)]; exact h4
      · rw [disjoint_and_zero_iff]
        intro m hm hbm
        dsimp only at hbm; rw [bitOf_getLsbD atomParadox m (by decide) hm] at hbm
        have hmEq : m = atomParadox := of_decide_eq_true hbm
        subst hmEq; exact h14f
  have ht1_5 : (roundsBits P 1).getLsbD atomOverrideExempt = P.facts.getLsbD atomOverrideExempt :=
    hbit_below11 _ atomOverrideExempt (by decide)
  have ht2_5 : (roundsBits P 2).getLsbD atomOverrideExempt = P.facts.getLsbD atomOverrideExempt :=
    hbit_below11 _ atomOverrideExempt (by decide)
  have hu0_14 : (gammaBits P 0#64).getLsbD atomParadox = P.facts.getLsbD atomParadoxEnable := by
    rw [h14]; simp
  have ht1_14 : (roundsBits P 1).getLsbD atomParadox = false := by
    show (gammaBits P (gammaBits P 0#64)).getLsbD atomParadox = false
    rw [h14, hu0_14]; cases P.facts.getLsbD atomParadoxEnable <;> rfl
  have hu1_14 : (gammaBits P (roundsBits P 1)).getLsbD atomParadox = P.facts.getLsbD atomParadoxEnable := by
    rw [h14, ht1_14]; simp
  have ht2_14 : (roundsBits P 2).getLsbD atomParadox = false := by
    show (gammaBits P (gammaBits P (roundsBits P 1))).getLsbD atomParadox = false
    rw [h14, hu1_14]; cases P.facts.getLsbD atomParadoxEnable <;> rfl
  have hfix2 : roundsBits P 3 = roundsBits P 2 := by
    show gammaBits P (gammaBits P (roundsBits P 2)) = gammaBits P (gammaBits P (roundsBits P 1))
    apply gamma_policy_congr_defeaters a0 a1
    · rw [hbit_below11 _ atomOverrideExempt (by decide), hbit_below11 _ atomOverrideExempt (by decide)]
    · rw [h12, h12, ht2_5, ht1_5]
    · rw [h13, h13]
    · rw [h14, h14, ht2_14, ht1_14]
  have hwf1 : roundsBits P 2 = (wfBits P).1 := rounds_const_eq_wf P hfix2
  change fastWfPolicy P.facts = wfBits P
  unfold fastWfPolicy
  simp only [hg]
  have hpair : (roundsBits P 2, gammaBits P (roundsBits P 2)) = ((wfBits P).1, (wfBits P).2) := by
    rw [wfBits_snd, hwf1]
  exact hpair

/-! ### Self-Contained `SemWP` Rules for `hashReadW` and `hashAllocW` -/

private theorem agree_lookup_loc {V : Nat → BitVec 64} {es es' : ESt} {i : Nat}
    (hext : es.Extends es') (hAg : Agree V es') (hi : i < es.vals.length) :
    es.v i = V i :=
  ((Agree.of_extends hext hAg) i hi).symm

/-- Guarded 4-word arena hash-record read WP rule (`hashReadW`). -/
theorem wp_hashReadW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {p : W .hashPtr} (hp : p.id < n) :
    SemWP V g gVal n es (hashReadW p) (fun out n' es' =>
      n < n' ∧ out.1.id < n' ∧ out.2.1.id < n' ∧ out.2.2.1.id < n' ∧ out.2.2.2.id < n' ∧
      (gVal = true →
        let r0 := es.reply
        let r1 := (es.ask (.read (V p.id))).reply
        es'.log = es.log ++ [(.read (V p.id), r0), (.read (V p.id ^^^ 1#64), r1)] ∧
        V out.1.id = r0.getD 0 0#64 ∧
        V out.2.1.id = r0.getD 1 0#64 ∧
        V out.2.2.1.id = r1.getD 0 0#64 ∧
        V out.2.2.2.id = r1.getD 1 0#64) ∧
      (gVal = false → es'.log = es.log)) := ⟨by
  intro hlen hg hgVal hAg hSt
  dsimp only [runSem, hashReadW] at hAg hSt ⊢
  let es' := estep es (.hashRead g.id p.id)
  change Agree V es' at hAg
  change es'.status = 0#64 at hSt
  have hext : es.Extends es' := (estep_vals_len_and_extends es (.hashRead g.id p.id) rfl).2
  have hSt₀ : es.status = 0#64 := estep_status_zero es (.hashRead g.id p.id) hSt
  have hvg := agree_lookup_loc hext hAg (hlen ▸ hg)
  have hvp := agree_lookup_loc hext hAg (hlen ▸ hp)
  have hruns : es.runs (es.v g.id) = gVal := by
    unfold ESt.runs; simp only [hSt₀, decide_true, Bool.true_and, hvg, hgVal]
  have hlen' : es'.vals.length = n + 4 := by
    rw [(estep_vals_len_and_extends es (.hashRead g.id p.id) rfl).1, hlen]; rfl
  refine ⟨by show n < n + 4; omega, by show n < n + 4; omega, by show n + 1 < n + 4; omega,
    by show n + 2 < n + 4; omega, by show n + 3 < n + 4; omega, fun hgT => ?_, fun hgF => ?_⟩
  · have hrT : es.runs (es.v g.id) = true := hruns.trans hgT
    let e1 := es.ask (.read (V p.id))
    have hes' : es' = (e1.ask (.read (V p.id ^^^ 1#64))).pushAll
        [es.reply.getD 0 0#64, es.reply.getD 1 0#64, e1.reply.getD 0 0#64, e1.reply.getD 1 0#64] := by
      simp only [es', estep, hashReadOp, hrT, ↓reduceIte, hvp, e1]
    have hget : ∀ k < 4, V (n + k) =
        ([es.reply.getD 0 0#64, es.reply.getD 1 0#64, e1.reply.getD 0 0#64, e1.reply.getD 1 0#64]).getD k 0#64 := by
      intro k hk
      rw [hAg (n + k) (by omega), hes']
      simp only [ESt.pushAll, ESt.ask, ESt.v, List.getD_eq_getElem?_getD, e1]
      rw [List.getElem?_append_right (by omega)]
      have hsub : n + k - es.vals.length = k := by omega
      rw [hsub]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change es'.log = _
      rw [hes']; simp [ESt.pushAll, ESt.ask, e1, List.append_assoc]
    · exact hget 0 (by decide)
    · exact hget 1 (by decide)
    · exact hget 2 (by decide)
    · exact hget 3 (by decide)
  · have hrF : es.runs (es.v g.id) = false := hruns.trans hgF
    change es'.log = es.log
    have hes'F : es' = es.pushAll [0#64, 0#64, 0#64, 0#64] := by
      simp only [es', estep, hashReadOp, hrF, Bool.false_eq_true, ↓reduceIte]
    rw [hes'F]; rfl⟩

/-- Guarded 4-word arena hash-record allocation WP rule (`hashAllocW`). -/
theorem wp_hashAllocW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {v0 v1 v2 v3 : W .u64}
    (h0 : v0.id < n) (h1 : v1.id < n) (h2 : v2.id < n) (h3 : v3.id < n) :
    SemWP V g gVal n es (hashAllocW v0 v1 v2 v3) (fun ptr n' es' =>
      n < n' ∧ ptr.id < n' ∧
      (gVal = true →
        es'.log = es.log ++ [(.alloc [(V v0.id, V v1.id), (V v2.id, V v3.id)], es.reply)] ∧
        V ptr.id = es.reply.getD 0 0#64) ∧
      (gVal = false → es'.log = es.log ∧ V ptr.id = 0#64)) := ⟨by
  intro hlen hg hgVal hAg hSt
  dsimp only [runSem, hashAllocW] at hAg hSt ⊢
  let es' := estep es (.hashAlloc g.id v0.id v1.id v2.id v3.id)
  change Agree V es' at hAg
  change es'.status = 0#64 at hSt
  have hext : es.Extends es' := (estep_vals_len_and_extends es (.hashAlloc g.id v0.id v1.id v2.id v3.id) rfl).2
  have hSt₀ : es.status = 0#64 := estep_status_zero es (.hashAlloc g.id v0.id v1.id v2.id v3.id) hSt
  have hvg := agree_lookup_loc hext hAg (hlen ▸ hg)
  have hv0 := agree_lookup_loc hext hAg (hlen ▸ h0)
  have hv1 := agree_lookup_loc hext hAg (hlen ▸ h1)
  have hv2 := agree_lookup_loc hext hAg (hlen ▸ h2)
  have hv3 := agree_lookup_loc hext hAg (hlen ▸ h3)
  have hruns : es.runs (es.v g.id) = gVal := by
    unfold ESt.runs; simp only [hSt₀, decide_true, Bool.true_and, hvg, hgVal]
  have hlen' : es'.vals.length = n + 1 := by
    rw [(estep_vals_len_and_extends es (.hashAlloc g.id v0.id v1.id v2.id v3.id) rfl).1, hlen]; rfl
  refine ⟨by show n < n + 1; omega, by show n < n + 1; omega, fun hgT => ?_, fun hgF => ?_⟩
  · have hrT : es.runs (es.v g.id) = true := hruns.trans hgT
    have hes' : es' = (es.ask (.alloc [(V v0.id, V v1.id), (V v2.id, V v3.id)])).push (es.reply.getD 0 0#64) := by
      simp only [es', estep, allocOp, hrT, ↓reduceIte, hv0, hv1, hv2, hv3]
    refine ⟨by change es'.log = _; rw [hes']; rfl, ?_⟩
    show V n = es.reply.getD 0 0#64
    rw [hAg n (by omega), hes']
    simp only [ESt.push, ESt.pushAll, ESt.ask, ESt.v, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), show n - es.vals.length = 0 by omega]
    rfl
  · have hrF : es.runs (es.v g.id) = false := hruns.trans hgF
    have hes'F : es' = es.push 0#64 := by
      simp only [es', estep, allocOp, hrF, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by change es'.log = es.log; rw [hes'F]; rfl, ?_⟩
    show V n = 0#64
    rw [hAg n (by omega), hes'F]
    simp only [ESt.push, ESt.pushAll, ESt.v, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), show n - es.vals.length = 0 by omega]
    rfl⟩

/-! ### `SemDsl` Implementation of `stepT`, `fastGammaPolicy`, `fastWfPolicy`, and `defeasiblePolicySrc` -/

/-- Apply one `BitRule` inside `SemM` (`acc' = if firesRule J I r then acc ||| r.conclBit else acc`). -/
def applyRuleW (jW iW accW : W .u64) (r : BitRule) : SemM (W .u64) := do
  let posC   ← constW r.posMask
  let negC   ← constW r.negMask
  let conclC ← constW r.conclBit
  let iPos   ← iW &&w posC
  let posOk  ← (iPos === posC)
  let jNeg   ← jW &&w negC
  let negOk  ← isZeroW jNeg
  let fires  ← posOk &&w negOk
  let orAcc  ← accW ||w conclC
  muxW fires orAcc accW

theorem wp_applyRuleW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {jW iW accW : W .u64} (hj : jW.id < n) (hi : iW.id < n) (hacc : accW.id < n) (r : BitRule) :
    SemWP V g gVal n es (applyRuleW jW iW accW r) (fun out n' es' =>
      n < n' ∧ out.id < n' ∧ es'.log = es.log ∧
      V out.id = if firesRule (V jW.id) (V iW.id) r then V accW.id ||| r.conclBit else V accW.id) := by
  unfold applyRuleW
  sem_vcgen
  refine ⟨by omega, trivial, trivial, ?_⟩
  unfold firesRule
  simp_all only [Bool.and_eq_true, decide_eq_true_eq]

/-- Fold a list of `BitRule`s inside `SemM`, computing `stepT { facts, rules } J I`. -/
def foldRulesW (jW iW : W .u64) : List BitRule → W .u64 → SemM (W .u64)
  | [], accW => return accW
  | r :: rs, accW => do
    let acc' ← applyRuleW jW iW accW r
    foldRulesW jW iW rs acc'

theorem wp_foldRulesW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool}
    {jW iW : W .u64} :
    ∀ (rs : List BitRule) (n : Nat) (es : ESt) (accW : W .u64),
      jW.id < n → iW.id < n → accW.id < n →
      SemWP V g gVal n es (foldRulesW jW iW rs accW) (fun out n' es' =>
        n ≤ n' ∧ out.id < n' ∧ es'.log = es.log ∧
        V out.id = rs.foldl (fun acc r => if firesRule (V jW.id) (V iW.id) r then acc ||| r.conclBit else acc) (V accW.id))
  | [], n, es, accW, _, _, hacc =>
    SemWP.pure fun _ _ _ => ⟨Nat.le_refl n, hacc, rfl, rfl⟩
  | r :: rs, n, es, accW, hj, hi, hacc => by
    unfold foldRulesW
    apply (wp_applyRuleW hj hi hacc r).step
    intro acc1 n1 es1 hle1 ⟨hn1, hacc1, hlog1, hv1⟩
    refine (wp_foldRulesW rs n1 es1 acc1 (Nat.lt_of_lt_of_le hj hle1) (Nat.lt_of_lt_of_le hi hle1) hacc1).weaken
      fun out n2 es2 _ ⟨hle2, hout, hlog2, hv2⟩ => ?_
    refine ⟨Nat.le_trans hle1 hle2, hout, hlog2.trans hlog1, ?_⟩
    rw [hv2, hv1]; rfl

/-- Evaluate `fastGammaPolicy facts J` inside `SemM`. -/
def fastGammaPolicyW (factsW jW : W .u64) : SemM (W .u64) := do
  let s2 ← foldRulesW jW factsW policyRules factsW
  foldRulesW jW s2 policyRules factsW

theorem wp_fastGammaPolicyW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {factsW jW : W .u64} (hf : factsW.id < n) (hj : jW.id < n) :
    SemWP V g gVal n es (fastGammaPolicyW factsW jW) (fun out n' es' =>
      n ≤ n' ∧ out.id < n' ∧ es'.log = es.log ∧
      V out.id = fastGammaPolicy (V factsW.id) (V jW.id)) := by
  unfold fastGammaPolicyW
  apply (wp_foldRulesW policyRules n es factsW hj hf hf).step
  intro s2 n1 es1 hle1 ⟨_, hs2, hlog1, hvs2⟩
  refine (wp_foldRulesW policyRules n1 es1 factsW
      (Nat.lt_of_lt_of_le hj hle1) hs2 (Nat.lt_of_lt_of_le hf hle1)).weaken
    fun out n2 es2 _ ⟨hle2, hout, hlog2, hvout⟩ => ?_
  refine ⟨Nat.le_trans hle1 hle2, hout, hlog2.trans hlog1, ?_⟩
  rw [hvout, hvs2]; rfl

/-- Evaluate the full VGRS alternating fixpoint `(supported, possible) = fastWfPolicy facts` inside `SemM`. -/
def fastWfPolicyW (factsW : W .u64) : SemM (W .u64 × W .u64) := do
  let z  ← constW 0#64
  let u0 ← fastGammaPolicyW factsW z
  let t1 ← fastGammaPolicyW factsW u0
  let u1 ← fastGammaPolicyW factsW t1
  let t2 ← fastGammaPolicyW factsW u1
  let u2 ← fastGammaPolicyW factsW t2
  return (t2, u2)

theorem wp_fastWfPolicyW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {factsW : W .u64} (hf : factsW.id < n) :
    SemWP V g gVal n es (fastWfPolicyW factsW) (fun out n' es' =>
      n ≤ n' ∧ out.1.id < n' ∧ out.2.id < n' ∧ es'.log = es.log ∧
      V out.1.id = (fastWfPolicy (V factsW.id)).1 ∧
      V out.2.id = (fastWfPolicy (V factsW.id)).2) := by
  unfold fastWfPolicyW
  apply (wp_constW 0#64).step; intro z n1 es1 hle1 ⟨hn1, hz, hlog1, hvz⟩
  apply (wp_fastGammaPolicyW (Nat.lt_of_lt_of_le hf hle1) hz).step
  intro u0 n2 es2 hle2 ⟨_, hu0, hlog2, hvu0⟩
  have hf2 : factsW.id < n2 := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hf hle1) hle2
  apply (wp_fastGammaPolicyW hf2 hu0).step
  intro t1 n3 es3 hle3 ⟨_, ht1, hlog3, hvt1⟩
  have hf3 : factsW.id < n3 := Nat.lt_of_lt_of_le hf2 hle3
  apply (wp_fastGammaPolicyW hf3 ht1).step
  intro u1 n4 es4 hle4 ⟨_, hu1, hlog4, hvu1⟩
  have hf4 : factsW.id < n4 := Nat.lt_of_lt_of_le hf3 hle4
  apply (wp_fastGammaPolicyW hf4 hu1).step
  intro t2 n5 es5 hle5 ⟨_, ht2, hlog5, hvt2⟩
  have hf5 : factsW.id < n5 := Nat.lt_of_lt_of_le hf4 hle5
  apply (wp_fastGammaPolicyW hf5 ht2).step
  intro u2 n6 es6 hle6 ⟨_, hu2, hlog6, hvu2⟩
  apply SemWP.pure
  intro _ _ _
  refine ⟨by omega, Nat.lt_of_lt_of_le ht2 hle6, hu2,
    hlog6.trans (hlog5.trans (hlog4.trans (hlog3.trans (hlog2.trans hlog1)))), ?_, ?_⟩
  · rw [hvt2, hvu1, hvt1, hvu0, hvz]; rfl
  · rw [hvu2, hvt2, hvu1, hvt1, hvu0, hvz]; rfl

/-- Build the ground fact bitmask inside `SemM` from unpacked `PolicyFactInputW` and `PolicyWindowInputW`. -/
def buildFactsMaskW (a0 a1 : W .u64) : SemM (W .u64) := do
  let z        ← constW 0#64
  let slipBitC ← constW (bitOf atomSlippageOk)
  let timeBitC ← constW (bitOf atomNotExpired)
  let lotBitC  ← constW (bitOf atomLotOk)
  let f        ← PolicyFactInput.unpackW a0
  let w        ← PolicyWindowInput.unpackW a1
  let slipOk   ← (f.observedSlippageBps <=w f.maxSlippageBps)
  let timeOk   ← (f.nowSlotLow <=w w.expirySlotLow)
  let amtPos   ← (z <w w.fillAmount)
  let amtCap   ← (w.fillAmount <=w w.maxFillAmount)
  let lotOk    ← amtPos &&w amtCap
  let slipW    ← muxW slipOk slipBitC z
  let timeW    ← muxW timeOk timeBitC z
  let lotW     ← muxW lotOk lotBitC z
  let m1       ← f.baseFacts ||w slipW
  let m2       ← m1 ||w timeW
  m2 ||w lotW

theorem wp_buildFactsMaskW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {a0 a1 : W .u64} (ha0 : a0.id < n) (ha1 : a1.id < n) :
    SemWP V g gVal n es (buildFactsMaskW a0 a1) (fun factsW n' es' =>
      n ≤ n' ∧ factsW.id < n' ∧ es'.log = es.log ∧
      (gVal = true → PolicyFactInput.padOk (V a0.id) ∧ PolicyWindowInput.padOk (V a1.id)) ∧
      V factsW.id = policyFactsMask (V a0.id) (V a1.id)) := by
  unfold buildFactsMaskW PolicyFactInput.unpackW PolicyWindowInput.unpackW
  sem_vcgen
  refine ⟨by omega, trivial, trivial, ?_, ?_⟩
  · intro hg
    exact ⟨by simp_all [PolicyFactInput.padOk], by simp_all [PolicyWindowInput.padOk]⟩
  · unfold policyFactsMask PolicyFactInput.unpack PolicyWindowInput.unpack
    simp_all only [BitVec.toNat_zero, Bool.and_eq_true, decide_eq_true_eq]

/-- Defeasible Policy Region:
1. Unpacks `PolicyFactInput` (`arg0`) and `PolicyWindowInput` (`arg1`) via `sem_packed` (rejecting
   any non-zero reserved padding).
2. Evaluates verified 64-bit slippage, expiry, and lot-size comparators into ground fact bits.
3. Computes the exact VGRS 3-valued well-founded model `(supported, possible)` via `fastWfPolicyW`.
4. **Fail-closed gate:** traps unless `ATOM_FILL_AUTHORIZED` is strictly `.supported`
   (refusing `.undefined` paradoxes, active halt/sanction defeaters, and positive-only cycles).
5. Reads the private 256-bit `DRGLINK/BUS/v1` salt from arena cell `0` (`hashReadW`), computes
   the salted 2-call `TurboShake12` `DRGLINK/BUS/v1` commitment over `(a0, a1, supported, possible)`
   matching `PanZk.ZkLean.SemVmBook.busPortCommit256`, and allocates it via `hashAllocW`
   (`ArenaHashPtr` -> `settled_root`). -/
def defeasiblePolicyProg : SemM (W .hashPtr) := do
  let a0 ← arg0W .u64
  let a1 ← arg1W .u64
  let factsW ← buildFactsMaskW a0 a1
  let (suppW, possW) ← fastWfPolicyW factsW
  let authBitC ← constW (bitOf atomFillAuthorized)
  let authMasked ← suppW &&w authBitC
  let authOk ← neZeroW authMasked
  requireW authOk
  -- Private 256-bit DRGLINK/BUS/v1 salt at arena hash-record ptr 0 (`cells 0, 1`):
  let saltPtr : W .hashPtr ← emitW .hashPtr (.const 0#64)
  let (s0, s1, s2, s3) ← hashReadW saltPtr
  let domA ← constW domDrgLinkA
  let domB ← constW domDrgLinkB
  let schW ← constW schemaDefeasiblePolicyV1
  let fourW ← constW 4#64
  let (sh0, sh1, sh2, sh3) ← hash8W domA domB schW s0 s1 s2 s3 fourW
  let (c0, c1, c2, c3) ← hash8W sh0 sh1 sh2 sh3 a0 a1 suppW possW
  hashAllocW c0 c1 c2 c3

/-- Compiled `SemSrc` region (`regionId = 0`, `cost = 2`, 0 carried inputs). Its circuit contains the fixed
rule table `policyRules`; another policy is another region with another book digest. -/
def defeasiblePolicySrc : SemSrc :=
  SemM.region 0 "defeasible_policy" 2 defeasiblePolicyProg

/-- Complete `SemBook` hosting `defeasiblePolicySrc` under `TurboShake12` + `ArenaHashPtr`. -/
def defeasiblePolicyBook : SemBook where
  name     := "defeasible_policy"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs     := [defeasiblePolicySrc]

/-- The `SVB7` bytes of `defeasiblePolicyBook`. -/
def defeasiblePolicySemBook : ByteArray :=
  encodeSemBook defeasiblePolicyBook

/-- Emit `defeasible_policy.sembook` and print its stats and 48-byte `SemVmBookDigest`. -/
def emitDefeasiblePolicySemBook (outPath : String) : IO Unit := do
  let bytes := defeasiblePolicySemBook
  IO.FS.writeBinFile outPath bytes
  for r in defeasiblePolicyBook.regions do
    IO.println s!"defeasible_policy region {r.src.name}: words={r.circuit.numWords} andRows={r.circuit.andRows.length} effects={r.effects.length} bytes={bytes.size}"

/-- Pure functional specification of a non-trapping `defeasiblePolicySrc` execution:
1. Both packed inputs have zero reserved padding (`padOk`);
2. `ATOM_FILL_AUTHORIZED` is strictly `.supported` (`admitsAtom = true`) in the full 64-step
   VGRS well-founded model `wfBits (policyProgram a0 a1)`;
3. The effect log records the exact private-salt arena read at cells `(0, 1)`, the two
   `TurboShake12` `DRGLINK/BUS/v1` sponge calls over `(a0, a1, supported, possible)`, and the
   arena allocation of the resulting 256-bit bus commitment. -/
def DefeasiblePolicySpec (a0 a1 retPtr : BitVec 64) (log : List (Query × Reply)) : Prop :=
  PolicyFactInput.padOk a0 ∧
  PolicyWindowInput.padOk a1 ∧
  statusBits (wfBits (policyProgram a0 a1)) atomFillAuthorized = .supported ∧
  admitsAtom (policyProgram a0 a1) atomFillAuthorized = true ∧
  ∃ s0 s1 s2 s3 sh0 sh1 sh2 sh3 c0 c1 c2 c3 r0 r1 rh1 rh2 ra,
    log =
      [ (.read 0#64, r0)
      , (.read 1#64, r1)
      , (.hash [domDrgLinkA, domDrgLinkB, schemaDefeasiblePolicyV1, s0, s1, s2, s3, 4#64] 4, rh1)
      , (.hash [sh0, sh1, sh2, sh3, a0, a1, (wfBits (policyProgram a0 a1)).1, (wfBits (policyProgram a0 a1)).2] 4, rh2)
      , (.alloc [(c0, c1), (c2, c3)], ra) ] ∧
    s0 = r0.getD 0 0#64 ∧ s1 = r0.getD 1 0#64 ∧
    s2 = r1.getD 0 0#64 ∧ s3 = r1.getD 1 0#64 ∧
    sh0 = rh1.getD 0 0#64 ∧ sh1 = rh1.getD 1 0#64 ∧
    sh2 = rh1.getD 2 0#64 ∧ sh3 = rh1.getD 3 0#64 ∧
    c0 = rh2.getD 0 0#64 ∧ c1 = rh2.getD 1 0#64 ∧
    c2 = rh2.getD 2 0#64 ∧ c3 = rh2.getD 3 0#64 ∧
    retPtr = ra.getD 0 0#64

private theorem wp_constHashPtr0 {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} :
    SemWP V g gVal n es (emitW .hashPtr (.const 0#64)) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = 0#64) := ⟨by
  intro hlen _ _ hAg _
  change Agree V (es.push 0#64) at hAg
  have hlt : es.vals.length < (es.push 0#64).vals.length := by simp [ESt.push, ESt.pushAll]
  have hv : V es.vals.length = 0#64 := by
    rw [hAg es.vals.length hlt]; simp [ESt.push, ESt.pushAll, ESt.v]
  rw [hlen] at hv
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, rfl, hv⟩⟩

/-- End-to-End `SemDsl` WP Proof for `defeasiblePolicyProg`:
Composes `wp_buildFactsMaskW`, `wp_fastWfPolicyW`, `sem_vcgen`, `wp_hashReadW`, `wp_hash8W`,
`wp_hashAllocW`, and `fastWfPolicy_eq_wfBits`. -/
theorem defeasiblePolicyProg_wp (V : Nat → BitVec 64) (es₁ : ESt) (a0 a1 : BitVec 64)
    (h0 : V 0 = a0) (h1 : V 1 = a1) (hlog0 : es₁.log = []) :
    SemWP V ⟨2⟩ true 3 es₁ defeasiblePolicyProg (fun retW _ esF =>
      DefeasiblePolicySpec a0 a1 (V retW.id) esF.log) := by
  unfold defeasiblePolicyProg
  apply (wp_arg0W .u64 (by decide)).step; intro wa0 n1 es1 _ ⟨hn1, hes1, _, hwa0, hva0⟩
  subst hn1; subst hes1
  apply (wp_arg1W .u64 (by decide)).step; intro wa1 n2 es2 _ ⟨hn2, hes2, _, hwa1, hva1⟩
  subst hn2; subst hes2
  apply (wp_buildFactsMaskW hwa0 hwa1).step; intro factsW n3 es3 hle3 ⟨_, hfacts, hlog3, hpad, hvfacts⟩
  apply (wp_fastWfPolicyW hfacts).step; intro ⟨suppW, possW⟩ n4 es4 hle4 ⟨_, hsupp, hposs, hlog4, hvsupp, hvposs⟩
  dsimp only at hsupp hposs hvsupp hvposs
  apply (wp_constW (bitOf atomFillAuthorized)).step; intro authBitC n5 es5 hle5 ⟨hn5, hauthC, hlog5, hvauthC⟩
  apply (wp_andW (Nat.lt_of_lt_of_le hsupp hle5) hauthC).step; intro authMasked n6 es6 hle6 ⟨hn6, hauthM, hlog6, hvauthM⟩
  apply (wp_neZeroW hauthM).step; intro authOk n7 es7 hle7 ⟨hn7, hauthOk, hlog7, hvauthOk⟩
  apply (wp_requireW hauthOk).step; intro _ n8 es8 hle8 ⟨hn8, hlog8, hreqAuth⟩
  apply wp_constHashPtr0.step; intro saltPtr n9 es9 hle9 ⟨hn9, hsaltPtr, hlog9, hvsaltPtr⟩
  apply (wp_hashReadW hsaltPtr).step
  intro ⟨s0, s1, s2, s3⟩ n10 es10 hle10 ⟨hn10, hs0, hs1, hs2, hs3, hreadT, _⟩
  dsimp only at hs0 hs1 hs2 hs3 hreadT
  apply (wp_constW domDrgLinkA).step; intro domA n11 es11 hle11 ⟨hn11, hdomA, hlog11, hvdomA⟩
  apply (wp_constW domDrgLinkB).step; intro domB n12 es12 hle12 ⟨hn12, hdomB, hlog12, hvdomB⟩
  apply (wp_constW schemaDefeasiblePolicyV1).step; intro schW n13 es13 hle13 ⟨hn13, hschW, hlog13, hvschW⟩
  apply (wp_constW 4#64).step; intro fourW n14 es14 hle14 ⟨hn14, hfourW, hlog14, hvfourW⟩
  apply (wp_hash8W (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).step
  intro ⟨sh0, sh1, sh2, sh3⟩ n15 es15 hle15 ⟨hn15, hsh0, hsh1, hsh2, hsh3, hhash1T, _⟩
  dsimp only at hsh0 hsh1 hsh2 hsh3 hhash1T
  apply (wp_hash8W (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).step
  intro ⟨c0, c1, c2, c3⟩ n16 es16 hle16 ⟨hn16, hc0, hc1, hc2, hc3, hhash2T, _⟩
  dsimp only at hc0 hc1 hc2 hc3 hhash2T
  refine (wp_hashAllocW hc0 hc1 hc2 hc3).weaken fun retW n17 es17 _ ⟨_, _, hallocT, _⟩ => ?_
  have hlog8_nil : es8.log = [] := by
    rw [hlog8, hlog7, hlog6, hlog5, hlog4, hlog3, hlog0]
  have hlog9_nil : es9.log = [] := hlog9.trans hlog8_nil
  have hv0' : V wa0.id = a0 := hva0.trans h0
  have hv1' : V wa1.id = a1 := hva1.trans h1
  obtain ⟨hpad0, hpad1⟩ := hpad rfl
  rw [hv0'] at hpad0; rw [hv1'] at hpad1
  have hwfEq : fastWfPolicy (policyFactsMask a0 a1) = wfBits (policyProgram a0 a1) :=
    fastWfPolicy_eq_wfBits a0 a1
  have hsuppEq : V suppW.id = (wfBits (policyProgram a0 a1)).1 := by
    rw [hvsupp, hvfacts, hv0', hv1', hwfEq]
  have hpossEq : V possW.id = (wfBits (policyProgram a0 a1)).2 := by
    rw [hvposs, hvfacts, hv0', hv1', hwfEq]
  have hAuthBitTrue : (wfBits (policyProgram a0 a1)).1.getLsbD atomFillAuthorized = true := by
    have hbit0 := hreqAuth rfl
    rw [hvauthOk, maskOf_getLsbD_zero] at hbit0
    have hnz : V authMasked.id ≠ 0#64 := of_decide_eq_true hbit0
    rw [hvauthM, hsuppEq, hvauthC] at hnz
    cases hb : (wfBits (policyProgram a0 a1)).1.getLsbD atomFillAuthorized
    · exfalso
      apply hnz
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, bitOf, single_bit_getLsbD atomFillAuthorized i (by decide) hi]
      by_cases h : i = atomFillAuthorized
      · subst h; simp [hb]
      · simp [h]
    · rfl
  have hStatus : statusBits (wfBits (policyProgram a0 a1)) atomFillAuthorized = .supported := by
    simp [statusBits, hAuthBitTrue]
  obtain ⟨hlogRead, hvs0, hvs1, hvs2, hvs3⟩ := hreadT rfl
  have hlog14 : es14.log = es10.log := hlog14.trans (hlog13.trans (hlog12.trans hlog11))
  obtain ⟨hlogH1, hvsh0, hvsh1, hvsh2, hvsh3⟩ := hhash1T rfl
  obtain ⟨hlogH2, hvc0, hvc1, hvc2, hvc3⟩ := hhash2T rfl
  obtain ⟨hlogAl, hvret⟩ := hallocT rfl
  refine ⟨hpad0, hpad1, hStatus, by simp [admitsAtom, hStatus], ?_⟩
  refine ⟨V s0.id, V s1.id, V s2.id, V s3.id,
          V sh0.id, V sh1.id, V sh2.id, V sh3.id,
          V c0.id, V c1.id, V c2.id, V c3.id,
          es9.reply, (es9.ask (.read (V saltPtr.id))).reply, es14.reply, es15.reply, es16.reply,
          ?_, hvs0, hvs1, hvs2, hvs3, hvsh0, hvsh1, hvsh2, hvsh3, hvc0, hvc1, hvc2, hvc3, hvret⟩
  rw [hlogAl, hlogH2, hlogH1, hlog14, hlogRead, hlog9_nil, List.nil_append,
      hvsaltPtr, hvdomA, hvdomB, hvschW, hvfourW, hv0', hv1', hsuppEq, hpossEq]
  simp [BitVec.zero_xor]

/-- Top-Level `evalSrc` Soundness:
Every non-trapping execution of `defeasiblePolicySrc` satisfies `DefeasiblePolicySpec`
(including `admitsAtom (policyProgram a0 a1) atomFillAuthorized = true` in full VGRS `wfBits`). -/
theorem defeasiblePolicy_eval_sound (a0 a1 fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc defeasiblePolicySrc a0 a1 fuelIn [] rs).status = 0#64) :
    DefeasiblePolicySpec a0 a1
      (evalSrc defeasiblePolicySrc a0 a1 fuelIn [] rs).ret
      (evalSrc defeasiblePolicySrc a0 a1 fuelIn [] rs).log :=
  (SemM.evalSrc_wp 0 "defeasible_policy" 2 defeasiblePolicyProg a0 a1 fuelIn rs
    (fun ret log => DefeasiblePolicySpec a0 a1 ret log)
    (fun V es₁ h0 h1 hlog => defeasiblePolicyProg_wp V es₁ a0 a1 h0 h1 hlog) hok).2

/-- End-to-End Compiled `WordCircuit` Soundness:
Every satisfying assignment `w` of `(SemReg.compile defeasiblePolicySrc).circuit` on an enabled
lane (`w wEn = allOnes`) with `status = 0` satisfies `DefeasiblePolicySpec`. -/
theorem defeasiblePolicy_circuit_sound (w : Nat → BitVec 64)
    (hsat : (SemReg.compile defeasiblePolicySrc).circuit.Sat w)
    (hen : w wEn = BitVec.allOnes 64)
    (hok : w (SemReg.compile defeasiblePolicySrc).statusWord = 0#64) :
    DefeasiblePolicySpec (w wArg0) (w wArg1)
      (w (SemReg.compile defeasiblePolicySrc).ret0Word)
      ((SemReg.compile defeasiblePolicySrc).effects.filterMap (portQR w)) :=
  (SemM.compiled_region_wp 0 "defeasible_policy" 2 (by decide) (by decide) defeasiblePolicyProg
    w hsat hen hok
    (fun ret log => DefeasiblePolicySpec (w wArg0) (w wArg1) ret log)
    (fun V es₁ h0 h1 hlog => defeasiblePolicyProg_wp V es₁ (w wArg0) (w wArg1) h0 h1 hlog)).2

/-! ### Inputs on which `defeasiblePolicySrc` traps: a live defeater, a paradox, a cycle, bad padding -/

/-- Helper constructor for valid baseline inputs (`KYC + QUOTE + MERKLE`, `slip 30 ≤ 50`, `slot 100 ≤ 200`, `lot 100 ≤ 500`). -/
def baselineFactWord (extraBase : BitVec 64) : BitVec 64 :=
  PolicyFactInput.pack
    { baseFacts := bitOf atomKycTier2 ||| bitOf atomQuoteFresh ||| bitOf atomMerkleAnchorOk ||| extraBase
    , observedSlippageBps := 30#64
    , maxSlippageBps := 50#64
    , nowSlotLow := 100#64 }

def baselineWindowWord : BitVec 64 :=
  PolicyWindowInput.pack
    { expirySlotLow := 200#64
    , fillAmount := 100#64
    , maxFillAmount := 500#64 }

private theorem fastWfPolicy_step_eval (facts u0 t1 u1 t2 u2 : BitVec 64)
    (hu0 : fastGammaPolicy facts 0#64 = u0)
    (ht1 : fastGammaPolicy facts u0 = t1)
    (hu1 : fastGammaPolicy facts t1 = u1)
    (ht2 : fastGammaPolicy facts u1 = t2)
    (hu2 : fastGammaPolicy facts t2 = u2) :
    fastWfPolicy facts = (t2, u2) := by
  unfold fastWfPolicy
  dsimp only
  rw [hu0, ht1, hu1, ht2, hu2]

/-- An active emergency circuit-breaker halt (`HALT_SIGNAL`, no override) traps `defeasiblePolicySrc`. -/
theorem tooth_policy_halt_traps (fuelIn : BitVec 64) (rs : List Reply) :
    (evalSrc defeasiblePolicySrc (baselineFactWord (bitOf atomHaltSignal)) baselineWindowWord fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  have hadm := (defeasiblePolicy_eval_sound _ _ fuelIn rs hok).2.2.2.1
  have hm : policyFactsMask (baselineFactWord (bitOf atomHaltSignal)) baselineWindowWord = 0x0787#64 := by decide
  have hwfFast : fastWfPolicy 0x0787#64 = (0x1f87#64, 0x1f87#64) :=
    fastWfPolicy_step_eval 0x0787#64 0x9f87#64 0x1f87#64 0x1f87#64 0x1f87#64 0x1f87#64
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hwf : wfBits (policyProgram (baselineFactWord (bitOf atomHaltSignal)) baselineWindowWord) = (0x1f87#64, 0x1f87#64) :=
    (fastWfPolicy_eq_wfBits _ _).symm.trans ((congrArg fastWfPolicy hm).trans hwfFast)
  have hfalse : admitsAtom (policyProgram (baselineFactWord (bitOf atomHaltSignal)) baselineWindowWord) atomFillAuthorized = false :=
    (admitsAtom_eq_of_wf_eq hwf).trans (by decide)
  rw [hfalse] at hadm; cases hadm

/-- A sanction defeater (`SANCTION_HIT`) traps `defeasiblePolicySrc` even when governance override is set. -/
theorem tooth_policy_sanction_overrides_exempt_traps (fuelIn : BitVec 64) (rs : List Reply) :
    (evalSrc defeasiblePolicySrc
      (baselineFactWord (bitOf atomSanctionHit ||| bitOf atomOverrideExempt))
      baselineWindowWord fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  have hadm := (defeasiblePolicy_eval_sound _ _ fuelIn rs hok).2.2.2.1
  have hm : policyFactsMask (baselineFactWord (bitOf atomSanctionHit ||| bitOf atomOverrideExempt)) baselineWindowWord = 0x07ab#64 := by decide
  have hwfFast : fastWfPolicy 0x07ab#64 = (0x2fab#64, 0x2fab#64) :=
    fastWfPolicy_step_eval 0x07ab#64 0xafab#64 0x2fab#64 0x2fab#64 0x2fab#64 0x2fab#64
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hwf : wfBits (policyProgram (baselineFactWord (bitOf atomSanctionHit ||| bitOf atomOverrideExempt)) baselineWindowWord) = (0x2fab#64, 0x2fab#64) :=
    (fastWfPolicy_eq_wfBits _ _).symm.trans ((congrArg fastWfPolicy hm).trans hwfFast)
  have hfalse : admitsAtom (policyProgram (baselineFactWord (bitOf atomSanctionHit ||| bitOf atomOverrideExempt)) baselineWindowWord) atomFillAuthorized = false :=
    (admitsAtom_eq_of_wf_eq hwf).trans (by decide)
  rw [hfalse] at hadm; cases hadm

/-- Enabling the self-defeating paradox rule (`PARADOX_ENABLE`) makes `FILL_AUTHORIZED`
`.undefined` and traps `defeasiblePolicySrc` (strict fail-closed). -/
theorem tooth_policy_paradox_traps (fuelIn : BitVec 64) (rs : List Reply) :
    (evalSrc defeasiblePolicySrc (baselineFactWord (bitOf atomParadoxEnable)) baselineWindowWord fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  have hadm := (defeasiblePolicy_eval_sound _ _ fuelIn rs hok).2.2.2.1
  have hm : policyFactsMask (baselineFactWord (bitOf atomParadoxEnable)) baselineWindowWord = 0x0793#64 := by decide
  have hwfFast : fastWfPolicy 0x0793#64 = (0x0f93#64, 0xcf93#64) :=
    fastWfPolicy_step_eval 0x0793#64 0xcf93#64 0x0f93#64 0xcf93#64 0x0f93#64 0xcf93#64
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hwf : wfBits (policyProgram (baselineFactWord (bitOf atomParadoxEnable)) baselineWindowWord) = (0x0f93#64, 0xcf93#64) :=
    (fastWfPolicy_eq_wfBits _ _).symm.trans ((congrArg fastWfPolicy hm).trans hwfFast)
  have hfalse : admitsAtom (policyProgram (baselineFactWord (bitOf atomParadoxEnable)) baselineWindowWord) atomFillAuthorized = false :=
    (admitsAtom_eq_of_wf_eq hwf).trans (by decide)
  rw [hfalse] at hadm; cases hadm

/-- Setting `CYCLE_SEED` without `KYC_TIER2` cannot bootstrap `FILL_AUTHORIZED` via the positive cycle. -/
theorem tooth_policy_positive_cycle_traps (fuelIn : BitVec 64) (rs : List Reply) :
    let badFacts := PolicyFactInput.pack
      { baseFacts := bitOf atomQuoteFresh ||| bitOf atomMerkleAnchorOk ||| bitOf atomCycleSeed
      , observedSlippageBps := 10#64, maxSlippageBps := 50#64, nowSlotLow := 100#64 }
    (evalSrc defeasiblePolicySrc badFacts baselineWindowWord fuelIn [] rs).status ≠ 0#64 := by
  intro badFacts hok
  have hadm := (defeasiblePolicy_eval_sound badFacts baselineWindowWord fuelIn rs hok).2.2.2.1
  have hm : policyFactsMask badFacts baselineWindowWord = 0x07c2#64 := by decide
  have hwfFast : fastWfPolicy 0x07c2#64 = (0x07c2#64, 0x07c2#64) :=
    fastWfPolicy_step_eval 0x07c2#64 0x07c2#64 0x07c2#64 0x07c2#64 0x07c2#64 0x07c2#64
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hwf : wfBits (policyProgram badFacts baselineWindowWord) = (0x07c2#64, 0x07c2#64) :=
    (fastWfPolicy_eq_wfBits _ _).symm.trans ((congrArg fastWfPolicy hm).trans hwfFast)
  have hfalse : admitsAtom (policyProgram badFacts baselineWindowWord) atomFillAuthorized = false :=
    (admitsAtom_eq_of_wf_eq hwf).trans (by decide)
  rw [hfalse] at hadm; cases hadm

/-- Non-zero reserved padding in `PolicyFactInput` (`bit 56 = 1`) traps `defeasiblePolicySrc`. -/
theorem tooth_policy_bad_padding_traps (fuelIn : BitVec 64) (rs : List Reply) :
    (evalSrc defeasiblePolicySrc (baselineFactWord 0#64 ||| (1#64 <<< 56)) baselineWindowWord fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  have hpad := (defeasiblePolicy_eval_sound _ _ fuelIn rs hok).1
  unfold PolicyFactInput.padOk at hpad
  exact absurd hpad (by decide)

/-! ## 3. Intentions: renewal without a new signature, and permanent blocks -/

/-- What the maker signs, apart from the roots (`poolRoot`, `regRoot`) it is later checked against.
* `noteCm` (`32 B`), `leafIdx` (`64-bit`), `noteNf` (`32 B` canonical leaf nullifier),
* `capId` (`32 B`), `regSlot` (`64-bit` registry slot),
* `policyDigest` (`48 B` = 6 `u64` words, the digest of the policy's book),
* `expirySlot` (`64-bit` Solana slot),
* `makerAuthDigest` (`32 B` FaceID-PRF / `ownerRoot5` signature commitment over the ref). -/
structure IntentionRef where
  noteCm          : List (BitVec 64)
  leafIdx         : BitVec 64
  noteNf          : List (BitVec 64)
  capId           : List (BitVec 64)
  regSlot         : BitVec 64
  policyDigest    : List (BitVec 64)
  expirySlot      : BitVec 64
  makerAuthDigest : List (BitVec 64)
  hcmLen          : noteCm.length = 4
  hnfLen          : noteNf.length = 4
  hcapLen         : capId.length = 4
  hpolLen         : policyDigest.length = 6
  hauthLen        : makerAuthDigest.length = 4

/-- The state an intention is checked against: the `DRGPOOL5` tree (depth `dPool`), the spent nullifiers, the
`UniformBlindVc` registry (depth `dReg`), the digests of the policy books it admits, and the slot. -/
structure WorldState (dPool dReg : Nat) where
  poolLeaves      : Pool
  hPoolWF         : ∀ j leaf, poolLeaves j = some leaf → leaf.length = 4
  spentNullifiers : List (List (BitVec 64))
  regLeaves       : Pool
  hRegWF          : ∀ j leaf, regLeaves j = some leaf → leaf.length = 4
  admittedPolicies : List (List (BitVec 64))
  nowSlot         : BitVec 64

/-- Derived `DRGPOOL5` 4-ary `TurboSHAKE256` Merkle root of world `w`. -/
def WorldState.poolRoot {dPool dReg : Nat} (w : WorldState dPool dReg) : List (BitVec 64) :=
  pool5Root dPool w.poolLeaves

/-- Derived `UniformBlindVc` 4-ary `TurboSHAKE256` non-revocation registry root of world `w`. -/
def WorldState.regRoot {dPool dReg : Nat} (w : WorldState dPool dReg) : List (BitVec 64) :=
  pool5Root dReg w.regLeaves

/-- Monotonic world extension (`MonotonicWorldStep w w'`):
1. `DRGPOOL5` tree is append-only (all occupied leaves remain verbatim; arbitrarily many fresh
   deposits may append at empty slots, advancing `poolRoot_0 → poolRoot_1`);
2. Spent nullifiers only grow (once a nullifier PDA exists on-chain, it is never un-spent);
3. Registry revocations (`flag = 1#64`) are irreversible (two-phase set: once revoked, forever revoked);
4. The slot does not decrease (`w.nowSlot ≤ w'.nowSlot`).

`admittedPolicies` is not constrained: a policy may be admitted or withdrawn by a step, so a pin's policy is
checked again at each world. -/
structure MonotonicWorldStep {dPool dReg : Nat} (w w' : WorldState dPool dReg) : Prop where
  poolAppendOnly : ∀ j leaf, w.poolLeaves j = some leaf → w'.poolLeaves j = some leaf
  spentMono      : ∀ nf, nf ∈ w.spentNullifiers → nf ∈ w'.spentNullifiers
  revokedIrrev   : ∀ (slot : BitVec 64) (capId : List (BitVec 64)),
                     w.regLeaves slot.toNat = some (vcRegLeaf slot capId 1#64) →
                     w'.regLeaves slot.toNat = some (vcRegLeaf slot capId 1#64)
  slotMono       : w.nowSlot.toNat ≤ w'.nowSlot.toNat

/-- An intention with the Merkle paths that open it at `(poolRoot, regRoot)`. Anyone can replace the paths;
`ref` and its `makerAuthDigest` stay. -/
structure IntentionPin (dPool dReg : Nat) where
  ref      : IntentionRef
  poolRoot : List (BitVec 64)
  poolPath : List QuadStep
  regRoot  : List (BitVec 64)
  regPath  : List QuadStep

/-- A pin is admissible at world `w` when:
1. `pin.poolPath` authenticates `ref.noteCm` at `ref.leafIdx` in `w.poolRoot`;
2. `pin.regPath` authenticates the active (`flag = 0#64`) non-revocation leaf `vcRegLeaf ref.regSlot ref.capId 0#64`
   at `ref.regSlot` in `w.regRoot`;
3. `ref.noteNf ∉ w.spentNullifiers`;
4. `w.nowSlot ≤ ref.expirySlot`;
5. `ref.policyDigest` is one of `w.admittedPolicies`. -/
def PinAdmissibleAt {dPool dReg : Nat} (w : WorldState dPool dReg) (pin : IntentionPin dPool dReg) : Prop :=
  pin.poolRoot = w.poolRoot ∧
  pin.poolPath.length = dPool ∧
  (∀ s ∈ pin.poolPath, StepWF s) ∧
  pathRoot pin.poolPath pin.ref.noteCm = w.poolRoot ∧
  pathIdx pin.poolPath 0 = pin.ref.leafIdx.toNat ∧
  pin.regRoot = w.regRoot ∧
  pin.regPath.length = dReg ∧
  (∀ s ∈ pin.regPath, StepWF s) ∧
  pathRoot pin.regPath (vcRegLeaf pin.ref.regSlot pin.ref.capId 0#64) = w.regRoot ∧
  pathIdx pin.regPath 0 = pin.ref.regSlot.toNat ∧
  pin.ref.noteNf ∉ w.spentNullifiers ∧
  w.nowSlot.toNat ≤ pin.ref.expirySlot.toNat ∧
  pin.ref.policyDigest ∈ w.admittedPolicies

/-- A pin whose signed policy digest the world does not admit is refused, whatever its Merkle paths. -/
theorem unadmitted_policy_not_admissible {dPool dReg : Nat} {w : WorldState dPool dReg}
    {pin : IntentionPin dPool dReg} (h : pin.ref.policyDigest ∉ w.admittedPolicies) :
    ¬ PinAdmissibleAt w pin :=
  fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, hPol⟩ => h hPol

/-- The policy check decides on its own: withdraw one policy from a world where a pin signed under it is
admissible, change nothing else, and the pin is refused. -/
#tooth tooth_unadmitted_policy_pin_rejected :
    ∀ {dPool dReg : Nat} (w : WorldState dPool dReg) (pin : IntentionPin dPool dReg),
      PinAdmissibleAt w pin →
      ¬ PinAdmissibleAt
        { w with admittedPolicies := w.admittedPolicies.filter (· != pin.ref.policyDigest) } pin := by
  intro dPool dReg w pin _
  exact unadmitted_policy_not_admissible (by simp)

/-- Renewal: given a stale pin `pin` (whose `poolRoot`/`regRoot` lagged behind new deposits) and fresh Merkle
witness paths `(newPoolPath, newRegPath)` at `w'`, re-anchors `pin` to `w'` while preserving
`pin.ref` and `pin.ref.makerAuthDigest`. -/
def renewPin {dPool dReg : Nat} (w' : WorldState dPool dReg) (pin : IntentionPin dPool dReg)
    (newPoolPath newRegPath : List QuadStep) : IntentionPin dPool dReg where
  ref      := pin.ref
  poolRoot := w'.poolRoot
  poolPath := newPoolPath
  regRoot  := w'.regRoot
  regPath  := newRegPath

/-- Bottom-up canonical 4-ary Merkle path constructor from height `h` to `h + k` for index `idx`. -/
def buildQuadPathAux (leaves : Pool) : (h k idx : Nat) → List QuadStep
  | _, 0, _ => []
  | h, k + 1, idx =>
    let digit := idx % 4
    let pIdx := idx / 4
    let base := 4 * pIdx
    let step : QuadStep :=
      if digit = 0 then
        (0, treeNode (poolLeaf leaves) h (base + 1), treeNode (poolLeaf leaves) h (base + 2), treeNode (poolLeaf leaves) h (base + 3))
      else if digit = 1 then
        (1, treeNode (poolLeaf leaves) h base, treeNode (poolLeaf leaves) h (base + 2), treeNode (poolLeaf leaves) h (base + 3))
      else if digit = 2 then
        (2, treeNode (poolLeaf leaves) h base, treeNode (poolLeaf leaves) h (base + 1), treeNode (poolLeaf leaves) h (base + 3))
      else
        (3, treeNode (poolLeaf leaves) h base, treeNode (poolLeaf leaves) h (base + 1), treeNode (poolLeaf leaves) h (base + 2))
    buildQuadPathAux leaves (h + 1) k pIdx ++ [step]

private theorem pathRoot_append (ps qs : List QuadStep) (leaf : List (BitVec 64)) :
    pathRoot (ps ++ qs) leaf = pathRoot ps (pathRoot qs leaf) := by
  induction ps with
  | nil => rfl
  | cons s ps ih =>
    simp only [List.cons_append, pathRoot]
    rw [ih]

private theorem pathIdx_append (ps qs : List QuadStep) (j : Nat) :
    pathIdx (ps ++ qs) j = pathIdx qs (pathIdx ps j) := by
  induction ps generalizing j with
  | nil => rfl
  | cons s ps ih =>
    simp only [List.cons_append, pathIdx]
    exact ih (4 * j + s.1)

private theorem buildQuadPathAux_spec (leaves : Pool)
    (hleaves : ∀ j leaf, leaves j = some leaf → leaf.length = 4) :
    ∀ (k h idx : Nat), idx < 4 ^ k →
      (buildQuadPathAux leaves h k idx).length = k ∧
      (∀ s ∈ buildQuadPathAux leaves h k idx, StepWF s) ∧
      pathRoot (buildQuadPathAux leaves h k idx) (treeNode (poolLeaf leaves) h idx) =
        treeNode (poolLeaf leaves) (h + k) 0 ∧
      pathIdx (buildQuadPathAux leaves h k idx) 0 = idx := by
  intro k
  induction k with
  | zero =>
    intro h idx hlt
    have hidx0 : idx = 0 := by simp at hlt; omega
    subst hidx0
    exact ⟨rfl, fun _ h => by simp [buildQuadPathAux] at h, rfl, rfl⟩
  | succ k ih =>
    intro h idx hlt
    let digit := idx % 4
    let pIdx := idx / 4
    have hpIdx : pIdx < 4 ^ k := by
      have hpow : 4 ^ (k + 1) = 4 ^ k * 4 := Nat.pow_succ 4 k
      omega
    obtain ⟨hlen, hwf, hroot, hpi⟩ := ih (h + 1) pIdx hpIdx
    have htl : ∀ m j, (treeNode (poolLeaf leaves) m j).length = 4 :=
      fun m j => treeNode_length (poolLeaf leaves) (poolLeaf_length leaves hleaves) m j
    have hdig : digit = 0 ∨ digit = 1 ∨ digit = 2 ∨ digit = 3 := by omega
    unfold buildQuadPathAux
    dsimp only
    let step : QuadStep :=
      if digit = 0 then (0, treeNode (poolLeaf leaves) h (4 * pIdx + 1), treeNode (poolLeaf leaves) h (4 * pIdx + 2), treeNode (poolLeaf leaves) h (4 * pIdx + 3))
      else if digit = 1 then (1, treeNode (poolLeaf leaves) h (4 * pIdx), treeNode (poolLeaf leaves) h (4 * pIdx + 2), treeNode (poolLeaf leaves) h (4 * pIdx + 3))
      else if digit = 2 then (2, treeNode (poolLeaf leaves) h (4 * pIdx), treeNode (poolLeaf leaves) h (4 * pIdx + 1), treeNode (poolLeaf leaves) h (4 * pIdx + 3))
      else (3, treeNode (poolLeaf leaves) h (4 * pIdx), treeNode (poolLeaf leaves) h (4 * pIdx + 1), treeNode (poolLeaf leaves) h (4 * pIdx + 2))
    have hstepWF : StepWF step := by
      rcases hdig with hd | hd | hd | hd <;> simp [step, hd, StepWF, htl]
    have hclimb : PanZk.Pool.PoolSpend.climb step (treeNode (poolLeaf leaves) h idx) =
        treeNode (poolLeaf leaves) (h + 1) pIdx := by
      rcases hdig with hd | hd | hd | hd
      · have heq : idx = 4 * pIdx := by dsimp [pIdx, digit] at hd ⊢; omega
        simp [step, hd, heq, PanZk.Pool.PoolSpend.climb, treeNode]
      · have heq : idx = 4 * pIdx + 1 := by dsimp [pIdx, digit] at hd ⊢; omega
        simp [step, hd, heq, PanZk.Pool.PoolSpend.climb, treeNode]
      · have heq : idx = 4 * pIdx + 2 := by dsimp [pIdx, digit] at hd ⊢; omega
        simp [step, hd, heq, PanZk.Pool.PoolSpend.climb, treeNode]
      · have heq : idx = 4 * pIdx + 3 := by dsimp [pIdx, digit] at hd ⊢; omega
        simp [step, hd, heq, PanZk.Pool.PoolSpend.climb, treeNode]
    have hfirst : step.1 = digit := by
      rcases hdig with hd | hd | hd | hd <;> simp [step, hd]
    refine ⟨by simp [List.length_append]; exact hlen, ?_, ?_, ?_⟩
    · intro s hs
      rw [List.mem_append, List.mem_singleton] at hs
      rcases hs with hs | rfl
      · exact hwf s hs
      · exact hstepWF
    · rw [pathRoot_append]
      change pathRoot (buildQuadPathAux leaves (h + 1) k pIdx)
          (PanZk.Pool.PoolSpend.climb step (treeNode (poolLeaf leaves) h idx)) =
        treeNode (poolLeaf leaves) (h + (k + 1)) 0
      rw [hclimb, show h + (k + 1) = h + 1 + k by omega]
      exact hroot
    · rw [pathIdx_append, hpi]
      change 4 * pIdx + step.1 = idx
      rw [hfirst]
      dsimp only [pIdx, digit]
      omega

/-- Canonical depth-`d` Merkle path in `leaves` for slot `idx < 4 ^ d`. -/
def canonicalQuadPath (leaves : Pool) (d idx : Nat) : List QuadStep :=
  buildQuadPathAux leaves 0 d idx

/-- `renew_preserves_maker_auth_without_resign`:
When arbitrarily many unrelated deposits advance `w.poolRoot → w'.poolRoot` (e.g., 1,000 unrelated
deposits at fresh indices `j ≠ pin.ref.leafIdx`), as long as the note is unspent, unrevoked and unexpired at
`w'` and its policy is admitted there, `renewPin` constructs a fresh admissible `pin'` at `w'` whose immutable
`ref` and `makerAuthDigest` are those of `pin`. -/
theorem renew_preserves_maker_auth_without_resign {dPool dReg : Nat}
    {w w' : WorldState dPool dReg} (hstep : MonotonicWorldStep w w')
    (pin : IntentionPin dPool dReg)
    (hLeafIn : w.poolLeaves pin.ref.leafIdx.toNat = some pin.ref.noteCm)
    (hLeafBound : pin.ref.leafIdx.toNat < 4 ^ dPool)
    (hRegActive : w'.regLeaves pin.ref.regSlot.toNat = some (vcRegLeaf pin.ref.regSlot pin.ref.capId 0#64))
    (hRegBound : pin.ref.regSlot.toNat < 4 ^ dReg)
    (hUnspent : pin.ref.noteNf ∉ w'.spentNullifiers)
    (hNotExpired : w'.nowSlot.toNat ≤ pin.ref.expirySlot.toNat)
    (hPolicy : pin.ref.policyDigest ∈ w'.admittedPolicies) :
    let pin' := renewPin w' pin
      (canonicalQuadPath w'.poolLeaves dPool pin.ref.leafIdx.toNat)
      (canonicalQuadPath w'.regLeaves dReg pin.ref.regSlot.toNat)
    pin'.ref = pin.ref ∧
    pin'.ref.makerAuthDigest = pin.ref.makerAuthDigest ∧
    PinAdmissibleAt w' pin' := by
  have hLeafIn' : w'.poolLeaves pin.ref.leafIdx.toNat = some pin.ref.noteCm :=
    hstep.poolAppendOnly pin.ref.leafIdx.toNat pin.ref.noteCm hLeafIn
  obtain ⟨hPLen, hPWF, hPRoot, hPIdx⟩ :=
    buildQuadPathAux_spec w'.poolLeaves w'.hPoolWF dPool 0 pin.ref.leafIdx.toNat hLeafBound
  obtain ⟨hRLen, hRWF, hRRoot, hRIdx⟩ :=
    buildQuadPathAux_spec w'.regLeaves w'.hRegWF dReg 0 pin.ref.regSlot.toNat hRegBound
  have hP0 : treeNode (poolLeaf w'.poolLeaves) 0 pin.ref.leafIdx.toNat = pin.ref.noteCm := by
    simp [treeNode, poolLeaf, hLeafIn']
  have hR0 : treeNode (poolLeaf w'.regLeaves) 0 pin.ref.regSlot.toNat =
      vcRegLeaf pin.ref.regSlot pin.ref.capId 0#64 := by
    simp [treeNode, poolLeaf, hRegActive]
  rw [hP0, Nat.zero_add] at hPRoot
  rw [hR0, Nat.zero_add] at hRRoot
  exact ⟨rfl, rfl, rfl, hPLen, hPWF, hPRoot, hPIdx, rfl, hRLen, hRWF, hRRoot, hRIdx, hUnspent, hNotExpired, hPolicy⟩

/-- The sponge calls made when an unrevoked-grant path `regPath` for `(regSlot, capId)` is checked
against a registry `regLeaves` whose slot holds the revoked leaf: the node calls of the path and
of the tree along it, then the unrevoked and revoked registry-leaf calls. -/
def revokedRegQueries (regLeaves : Pool) (regPath : List QuadStep) (regSlot : BitVec 64)
    (capId : List (BitVec 64)) : List SpongeQuery :=
  pathQueries (poolLeaf regLeaves) regPath (vcRegLeaf regSlot capId 0#64) 0 ++
    [(vcRegLeafTag, [regSlot] ++ capId ++ [0#64]), (vcRegLeafTag, [regSlot] ++ capId ++ [1#64])]

/-- Permanent blocking causes for a `ShieldedIntention`: spent nullifier PDA, expired slot,
or revoked capability leaf (`flag = 1#64`) in the `UniformBlindVc` registry. -/
def PermanentlyBlocked {dPool dReg : Nat} (w : WorldState dPool dReg) (ref : IntentionRef) : Prop :=
  ref.noteNf ∈ w.spentNullifiers ∨
  ref.expirySlot.toNat < w.nowSlot.toNat ∨
  w.regLeaves ref.regSlot.toNat = some (vcRegLeaf ref.regSlot ref.capId 1#64)

/-- The three irreversible reasons to discard a pin. A stale path or a
temporary policy refusal does not suffice. -/
def discardPin {dPool dReg : Nat} (w : WorldState dPool dReg) (ref : IntentionRef) : Bool :=
  w.spentNullifiers.contains ref.noteNf || decide (ref.expirySlot.toNat < w.nowSlot.toNat) ||
    decide (w.regLeaves ref.regSlot.toNat = some (vcRegLeaf ref.regSlot ref.capId 1#64))

theorem discardPin_iff {dPool dReg : Nat} (w : WorldState dPool dReg) (ref : IntentionRef) :
    discardPin w ref = true ↔ PermanentlyBlocked w ref := by
  simp only [discardPin, PermanentlyBlocked, Bool.or_eq_true, List.contains_iff_mem,
    decide_eq_true_eq, or_assoc]

/-- `permanent_block_irreversible`:
Once a `ShieldedIntention` is permanently blocked at world `w` (spent nullifier, `nowSlot > expirySlot`,
or revoked `cap_id` in `regLeaves`), then across all monotonic world extensions `w'` and all
candidate pins `pin'`, `pin'` can never be admissible at `w'` unless
two of the sponge calls of that pin's own registry check collide (`revokedRegQueries`). -/
theorem permanent_block_irreversible {dPool dReg : Nat}
    {w w' : WorldState dPool dReg} (hstep : MonotonicWorldStep w w')
    {ref : IntentionRef} (discarded : discardPin w ref = true)
    (pin' : IntentionPin dPool dReg) (href : pin'.ref = ref) :
    ¬ PinAdmissibleAt w' pin' ∨
      TraceCollision
        (revokedRegQueries w'.regLeaves pin'.regPath pin'.ref.regSlot pin'.ref.capId) := by
  subst href
  rcases (discardPin_iff w _).mp discarded with hSpent | hExp | hRev
  · left
    intro hadm
    exact hadm.2.2.2.2.2.2.2.2.2.2.1 (hstep.spentMono pin'.ref.noteNf hSpent)
  · left
    intro hadm
    have hle := hadm.2.2.2.2.2.2.2.2.2.2.2.1
    have hsm := hstep.slotMono
    omega
  · by_cases hadm : PinAdmissibleAt w' pin'
    · right
      have hRev' : w'.regLeaves pin'.ref.regSlot.toNat =
          some (vcRegLeaf pin'.ref.regSlot pin'.ref.capId 1#64) :=
        hstep.revokedIrrev pin'.ref.regSlot pin'.ref.capId hRev
      obtain ⟨_, _, _, _, _, _, hRLen, hRWF, hRRoot, hRIdx, _, _, _⟩ := hadm
      have hRRoot' : pathRoot pin'.regPath (vcRegLeaf pin'.ref.regSlot pin'.ref.capId 0#64) =
          treeNode (poolLeaf w'.regLeaves) pin'.regPath.length 0 :=
        hRRoot.trans (congrArg (fun k => treeNode (poolLeaf w'.regLeaves) k 0) hRLen.symm)
      rcases pathRoot_extract (poolLeaf w'.regLeaves) (poolLeaf_length w'.regLeaves w'.hRegWF)
          pin'.regPath (vcRegLeaf pin'.ref.regSlot pin'.ref.capId 0#64) 0 rfl hRWF hRRoot' with hcol | hleaf
      · exact hcol.mono fun q hq => List.mem_append_left _ hq
      · rw [hRIdx] at hleaf
        simp only [poolLeaf, hRev'] at hleaf
        have hmsgNe : ([pin'.ref.regSlot] ++ pin'.ref.capId ++ [0#64]) ≠
                      ([pin'.ref.regSlot] ++ pin'.ref.capId ++ [1#64]) := by
          intro h
          have htail := List.append_cancel_left h
          have h01 : (0#64 : BitVec 64) = 1#64 := (List.cons.inj htail).1
          exact absurd h01 (by decide)
        have hb0 := vcRegLeaf_msg_bytes pin'.ref.regSlot 0#64 pin'.ref.capId pin'.ref.hcapLen
        have hb1 := vcRegLeaf_msg_bytes pin'.ref.regSlot 1#64 pin'.ref.capId pin'.ref.hcapLen
        exact (TraceCollision.pair (tag := vcRegLeafTag) (by omega) (by omega) hmsgNe
          hleaf).mono fun q hq => List.mem_append_right _ hq
    · exact Or.inl hadm

/-! ## 4. Carried titles across a schema change, and admission by origin -/

/-- Semantic field meaning across a Bushel vat schema upgrade. -/
inductive VatFieldMeaning where
  | title
  | membership
  deriving DecidableEq, Repr

def oldSlot64 : VatFieldMeaning → BitVec 64
  | .title      => 3#64
  | .membership => 8#64

def nextSlot64 : VatFieldMeaning → BitVec 64
  | .title      => 7#64
  | .membership => 3#64

/-- Bitmask grant over numeric field slot IDs (`bit i = 1` permits editing slot `i`). -/
def slotMask (slot : BitVec 64) : BitVec 64 := 1#64 <<< slot.toNat

def SlotPermits (grantMask slot : BitVec 64) : Prop :=
  (grantMask &&& slotMask slot) ≠ 0#64

/-- Schema-migration safety (`NoNewMeaning64`): every semantic field writable under `newMask`
was already writable under `oldMask`. -/
def NoNewMeaning64 (oldMask newMask : BitVec 64) : Prop :=
  ∀ m : VatFieldMeaning, SlotPermits newMask (nextSlot64 m) → SlotPermits oldMask (oldSlot64 m)

/-- Copying raw numeric slot mask `slotMask 3#64` across schema remap `(3 → 7, 8 → 3)` gives
`.membership` write authority (`NoNewMeaning64` fails). -/
theorem copied_slot_grant_violates_noNewMeaning :
    ¬ NoNewMeaning64 (slotMask 3#64) (slotMask 3#64) := by
  intro h
  have hmem : SlotPermits (slotMask 3#64) (nextSlot64 .membership) := by
    unfold SlotPermits nextSlot64 slotMask; decide
  have hold := h .membership hmem
  unfold SlotPermits oldSlot64 slotMask at hold
  exact absurd hold (by decide)

/-- Translating `slotMask 3#64 → slotMask 7#64` preserves `NoNewMeaning64`. -/
theorem translated_slot_grant_preserves_noNewMeaning :
    NoNewMeaning64 (slotMask 3#64) (slotMask 7#64) := by
  intro m hm
  cases m with
  | title => unfold SlotPermits oldSlot64 slotMask; decide
  | membership =>
    unfold SlotPermits nextSlot64 slotMask at hm
    exact absurd hm (by decide)

structure VatDoc64 where
  title      : BitVec 64
  membership : BitVec 64
  deriving DecidableEq, Repr

structure VatEdit64 where
  slot  : BitVec 64
  value : BitVec 64
  deriving DecidableEq, Repr

def oldEditStep64 (d : VatDoc64) (e : VatEdit64) : Option VatDoc64 :=
  if e.slot = 3#64 then some { d with title := e.value }
  else if e.slot = 8#64 then some { d with membership := e.value }
  else none

def nextEditStep64 (d : VatDoc64) (e : VatEdit64) : Option VatDoc64 :=
  if e.slot = 7#64 then some { d with title := e.value }
  else if e.slot = 3#64 then some { d with membership := e.value }
  else none

def translateEdit64 (e : VatEdit64) : Option VatEdit64 :=
  if e.slot = 3#64 then some { e with slot := 7#64 }
  else if e.slot = 8#64 then some { e with slot := 3#64 }
  else none

/-- A translated edit does to the new document what the original did to the old one. -/
theorem translated_edit64_exact (d : VatDoc64) (e : VatEdit64) :
    (translateEdit64 e).bind (nextEditStep64 d) = oldEditStep64 d e := by
  rcases e with ⟨slot, val⟩
  by_cases h3 : slot = 3#64
  · simp [translateEdit64, nextEditStep64, oldEditStep64, h3]
  · by_cases h8 : slot = 8#64
    · simp [translateEdit64, nextEditStep64, oldEditStep64, h8]
    · simp [translateEdit64, oldEditStep64, h3, h8]

/-- Cryptographic shared-origin identity (`32 B` `TurboSHAKE256` digests + `BitVec 64` effect index). -/
structure CryptoOrigin where
  domain      : List (BitVec 64)
  genesis     : List (BitVec 64)
  txDigest    : List (BitVec 64)
  effectIndex : BitVec 64
  deriving DecidableEq

structure CryptoReceipt where
  origin  : CryptoOrigin
  meaning : List (BitVec 64)
  outcome : List (BitVec 64)
  deriving DecidableEq

inductive CryptoRecovery where
  | fresh
  | historical (outcome : List (BitVec 64))
  | conflict
  deriving DecidableEq

def recoverCrypto (journal : List CryptoReceipt) (origin : CryptoOrigin)
    (meaning : List (BitVec 64)) : CryptoRecovery :=
  match journal.find? (fun r => decide (r.origin = origin)) with
  | none => .fresh
  | some r => if r.meaning = meaning then .historical r.outcome else .conflict

inductive CryptoAdmission where
  | accepted (journal : List CryptoReceipt) (outcome : List (BitVec 64))
  | replayed (outcome : List (BitVec 64))
  | refused
  deriving DecidableEq

/-- Admission of a carried title. A fresh origin is accepted only with a path `regPath` that opens the unrevoked
leaf (`flag = 0#64`) of `capId` at `regSlot` under the registry root `regRoot`; a recorded origin returns its
recorded outcome, or is refused if its meaning changed. -/
def admitCryptoCarry (dReg : Nat) (regRoot : List (BitVec 64))
    (journal : List CryptoReceipt) (origin : CryptoOrigin)
    (meaning outcome : List (BitVec 64))
    (regSlot : BitVec 64) (capId : List (BitVec 64)) (regPath : List QuadStep) : CryptoAdmission :=
  match recoverCrypto journal origin meaning with
  | .historical recorded => .replayed recorded
  | .conflict => .refused
  | .fresh =>
    let nonRevoked :=
      decide (regPath.length = dReg) &&
      decide (pathRoot regPath (vcRegLeaf regSlot capId 0#64) = regRoot) &&
      decide (pathIdx regPath 0 = regSlot.toNat)
    if nonRevoked then
      .accepted (⟨origin, meaning, outcome⟩ :: journal) outcome
    else
      .refused

theorem checkedCarry_origin_replay_idempotent (dReg : Nat) (regRoot : List (BitVec 64))
    (journal : List CryptoReceipt) (origin : CryptoOrigin)
    (meaning recorded candidate : List (BitVec 64))
    (regSlot : BitVec 64) (capId : List (BitVec 64)) (regPath : List QuadStep) :
    admitCryptoCarry dReg regRoot (⟨origin, meaning, recorded⟩ :: journal)
      origin meaning candidate regSlot capId regPath = .replayed recorded := by
  simp [admitCryptoCarry, recoverCrypto]

theorem checkedCarry_changed_meaning_refused (dReg : Nat) (regRoot : List (BitVec 64))
    (journal : List CryptoReceipt) (origin : CryptoOrigin)
    (oldMeaning newMeaning recorded candidate : List (BitVec 64))
    (hne : oldMeaning ≠ newMeaning)
    (regSlot : BitVec 64) (capId : List (BitVec 64)) (regPath : List QuadStep) :
    admitCryptoCarry dReg regRoot (⟨origin, oldMeaning, recorded⟩ :: journal)
      origin newMeaning candidate regSlot capId regPath = .refused := by
  simp [admitCryptoCarry, recoverCrypto, hne]

/-- Revoked capability refusal:
If `capId` at `regSlot` is revoked (`flag = 1#64`) in `regLeaves` (`regRoot = pool5Root dReg regLeaves`),
a fresh request cannot be `.accepted` under any `regPath`, unless two of the sponge calls of
that very check collide (`revokedRegQueries`). -/
theorem checkedCarry_revoked_cap_refused (dReg : Nat) (regLeaves : Pool)
    (hRegWF : ∀ j leaf, regLeaves j = some leaf → leaf.length = 4)
    (journal : List CryptoReceipt) (origin : CryptoOrigin)
    (meaning outcome : List (BitVec 64))
    (hFresh : recoverCrypto journal origin meaning = .fresh)
    (regSlot : BitVec 64) (capId : List (BitVec 64)) (hcapLen : capId.length = 4)
    (hRev : regLeaves regSlot.toNat = some (vcRegLeaf regSlot capId 1#64))
    (regPath : List QuadStep) (hWF : ∀ s ∈ regPath, StepWF s) :
    admitCryptoCarry dReg (pool5Root dReg regLeaves) journal origin meaning outcome regSlot capId regPath = .refused ∨
    TraceCollision (revokedRegQueries regLeaves regPath regSlot capId) := by
  unfold admitCryptoCarry
  rw [hFresh]
  by_cases hok :
      (decide (regPath.length = dReg) &&
       decide (pathRoot regPath (vcRegLeaf regSlot capId 0#64) = pool5Root dReg regLeaves) &&
       decide (pathIdx regPath 0 = regSlot.toNat)) = true
  · right
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hLen, hRoot⟩, hIdx⟩ := hok
    have hRoot' : pathRoot regPath (vcRegLeaf regSlot capId 0#64) =
        treeNode (poolLeaf regLeaves) regPath.length 0 :=
      hRoot.trans (congrArg (fun k => treeNode (poolLeaf regLeaves) k 0) hLen.symm)
    rcases pathRoot_extract (poolLeaf regLeaves) (poolLeaf_length regLeaves hRegWF)
        regPath (vcRegLeaf regSlot capId 0#64) 0 rfl hWF hRoot' with hcol | hleaf
    · exact hcol.mono fun q hq => List.mem_append_left _ hq
    · rw [hIdx] at hleaf
      simp only [poolLeaf, hRev] at hleaf
      have hmsgNe : ([regSlot] ++ capId ++ [0#64]) ≠ ([regSlot] ++ capId ++ [1#64]) := by
        intro h
        have h01 : (0#64 : BitVec 64) = 1#64 := (List.cons.inj (List.append_cancel_left h)).1
        exact absurd h01 (by decide)
      have hb0 := vcRegLeaf_msg_bytes regSlot 0#64 capId hcapLen
      have hb1 := vcRegLeaf_msg_bytes regSlot 1#64 capId hcapLen
      exact (TraceCollision.pair (tag := vcRegLeafTag) (by omega) (by omega) hmsgNe
        hleaf).mono fun q hq => List.mem_append_right _ hq
  · left
    simp [hok]

/-! ## 5. Partial fills on checked 64-bit amounts (`stepFill64`) -/

/-- Checked unsigned 64-bit addition (`none` on overflow `≥ 2^64`). -/
def checkedAdd64 (a b : BitVec 64) : Option (BitVec 64) :=
  if a.toNat + b.toNat < 2 ^ 64 then some (a + b) else none

/-- Checked unsigned 64-bit subtraction (`none` on underflow `b > a`). -/
def checkedSub64 (a b : BitVec 64) : Option (BitVec 64) :=
  if b.toNat ≤ a.toNat then some (a - b) else none

theorem checkedAdd64_some_iff {a b c : BitVec 64} :
    checkedAdd64 a b = some c ↔ a.toNat + b.toNat = c.toNat := by
  unfold checkedAdd64
  constructor
  · intro h
    split at h
    · rename_i hlt
      injection h with hc
      rw [← hc, BitVec.toNat_add, Nat.mod_eq_of_lt hlt]
    · cases h
  · intro heq
    have hlt : a.toNat + b.toNat < 2 ^ 64 := heq ▸ c.isLt
    simp only [hlt, ↓reduceIte, Option.some.injEq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hlt, heq]

theorem checkedSub64_some_iff {a b c : BitVec 64} :
    checkedSub64 a b = some c ↔ b.toNat ≤ a.toNat ∧ c.toNat + b.toNat = a.toNat := by
  unfold checkedSub64
  constructor
  · intro h
    split at h
    · rename_i hle
      injection h with hc
      have ha := a.isLt
      have hb := b.isLt
      have hsub : (a - b).toNat = a.toNat - b.toNat := by
        rw [BitVec.toNat_sub]; omega
      rw [← hc, hsub]; omega
    · cases h
  · rintro ⟨hle, heq⟩
    simp only [hle, ↓reduceIte, Option.some.injEq]
    apply BitVec.eq_of_toNat_eq
    have ha := a.isLt
    have hb := b.isLt
    rw [BitVec.toNat_sub]; omega

/-- An order that may be filled in several steps, with 64-bit amounts. -/
structure PartialFillForm64 where
  sellAsset   : List (BitVec 64)
  buyAsset    : List (BitVec 64)
  totalSell   : BitVec 64
  totalMinBuy : BitVec 64
  remSell     : BitVec 64
  minLot      : BitVec 64
  expirySlot  : BitVec 64
  cumSold     : BitVec 64
  cumBuyRcvd  : BitVec 64
  deriving DecidableEq, Repr

/-- One counterparty partial-fill step submitted to `stepFill64`. -/
structure FillStep64 where
  sold         : BitVec 64
  buyDelivered : BitVec 64
  nowSlot      : BitVec 64
  deriving DecidableEq, Repr

/-- Emitted atomic partial-fill settlement turn. -/
structure FillTurn64 where
  sellAsset    : List (BitVec 64)
  buyAsset     : List (BitVec 64)
  sold         : BitVec 64
  buyDelivered : BitVec 64
  remAfter     : BitVec 64
  deriving DecidableEq, Repr

inductive FillErr64 where
  | expired
  | zeroFill
  | overfill
  | belowMinLot
  | underpaidProRata
  | overflow64
  deriving DecidableEq, Repr

/-- Exact well-formedness & cumulative ceiling pro-rata invariant `Φ_min` on a rolling partial-fill form. -/
def PartialFillForm64.Inv (f : PartialFillForm64) : Prop :=
  0 < f.totalSell.toNat ∧
  f.cumSold.toNat + f.remSell.toNat = f.totalSell.toNat ∧
  f.cumSold.toNat * f.totalMinBuy.toNat ≤ f.cumBuyRcvd.toNat * f.totalSell.toNat

/-- One partial fill. Returns `.ok (turn, none)` on final completion (`remAfter = 0`) or `.ok (turn, some nextForm)`
on a valid rolling partial fill, enforcing zero 64-bit wraparound and exact ceiling pro-rata `Φ_min`. -/
def stepFill64 (f : PartialFillForm64) (step : FillStep64) :
    Except FillErr64 (FillTurn64 × Option PartialFillForm64) :=
  if f.expirySlot.toNat < step.nowSlot.toNat then .error .expired
  else if step.sold = 0#64 then .error .zeroFill
  else match checkedSub64 f.remSell step.sold with
  | none => .error .overfill
  | some remAfter =>
    if remAfter ≠ 0#64 ∧ step.sold.toNat < f.minLot.toNat then .error .belowMinLot
    else if step.sold.toNat * f.totalMinBuy.toNat > step.buyDelivered.toNat * f.totalSell.toNat then
      .error .underpaidProRata
    else match checkedAdd64 f.cumSold step.sold, checkedAdd64 f.cumBuyRcvd step.buyDelivered with
    | some cumSold', some cumBuy' =>
      let turn : FillTurn64 :=
        { sellAsset := f.sellAsset, buyAsset := f.buyAsset
        , sold := step.sold, buyDelivered := step.buyDelivered, remAfter }
      if remAfter = 0#64 then
        .ok (turn, none)
      else
        .ok (turn, some { f with remSell := remAfter, cumSold := cumSold', cumBuyRcvd := cumBuy' })
    | _, _ => .error .overflow64

/-- `stepFill64_conserves_and_preserves_phi_min`:
Every accepted `stepFill64` transition enforces `0 < turn.sold ≤ f.remSell`, exact overflow-free
conservation `turn.sold + turn.remAfter = f.remSell`, ceiling pro-rata `Φ_min`, and either:
* terminates (`none`) with full order completion `f.cumSold + turn.sold = f.totalSell` and
  `f.totalMinBuy ≤ f.cumBuyRcvd + turn.buyDelivered`; OR
* emits `some f'` satisfying `f'.Inv` with strictly smaller `f'.remSell < f.remSell`. -/
theorem stepFill64_conserves_and_preserves_phi_min
    {f : PartialFillForm64} (hInv : f.Inv)
    {step : FillStep64} {turn : FillTurn64} {next? : Option PartialFillForm64}
    (hok : stepFill64 f step = .ok (turn, next?)) :
    step.nowSlot.toNat ≤ f.expirySlot.toNat ∧
    0 < turn.sold.toNat ∧
    turn.sold.toNat + turn.remAfter.toNat = f.remSell.toNat ∧
    turn.sold.toNat * f.totalMinBuy.toNat ≤ turn.buyDelivered.toNat * f.totalSell.toNat ∧
    (match next? with
     | none =>
       turn.remAfter = 0#64 ∧
       f.cumSold.toNat + turn.sold.toNat = f.totalSell.toNat ∧
       f.totalMinBuy.toNat ≤ f.cumBuyRcvd.toNat + turn.buyDelivered.toNat
     | some f' =>
       f'.Inv ∧
       f'.remSell.toNat < f.remSell.toNat ∧
       f'.cumSold.toNat = f.cumSold.toNat + turn.sold.toNat ∧
       f'.cumBuyRcvd.toNat = f.cumBuyRcvd.toNat + turn.buyDelivered.toNat ∧
       f'.totalSell = f.totalSell ∧
       f'.totalMinBuy = f.totalMinBuy) := by
  obtain ⟨htotPos, hcons, hphi⟩ := hInv
  unfold stepFill64 at hok
  by_cases hExp : f.expirySlot.toNat < step.nowSlot.toNat
  · simp [hExp] at hok
  simp only [hExp, ↓reduceIte] at hok
  by_cases hZ : step.sold = 0#64
  · simp [hZ] at hok
  simp only [hZ, ↓reduceIte] at hok
  cases hSub : checkedSub64 f.remSell step.sold with
  | none => rw [hSub] at hok; cases hok
  | some remAfter =>
    rw [hSub] at hok; dsimp only at hok
    obtain ⟨hle, hsubEq⟩ := checkedSub64_some_iff.1 hSub
    by_cases hLot : remAfter ≠ 0#64 ∧ step.sold.toNat < f.minLot.toNat
    · simp [hLot] at hok
    simp only [hLot, ↓reduceIte] at hok
    by_cases hUnder : step.sold.toNat * f.totalMinBuy.toNat > step.buyDelivered.toNat * f.totalSell.toNat
    · simp [hUnder] at hok
    simp only [hUnder, ↓reduceIte] at hok
    cases hAddS : checkedAdd64 f.cumSold step.sold with
    | none => rw [hAddS] at hok; cases hok
    | some cumSold' =>
      cases hAddB : checkedAdd64 f.cumBuyRcvd step.buyDelivered with
      | none => rw [hAddS, hAddB] at hok; cases hok
      | some cumBuy' =>
        rw [hAddS, hAddB] at hok; dsimp only at hok
        have hSoldAdd := checkedAdd64_some_iff.1 hAddS
        have hBuyAdd := checkedAdd64_some_iff.1 hAddB
        have hSoldPos : 0 < step.sold.toNat := by
          rcases Nat.eq_zero_or_pos step.sold.toNat with h0 | hpos
          · exact absurd (BitVec.eq_of_toNat_eq h0) hZ
          · exact hpos
        have hPro : step.sold.toNat * f.totalMinBuy.toNat ≤ step.buyDelivered.toNat * f.totalSell.toNat := by
          omega
        have hCumPhi : cumSold'.toNat * f.totalMinBuy.toNat ≤ cumBuy'.toNat * f.totalSell.toNat := by
          rw [← hSoldAdd, ← hBuyAdd, Nat.add_mul, Nat.add_mul]
          omega
        by_cases hRem0 : remAfter = 0#64
        · simp only [hRem0, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hok
          obtain ⟨rfl, rfl⟩ := hok
          dsimp only
          have hRem0Nat : remAfter.toNat = 0 := by rw [hRem0]; rfl
          have hTotSold : f.cumSold.toNat + step.sold.toNat = f.totalSell.toNat := by omega
          have hMinMul : f.totalSell.toNat * f.totalMinBuy.toNat ≤
              (f.cumBuyRcvd.toNat + step.buyDelivered.toNat) * f.totalSell.toNat := by
            have hEqS : f.totalSell.toNat = cumSold'.toNat := by omega
            rw [hBuyAdd]
            calc f.totalSell.toNat * f.totalMinBuy.toNat
                = cumSold'.toNat * f.totalMinBuy.toNat := by rw [hEqS]
              _ ≤ cumBuy'.toNat * f.totalSell.toNat := hCumPhi
          have hMinBuy : f.totalMinBuy.toNat ≤ f.cumBuyRcvd.toNat + step.buyDelivered.toNat := by
            have h1 : f.totalMinBuy.toNat * f.totalSell.toNat ≤
                (f.cumBuyRcvd.toNat + step.buyDelivered.toNat) * f.totalSell.toNat := by
              rwa [Nat.mul_comm] at hMinMul
            exact Nat.le_of_mul_le_mul_right h1 htotPos
          exact ⟨by omega, hSoldPos, by simp; omega, hPro, rfl, hTotSold, hMinBuy⟩
        · simp only [hRem0, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hok
          obtain ⟨rfl, rfl⟩ := hok
          dsimp only
          exact ⟨by omega, hSoldPos, by omega, hPro,
            ⟨htotPos, by dsimp only; omega, hCumPhi⟩, by omega, hSoldAdd.symm, hBuyAdd.symm, rfl, rfl⟩

/-- A new order: nothing of it is filled yet. An order to sell nothing is refused, since a price per unit of it says nothing. -/
def openFill64 (sellAsset buyAsset : List (BitVec 64)) (totalSell totalMinBuy minLot expirySlot : BitVec 64) : Option PartialFillForm64 :=
  if totalSell = 0#64 then none
  else some { sellAsset, buyAsset, totalSell, totalMinBuy, remSell := totalSell, minLot, expirySlot, cumSold := 0#64, cumBuyRcvd := 0#64 }

/-- **A new order meets the invariant.** -/
theorem openFill64_inv {sellAsset buyAsset : List (BitVec 64)} {totalSell totalMinBuy minLot expirySlot : BitVec 64} {f : PartialFillForm64}
    (h : openFill64 sellAsset buyAsset totalSell totalMinBuy minLot expirySlot = some f) :
    f.Inv ∧ f.totalSell = totalSell ∧ f.totalMinBuy = totalMinBuy ∧ f.cumSold = 0#64 ∧ f.cumBuyRcvd = 0#64 := by
  unfold openFill64 at h
  split at h
  · cases h
  · rename_i pos
    cases h
    refine ⟨⟨Nat.pos_of_ne_zero fun z => pos (BitVec.eq_of_toNat_eq z), ?_, ?_⟩, rfl, rfl, rfl, rfl⟩ <;> simp

/-- Multi-step coalgebraic partial-fill chain executor (`runFillChain64`). -/
def runFillChain64 : PartialFillForm64 → List FillStep64 → Except FillErr64 (List FillTurn64 × Option PartialFillForm64)
  | f, [] => .ok ([], some f)
  | f, s :: ss =>
    match stepFill64 f s with
    | .error e => .error e
    | .ok (t, none) => if ss.isEmpty then .ok ([t], none) else .error .overfill
    | .ok (t, some f') =>
      match runFillChain64 f' ss with
      | .error e => .error e
      | .ok (ts, rem?) => .ok (t :: ts, rem?)

/-- `runFillChain64_conserves_total`:
Across any multi-step chain of partial fills, total sold equals the reduction in `remSell`,
total buy delivered satisfies cumulative ceiling pro-rata `Φ_min`, and on full completion
(`rem? = none`) `f.totalMinBuy ≤ f.cumBuyRcvd + totalBuyDelivered`. -/
theorem runFillChain64_conserves_total :
    ∀ (steps : List FillStep64) (f : PartialFillForm64), f.Inv →
      ∀ (turns : List FillTurn64) (rem? : Option PartialFillForm64),
        runFillChain64 f steps = .ok (turns, rem?) →
        let sumSold := (turns.map fun t => t.sold.toNat).sum
        let sumBuy  := (turns.map fun t => t.buyDelivered.toNat).sum
        match rem? with
        | none =>
          f.cumSold.toNat + sumSold = f.totalSell.toNat ∧
          f.totalMinBuy.toNat ≤ f.cumBuyRcvd.toNat + sumBuy
        | some f' =>
          f'.Inv ∧
          f'.cumSold.toNat = f.cumSold.toNat + sumSold ∧
          f'.cumBuyRcvd.toNat = f.cumBuyRcvd.toNat + sumBuy ∧
          f'.totalSell = f.totalSell ∧ f'.totalMinBuy = f.totalMinBuy
  | [], f, hInv, turns, rem?, hok => by
    simp only [runFillChain64, Except.ok.injEq, Prod.mk.injEq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    exact ⟨hInv, rfl, rfl, rfl, rfl⟩
  | s :: ss, f, hInv, turns, rem?, hok => by
    simp only [runFillChain64] at hok
    cases hst : stepFill64 f s with
    | error e => rw [hst] at hok; cases hok
    | ok res =>
      rw [hst] at hok
      rcases res with ⟨t, next?⟩
      have h1 := stepFill64_conserves_and_preserves_phi_min hInv hst
      cases next? with
      | none =>
        dsimp only at hok
        cases ss with
        | nil =>
          simp only [List.isEmpty_nil, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hok
          obtain ⟨rfl, rfl⟩ := hok
          simpa using ⟨h1.2.2.2.2.2.1, h1.2.2.2.2.2.2⟩
        | cons _ _ =>
          simp at hok
      | some f' =>
        dsimp only at hok
        obtain ⟨hInv', _, hS', hB', hTotS', hTotB'⟩ := h1.2.2.2.2
        cases hrec : runFillChain64 f' ss with
        | error e => rw [hrec] at hok; cases hok
        | ok res2 =>
          rw [hrec] at hok
          rcases res2 with ⟨ts, final?⟩
          simp only [Except.ok.injEq, Prod.mk.injEq] at hok
          obtain ⟨rfl, rfl⟩ := hok
          have ih := runFillChain64_conserves_total ss f' hInv' ts final? hrec
          cases final? with
          | none =>
            simp only [List.map_cons, List.sum_cons, hTotS', hTotB'] at ih ⊢
            omega
          | some f'' =>
            simp only [List.map_cons, List.sum_cons] at ih ⊢
            exact ⟨ih.1, by omega, by omega, ih.2.2.2.1.trans hTotS', ih.2.2.2.2.trans hTotB'⟩

/-- A 64-bit cumulative overflow in `buyDelivered` is refused (`overflow64`). -/
theorem tooth_stepFill64_overflow_rejected :
    let f : PartialFillForm64 :=
      { sellAsset := [1#64, 0#64, 0#64, 0#64], buyAsset := [2#64, 0#64, 0#64, 0#64]
      , totalSell := 100#64, totalMinBuy := 100#64, remSell := 50#64, minLot := 1#64
      , expirySlot := 500#64, cumSold := 50#64, cumBuyRcvd := BitVec.allOnes 64 }
    stepFill64 f { sold := 10#64, buyDelivered := 10#64, nowSlot := 100#64 } = .error .overflow64 :=
  rfl

/-- A ceiling pro-rata underpayment (`sold * totalMinBuy > buyDelivered * totalSell`) is refused. -/
theorem tooth_stepFill64_underpay_rejected :
    let f : PartialFillForm64 :=
      { sellAsset := [1#64, 0#64, 0#64, 0#64], buyAsset := [2#64, 0#64, 0#64, 0#64]
      , totalSell := 3#64, totalMinBuy := 10#64, remSell := 3#64, minLot := 1#64
      , expirySlot := 500#64, cumSold := 0#64, cumBuyRcvd := 0#64 }
    -- Floor(1 * 10 / 3) = 3 underpays by 1/3; ceiling requires 4.
    stepFill64 f { sold := 1#64, buyDelivered := 3#64, nowSlot := 100#64 } = .error .underpaidProRata :=
  rfl

end PanZk.Bushel.DefeasibleReasonsAndIntention

#assert_std_axioms
  PanZk.Bushel.DefeasibleReasonsAndIntention.bitvec64_stabilizes
  PanZk.Bushel.DefeasibleReasonsAndIntention.gammaBits_fix
  PanZk.Bushel.DefeasibleReasonsAndIntention.gammaBits_least
  PanZk.Bushel.DefeasibleReasonsAndIntention.roundsBits_fix
  PanZk.Bushel.DefeasibleReasonsAndIntention.roundsBits_least
  PanZk.Bushel.DefeasibleReasonsAndIntention.supported_sub_possible
  PanZk.Bushel.DefeasibleReasonsAndIntention.no_conclusion_from_positive_cycles
  PanZk.Bushel.DefeasibleReasonsAndIntention.defeat_blocks_authorization
  PanZk.Bushel.DefeasibleReasonsAndIntention.paradox_undefined_fails_closed
  PanZk.Bushel.DefeasibleReasonsAndIntention.fastGammaPolicy_eq_gammaBits
  PanZk.Bushel.DefeasibleReasonsAndIntention.fastWfPolicy_eq_wfBits
  PanZk.Bushel.DefeasibleReasonsAndIntention.defeasiblePolicyProg_wp
  PanZk.Bushel.DefeasibleReasonsAndIntention.defeasiblePolicy_eval_sound
  PanZk.Bushel.DefeasibleReasonsAndIntention.defeasiblePolicy_circuit_sound
  PanZk.Bushel.DefeasibleReasonsAndIntention.tooth_policy_halt_traps
  PanZk.Bushel.DefeasibleReasonsAndIntention.tooth_policy_sanction_overrides_exempt_traps
  PanZk.Bushel.DefeasibleReasonsAndIntention.tooth_policy_paradox_traps
  PanZk.Bushel.DefeasibleReasonsAndIntention.tooth_policy_positive_cycle_traps
  PanZk.Bushel.DefeasibleReasonsAndIntention.tooth_policy_bad_padding_traps
  PanZk.Bushel.DefeasibleReasonsAndIntention.unadmitted_policy_not_admissible
  PanZk.Bushel.DefeasibleReasonsAndIntention.tooth_unadmitted_policy_pin_rejected
  PanZk.Bushel.DefeasibleReasonsAndIntention.renew_preserves_maker_auth_without_resign
  PanZk.Bushel.DefeasibleReasonsAndIntention.permanent_block_irreversible
  PanZk.Bushel.DefeasibleReasonsAndIntention.copied_slot_grant_violates_noNewMeaning
  PanZk.Bushel.DefeasibleReasonsAndIntention.translated_slot_grant_preserves_noNewMeaning
  PanZk.Bushel.DefeasibleReasonsAndIntention.translated_edit64_exact
  PanZk.Bushel.DefeasibleReasonsAndIntention.checkedCarry_origin_replay_idempotent
  PanZk.Bushel.DefeasibleReasonsAndIntention.checkedCarry_changed_meaning_refused
  PanZk.Bushel.DefeasibleReasonsAndIntention.checkedCarry_revoked_cap_refused
  PanZk.Bushel.DefeasibleReasonsAndIntention.stepFill64_conserves_and_preserves_phi_min
  PanZk.Bushel.DefeasibleReasonsAndIntention.runFillChain64_conserves_total
  PanZk.Bushel.DefeasibleReasonsAndIntention.tooth_stepFill64_overflow_rejected
  PanZk.Bushel.DefeasibleReasonsAndIntention.tooth_stepFill64_underpay_rejected
