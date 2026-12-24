/-!
# `PanZk.Layerless.ConservationKernel` — the frozen multi-asset conservation kernel

A shielded turn consumes and creates notes. Each note is one *leg* `(asset_id, amount, direction)`.
The kernel receives the legs already permuted into `asset_id`-sorted order (the permutation is a
multiset-channel argument outside this file). It scans them once. A prover-declared `sameNext`
flag says whether the next leg continues the current *run*. Each run is checked to cancel, and
the accumulator is reset at every run boundary.

The specification is per asset and does not mention runs:

  `Conserves t legs  :=  ∀ a, inputs(a) + mint(a) = outputs(a) + burn(a)`

`t` names the one asset whose net issuance in this turn may be nonzero. For an ordinary turn this
is the native fee asset with `burn = fee` and `mint = 0`. For an issuer turn it is the issuer's own
asset with an authorized `mint`.

Main results:
* `accepts_iff`: the strict kernel accepts a leg list iff its run declaration is canonical
  (`WellRun`: equal assets inside a run, strictly increasing `asset_id` across boundaries) **and**
  the list conserves every asset. This holds for every length, not only the compiled `K = 4`.
* `lax_split_inflates_supply`: with the boundary check weakened to `≤`, the kernel accepts an
  issuer turn that splits its asset across two runs and mints twice the authorized amount.
* `lax_split_overburns_fee`: the same weakening lets a turn burn `2·fee` while the
  fee market accounts for `fee`.
* `word64_accumulator_wraps`: a single 64-bit accumulator accepts a run whose outputs
  exceed its inputs by `2^64`. `run_sum_lt` is the width bound `K · 2^64` that the two-word
  accumulator of `WprgEmit` covers.
* `upgrade_keeps_asset` / `vk_derived_asset_id_forks`: `asset_id` is the issuer bushel's genesis id, so the
  kernel accepts a spend of a note across an upgrade of the bushel's `vk`. An id derived from `vk` is refused.
-/

namespace PanZk.Layerless.Conservation

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! ## 1. Legs, targets and the per-asset specification -/

/-- One leg of a turn. `isOut = false` consumes a note (an input), `isOut = true` creates one.
`sameNext` is the prover's run declaration: the next leg belongs to the same run. It is ignored on
the last leg. -/
structure Leg where
  asset : Nat
  amt : Nat
  isOut : Bool
  sameNext : Bool
  deriving DecidableEq, Repr

/-- Net issuance allowed in one turn: asset `sp` may have inputs + `mint` = outputs + `burn`;
every other asset must balance exactly. -/
structure Target where
  sp : Nat
  mint : Nat
  burn : Nat
  deriving DecidableEq, Repr

/-- The fee target of an ordinary turn: `fee` units of the native asset are burned. -/
def Target.fee (native fee : Nat) : Target := ⟨native, 0, fee⟩

/-- Total consumed (input) amount of asset `a`. -/
def credit (a : Nat) : List Leg → Nat
  | [] => 0
  | l :: r => (if l.asset = a ∧ l.isOut = false then l.amt else 0) + credit a r

/-- Total created (output) amount of asset `a`. -/
def debit (a : Nat) : List Leg → Nat
  | [] => 0
  | l :: r => (if l.asset = a ∧ l.isOut = true then l.amt else 0) + debit a r

/-- Per-asset conservation with the turn's single issuance target. -/
def Conserves (t : Target) (legs : List Leg) : Prop :=
  ∀ a, credit a legs + (if a = t.sp then t.mint else 0) =
    debit a legs + (if a = t.sp then t.burn else 0)

/-- Canonical run declaration: inside a run the asset is equal; across a boundary it strictly
increases. -/
def WellRun : List Leg → Prop
  | [] => True
  | [_] => True
  | l :: l' :: rest =>
    (if l.sameNext then l.asset = l'.asset else l.asset < l'.asset) ∧ WellRun (l' :: rest)

/-! ## 2. The kernel -/

/-- Kernel state: open-run accumulators, the running verdict, and whether the target asset's
run has been closed. -/
structure KSt where
  cred : Nat
  deb : Nat
  ok : Bool
  seen : Bool
  deriving DecidableEq, Repr

def KSt.init : KSt := ⟨0, 0, true, false⟩

def addLeg (l : Leg) (s : KSt) : KSt :=
  if l.isOut then { s with deb := s.deb + l.amt } else { s with cred := s.cred + l.amt }

@[simp] theorem addLeg_ok (l : Leg) (s : KSt) : (addLeg l s).ok = s.ok := by
  unfold addLeg; split <;> rfl
@[simp] theorem addLeg_seen (l : Leg) (s : KSt) : (addLeg l s).seen = s.seen := by
  unfold addLeg; split <;> rfl
@[simp] theorem addLeg_cred (l : Leg) (s : KSt) :
    (addLeg l s).cred = s.cred + (if l.isOut then 0 else l.amt) := by
  unfold addLeg; split <;> simp_all
@[simp] theorem addLeg_deb (l : Leg) (s : KSt) :
    (addLeg l s).deb = s.deb + (if l.isOut then l.amt else 0) := by
  unfold addLeg; split <;> simp_all

/-- Close the run of asset `a`: check cancellation against the target and reset. -/
def closeRun (t : Target) (a : Nat) (s : KSt) : KSt :=
  { cred := 0, deb := 0,
    ok := s.ok && (s.cred + (if a = t.sp then t.mint else 0) == s.deb + (if a = t.sp then t.burn else 0)),
    seen := s.seen || decide (a = t.sp) }

/-- Boundary order check: `strict = true` is the frozen kernel's `<`; `false` is the
`≤` variant, kept only to state the falsifier. -/
def boundaryOk (strict : Bool) (a b : Nat) : Bool :=
  if strict then decide (a < b) else decide (a ≤ b)

/-- Process a non-last leg whose successor has asset `next`. -/
def stepWith (strict : Bool) (t : Target) (l : Leg) (next : Nat) (s : KSt) : KSt :=
  let s1 := addLeg l s
  if l.sameNext then { s1 with ok := s1.ok && decide (l.asset = next) }
  else
    let c := closeRun t l.asset s1
    { c with ok := c.ok && boundaryOk strict l.asset next }

def runKernel (strict : Bool) (t : Target) : List Leg → KSt → KSt
  | [], s => s
  | [l], s => closeRun t l.asset (addLeg l s)
  | l :: l' :: rest, s => runKernel strict t (l' :: rest) (stepWith strict t l l'.asset s)

/-- Kernel verdict: every run cancelled and, if the target asset never appeared, its mint and burn
agree (so a positive fee cannot go unburned). -/
def accepts (strict : Bool) (t : Target) (legs : List Leg) : Bool :=
  let f := runKernel strict t legs KSt.init
  f.ok && (f.seen || decide (t.mint = t.burn))

/-! ## 3. Soundness and completeness of the strict kernel -/

theorem runKernel_ok_false (strict : Bool) (t : Target) :
    ∀ (legs : List Leg) (s : KSt), s.ok = false → (runKernel strict t legs s).ok = false
  | [], s, h => h
  | [l], s, h => by
    simp [runKernel, closeRun, h]
  | l :: l' :: rest, s, h => by
    apply runKernel_ok_false strict t (l' :: rest)
    unfold stepWith closeRun
    cases l.sameNext <;> simp [h]

theorem wellRun_head_le : ∀ (l : Leg) (rest : List Leg), WellRun (l :: rest) →
    ∀ x ∈ rest, l.asset ≤ x.asset
  | _, [], _, _, hx => nomatch hx
  | l, l' :: rest, h, x, hx => by
    have h1 : l.asset ≤ l'.asset := by
      have := h.1
      split at this <;> omega
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h1
    · exact Nat.le_trans h1 (wellRun_head_le l' rest h.2 x hmem)

theorem credit_eq_zero_of_lt (a : Nat) : ∀ (legs : List Leg),
    (∀ x ∈ legs, a < x.asset) → credit a legs = 0
  | [], _ => rfl
  | l :: r, h => by
    have hl := h l List.mem_cons_self
    have hr := credit_eq_zero_of_lt a r (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [credit, hr]
    have : ¬ (l.asset = a ∧ l.isOut = false) := fun h' => by omega
    simp [this]

theorem debit_eq_zero_of_lt (a : Nat) : ∀ (legs : List Leg),
    (∀ x ∈ legs, a < x.asset) → debit a legs = 0
  | [], _ => rfl
  | l :: r, h => by
    have hl := h l List.mem_cons_self
    have hr := debit_eq_zero_of_lt a r (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [debit, hr]
    have : ¬ (l.asset = a ∧ l.isOut = true) := fun h' => by omega
    simp [this]

/-- Under a canonical run declaration starting at `l`, assets below `l.asset` are absent. -/
theorem below_head_absent (l : Leg) (rest : List Leg) (h : WellRun (l :: rest)) (a : Nat)
    (ha : a < l.asset) : credit a (l :: rest) = 0 ∧ debit a (l :: rest) = 0 := by
  have hall : ∀ x ∈ l :: rest, a < x.asset := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ha
    · exact Nat.lt_of_lt_of_le ha (wellRun_head_le l rest h x hmem)
  exact ⟨credit_eq_zero_of_lt a _ hall, debit_eq_zero_of_lt a _ hall⟩

/-- The open-run part of the invariant: the target term still owed by asset `a`. -/
def owed (t : Target) (seen : Bool) (a : Nat) (mint : Bool) : Nat :=
  if a = t.sp ∧ seen = false then (if mint then t.mint else t.burn) else 0

theorem credit_cons (a : Nat) (l : Leg) (r : List Leg) :
    credit a (l :: r) = (if l.asset = a ∧ l.isOut = false then l.amt else 0) + credit a r := rfl

theorem debit_cons (a : Nat) (l : Leg) (r : List Leg) :
    debit a (l :: r) = (if l.asset = a ∧ l.isOut = true then l.amt else 0) + debit a r := rfl

/-- The contribution of leg `l` to asset `a`'s input sum. -/
theorem leg_credit (a : Nat) (l : Leg) :
    (if l.asset = a ∧ l.isOut = false then l.amt else 0) =
      if a = l.asset then (if l.isOut then 0 else l.amt) else 0 := by
  by_cases h : a = l.asset
  · subst h; cases l.isOut <;> simp
  · have h' : ¬ l.asset = a := fun e => h e.symm
    simp [h, h']

theorem leg_debit (a : Nat) (l : Leg) :
    (if l.asset = a ∧ l.isOut = true then l.amt else 0) =
      if a = l.asset then (if l.isOut then l.amt else 0) else 0 := by
  by_cases h : a = l.asset
  · subst h; cases l.isOut <;> simp
  · have h' : ¬ l.asset = a := fun e => h e.symm
    simp [h, h']

theorem closeRun_ok (t : Target) (a : Nat) (s : KSt) :
    (closeRun t a s).ok = (s.ok && (s.cred + (if a = t.sp then t.mint else 0) ==
      s.deb + (if a = t.sp then t.burn else 0))) := rfl

theorem closeRun_seen (t : Target) (a : Nat) (s : KSt) :
    (closeRun t a s).seen = (s.seen || decide (a = t.sp)) := rfl

/-- Generalised invariant. Starting from state `s` whose open run belongs to `l.asset`, the strict
kernel's final verdict holds iff `s` is still good, the remaining declaration is canonical, and
every asset balances once the open-run partial sums and the still-owed target are included. -/
theorem runKernel_spec (t : Target) : ∀ (rest : List Leg) (l : Leg) (s : KSt),
    (s.ok = true → s.seen = true → t.sp < l.asset) →
    (((runKernel true t (l :: rest) s).ok = true ∧
        ((runKernel true t (l :: rest) s).seen = true ∨ t.mint = t.burn)) ↔
      (s.ok = true ∧ WellRun (l :: rest) ∧ ∀ a,
        (if a = l.asset then s.cred else 0) + credit a (l :: rest) + owed t s.seen a true =
          (if a = l.asset then s.deb else 0) + debit a (l :: rest) + owed t s.seen a false))
  | [], l, s, hseen => by
    simp only [runKernel, WellRun, true_and, closeRun_ok, closeRun_seen, addLeg_ok, addLeg_seen,
      addLeg_cred, addLeg_deb, credit_cons, debit_cons, leg_credit, leg_debit, credit, debit,
      Nat.add_zero, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq]
    cases hok : s.ok
    · simp
    · simp only [true_and]
      have hs := hseen hok
      constructor
      · rintro ⟨hrun, hfin⟩ a
        by_cases hal : a = l.asset
        · subst hal
          by_cases hsp : l.asset = t.sp
          · have hsf : s.seen = false := by
              cases h : s.seen
              · rfl
              · have := hs h; omega
            cases hout : l.isOut <;> simp_all [owed] <;> omega
          · cases hout : l.isOut <;> simp_all [owed]
        · simp only [hal, ite_false, Nat.zero_add]
          by_cases hsp : a = t.sp
          · subst hsp
            have hne : ¬ l.asset = t.sp := fun e => hal e.symm
            have hmb : s.seen = true ∨ t.mint = t.burn := by
              rcases hfin with h | h
              · rcases h with h | h
                · exact Or.inl h
                · exact absurd h hne
              · exact Or.inr h
            cases hsn : s.seen <;> simp_all [owed]
          · simp [owed, hsp]
      · intro h
        have hl := h l.asset
        simp only [ite_true] at hl
        by_cases hsp : l.asset = t.sp
        · have hsf : s.seen = false := by
            cases hh : s.seen
            · rfl
            · have := hs hh; omega
          refine ⟨?_, Or.inl (Or.inr hsp)⟩
          simp only [owed, hsp, hsf, and_self, ite_true] at hl
          simp only [hsp, ite_true]
          cases hout : l.isOut <;> simp_all <;> omega
        · refine ⟨?_, ?_⟩
          · simp only [owed, hsp, false_and, ite_false, Bool.false_eq_true] at hl
            simp only [hsp, ite_false]
            cases hout : l.isOut <;> simp_all
          · cases hsn : s.seen
            · right
              have hsp' := h t.sp
              have hne : ¬ t.sp = l.asset := fun e => hsp e.symm
              simpa [hne, owed, hsn] using hsp'
            · exact Or.inl (Or.inl rfl)
  | l' :: rest, l, s, hseen => by
    rw [show runKernel true t (l :: l' :: rest) s =
      runKernel true t (l' :: rest) (stepWith true t l l'.asset s) from rfl]
    have hcl : ∀ a, credit a (l :: l' :: rest) =
        (if a = l.asset then (if l.isOut then 0 else l.amt) else 0) + credit a (l' :: rest) := by
      intro a; rw [credit_cons, leg_credit]
    have hdl : ∀ a, debit a (l :: l' :: rest) =
        (if a = l.asset then (if l.isOut then l.amt else 0) else 0) + debit a (l' :: rest) := by
      intro a; rw [debit_cons, leg_debit]
    cases hsame : l.sameNext
    · -- run boundary after `l`
      have hs2ok : (stepWith true t l l'.asset s).ok =
          (s.ok && ((s.cred + (if l.isOut then 0 else l.amt)) + (if l.asset = t.sp then t.mint else 0) ==
            (s.deb + (if l.isOut then l.amt else 0)) + (if l.asset = t.sp then t.burn else 0)) &&
            decide (l.asset < l'.asset)) := by
        simp [stepWith, hsame, closeRun, boundaryOk]
      have hs2seen : (stepWith true t l l'.asset s).seen = (s.seen || decide (l.asset = t.sp)) := by
        simp [stepWith, hsame, closeRun]
      have hs2c : (stepWith true t l l'.asset s).cred = 0 := by simp [stepWith, hsame, closeRun]
      have hs2d : (stepWith true t l l'.asset s).deb = 0 := by simp [stepWith, hsame, closeRun]
      have hseen2 : (stepWith true t l l'.asset s).ok = true →
          (stepWith true t l l'.asset s).seen = true → t.sp < l'.asset := by
        intro hok hsn
        rw [hs2ok] at hok
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
        rw [hs2seen] at hsn
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hsn
        rcases hsn with h | h
        · have := hseen hok.1.1 h; omega
        · omega
      rw [runKernel_spec t rest l' (stepWith true t l l'.asset s) hseen2]
      rw [hs2c, hs2d, hs2ok, hs2seen]
      simp only [WellRun, hsame, Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq, hcl, hdl, ite_self, Nat.add_zero]
      constructor
      · rintro ⟨⟨⟨hok, hrun⟩, hlt⟩, hwr, hall⟩
        refine ⟨hok, ⟨hlt, hwr⟩, ?_⟩
        intro a
        have habs := below_head_absent l' rest hwr
        have hsn : l.asset = t.sp → s.seen = false := by
          intro he; cases h : s.seen
          · rfl
          · have := hseen hok h; omega
        by_cases hal : a = l.asset
        · subst hal
          obtain ⟨hc, hd⟩ := habs l.asset hlt
          rw [hc, hd]
          by_cases hsp : l.asset = t.sp
          · have hsf := hsn hsp
            cases hout : l.isOut <;> simp_all [owed] <;> omega
          · cases hout : l.isOut <;> simp_all [owed] <;> omega
        · have ha := hall a
          simp only [hal, ite_false, Nat.zero_add]
          by_cases hsp : a = t.sp
          · have hne : ¬ l.asset = t.sp := fun e => hal (hsp.trans e.symm)
            simpa [owed, hne] using ha
          · simpa [owed, hsp] using ha
      · rintro ⟨hok, ⟨hlt, hwr⟩, hall⟩
        have habs := below_head_absent l' rest hwr
        have hsn : l.asset = t.sp → s.seen = false := by
          intro he; cases h : s.seen
          · rfl
          · have := hseen hok h; omega
        refine ⟨⟨⟨hok, ?_⟩, hlt⟩, hwr, ?_⟩
        · have hl := hall l.asset
          obtain ⟨hc, hd⟩ := habs l.asset hlt
          rw [hc, hd] at hl
          simp only [ite_true, Nat.add_zero] at hl
          by_cases hsp : l.asset = t.sp
          · have hsf := hsn hsp
            simp only [owed, hsp, hsf, and_self, ite_true, Bool.false_eq_true, ite_false] at hl
            simp only [hsp, ite_true]
            omega
          · simp only [owed, hsp, false_and, ite_false, Bool.false_eq_true] at hl
            simp only [hsp, ite_false]
            omega
        · intro a
          by_cases hal : a = l.asset
          · subst hal
            obtain ⟨hc, hd⟩ := habs l.asset hlt
            rw [hc, hd]
            by_cases hsp : l.asset = t.sp
            · simp [owed, hsp]
            · simp [owed, hsp]
          · have ha := hall a
            simp only [hal, ite_false, Nat.zero_add] at ha
            by_cases hsp : a = t.sp
            · have hne : ¬ l.asset = t.sp := fun e => hal (hsp.trans e.symm)
              simpa [owed, hne] using ha
            · simpa [owed, hsp] using ha
    · -- `l` continues into `l'`
      have hs2ok : (stepWith true t l l'.asset s).ok = (s.ok && decide (l.asset = l'.asset)) := by
        simp [stepWith, hsame]
      have hs2seen : (stepWith true t l l'.asset s).seen = s.seen := by
        simp [stepWith, hsame]
      have hs2c : (stepWith true t l l'.asset s).cred = s.cred + (if l.isOut then 0 else l.amt) := by
        simp [stepWith, hsame]
      have hs2d : (stepWith true t l l'.asset s).deb = s.deb + (if l.isOut then l.amt else 0) := by
        simp [stepWith, hsame]
      have hseen2 : (stepWith true t l l'.asset s).ok = true →
          (stepWith true t l l'.asset s).seen = true → t.sp < l'.asset := by
        intro hok hsn
        rw [hs2ok] at hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        rw [hs2seen] at hsn
        rw [← hok.2]; exact hseen hok.1 hsn
      rw [runKernel_spec t rest l' (stepWith true t l l'.asset s) hseen2]
      rw [hs2c, hs2d, hs2ok, hs2seen]
      simp only [WellRun, hsame, ite_true, Bool.and_eq_true, decide_eq_true_eq, hcl, hdl]
      constructor
      · rintro ⟨⟨hok, heq⟩, hwr, hall⟩
        refine ⟨hok, ⟨heq, hwr⟩, fun a => ?_⟩
        have ha := hall a
        rw [← heq] at ha
        by_cases hal : a = l.asset
        · simp only [hal, ite_true] at ha ⊢
          omega
        · simp only [hal, ite_false, Nat.zero_add] at ha ⊢
          exact ha
      · rintro ⟨hok, ⟨heq, hwr⟩, hall⟩
        refine ⟨⟨hok, heq⟩, hwr, fun a => ?_⟩
        have ha := hall a
        rw [← heq]
        by_cases hal : a = l.asset
        · simp only [hal, ite_true] at ha ⊢
          omega
        · simp only [hal, ite_false, Nat.zero_add] at ha ⊢
          exact ha


/-- **Kernel soundness and completeness (`accepts_iff`).** The strict kernel accepts exactly the
leg lists with a canonical run declaration that conserve every asset against the turn's target. -/
theorem accepts_iff (t : Target) (legs : List Leg) :
    accepts true t legs = true ↔ WellRun legs ∧ Conserves t legs := by
  cases legs with
  | nil =>
    simp only [accepts, runKernel, KSt.init, Bool.true_and, Bool.false_or, decide_eq_true_eq,
      WellRun, true_and, Conserves, credit, debit, Nat.zero_add]
    constructor
    · intro h a; split <;> simp_all
    · intro h; simpa using h t.sp
  | cons l rest =>
    have hspec := runKernel_spec t rest l KSt.init (by simp [KSt.init])
    unfold accepts
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    rw [hspec]
    simp only [KSt.init, true_and, ite_self, Nat.zero_add, Conserves, owed]
    simp

/-! ## 4. Falsifiers -/

/-- An issuer turn: asset `7` may mint `5`. The prover splits the asset into two runs, each
creating `5` from nothing. -/
def splitIssuerLegs : List Leg := [⟨7, 5, true, false⟩, ⟨7, 5, true, false⟩]

/-- **`≤` at run boundaries inflates supply (`lax_split_inflates_supply`).** The lax kernel accepts
the split turn, the turn creates `10` units of asset `7` against an authorization of `5`, and the
strict kernel rejects it. -/
theorem lax_split_inflates_supply :
    accepts false ⟨7, 5, 0⟩ splitIssuerLegs = true ∧
      ¬ Conserves ⟨7, 5, 0⟩ splitIssuerLegs ∧
      debit 7 splitIssuerLegs - credit 7 splitIssuerLegs = 2 * 5 ∧
      accepts true ⟨7, 5, 0⟩ splitIssuerLegs = false := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro h
  have := h 7
  simp [splitIssuerLegs, credit, debit] at this

/-- **`≤` at run boundaries double-charges the fee (`lax_split_overburns_fee`).** With native asset
`0` and fee `3`, splitting the native inputs into two runs makes each run burn `3`. -/
def splitFeeLegs : List Leg := [⟨0, 3, false, false⟩, ⟨0, 3, false, false⟩]

theorem lax_split_overburns_fee :
    accepts false (Target.fee 0 3) splitFeeLegs = true ∧
      ¬ Conserves (Target.fee 0 3) splitFeeLegs ∧
      accepts true (Target.fee 0 3) splitFeeLegs = false := by
  refine ⟨by decide, ?_, by decide⟩
  intro h
  have := h 0
  simp [splitFeeLegs, credit, debit, Target.fee] at this

/-- A run check that compares single 64-bit accumulators (sums taken mod `2^64`). -/
def runBalances64 (legs : List Leg) (a : Nat) : Bool :=
  credit a legs % 2 ^ 64 == debit a legs % 2 ^ 64

/-- **A one-word accumulator mints `2^64` (`word64_accumulator_wraps`).** Two outputs of `2^63`
with no inputs pass the mod-`2^64` run check, yet the turn creates `2^64` units. -/
theorem word64_accumulator_wraps :
    let legs : List Leg := [⟨1, 2 ^ 63, true, true⟩, ⟨1, 2 ^ 63, true, false⟩]
    runBalances64 legs 1 = true ∧ ¬ Conserves (Target.fee 0 0) legs ∧
      debit 1 legs - credit 1 legs = 2 ^ 64 := by
  refine ⟨by decide, ?_, by decide⟩
  intro h
  have := h 1
  simp [credit, debit, Target.fee] at this

/-- **Accumulator width (`run_sum_lt`).** With every amount below `2^64`, any asset's input or
output sum over `K` legs is below `K · 2^64`, so `64 + ⌈log₂ K⌉` bits never wrap. -/
theorem run_sum_lt (a : Nat) : ∀ legs : List Leg, (∀ l ∈ legs, l.amt < 2 ^ 64) →
    credit a legs ≤ legs.length * (2 ^ 64 - 1) ∧ debit a legs ≤ legs.length * (2 ^ 64 - 1)
  | [], _ => by simp [credit, debit]
  | l :: r, h => by
    have hl := h l List.mem_cons_self
    obtain ⟨h1, h2⟩ := run_sum_lt a r (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [credit, debit, List.length_cons, Nat.succ_mul]
    constructor <;> split <;> omega

/-! ## 5. `asset_id` is the issuer bushel id, not its verifying key -/

/-- An issuer bushel: a genesis id fixed at creation and an upgradeable verifying key. -/
structure IssuerBushel where
  genesisId : Nat
  vk : Nat
  deriving DecidableEq, Repr

/-- `asset_id := issuer_bushel_id`. -/
def assetIdOf (b : IssuerBushel) : Nat := b.genesisId

/-- A bug-fix upgrade replaces the verifying key only. -/
def IssuerBushel.upgrade (b : IssuerBushel) (vk' : Nat) : IssuerBushel := { b with vk := vk' }

/-- **An upgrade does not fork the asset.** The kernel accepts a turn that spends a note issued before the upgrade
into a note of the same value issued after it. -/
theorem upgrade_keeps_asset (b : IssuerBushel) (vk' native v : Nat) :
    accepts true (Target.fee native 0)
      [⟨assetIdOf b, v, false, true⟩, ⟨assetIdOf (b.upgrade vk'), v, true, false⟩] = true :=
  (accepts_iff _ _).2 ⟨by simp [WellRun, assetIdOf, IssuerBushel.upgrade], fun a => by
    simp [credit, debit, Target.fee, assetIdOf, IssuerBushel.upgrade]⟩

/-- **Deriving `asset_id` from the verifying key forks the asset on upgrade
(`vk_derived_asset_id_forks`).** For any id derivation `H` that separates the two keys, a holder
who spends a pre-upgrade note into a post-upgrade note of the same value is rejected by the
kernel, so the supply splits into two non-fungible assets. -/
theorem vk_derived_asset_id_forks (H : Nat → Nat) (b : IssuerBushel) (vk' : Nat)
    (hsep : H b.vk ≠ H vk') (v : Nat) (hv : 0 < v) :
    let legs : List Leg := [⟨H b.vk, v, false, false⟩, ⟨H vk', v, true, false⟩]
    ¬ Conserves (Target.fee (H b.vk + H vk' + 1) 0) legs := by
  intro legs h
  have := h (H b.vk)
  have hne : H b.vk ≠ H b.vk + H vk' + 1 := by omega
  simp [legs, credit, debit, Target.fee, hne] at this
  omega

end PanZk.Layerless.Conservation
