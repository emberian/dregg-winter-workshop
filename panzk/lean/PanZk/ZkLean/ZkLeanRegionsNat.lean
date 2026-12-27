import PanZk.ZkLean.ZkLeanRegionsExpr

/-!
# `PanZk.ZkLean.ZkLeanRegionsNat`: `R_14` (`check_nat_mul`)

The row `g ⊢ op a b ≡ c : A` for numeral literals `a`, `b`, `c` and `op` the addition or the
multiplication that the bundle names. `NatRow` is what an accepting run checked: the left side is typed
at `A` by a premise, the entries have the shape claimed, and `c` is the sum or the product as natural
numbers, no wrap having occurred.
-/

namespace PanZk.ZkLean.SemVmBookSound

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean
open PanZk.ZkLean.SemVmBook

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-- The record `R_14` returns: the row's claim, with its last word cleared. -/
abbrev natFact (mem : Heap) (adv : BitVec 64) : Hash256 :=
  ((mem adv).2, (mem (adv ^^^ 1#64)).1, (mem (adv ^^^ 1#64)).2, 0#64)

/-- What `R_14` checks. `np` is the bundle's record of the `Nat` constants. -/
structure NatRow (CallOk : SRec → Prop) (mem : Heap) (adv b : BitVec 64) : Prop where
  cls : factCls (natFact mem adv) = 0#64
  typed : ∃ p, PremAt mem CallOk adv b (mem (adv + 4#64 ^^^ 1#64)).2 p ∧ TypesLeft (natFact mem adv) (readHash4 mem p)
  named : (mem (b + 11#64)).2 ≠ 0#64
  natTy : ∃ eC eCU,
    OpenAt CallOk b (factC (natFact mem adv)) eC ∧ entTag (readHash4 mem eC) = 3#64 ∧
    entD1 (readHash4 mem eC) = (mem (mem (b + 11#64)).2).1 ∧
    OpenLvlAt CallOk b (entD2 (readHash4 mem eC)) eCU ∧ recTag mem eCU = 5#64
  shape : ∃ eL e1 eF eU eA eB eR,
    OpenAt CallOk b (factA (natFact mem adv)) eL ∧ entTag (readHash4 mem eL) = 4#64 ∧
    OpenAt CallOk b (entK1 (readHash4 mem eL)) e1 ∧ entTag (readHash4 mem e1) = 4#64 ∧
    OpenAt CallOk b (entK1 (readHash4 mem e1)) eF ∧ entTag (readHash4 mem eF) = 3#64 ∧
    OpenLvlAt CallOk b (entD2 (readHash4 mem eF)) eU ∧ recTag mem eU = 5#64 ∧
    OpenAt CallOk b (entK2 (readHash4 mem e1)) eA ∧ entTag (readHash4 mem eA) = 8#64 ∧
    OpenAt CallOk b (entK2 (readHash4 mem eL)) eB ∧ entTag (readHash4 mem eB) = 8#64 ∧
    OpenAt CallOk b (factB (natFact mem adv)) eR ∧ entTag (readHash4 mem eR) = 8#64 ∧
    ((entD1 (readHash4 mem eF) = (mem ((mem (b + 11#64)).2 + 1#64)).2 ∧
        (mem eR).2.toNat = (mem eA).2.toNat + (mem eB).2.toNat) ∨
     (entD1 (readHash4 mem eF) = (mem ((mem (b + 11#64)).2 + 2#64)).1 ∧
        (mem eR).2.toNat = (mem eA).2.toNat * (mem eB).2.toNat))

theorem zlCheckNatMulSrc_row (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop) (adv b fuelIn : BitVec 64)
    (rs : List Reply) (hok : (evalSrc zlCheckNatMulSrc adv b fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckNatMulSrc adv b fuelIn [] rs).log, EnvLogOk mem sponge CallOk qr) :
    readHash4 mem (evalSrc zlCheckNatMulSrc adv b fuelIn [] rs).ret = natFact mem adv ∧ NatRow CallOk mem adv b := by
  apply evalSrc_of_opsBWP0 zlCheckNatMulSrc (by decide +kernel) mem sponge CallOk adv b fuelIn rs
    (fun ret => readHash4 mem ret = natFact mem adv ∧ NatRow CallOk mem adv b) ?_ hok hlog
  sop_bvcgen (kernel)
  sop_norm_traps
  sop_prune_wires
  zl_words
  clear hok hlog
  refine ⟨readHash4_of_alloc halloc165.1 halloc165.2, hn2, ⟨v35, ⟨_, _, hcall29⟩, hn3, hn4, hn5, hn6⟩, hn11,
    ⟨v119, v135, ⟨_, _, hcall106⟩, hn13, hn14, ⟨_, _, hcall121⟩, hn15⟩,
    ⟨v55, v67, v79, v93, v142, v147, v152, ⟨_, _, hcall50⟩, hn7, ⟨_, _, hcall60⟩, hn8, ⟨_, _, hcall70⟩, hn9,
      ⟨_, _, hcall82⟩, hn10, ⟨_, _, hcall128⟩, hn16, ⟨_, _, hcall130⟩, hn17, ⟨_, _, hcall132⟩, hn18, ?_⟩⟩
  have ha := (mem v142).2.isLt
  have hb := (mem v147).2.isLt
  by_cases hm : (mem adv).1.getLsbD 0 = true
  · refine Or.inr ?_
    simp only [hm, ↓reduceIte, forall_const] at hn12 hn19 hn21
    refine ⟨hn12, ?_⟩
    have hz := congrArg BitVec.toNat hn19
    have hlt : (mem v142).2.toNat * (mem v147).2.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hlt)] at hz
    have hsmall : (mem v142).2.toNat * (mem v147).2.toNat < 2 ^ 64 := by
      rcases Nat.div_eq_zero_iff.mp hz with h | h
      · exact absurd h (by decide)
      · exact h
    rw [hn21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsmall]
  · refine Or.inl ?_
    have hf : (mem adv).1.getLsbD 0 = false := by simpa using hm
    simp only [hf, Bool.false_eq_true, ↓reduceIte, forall_const] at hn12 hn20 hn21
    refine ⟨hn12, ?_⟩
    rw [hn21]
    rw [BitVec.toNat_add] at hn20 ⊢
    omega

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zlCheckNatMulSrc_row
