import Dsig.Compiler.DeployedSlabSound

/-!
# `Dsig.Compiler.DeployedSlabInstance` — the deployed slab theorem's hypotheses on a circuit with one row of each kind

`demoCircuit` has seven words, one AND row `(w0 &&& w1) ^^^ w2 = 0`, one multiplication
`w0 · w1 = w3 + 2^64 w4` and one lookup `w6 = T[w5]` into the public table `T = [7, 9]` of one
address bit. `demoPlan` lowers it (`demo_lowers`): the words at bits `64 i ..`, the slot's runs at
`512`, `704`, `896`, the arena at `1280`, the query's address bit at `1408` and its value at `1472`.

* On the honest table (`3, 5, 1, 15, 0, 1, 9`) the four relations hold of the bits
  (`demo_claims_honest`), so the circuit is satisfied.
* On the forged table (the looked-up value `7`, consistent with every copy and pin) the circuit is
  not satisfied (`demo_forged_unsat`).
* `demoView t` is a layout of the six logical segments on any table `t`; every layout and shape
  hypothesis of `slabCop_relation_sat` and `deployed_slab_binPcs_sound` holds of it
  (`demo_shapes`, `demo_layout_*`).
* So the coprocessors' joint relation fails on the forged table's view (`demo_forged_fails`,
  through the four relations and `slabClaimsHold_implies_slabCircuitSat`), and holds on the
  honest one's (`demo_honest_relation`).
-/

namespace Dsig.Compiler.DeployedSlabInstance

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabPiopSound
open Dsig.Compiler.SlabWordAndCop Dsig.Compiler.SlabIntMulCop Dsig.Compiler.SlabShoutCop
open Dsig.Compiler.DeployedSlabSound
open Dsig.Piop Dsig.Category Dsig.Spine Dsig.BinField
open Dsig.Piop.Twist hiding mle
open Dsig.Spine.DeployedSpineSound Dsig.Spine.IntMulSound Dsig.Spine.CoinRed
open CommRingOps LawfulCommRing

set_option autoImplicit false

local notation "E" => BinExt320

/-! ## The circuit and its plan -/

def demoCircuit : SlabCircuit :=
  { numWords := 7, pubIoWords := [],
    andRows := [⟨SlabLin.word 0, SlabLin.word 1, SlabLin.word 2⟩],
    mulRows := [⟨SlabLin.word 0, SlabLin.word 1, SlabLin.word 3, SlabLin.word 4⟩],
    shoutTables := [⟨1, 1, .publicTable [[7#64], [9#64]]⟩],
    shoutReads := [⟨0, SlabLin.word 5, [SlabLin.word 6]⟩] }

def demoPlan : SlabPlan :=
  { wordPos := fun i b => 64 * i + b
    projections := []
    mulSlots := [(0, 1, 3, 4)]
    mulPos := fun _ f b => 512 + (if f = 0 then 0 else if f = 1 then 192 else 384) + b
    reads := [(5, [6])]
    columns := [(0, 0, [0])]
    arenaPos := fun _ k b => 1280 + 64 * k + b
    addrPos := fun _ _ a => 1408 + a
    valPos := fun _ _ b => 1472 + b }

theorem demo_wf : demoCircuit.WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro idx h; cases h
  · intro r hr
    simp only [demoCircuit, SlabCircuit.allAndRows, List.flatMap_nil, List.nil_append,
      List.mem_singleton] at hr
    subst hr
    refine ⟨?_, ?_, ?_⟩ <;> intro t ht <;>
      simp [SlabLin.word] at ht <;> subst ht <;> decide
  · intro r hr
    simp only [demoCircuit, List.mem_singleton] at hr
    subst hr
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro t ht <;>
      simp [SlabLin.word] at ht <;> subst ht <;> decide
  · intro t ht
    simp only [demoCircuit, List.mem_singleton] at ht
    subst ht
    refine ⟨by decide, rfl, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> rfl
  · intro rd hrd
    simp only [demoCircuit, SlabCircuit.allShoutReads, List.flatMap_nil, List.nil_append,
      List.mem_singleton] at hrd
    subst hrd
    refine ⟨by decide, ?_, ?_⟩
    · intro t ht; simp [SlabLin.word] at ht; subst ht; decide
    · intro v hv
      simp only [List.mem_singleton] at hv
      subst hv
      intro t ht; simp [SlabLin.word] at ht; subst ht; decide

theorem demo_lowers : demoPlan.Lowers demoCircuit where
  mul_len := rfl
  mul_slot := by
    intro i r s hr hs
    cases i with
    | zero =>
      cases hr; cases hs
      exact ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
    | succ i => cases hr
  reads_len := rfl
  read_slot := by
    intro i rd s hr hs
    cases i with
    | zero =>
      cases hr; cases hs
      refine ⟨Or.inl rfl, rfl, fun j lin v hj hv => ?_⟩
      cases j with
      | zero => cases hj; cases hv; exact Or.inl rfl
      | succ j => cases hj
    | succ i => cases hr
  read_table := by
    intro rd hrd
    simp only [demoCircuit, SlabCircuit.allShoutReads, List.flatMap_nil, List.nil_append,
      List.mem_singleton] at hrd
    subst hrd
    exact ⟨_, rfl, rfl⟩
  read_column := by
    intro i rd hr j hj
    cases i with
    | zero =>
      cases hr
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      exact ⟨0, 0, [0], rfl, rfl⟩
    | succ i => cases hr
  table_bits := by
    intro t ht
    simp only [demoCircuit, List.mem_singleton] at ht
    subst ht
    decide
  column_table := by
    intro col hcol
    simp only [demoPlan, List.mem_singleton] at hcol
    subst hcol
    decide

/-! ## The tables -/

def gw (v : Nat) : GF2_64 := GF2_64.ofNat v

/-- The honest table: words `3, 5, 1, 15, 0, 1, 9`; the slot `a = 3` (word 8), `b = 5` (word 11),
`c = 15` (word 14); the arena `7, 9` (words 20, 21); the query's address `1` (word 22) and value
`9` (word 23). -/
def demoHonest : Nat → GF2_64 := fun i =>
  if i = 0 ∨ i = 8 then gw 3 else if i = 1 ∨ i = 11 then gw 5
  else if i = 2 ∨ i = 5 ∨ i = 22 then gw 1 else if i = 3 ∨ i = 14 then gw 15
  else if i = 6 ∨ i = 21 ∨ i = 23 then gw 9 else if i = 20 then gw 7 else gw 0

/-- The forged table: the looked-up value is `7` (word 6 and the query's value), every copy and pin
as before. -/
def demoForged : Nat → GF2_64 := fun i =>
  if i = 6 ∨ i = 23 then gw 7 else demoHonest i

theorem demo_claims_honest : SlabClaimsHold demoCircuit demoPlan [] demoHonest := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro r hr
    simp only [demoCircuit, SlabCircuit.allAndRows, List.flatMap_nil, List.nil_append,
      List.mem_singleton] at hr
    subst hr
    unfold SlabAndRow.Sat
    decide +kernel
  · intro k lin h; cases h
  · intro k hk
    have hk0 : k = 0 := by simpa [demoPlan] using hk
    subst hk0
    decide +kernel
  · intro col t ht decl hdecl q hq b hb
    cases col with
    | zero =>
      cases ht
      cases hdecl
      have hq0 : q = 0 := by simpa using hq
      subst hq0
      revert b
      decide +kernel
    | succ col => cases ht
  · unfold WiringHolds
    decide +kernel

theorem demo_honest_sat : demoCircuit.Sat [] (slabTrace demoPlan demoHonest) :=
  slabClaimsHold_implies_slabCircuitSat demoCircuit demo_wf demoPlan demo_lowers [] rfl demoHonest
    demo_claims_honest

theorem demo_forged_unsat : ¬ demoCircuit.Sat [] (slabTrace demoPlan demoForged) := by
  intro h
  have hrd := h.2.2.2.2 ⟨0, SlabLin.word 5, [SlabLin.word 6]⟩
    (by simp [demoCircuit, SlabCircuit.allShoutReads])
  obtain ⟨decl, hdecl, _, _, hval⟩ := hrd
  have hv := hval 0 (by decide)
  simp only [demoCircuit, List.getElem?_cons_zero, Option.some.injEq] at hdecl
  subst hdecl
  revert hv
  decide +kernel

/-! ## The layout -/

/-- The multiplier's segment: word `16 x + r` of slot `x` holds run `0` (`r < 3`), `1`
(`3 ≤ r < 6`) or `2` (`6 ≤ r < 11`) at bits `64 (r - off) ..`. -/
def demoMulBit (t : Nat → GF2_64) (y : Nat) : Bool :=
  let w := y / 64
  let r := w % 16
  let ρ := if r < 3 then 0 else if r < 6 then 1 else 2
  let b := 64 * (r - slotOff ρ) + y % 64
  decide (r < 11) && decide (b < slotBits ρ) && tableBit t (demoPlan.mulPos (w / 16) ρ b)

/-- The six logical segments on table `t`: `0` the words, `1` the multiplier's segment, `2` its
mask (zero), `3` the arena, `4` the queries, `5` the whole table. -/
def demoView (t : Nat → GF2_64) : Nat → List Bool → E := fun s bs =>
  let q := bitsNat bs
  if s = 1 then bitVal (demoMulBit t q)
  else if s = 2 then zero
  else if s = 3 then bitVal (tableBit t (demoPlan.arenaPos 0 (q / 64) (q % 64)))
  else if s = 4 then
    (if q % 128 < 64 then bitVal (tableBit t (demoPlan.valPos 0 (q / 128) (q % 128)))
     else if q % 128 < 65 then bitVal (tableBit t (demoPlan.addrPos 0 (q / 128) (q % 128 - 64)))
     else zero)
  else bitVal (tableBit t q)


private theorem bn (k q : Nat) (hq : q < 2 ^ k) : bitsNat (lsbBits k q) = q := bitsNat_lsbBits k q hq

/-! ## The layout's hypotheses on every table -/

/-- The segments' parameters: words on `9` variables, the multiplier's `10` and its mask's `16`,
the arena's `7`, the queries' `7`, the whole table's `11`. -/
abbrev nW : Nat := 6
abbrev kW : Nat := 9
abbrev bI : Nat := 10
abbrev kI : Nat := 11

theorem demo_layoutW (t : Nat → GF2_64) : ∀ idx β, β < 64 → 64 * idx + 64 ≤ 2 ^ kW →
    segTab kW (demoView t 0) (64 * idx + β) = bitVal (tableBit t (demoPlan.wordPos idx β)) := by
  intro idx β hβ hi
  show demoView t 0 (lsbBits kW (64 * idx + β)) = _
  simp only [demoView, bn kW (64 * idx + β) (by omega)]
  rfl

theorem demo_layoutM (t : Nat → GF2_64) : ∀ y, y < 2 ^ (6 + (slotPlan demoPlan.mulSlots.length 0).m) →
    segTab (6 + (slotPlan demoPlan.mulSlots.length 0).m) (demoView t 1) y = bitVal (demoMulBit t y) := by
  intro y hy
  show demoView t 1 (lsbBits _ y) = _
  simp only [demoView, bn _ y hy]
  rfl

theorem demo_layoutK (t : Nat → GF2_64) : ∀ y, y < 2 ^ (6 + (slotPlan demoPlan.mulSlots.length 0).mm) →
    segTab (6 + (slotPlan demoPlan.mulSlots.length 0).mm) (demoView t 2) y =
      bitVal ((fun _ => false) y) := fun _ _ => rfl

theorem demo_layoutPos (t : Nat → GF2_64) : ∀ x, x < demoPlan.mulSlots.length → ∀ ρ, ρ < 3 →
    ∀ b, b < slotBits ρ →
      demoMulBit t (64 * (16 * x + slotOff ρ + b / 64) + b % 64) = tableBit t (demoPlan.mulPos x ρ b) := by
  intro x hx ρ hρ b hb
  have hx0 : x = 0 := by simpa [demoPlan] using hx
  subst hx0
  obtain rfl | rfl | rfl : ρ = 0 ∨ ρ = 1 ∨ ρ = 2 := by omega
  · have hb' : b < 130 := hb
    show demoMulBit t (64 * (16 * 0 + 0 + b / 64) + b % 64) = tableBit t (demoPlan.mulPos 0 0 b)
    have e1 : (64 * (16 * 0 + 0 + b / 64) + b % 64) / 64 % 16 = b / 64 := by omega
    have e2 : (64 * (16 * 0 + 0 + b / 64) + b % 64) / 64 / 16 = 0 := by omega
    have e3 : (64 * (16 * 0 + 0 + b / 64) + b % 64) % 64 = b % 64 := by omega
    unfold demoMulBit
    simp only [e1, e2, e3]
    simp [show b / 64 < 3 by omega, show b / 64 < 11 by omega, slotOff, slotBits, show 64 * (b / 64) + b % 64 = b by omega, hb']
  · have hb' : b < 130 := hb
    show demoMulBit t (64 * (16 * 0 + 3 + b / 64) + b % 64) = tableBit t (demoPlan.mulPos 0 1 b)
    have e1 : (64 * (16 * 0 + 3 + b / 64) + b % 64) / 64 % 16 = 3 + b / 64 := by omega
    have e2 : (64 * (16 * 0 + 3 + b / 64) + b % 64) / 64 / 16 = 0 := by omega
    have e3 : (64 * (16 * 0 + 3 + b / 64) + b % 64) % 64 = b % 64 := by omega
    unfold demoMulBit
    simp only [e1, e2, e3]
    simp [show ¬ (3 + b / 64 < 3) by omega, show 3 + b / 64 < 6 by omega,
      show 3 + b / 64 < 11 by omega, slotOff, slotBits, show 64 * (b / 64) + b % 64 = b by omega, hb']
  · have hb' : b < 260 := hb
    show demoMulBit t (64 * (16 * 0 + 6 + b / 64) + b % 64) = tableBit t (demoPlan.mulPos 0 2 b)
    have e1 : (64 * (16 * 0 + 6 + b / 64) + b % 64) / 64 % 16 = 6 + b / 64 := by omega
    have e2 : (64 * (16 * 0 + 6 + b / 64) + b % 64) / 64 / 16 = 0 := by omega
    have e3 : (64 * (16 * 0 + 6 + b / 64) + b % 64) % 64 = b % 64 := by omega
    unfold demoMulBit
    simp only [e1, e2, e3]
    simp [show ¬ (6 + b / 64 < 3) by omega, show ¬ (6 + b / 64 < 6) by omega,
      show 6 + b / 64 < 11 by omega, slotOff, slotBits, show 64 * (b / 64) + b % 64 = b by omega, hb']

theorem demo_colBits (col : Nat) (hcol : col < demoPlan.columns.length) :
    colBits demoCircuit demoPlan col = 1 := by
  have : col = 0 := by simpa [demoPlan] using hcol
  subst this; rfl

theorem demo_colQueries (col : Nat) (hcol : col < demoPlan.columns.length) :
    colQueries demoPlan col = 1 := by
  have : col = 0 := by simpa [demoPlan] using hcol
  subst this; rfl

theorem demo_layoutA (t : Nat → GF2_64) : ∀ col, col < demoPlan.columns.length → ∀ k b,
    k < 2 ^ colBits demoCircuit demoPlan col → b < 64 →
      segTab (6 + colBits demoCircuit demoPlan col) (demoView t 3) (b + 64 * k) =
        bitVal (tableBit t (demoPlan.arenaPos col k b)) := by
  intro col hcol k b hk hb
  rw [demo_colBits col hcol] at hk ⊢
  show demoView t 3 (lsbBits 7 (b + 64 * k)) = _
  simp only [demoView, bn 7 (b + 64 * k) (by simp at hk; omega)]
  simp only [show (3 : Nat) = 1 ↔ False by decide, show (3 : Nat) = 2 ↔ False by decide, ite_false,
    ite_true, show (b + 64 * k) / 64 = k by omega, show (b + 64 * k) % 64 = b by omega]
  rfl

theorem demo_layoutV (t : Nat → GF2_64) : ∀ col, col < demoPlan.columns.length → ∀ q b,
    q < colQueries demoPlan col → b < 64 →
      segTab (7 + 0) (demoView t 4) (128 * q + b) = bitVal (tableBit t (demoPlan.valPos col q b)) := by
  intro col hcol q b hq hb
  rw [demo_colQueries col hcol] at hq
  have hq0 : q = 0 := by omega
  subst hq0
  show demoView t 4 (lsbBits 7 (128 * 0 + b)) = _
  simp only [demoView, bn 7 (128 * 0 + b) (by omega)]
  simp only [show (4 : Nat) = 1 ↔ False by decide, show (4 : Nat) = 2 ↔ False by decide,
    show (4 : Nat) = 3 ↔ False by decide, ite_false, ite_true,
    show (128 * 0 + b) % 128 = b by omega, show b < 64 from hb]
  rfl

theorem demo_layoutAd (t : Nat → GF2_64) : ∀ col, col < demoPlan.columns.length → ∀ q a,
    q < colQueries demoPlan col → a < colBits demoCircuit demoPlan col →
      segTab (7 + 0) (demoView t 4) (128 * q + 64 + a) =
        bitVal (tableBit t (demoPlan.addrPos col q a)) := by
  intro col hcol q a hq ha
  rw [demo_colQueries col hcol] at hq
  rw [demo_colBits col hcol] at ha
  have hq0 : q = 0 := by omega
  have ha0 : a = 0 := by omega
  subst hq0; subst ha0
  rfl

theorem demo_layoutI (t : Nat → GF2_64) : ∀ q, q < 2 ^ kI →
    segTab kI (demoView t 5) q = bitVal (tableBit t q) := by
  intro q hq
  show demoView t 5 (lsbBits kI q) = _
  simp only [demoView, bn kI q hq]
  rfl

/-! ## The shapes -/

theorem demo_shapes :
    (andRowsOf demoCircuit demoPlan).length * 64 ≤ 2 ^ nW ∧
    TermsIn kW (andRowsOf demoCircuit demoPlan) ∧
    demoPlan.mulSlots.length ≤ 2 ^ 0 ∧
    (∀ col, col < demoPlan.columns.length → colQueries demoPlan col ≤ 2 ^ 0) ∧
    (wiringE demoCircuit demoPlan [] : List (Wiring.Constraint E)).length ≤ 2 ^ bI ∧
    (∀ k ∈ (wiringE demoCircuit demoPlan [] : List (Wiring.Constraint E)), k.InBounds (2 ^ kI)) := by
  refine ⟨by decide, by unfold TermsIn; decide, by decide, fun col hcol => by rw [demo_colQueries col hcol]; decide,
    ?_, ?_⟩
  · simp only [wiringE, List.length_map]
    decide +kernel
  · have hb : ∀ k₀ ∈ planWiring demoCircuit demoPlan [], k₀.InBounds (2 ^ kI) := by
      decide +kernel
    intro k hk
    obtain ⟨k₀, hk₀, rfl⟩ := List.mem_map.mp hk
    have := hb k₀ hk₀
    cases k₀ <;> exact this

/-! ## The relations on the two tables -/

section Relations

variable (S : List E) (PrW : Strat E) (basis : Nat → E) (PrM : Strat E) (PrS : Nat → Strat E)
  (Pw : List E → List E → UniPoly E) (ew : List E → List E → E)

/-- The coprocessors of the demo circuit on the layout `demoView`. -/
abbrev demoCop :=
  slabCop S demoCircuit demoPlan [] nW kW 0 PrW 0 1 2 basis PrM (fun _ => 0) (fun _ => 3)
    (fun _ => 4) PrS bI kI 5 Pw ew

/-- **The joint relation fails on the forged table's view**: every layout hypothesis holds, and
the trace read off the table does not satisfy the circuit. -/
theorem demo_forged_fails : ¬ (demoCop S PrW basis PrM PrS Pw ew).relation (demoView demoForged) :=
  fun hrel => demo_forged_unsat (slabCop_relation_sat S demoCircuit demo_wf demoPlan demo_lowers []
    rfl nW kW 0 PrW demo_shapes.1 demo_shapes.2.1 0 1 2 basis PrM demo_shapes.2.2.1 (fun _ => 0)
    (fun _ => 3) (fun _ => 4) PrS demo_shapes.2.2.2.1 bI kI 5 Pw ew demo_shapes.2.2.2.2.2
    demoForged (demoView demoForged) (demo_layoutW _) (demoMulBit demoForged) (fun _ => false)
    (demo_layoutM _) (demo_layoutK _) (demo_layoutPos _) (demo_layoutA _) (demo_layoutV _)
    (demo_layoutAd _) (demo_layoutI _) hrel)

/-- **The joint relation holds on the honest table's view.** -/
theorem demo_honest_relation : (demoCop S PrW basis PrM PrS Pw ew).relation (demoView demoHonest) := by
  obtain ⟨⟨hA1, hA2⟩, hM, hSh, hI⟩ := demo_claims_honest
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact wordAnd_relation_of_holds binExt_char2 demoCircuit demoPlan demoHonest nW kW 0 _
      demo_shapes.2.1 (demo_layoutW _) ⟨hA1, hA2⟩
  · exact intMulRel_of_holds demoPlan demoHonest 0 1 2 _ (demoMulBit demoHonest) demo_shapes.2.2.1
      (demo_layoutM _) (demo_layoutPos _) hM
  · refine (CoinCop.all_relation _ _).mpr fun c' hc' => ?_
    obtain ⟨col, hcol, rfl⟩ := List.mem_map.mp hc'
    have hcol' := List.mem_range.mp hcol
    exact shout_relation_of_holds demoCircuit demoPlan demoHonest (fun _ => 0) (fun _ => 3)
      (fun _ => 4) _ (fun col hcol => by
        have : col = 0 := by simpa [demoPlan] using hcol
        subst this; decide)
      (demo_layoutA _) (demo_layoutV _) (demo_layoutAd _) hSh col hcol'
  · exact wiring_relation_of_holds demoCircuit demoPlan [] demoHonest kI _ demo_shapes.2.2.2.2.2
      (demo_layoutI _) hI

end Relations

#assert_std_axioms demo_wf demo_lowers demo_claims_honest demo_honest_sat demo_forged_unsat
#assert_std_axioms demo_layoutW demo_layoutM demo_layoutK demo_layoutPos demo_layoutA demo_layoutV
#assert_std_axioms demo_layoutAd demo_layoutI demo_shapes demo_forged_fails demo_honest_relation

end Dsig.Compiler.DeployedSlabInstance
