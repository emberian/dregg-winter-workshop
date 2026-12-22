import Dsig.Compiler.SlabWordAndCop
import Dsig.Compiler.SlabIntMulCop
import Dsig.Compiler.SlabShoutCop

/-!
# `Dsig.Compiler.DeployedSlabSound` — the slab's four coprocessors on their coins, through the claim batch and the opening

`Dsig.Compiler.SlabPiopSound.slabSpine_sound` takes a lowered `SlabCircuit`'s coprocessors with a
deterministic hypothesis `contract` (a coprocessor's claims being true of the committed table give
its relation), which no sum-check can give. Here each of the four coprocessors is a `CoinCop` whose
soundness over its own coins is proved:

* `WordAndZkCo`: `Dsig.Compiler.SlabWordAndCop.wordAndCop` on the word segment `sW`;
* `IntMulZkCo`: `Dsig.Compiler.SlabIntMulCop.intMulCop` of `slotPlan` on the multiplier's segment
  `sM` and its mask `sK`;
* one `SelfShoutZkCo` per column: `Dsig.Compiler.SlabShoutCop.shoutCops` on the segments
  `sAOf col`, `sQOf col`, joined by `CoinCop.all`;
* `WiringZk`: `Dsig.Spine.DeployedSpineSound.wiringCop` of the plan's constraints (`wiringE`, the
  bits read in `GF(2^320)`) on the segment `sI` holding the whole committed bit table.

`slabCop` pairs them; `slabCop_sound` adds their errors (`slabErr`), `slabCop_fits` counts their
claims (`slabK`), and `slabCop_relation_sat` turns their relations on a table of committed bits at
the plan's positions into `SlabCircuit.Sat` of the trace read off it
(`slabClaimsHold_implies_slabCircuitSat`).

**`deployed_slab_binPcs_sound`**: if no table of the committed word's list satisfies the circuit,
the coin tuples `(copCoins, ((η, ρ), openingCoins))` on which the four receivers, the tiled claim
batch and the `BinPcs` opening all accept are bounded as in
`Dsig.Spine.DeployedSpineSound.deployed_tiled_claimBatch_binPcs_sound` with
`num / den = slabErr / |S|` and `K = slabK` claims. Its hypotheses are the plan's lowering, the
layout (each logical segment's table is the committed bits at the positions the plan names), the
shapes of the segments, and those of the opening; none is about a coprocessor's soundness.

Section 5 is a circuit with one AND row, one multiplication and one lookup, its plan and its
layout, with the relations holding on the honest table and failing on a forged one.
-/

namespace Dsig.Compiler.DeployedSlabSound

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabPiopSound
open Dsig.Compiler.SlabWordAndCop Dsig.Compiler.SlabIntMulCop Dsig.Compiler.SlabShoutCop
open Dsig.Piop Dsig.Category Dsig.Spine Dsig.BinField
open Dsig.Piop.Twist hiding mle
open Dsig.Spine.DeployedSpineSound Dsig.Spine.IntMulSound Dsig.Spine.CoinRed
open Dsig.Spine.ClaimBatch Dsig.Spine.LinearBatch Dsig.Spine.Tiling Dsig.Spine.LinearOpening
open Dsig.Crypto.RingSwitchSubfield Dsig.ConcreteSecurity
open Dsig.Spine.IntMulExponent (errorNumerator)
open CommRingOps LawfulCommRing

set_option autoImplicit false

local notation "E" => BinExt320

/-! ## 1. The wiring's constraints in the field -/

section Wiring

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- A constraint on bits as a constraint on their field values. -/
def constraintE : Wiring.Constraint Bool → Wiring.Constraint R
  | .equal p q => .equal p q
  | .fixed p v => .fixed p (bitVal v)

/-- The constraints `plan` pushes into its `Wiring`, on the bits' field values. -/
def wiringE (c : SlabCircuit) (P : SlabPlan) (pubIo : List (BitVec 64)) : List (Wiring.Constraint R) :=
  (planWiring c P pubIo).map constraintE

omit [DecidableEq R] in
theorem bitVal_inj (hne : (one : R) ≠ zero) {a b : Bool} (h : (bitVal a : R) = bitVal b) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd h.symm hne
  · exact absurd h hne
  · rfl

/-- **The wiring's relation gives `WiringHolds`**, on a segment that is the committed bit table on
the positions the constraints name. -/
theorem wiring_holds_of_relation (hne : (one : R) ≠ zero) (c : SlabCircuit) (P : SlabPlan)
    (pubIo : List (BitVec 64)) (wTable : Nat → GF2_64) (kI : Nat) (m : Nat → R)
    (hin : ∀ k ∈ (wiringE c P pubIo : List (Wiring.Constraint R)), k.InBounds (2 ^ kI))
    (hlay : ∀ q, q < 2 ^ kI → m q = bitVal (tableBit wTable q))
    (hrel : ∀ k ∈ (wiringE c P pubIo : List (Wiring.Constraint R)), k.Holds m) :
    WiringHolds c P pubIo wTable := by
  intro k hk
  have hkE : (constraintE k : Wiring.Constraint R) ∈ wiringE c P pubIo := List.mem_map_of_mem hk
  have hb := hin _ hkE
  have hh := hrel _ hkE
  cases k with
  | equal p q =>
    simp only [constraintE, Wiring.Constraint.InBounds, Wiring.Constraint.Holds] at hb hh ⊢
    rw [hlay p hb.1, hlay q hb.2] at hh
    exact bitVal_inj hne hh
  | fixed p v =>
    simp only [constraintE, Wiring.Constraint.InBounds, Wiring.Constraint.Holds] at hb hh ⊢
    rw [hlay p hb] at hh
    exact bitVal_inj hne hh

/-- **On a segment that is the committed bit table, `WiringHolds` gives the wiring's relation.** -/
theorem wiring_relation_of_holds (c : SlabCircuit) (P : SlabPlan) (pubIo : List (BitVec 64))
    (wTable : Nat → GF2_64) (kI : Nat) (m : Nat → R)
    (hin : ∀ k ∈ (wiringE c P pubIo : List (Wiring.Constraint R)), k.InBounds (2 ^ kI))
    (hlay : ∀ q, q < 2 ^ kI → m q = bitVal (tableBit wTable q))
    (hholds : WiringHolds c P pubIo wTable) :
    ∀ k ∈ (wiringE c P pubIo : List (Wiring.Constraint R)), k.Holds m := by
  intro kE hkE
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hkE
  have hb := hin _ hkE
  have hh := hholds k hk
  cases k with
  | equal p q =>
    simp only [constraintE, Wiring.Constraint.InBounds, Wiring.Constraint.Holds] at hb hh ⊢
    rw [hlay p hb.1, hlay q hb.2, hh]
  | fixed p v =>
    simp only [constraintE, Wiring.Constraint.InBounds, Wiring.Constraint.Holds] at hb hh ⊢
    rw [hlay p hb, hh]

end Wiring

/-! ## 2. Lists of coprocessors indexed by a list -/

section Lists

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

theorem all_map_sound {α U : Type} (f : α → CoinCop R U) (g : α → Nat) (d : Nat) :
    ∀ l : List α, (∀ a ∈ l, (f a).Sound (g a) d) →
      (CoinCop.all (l.map f)).Sound ((l.map g).sum) d
  | [], _ => CoinCop.nil_sound d
  | a :: l, h => by
    simp only [List.map_cons, CoinCop.all, List.sum_cons]
    exact CoinCop.cons_sound _ _ _ _ d (h a List.mem_cons_self)
      (all_map_sound f g d l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

theorem all_map_fits {α U : Type} (f : α → CoinCop R U) (g : α → Nat) (vars : Nat → Nat) :
    ∀ l : List α, (∀ a ∈ l, (f a).Fits vars (g a)) →
      (CoinCop.all (l.map f)).Fits vars ((l.map g).sum)
  | [], _ => by
    have := CoinCop.all_fits (R := R) (U := U) vars (fun _ => 0) [] (fun _ h => absurd h List.not_mem_nil)
    simpa using this
  | a :: l, h => by
    intro u hu
    simp only [List.map_cons, CoinCop.all, CoinCop.cons, List.mem_map] at hu
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hu
    obtain ⟨hx, hy⟩ := mem_coinPairs hxy
    obtain ⟨lx, px⟩ := h a List.mem_cons_self x hx
    obtain ⟨ly, py⟩ := all_map_fits f g vars l (fun a' ha' => h a' (List.mem_cons_of_mem _ ha')) y hy
    refine ⟨?_, fun sc hsc => ?_⟩
    · show ((f a).claims x ++ (CoinCop.all (l.map f)).claims y).length = _
      simp only [List.length_append, lx, ly, List.map_cons, List.sum_cons]
    · have hsc' : sc ∈ (f a).claims x ++ (CoinCop.all (l.map f)).claims y := hsc
      rcases List.mem_append.mp hsc' with h' | h'
      · exact px sc h'
      · exact py sc h'

end Lists

/-! ## 3. The four coprocessors of a lowered circuit -/

section Slab

/-- **The slab's coprocessors**: `WordAndZkCo` on `sW`, `IntMulZkCo` on `sM` and `sK`, a
`SelfShoutZkCo` per column, `WiringZk` on `sI`, each on its own coins and against its own prover
strategy. -/
def slabCop (S : List E) (c : SlabCircuit) (P : SlabPlan) (pubIo : List (BitVec 64))
    (nW kW sW : Nat) (PrW : Strat E)
    (nM sM sK : Nat) (basis : Nat → E) (PrM : Strat E)
    (lnOf sAOf sQOf : Nat → Nat) (PrS : Nat → Strat E)
    (bI kI sI : Nat) (Pw : List E → List E → UniPoly E) (ew : List E → List E → E) :=
  (wordAndCop S nW kW sW (andRowsOf c P) PrW).pair
    ((intMulCop S (slotPlan P.mulSlots.length nM) basis sM sK PrM).pair
      ((CoinCop.all (shoutCops S c P lnOf sAOf sQOf PrS)).pair
        (wiringCop S bI kI sI (wiringE c P pubIo) Pw ew)))

/-- The error numerator: the four coprocessors' errors added. -/
def slabErr (c : SlabCircuit) (P : SlabPlan) (nW kW nM : Nat) (lnOf : Nat → Nat) (bI kI : Nat) : Nat :=
  (4 * nW + 2 + 2 * kW) +
    (errorNumerator (slotPlan P.mulSlots.length nM).n (slotPlan P.mulSlots.length nM).m
        (slotPlan P.mulSlots.length nM).mm (slotPlan P.mulSlots.length nM).kb
        (slotPlan P.mulSlots.length nM).G (slotPlan P.mulSlots.length nM).K
        (slotPlan P.mulSlots.length nM).D0 (slotPlan P.mulSlots.length nM).D1 +
      (((List.range P.columns.length).map fun col => shoutErr (colBits c P col) (lnOf col)).sum +
        (bI + 2 * kI)))

/-- The claims the coprocessors return: one, two, two per column, one. -/
def slabK (P : SlabPlan) : Nat :=
  1 + (2 + (((List.range P.columns.length).map fun _ => 2).sum + 1))

theorem colBits_le (c : SlabCircuit) (P : SlabPlan) (hP : P.Lowers c) (col : Nat)
    (hcol : col < P.columns.length) : colBits c P col ≤ 64 := by
  have hmem : P.columns.getD col (0, 0, []) ∈ P.columns := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcol]
    exact List.getElem_mem hcol
  have ht := hP.column_table _ hmem
  have hmem' : c.shoutTables.getD (P.columns.getD col (0, 0, [])).1 default ∈ c.shoutTables := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
    exact List.getElem_mem ht
  have := (hP.table_bits _ hmem').2
  unfold colBits
  omega

/-- **The slab's coprocessors are sound** over their coins, error `slabErr / |S|`. -/
theorem slabCop_sound (S : List E) (hS : S.Nodup) (c : SlabCircuit) (P : SlabPlan) (hP : P.Lowers c)
    (pubIo : List (BitVec 64))
    (nW kW sW : Nat) (PrW : Strat E) (htermsW : TermsIn kW (andRowsOf c P))
    (nM sM sK : Nat) (basis : Nat → E) (PrM : Strat E) (hcountM : P.mulSlots.length ≤ 2 ^ nM)
    (lnOf sAOf sQOf : Nat → Nat) (PrS : Nat → Strat E)
    (bI kI sI : Nat) (Pw : List E → List E → UniPoly E) (ew : List E → List E → E)
    (hwlen : (wiringE c P pubIo : List (Wiring.Constraint E)).length ≤ 2 ^ bI)
    (hwin : ∀ k ∈ (wiringE c P pubIo : List (Wiring.Constraint E)), k.InBounds (2 ^ kI)) :
    (slabCop S c P pubIo nW kW sW PrW nM sM sK basis PrM lnOf sAOf sQOf PrS bI kI sI Pw ew).Sound
      (slabErr c P nW kW nM lnOf bI kI) S.length :=
  CoinCop.pair_sound _ _ _ _ _ (wordAndCop_sound S hS nW kW sW _ PrW htermsW)
    (CoinCop.pair_sound _ _ _ _ _
      (intMulCop_sound S hS _ (slotPlan_ok _ nM hcountM) basis sM sK PrM)
      (CoinCop.pair_sound _ _ _ _ _
        (all_map_sound _ (fun col => shoutErr (colBits c P col) (lnOf col)) S.length _
          fun col hcol => shoutColCop_sound S hS _ _ _ _ _ _
            (colBits_le c P hP col (List.mem_range.mp hcol)))
        (wiringCop_sound S hS bI kI sI _ Pw ew hwlen hwin)))

/-- **The slab's coprocessors fit the layout**: `slabK` claims, each at a point of its segment's
variable count. -/
theorem slabCop_fits (S : List E) (c : SlabCircuit) (P : SlabPlan) (pubIo : List (BitVec 64))
    (nW kW sW : Nat) (PrW : Strat E)
    (nM sM sK : Nat) (basis : Nat → E) (PrM : Strat E)
    (lnOf sAOf sQOf : Nat → Nat) (PrS : Nat → Strat E)
    (bI kI sI : Nat) (Pw : List E → List E → UniPoly E) (ew : List E → List E → E)
    (vars : Nat → Nat) (hvW : vars sW = kW)
    (hvM : vars sM = 6 + (slotPlan P.mulSlots.length nM).m)
    (hvK : vars sK = 6 + (slotPlan P.mulSlots.length nM).mm)
    (hvA : ∀ col, col < P.columns.length → vars (sAOf col) = 6 + colBits c P col)
    (hvQ : ∀ col, col < P.columns.length → vars (sQOf col) = 7 + lnOf col)
    (hvI : vars sI = kI) :
    (slabCop S c P pubIo nW kW sW PrW nM sM sK basis PrM lnOf sAOf sQOf PrS bI kI sI Pw ew).Fits
      vars (slabK P) := by
  refine CoinCop.pair_fits _ _ vars _ _ (wordAndCop_fits S nW kW sW _ PrW vars hvW)
    (CoinCop.pair_fits _ _ vars _ _ (intMulCop_fits S _ basis sM sK PrM vars hvM hvK)
      (CoinCop.pair_fits _ _ vars _ _
        (all_map_fits _ (fun _ => 2) vars _ fun col hcol =>
          shoutColCop_fits S _ _ _ _ _ _ vars (hvA col (List.mem_range.mp hcol))
            (hvQ col (List.mem_range.mp hcol)))
        ?_))
  intro u hu
  obtain ⟨r, ρ⟩ := u
  obtain ⟨_, hρ⟩ := mem_coinPairs hu
  refine ⟨rfl, fun sc hsc => ?_⟩
  simp only [wiringCop, List.mem_singleton] at hsc
  subst hsc
  rw [hvI]
  exact mem_tuples_length S kI ρ hρ

/-- **The relations of the slab's coprocessors on a table of committed bits give `Sat`.** The
logical tables `V` are the committed bits at the plan's positions: the word segment at
`P.wordPos` (`hlayW`), the multiplier's segment and mask Boolean (`hsegM`, `hmaskM`) with the
slots' runs at `P.mulPos` (`hposM`), each column's arena, values and addresses at
`P.arenaPos`, `P.valPos`, `P.addrPos` (`harena`, `hval`, `haddr`), the wiring's segment the whole
table (`hlayI`). -/
theorem slabCop_relation_sat (S : List E) (c : SlabCircuit) (hwf : c.WF) (P : SlabPlan)
    (hP : P.Lowers c) (pubIo : List (BitVec 64)) (hlen : pubIo.length = c.pubIoWords.length)
    (nW kW sW : Nat) (PrW : Strat E) (hrowsW : (andRowsOf c P).length * 64 ≤ 2 ^ nW)
    (htermsW : TermsIn kW (andRowsOf c P))
    (nM sM sK : Nat) (basis : Nat → E) (PrM : Strat E) (hcountM : P.mulSlots.length ≤ 2 ^ nM)
    (lnOf sAOf sQOf : Nat → Nat) (PrS : Nat → Strat E)
    (hnQ : ∀ col, col < P.columns.length → colQueries P col ≤ 2 ^ lnOf col)
    (bI kI sI : Nat) (Pw : List E → List E → UniPoly E) (ew : List E → List E → E)
    (hwin : ∀ k ∈ (wiringE c P pubIo : List (Wiring.Constraint E)), k.InBounds (2 ^ kI))
    (wTable : Nat → GF2_64) (V : Nat → List Bool → E)
    (hlayW : ∀ idx β, β < 64 → 64 * idx + 64 ≤ 2 ^ kW →
      segTab kW (V sW) (64 * idx + β) = bitVal (tableBit wTable (P.wordPos idx β)))
    (mulBit maskBit : Nat → Bool)
    (hsegM : ∀ y, y < 2 ^ (6 + (slotPlan P.mulSlots.length nM).m) →
      segTab (6 + (slotPlan P.mulSlots.length nM).m) (V sM) y = bitVal (mulBit y))
    (hmaskM : ∀ y, y < 2 ^ (6 + (slotPlan P.mulSlots.length nM).mm) →
      segTab (6 + (slotPlan P.mulSlots.length nM).mm) (V sK) y = bitVal (maskBit y))
    (hposM : ∀ x, x < P.mulSlots.length → ∀ ρ, ρ < 3 → ∀ b, b < slotBits ρ →
      mulBit (64 * (16 * x + slotOff ρ + b / 64) + b % 64) = tableBit wTable (P.mulPos x ρ b))
    (harena : ∀ col, col < P.columns.length → ∀ k b, k < 2 ^ colBits c P col → b < 64 →
      segTab (6 + colBits c P col) (V (sAOf col)) (b + 64 * k) =
        bitVal (tableBit wTable (P.arenaPos col k b)))
    (hval : ∀ col, col < P.columns.length → ∀ q b, q < colQueries P col → b < 64 →
      segTab (7 + lnOf col) (V (sQOf col)) (128 * q + b) = bitVal (tableBit wTable (P.valPos col q b)))
    (haddr : ∀ col, col < P.columns.length → ∀ q a, q < colQueries P col → a < colBits c P col →
      segTab (7 + lnOf col) (V (sQOf col)) (128 * q + 64 + a) =
        bitVal (tableBit wTable (P.addrPos col q a)))
    (hlayI : ∀ q, q < 2 ^ kI → segTab kI (V sI) q = bitVal (tableBit wTable q))
    (hrel : (slabCop S c P pubIo nW kW sW PrW nM sM sK basis PrM lnOf sAOf sQOf PrS bI kI sI Pw
      ew).relation V) :
    c.Sat pubIo (slabTrace P wTable) := by
  have hne : (one : E) ≠ zero := fun h => LawfulIntegralDomain.zero_ne_one h.symm
  obtain ⟨hW, hM, hSh, hI⟩ := hrel
  have hSh' := (CoinCop.all_relation V _).mp hSh
  refine slabClaimsHold_implies_slabCircuitSat c hwf P hP pubIo hlen wTable ⟨?_, ?_, ?_, ?_⟩
  · exact wordAnd_holds_of_relation binExt_char2 hne c P wTable nW kW sW V hrowsW htermsW hlayW hW
  · exact intMul_holds_of_relation P wTable nM sM sK V mulBit maskBit hcountM hsegM hmaskM hposM hM
  · refine shout_holds_of_relation hne c P wTable lnOf sAOf sQOf V hnQ harena hval haddr
      fun col hcol => ?_
    exact hSh' _ (List.mem_map.mpr ⟨col, List.mem_range.mpr hcol, rfl⟩)
  · exact wiring_holds_of_relation hne c P pubIo wTable kI (segTab kI (V sI)) hwin hlayI hI

end Slab

/-! ## 4. The deployed theorem -/

section Deployed

/-- The coins of `slabCop`: `WordAndZkCo`'s, `IntMulZkCo`'s, one tuple per column, the wiring's. -/
abbrev SlabCoin : Type := List E × (List E × (List (List E) × (List E × List E)))

/-- **The slab's coprocessors on their coins, the tiled claim batch and the `BinPcs` opening.** No
table of the committed word's list satisfies the circuit (`hunsat`); the layout puts each
coprocessor's logical segments on the committed bits at the plan's positions (`hlayW`, `hsegM`,
`hmaskM`, `hposM`, `harena`, `hval`, `haddr`, `hlayI`, per table) with the variable counts `vars`
(`hvW` .. `hvI`, `hvars`, `hpt`). Then the accepted coin tuples are bounded as in
`deployed_tiled_claimBatch_binPcs_sound`, at `num / den = slabErr / |S|` and `K = slabK` claims.
The coprocessors' soundness is `slabCop_sound`, their contract `slabCop_relation_sat`. -/
theorem deployed_slab_binPcs_sound (p : BinPcsShape)
    (c : SlabCircuit) (hwf : c.WF) (P : SlabPlan) (hP : P.Lowers c)
    (pubIo : List (BitVec 64)) (hlen : pubIo.length = c.pubIoWords.length)
    (nW kW sW : Nat) (PrW : Strat E) (hrowsW : (andRowsOf c P).length * 64 ≤ 2 ^ nW)
    (htermsW : TermsIn kW (andRowsOf c P))
    (nM sM sK : Nat) (basis : Nat → E) (PrM : Strat E) (hcountM : P.mulSlots.length ≤ 2 ^ nM)
    (lnOf sAOf sQOf : Nat → Nat) (PrS : Nat → Strat E)
    (hnQ : ∀ col, col < P.columns.length → colQueries P col ≤ 2 ^ lnOf col)
    (bI kI sI : Nat) (Pw : List E → List E → UniPoly E) (ew : List E → List E → E)
    (hwlen : (wiringE c P pubIo : List (Wiring.Constraint E)).length ≤ 2 ^ bI)
    (hwin : ∀ k ∈ (wiringE c P pubIo : List (Wiring.Constraint E)), k.InBounds (2 ^ kI))
    (vars : Nat → Nat) (hvW : vars sW = kW)
    (hvM : vars sM = 6 + (slotPlan P.mulSlots.length nM).m)
    (hvK : vars sK = 6 + (slotPlan P.mulSlots.length nM).mm)
    (hvA : ∀ col, col < P.columns.length → vars (sAOf col) = 6 + colBits c P col)
    (hvQ : ∀ col, col < P.columns.length → vars (sQOf col) = 7 + lnOf col)
    (hvI : vars sI = kI)
    (segs : Nat → List (Piece × List Bool))
    (hwfS : ∀ s, ∀ T ∈ segs s, Piece.WF T.1)
    (hvars : ∀ s, ∀ T ∈ segs s, Piece.vars T.1 = vars s)
    (hpt : ∀ s, ∀ T ∈ segs s, ∀ z : List E, z.length = vars s →
      (piecePoint T.1 z ++ T.2.map bit).length = 6 + p.wordVars)
    (tables : List (Nat → GF2_64))
    (hlayW : ∀ t ∈ tables, ∀ idx β, β < 64 → 64 * idx + 64 ≤ 2 ^ kW →
      segTab kW (tiledViews segs t sW) (64 * idx + β) = bitVal (tableBit t (P.wordPos idx β)))
    (mulBit maskBit : (Nat → GF2_64) → Nat → Bool)
    (hsegM : ∀ t ∈ tables, ∀ y, y < 2 ^ (6 + (slotPlan P.mulSlots.length nM).m) →
      segTab (6 + (slotPlan P.mulSlots.length nM).m) (tiledViews segs t sM) y = bitVal (mulBit t y))
    (hmaskM : ∀ t ∈ tables, ∀ y, y < 2 ^ (6 + (slotPlan P.mulSlots.length nM).mm) →
      segTab (6 + (slotPlan P.mulSlots.length nM).mm) (tiledViews segs t sK) y = bitVal (maskBit t y))
    (hposM : ∀ t ∈ tables, ∀ x, x < P.mulSlots.length → ∀ ρ, ρ < 3 → ∀ b, b < slotBits ρ →
      mulBit t (64 * (16 * x + slotOff ρ + b / 64) + b % 64) = tableBit t (P.mulPos x ρ b))
    (harena : ∀ t ∈ tables, ∀ col, col < P.columns.length → ∀ k b, k < 2 ^ colBits c P col → b < 64 →
      segTab (6 + colBits c P col) (tiledViews segs t (sAOf col)) (b + 64 * k) =
        bitVal (tableBit t (P.arenaPos col k b)))
    (hval : ∀ t ∈ tables, ∀ col, col < P.columns.length → ∀ q b, q < colQueries P col → b < 64 →
      segTab (7 + lnOf col) (tiledViews segs t (sQOf col)) (128 * q + b) =
        bitVal (tableBit t (P.valPos col q b)))
    (haddr : ∀ t ∈ tables, ∀ col, col < P.columns.length → ∀ q a, q < colQueries P col →
      a < colBits c P col →
      segTab (7 + lnOf col) (tiledViews segs t (sQOf col)) (128 * q + 64 + a) =
        bitVal (tableBit t (P.addrPos col q a)))
    (hlayI : ∀ t ∈ tables, ∀ q, q < 2 ^ kI → segTab kI (tiledViews segs t sI) q = bitVal (tableBit t q))
    (hunsat : ∀ t ∈ tables, ¬ c.Sat pubIo (slabTrace P t))
    (Pb : SlabCoin → E → List E → UniPoly E) (e : SlabCoin → E → List E → E)
    (laneEvals : SlabCoin → E → List E → Nat → Nat → E)
    (ringP : SlabCoin → E → List E → E → E → List (E × E) → UniPoly E × UniPoly E)
    (finalOf : SlabCoin → E → List E → E → E → List (E × E) → List E)
    (finalEval : List E → List E → E)
    (wEval : SlabCoin → E → List E → E → E → List E → E)
    (baseFoldAccepts : E → E → List (E × E) → List E → List Nat → Bool)
    (merkleCollision : Prop) (members : SlabCoin → E → List E → List (BinPcsMember bin320))
    (hmem : ∀ u g ρ, (members u g ρ).map BinPcsMember.wTable = tables)
    (hhonest : ∀ u g ρ, ∀ m ∈ members u g ρ, m.Honest p [(ρ, e u g ρ)] none finalEval (wEval u g ρ))
    (hbf : ∀ u g ρ η α, CWYZ26_AffineBaseFoldSound bin320 p (baseFoldAccepts η α)
      ((members u g ρ).map BinPcsMember.trueFinal) merkleCollision)
    (hnocoll : ¬ merkleCollision) :
    let S := BinExt320.elems
    let cop := slabCop S c P pubIo nW kW sW PrW nM sM sK basis PrM lnOf sAOf sQOf PrS bI kI sI Pw ew
    let num := slabErr c P nW kW nM lnOf bI kI
    let n := 6 + p.wordVars
    let X := coinPairs S (tuples S n)
    let Y := coinPairs (coinPairs S S)
      (coinPairs (tuples (coinPairs S S) p.wordVars) (words p.numFibers p.queries))
    let ε := binPcsSoundnessError 320 p tables.length 1
    let Nb := ((slabK P - 1) * S.length + S.length * (n * 2)) * S.length ^ n
    let den' := ε.den * S.length * X.length
    let num' := tables.length * Nb * ε.den + X.length * S.length * ε.num
    let acc := (coinPairs cop.coins (coinPairs X Y)).filter fun c =>
      cop.accepts c.1 &&
        (batchAccepts (tiledLins segs (cop.claims c.1)) (Pb c.1) (e c.1) c.2.1.1 c.2.1.2 &&
          binPcsVerifyAt bin320 p [(c.2.1.2, e c.1 c.2.1.1 c.2.1.2)] none
            (laneEvals c.1 c.2.1.1 c.2.1.2) (ringP c.1 c.2.1.1 c.2.1.2)
            (finalOf c.1 c.2.1.1 c.2.1.2) finalEval (wEval c.1 c.2.1.1 c.2.1.2) baseFoldAccepts
            c.2.2.1.1 c.2.2.1.2 c.2.2.2.1 c.2.2.2.2)
    acc.length * (den' * S.length)
      ≤ (tables.length * (num * cop.coins.length) * den' + cop.coins.length * S.length * num') *
          (X.length * Y.length) := by
  intro S cop num
  have hS : S.Nodup := BinExt320.nodup_elems
  exact deployed_fits_binPcs_sound p cop num S.length
    (slabCop_sound S hS c P hP pubIo nW kW sW PrW htermsW nM sM sK basis PrM hcountM lnOf sAOf sQOf
      PrS bI kI sI Pw ew hwlen hwin)
    vars (slabK P)
    (slabCop_fits S c P pubIo nW kW sW PrW nM sM sK basis PrM lnOf sAOf sQOf PrS bI kI sI Pw ew vars
      hvW hvM hvK hvA hvQ hvI)
    segs hwfS hvars hpt tables
    (fun t ht hrel => hunsat t ht (slabCop_relation_sat S c hwf P hP pubIo hlen nW kW sW PrW hrowsW
      htermsW nM sM sK basis PrM hcountM lnOf sAOf sQOf PrS hnQ bI kI sI Pw ew hwin t
      (tiledViews segs t) (hlayW t ht) (mulBit t) (maskBit t) (hsegM t ht) (hmaskM t ht) (hposM t ht)
      (harena t ht) (hval t ht) (haddr t ht) (hlayI t ht) hrel))
    Pb e laneEvals ringP finalOf finalEval wEval baseFoldAccepts merkleCollision members hmem hhonest
    hbf hnocoll

end Deployed

#assert_std_axioms bitVal_inj wiring_holds_of_relation wiring_relation_of_holds all_map_sound all_map_fits colBits_le
#assert_std_axioms slabCop_sound slabCop_fits slabCop_relation_sat deployed_slab_binPcs_sound

end Dsig.Compiler.DeployedSlabSound
