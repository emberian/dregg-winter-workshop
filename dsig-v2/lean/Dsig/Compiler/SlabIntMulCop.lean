import Dsig.Spine.CoinRed
import Dsig.Spine.IntMulSound.Sound
import Dsig.Compiler.SlabPiopSound

/-!
# `Dsig.Compiler.SlabIntMulCop` — `IntMulZkCo` as a coprocessor with coins

The multiplier's receiver `Dsig.Spine.IntMulSound.Plan.chain` (protocol v3, counted soundness
`chain_sound`, error `errorNumerator`) as a `CoinCop` over `GF(2^320)`, and the plan the slab's
multiplication slots are: `slotPlan count n`, one row group of `count` rows, each the product
`a · b` of two 130-bit runs against one 260-bit run `c`, row `x` reading words `16x .. 16x + 10` of
the multiplier's segment (`a` at `16x`, `b` at `16x + 3`, `c` at `16x + 6`).

* `IntMulRel`: on every committed segment `seg` and mask `mbit` whose bit tables are the logical
  segments `sM` (`6 + m` variables) and `sK` (`6 + mm`), every row of every group holds in the field
  of 320 bits.
* `intMulCop`, `intMulCop_sound`: the receiver on its challenges against the strategy `Pr`, its two
  claims the segment's and the mask's evaluation claims, error `errorNumerator / |S|`. The run is
  that of `Plan.chain` at any committed data (`Plan.chain_run_public`).
* `intMulCop_fits`: two claims, on `sM` at `6 + m` coordinates and on `sK` at `6 + mm`.
* `slotPlan_ok`: the shape check of `slotPlan`.
* `intMul_holds_of_relation`: on segments whose tables are committed bits (`mulBit`, `maskBit`)
  with the slots' runs at `P.mulPos`, the relation of `slotPlan` gives `IntMulHolds P wTable`
  (a product of two numbers below `2^130` is below `2^320 - 1`, so the congruence is equality).
-/

namespace Dsig.Compiler.SlabIntMulCop

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabPiopSound Dsig.Compiler.SlabSum
open Dsig.Piop Dsig.Category Dsig.Spine Dsig.BinField
open Dsig.Piop.Twist hiding mle
open Dsig.Spine.DeployedSpineSound Dsig.Spine.IntMulSound Dsig.Spine.CoinRed
open Dsig.Spine.IntMulExponent (errorNumerator)
open CommRingOps LawfulCommRing

set_option autoImplicit false

local notation "E" => BinExt320

/-! ## The slots as a plan -/

/-- The word offset of run `ρ` (`0`: `a`, `1`: `b`, `2`: `c`) in its row's sixteen words. -/
def slotOff (ρ : Nat) : Nat := if ρ = 0 then 0 else if ρ = 1 then 3 else 6

/-- One row per slot: `1 · (a · b) ≡ 1 · c`, `a`, `b` of 130 bits, `c` of 260. -/
def slotShape (count : Nat) : Shape :=
  ⟨count, [(1, 130, 130)], [(1, 260)], fun ρ x u => 16 * x + slotOff ρ + u⟩

/-- The slots' plan: `2^n` row slots, a segment of `2^(n+4)` words, the mask in `GF(2^320)`'s five
words. -/
def slotPlan (count n : Nat) : Plan := ⟨n, n + 4, 5, [slotShape count]⟩

theorem slotPlan_ok (count n : Nat) (h : count ≤ 2 ^ n) : (slotPlan count n).OK := by
  intro g hg
  have hg0 : g = 0 := by
    have : g < 1 := hg
    omega
  subst hg0
  refine ⟨h, fun ρ hρ x hx w hw => ?_⟩
  have hρ' : ρ < 3 := hρ
  have hx' : x < count := hx
  have hpow : 2 ^ (n + 4) = 16 * 2 ^ n := by
    rw [Nat.pow_add, Nat.mul_comm]
  have hoff : slotOff ρ + w < 16 := by
    rcases (show ρ = 0 ∨ ρ = 1 ∨ ρ = 2 by omega) with rfl | rfl | rfl
    · have hb : (slotShape count).bits 0 = 130 := rfl
      have h1 : w < ((slotShape count).bits 0 + 63) / 64 := hw
      rw [hb] at h1
      have h2 : slotOff 0 = 0 := rfl
      omega
    · have hb : (slotShape count).bits 1 = 130 := rfl
      have h1 : w < ((slotShape count).bits 1 + 63) / 64 := hw
      rw [hb] at h1
      have h2 : slotOff 1 = 3 := rfl
      omega
    · have hb : (slotShape count).bits 2 = 260 := rfl
      have h1 : w < ((slotShape count).bits 2 + 63) / 64 := hw
      rw [hb] at h1
      have h2 : slotOff 2 = 6 := rfl
      omega
  show 16 * x + slotOff ρ + w < 2 ^ (n + 4)
  omega

/-! ## The receiver as a coprocessor -/

/-- **The relation of the multiplier**: committed data whose bit tables are the logical segments
`sM` and `sK` satisfies every row of every group in the field of 320 bits. -/
def IntMulRel (Pm : Plan) (sM sK : Nat) (V : Nat → List Bool → E) : Prop :=
  ∀ (seg : Nat → BitVec 64) (mbit : Nat → Bool),
    (∀ y, y < 2 ^ (6 + Pm.m) → segTab (6 + Pm.m) (V sM) y = (Pm.words seg).segTab y) →
    (∀ y, y < 2 ^ (6 + Pm.mm) → segTab (6 + Pm.mm) (V sK) y = (Pm.maskWords mbit).segTab y) →
    ∀ g, g < Pm.G → ∀ x, x < (Pm.grp g).count → ((Pm.grp g).row x).Sat bin320.bits seg

/-- The receiver's run, read at any committed data (here zero); it reads none
(`Plan.chain_run_public`). -/
def intMulRun (Pm : Plan) (basis : Nat → E) (Pr : Strat E) : List E → Option (Final E) :=
  (Pm.chain (fun _ => 0#64) bin320.generator basis (fun _ => false)).run Pr ()

/-- The number of challenges of the receiver. -/
def intMulN (Pm : Plan) (basis : Nat → E) : Nat :=
  (Pm.chain (fun _ => 0#64) bin320.generator basis (fun _ => false)).N

/-- **`IntMulZkCo` as a coprocessor with coins**: the two evaluation claims, the segment's at
`(θ, ρ_w)` on `sM` and the mask's at `(θ, ρ_m)` on `sK`. -/
def intMulCop (S : List E) (Pm : Plan) (basis : Nat → E) (sM sK : Nat) (Pr : Strat E) :
    CoinCop E (List E) :=
  redCop S (intMulN Pm basis) (intMulRun Pm basis Pr)
    (fun b => decide (b.2.2.1.length = 6 + Pm.m) && decide (b.2.2.2.length = 6 + Pm.mm))
    (fun b => [(sM, (fitLen (6 + Pm.m) b.2.2.1, b.1)), (sK, (fitLen (6 + Pm.mm) b.2.2.2, b.2.1))])
    [(sM, (List.replicate (6 + Pm.m) zero, zero)), (sK, (List.replicate (6 + Pm.mm) zero, zero))]
    (IntMulRel Pm sM sK)

/-- **`IntMulZkCo` is sound**, error `errorNumerator n m mm kb G K D0 D1 / |S|`
(`Plan.chain_sound`, `Plan.input_false`, `Plan.chain_degSum`). -/
theorem intMulCop_sound (S : List E) (hS : S.Nodup) (Pm : Plan) (hP : Pm.OK) (basis : Nat → E)
    (sM sK : Nat) (Pr : Strat E) :
    (intMulCop S Pm basis sM sK Pr).Sound
      (errorNumerator Pm.n Pm.m Pm.mm Pm.kb Pm.G Pm.K Pm.D0 Pm.D1) S.length := by
  unfold intMulCop
  refine redCop_sound S hS _ _ _ _ _ _ _ Pr fun V hV => ?_
  have hex : ∃ (seg : Nat → BitVec 64) (mbit : Nat → Bool),
      (∀ y, y < 2 ^ (6 + Pm.m) → segTab (6 + Pm.m) (V sM) y = (Pm.words seg).segTab y) ∧
      (∀ y, y < 2 ^ (6 + Pm.mm) → segTab (6 + Pm.mm) (V sK) y = (Pm.maskWords mbit).segTab y) ∧
      ∃ g, g < Pm.G ∧ ∃ x, x < (Pm.grp g).count ∧ ¬ ((Pm.grp g).row x).Sat bin320.bits seg :=
    Classical.byContradiction fun hne => hV fun seg mbit h1 h2 g hg x hx =>
      Classical.byContradiction fun hs => hne ⟨seg, mbit, h1, h2, g, hg, x, hx, hs⟩
  obtain ⟨seg, mbit, h1, h2, hbad⟩ := hex
  have hsame := Pm.chain_run_public seg (fun _ => 0#64) bin320.generator basis mbit (fun _ => false)
  refine ⟨Pm.chain seg bin320.generator basis mbit,
    fun _ => true && (List.range Pm.G).all fun g =>
      allZero ((Pm.tree0 seg bin320.generator).rootDiff g) (Pm.tree0 seg bin320.generator).n,
    hsame.1, fun rs => by rw [hsame.2]; rfl,
    Pm.input_false seg bin320.bits_pos bin320.generator_hasOrder hP hbad, ?_,
    Nat.le_of_eq (Pm.chain_degSum seg bin320.generator basis mbit)⟩
  refine (Pm.chain_sound seg bin320.generator basis mbit bin320.char2 hP).weaken
    (fun _ h => h) fun b hb => ?_
  simp only [segTrue, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at hb
  obtain ⟨⟨hl1, hl2⟩, hs1, hs2⟩ := hb
  rw [fitLen_of_length hl1, mle_segTab _ _ _ hl1] at hs1
  rw [fitLen_of_length hl2, mle_segTab _ _ _ hl2] at hs2
  simp only [Plan.finalOut, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · rw [← hs1]
    exact Twist.mle_congr _ fun y hy => h1 y (by rw [hl1] at hy; exact hy)
  · rw [← hs2]
    exact Twist.mle_congr _ fun y hy => h2 y (by rw [hl2] at hy; exact hy)

theorem intMulCop_fits (S : List E) (Pm : Plan) (basis : Nat → E) (sM sK : Nat) (Pr : Strat E)
    (vars : Nat → Nat) (hM : vars sM = 6 + Pm.m) (hK : vars sK = 6 + Pm.mm) :
    (intMulCop S Pm basis sM sK Pr).Fits vars 2 := by
  unfold intMulCop
  refine redCop_fits _ _ _ _ _ _ _ vars 2 (fun b => ⟨rfl, fun sc hsc => ?_⟩) ⟨rfl, fun sc hsc => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsc
    rcases hsc with rfl | rfl
    · simp only [fitLen_length, hM]
    · simp only [fitLen_length, hK]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsc
    rcases hsc with rfl | rfl
    · simp only [List.length_replicate, hM]
    · simp only [List.length_replicate, hK]

/-! ## The relation on the committed bits -/

theorem testBit_natOfBits (f : Nat → Bool) : ∀ n i, i < n → (natOfBits n f).testBit i = f i
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    show (natOfBits n f + (if f n then 2 ^ n else 0)).testBit i = f i
    have hlt := natOfBits_lt n f
    by_cases hi : i < n
    · cases hf : f n
      · rw [ite_eq_right (by decide), Nat.add_zero]
        exact testBit_natOfBits f n i hi
      · rw [ite_eq_left rfl, Nat.add_comm, Nat.testBit_two_pow_add_gt hi]
        exact testBit_natOfBits f n i hi
    · have hin : i = n := by omega
      subst hin
      cases hf : f i
      · rw [ite_eq_right (by decide), Nat.add_zero]
        exact Nat.testBit_lt_two_pow hlt
      · rw [ite_eq_left rfl, Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        rfl

theorem bitsVal_eq_natOfBits (f : Nat → Bool) :
    ∀ n, Dsig.Spine.IntMulExponent.bitsVal f n = natOfBits n f
  | 0 => rfl
  | n + 1 => by
    show Dsig.Spine.IntMulExponent.bitsVal f n + _ = natOfBits n f + _
    rw [bitsVal_eq_natOfBits f n]

/-- The committed words of a table of bits: word `w` holds bits `64 w .. 64 w + 63`. -/
def segOfBits (bit : Nat → Bool) : Nat → BitVec 64 :=
  fun w => BitVec.ofNat 64 (natOfBits 64 fun β => bit (64 * w + β))

theorem wbit_segOfBits (bit : Nat → Bool) (w β : Nat) (hβ : β < 64) :
    Shape.wbit (segOfBits bit) w β = bit (64 * w + β) := by
  show (BitVec.ofNat 64 (natOfBits 64 fun β => bit (64 * w + β))).toNat.testBit β = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (natOfBits_lt 64 _)]
  exact testBit_natOfBits _ 64 β hβ

/-- The bit width of run `ρ` of a slot. -/
def slotBits (ρ : Nat) : Nat := if ρ = 2 then 260 else 130

/-- A slot's run `ρ` in row `k` is the number of its bits, when the bits the row reads are
`f ρ`. -/
theorem slot_runVal (L : Nat) (seg : Nat → BitVec 64) (f : Nat → Nat → Bool) (k : Nat)
    (hk : k < L)
    (hbit : ∀ ρ, ρ < 3 → ∀ s, s < slotBits ρ →
      Shape.wbit seg (16 * k + slotOff ρ + s / 64) (s % 64) = f ρ s)
    (ρ : Nat) (hρ : ρ < 3) :
    (slotShape L).runVal seg ρ k = natOfBits (slotBits ρ) (f ρ) := by
  have hb : (slotShape L).bits ρ = slotBits ρ := by
    rcases (show ρ = 0 ∨ ρ = 1 ∨ ρ = 2 by omega) with rfl | rfl | rfl <;> rfl
  unfold Shape.runVal
  rw [hb, bitsVal_eq_natOfBits]
  apply natOfBits_congr
  intro s hs
  show (decide (k < L) && Shape.wbit seg (16 * k + slotOff ρ + s / 64) (s % 64)) = _
  rw [decide_eq_true hk, Bool.true_and]
  exact hbit ρ hρ s hs

/-- A slot's row holds when its product is congruent to its third run. -/
theorem slotRow_sat (L : Nat) (seg : Nat → BitVec 64) (k : Nat) (hk : k < L) :
    ((slotShape L).row k).Sat 320 seg ↔
      ((slotShape L).runVal seg 0 k * (slotShape L).runVal seg 1 k) % order 320
        = (slotShape L).runVal seg 2 k % order 320 := by
  unfold SumRow.Sat
  rw [Shape.prodsVal_row _ _ k hk, Shape.linsVal_row _ _ k hk]
  show (0 + 1 * ((slotShape L).runVal seg 0 k * (slotShape L).runVal seg 1 k)) % order 320
      = (0 + 1 * (slotShape L).runVal seg 2 k) % order 320 ↔ _
  rw [Nat.zero_add, Nat.one_mul, Nat.zero_add, Nat.one_mul]

set_option exponentiation.threshold 512 in
/-- **The relation gives `IntMulHolds`.** The multiplier's segment `sM` is a table of bits
`mulBit` and its mask `sK` a table of bits `maskBit` (`hseg`, `hmask`); slot `x`'s run `ρ` has its
bit `b` at `P.mulPos x ρ b` (`hpos`); the slots are the plan's rows (`hcount`). Then every slot's
product holds over the naturals. -/
theorem intMul_holds_of_relation (P : SlabPlan) (wTable : Nat → GF2_64) (n sM sK : Nat)
    (V : Nat → List Bool → E) (mulBit maskBit : Nat → Bool)
    (hcount : P.mulSlots.length ≤ 2 ^ n)
    (hseg : ∀ y, y < 2 ^ (6 + (slotPlan P.mulSlots.length n).m) →
      segTab (6 + (slotPlan P.mulSlots.length n).m) (V sM) y = bitVal (mulBit y))
    (hmask : ∀ y, y < 2 ^ (6 + (slotPlan P.mulSlots.length n).mm) →
      segTab (6 + (slotPlan P.mulSlots.length n).mm) (V sK) y = bitVal (maskBit y))
    (hpos : ∀ x, x < P.mulSlots.length → ∀ ρ, ρ < 3 → ∀ b, b < slotBits ρ →
      mulBit (64 * (16 * x + slotOff ρ + b / 64) + b % 64) = tableBit wTable (P.mulPos x ρ b))
    (hrel : IntMulRel (slotPlan P.mulSlots.length n) sM sK V) :
    IntMulHolds P wTable := by
  intro k hk
  have h1 : ∀ y, y < 2 ^ (6 + (slotPlan P.mulSlots.length n).m) →
      segTab (6 + (slotPlan P.mulSlots.length n).m) (V sM) y
        = ((slotPlan P.mulSlots.length n).words (segOfBits mulBit)).segTab y := by
    intro y hy
    rw [hseg y hy]
    show bitVal (mulBit y) = bitVal (Shape.wbit (segOfBits mulBit) (y / 64) (y % 64))
    rw [wbit_segOfBits _ _ _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod]
  have h2 : ∀ y, y < 2 ^ (6 + (slotPlan P.mulSlots.length n).mm) →
      segTab (6 + (slotPlan P.mulSlots.length n).mm) (V sK) y
        = ((slotPlan P.mulSlots.length n).maskWords maskBit).segTab y := by
    intro y hy
    rw [hmask y hy]
    show bitVal (maskBit y) = bitVal (maskBit (64 * (y / 64) + y % 64))
    rw [Nat.div_add_mod]
  have hsat : ((slotShape P.mulSlots.length).row k).Sat 320 (segOfBits mulBit) :=
    hrel (segOfBits mulBit) maskBit h1 h2 0 (show 0 < 1 from Nat.zero_lt_one) k hk
  have hrun := slot_runVal P.mulSlots.length (segOfBits mulBit)
    (fun ρ b => tableBit wTable (P.mulPos k ρ b)) k hk
    (fun ρ hρ s hs => by
      rw [wbit_segOfBits _ _ _ (Nat.mod_lt _ (by decide))]
      exact hpos k hk ρ hρ s hs)
  have hsat2 := (slotRow_sat _ _ k hk).1 hsat
  rw [hrun 0 (by decide), hrun 1 (by decide), hrun 2 (by decide)] at hsat2
  have hAl : natOfBits (slotBits 0) (fun b => tableBit wTable (P.mulPos k 0 b)) < 2 ^ 130 :=
    natOfBits_lt 130 _
  have hBl : natOfBits (slotBits 1) (fun b => tableBit wTable (P.mulPos k 1 b)) < 2 ^ 130 :=
    natOfBits_lt 130 _
  have hCl : natOfBits (slotBits 2) (fun b => tableBit wTable (P.mulPos k 2 b)) < 2 ^ 260 :=
    natOfBits_lt 260 _
  have hAB := Nat.mul_lt_mul'' hAl hBl
  have hordAB : 2 ^ 130 * 2 ^ 130 < order 320 := by
    have e1 : 2 ^ 130 * 2 ^ 130 * 2 ≤ 2 ^ 320 := by
      have h := Nat.pow_le_pow_right (n := 2) (by decide) (show 130 + 130 + 1 ≤ 320 by decide)
      rw [Nat.pow_succ, Nat.pow_add] at h
      exact h
    have e2 : 1 < 2 ^ 130 := Nat.one_lt_two_pow (by decide)
    have e3 : 2 ^ 130 ≤ 2 ^ 130 * 2 ^ 130 := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos 130)
    unfold order
    generalize 2 ^ 130 * 2 ^ 130 = X at e1 e3 ⊢
    generalize 2 ^ 320 = Y at e1 ⊢
    generalize 2 ^ 130 = Z at e2 e3
    omega
  have hordC : 2 ^ 260 < order 320 := by
    have e1 : 2 ^ 260 * 2 ≤ 2 ^ 320 := by
      rw [← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by decide)
    have e2 : 1 < 2 ^ 260 := Nat.one_lt_two_pow (by decide)
    unfold order
    generalize 2 ^ 260 = X at e1 e2 ⊢
    generalize 2 ^ 320 = Y at e1 ⊢
    omega
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hAB hordAB), Nat.mod_eq_of_lt (Nat.lt_trans hCl hordC)] at hsat2
  exact hsat2

/-- **On Boolean segments at the slots' positions, `IntMulHolds` gives the relation.** Every
committed segment whose bit table is `V sM` reads, at slot `x`'s run `ρ`, the bits of
`P.mulPos x ρ`; there the product holds over the naturals, so it holds modulo `2^320 - 1`. The
reads stay in the segment because the slots fit `2^n` (`hcount`). -/
theorem intMulRel_of_holds (P : SlabPlan) (wTable : Nat → GF2_64) (n sM sK : Nat)
    (V : Nat → List Bool → E) (mulBit : Nat → Bool)
    (hcount : P.mulSlots.length ≤ 2 ^ n)
    (hseg : ∀ y, y < 2 ^ (6 + (slotPlan P.mulSlots.length n).m) →
      segTab (6 + (slotPlan P.mulSlots.length n).m) (V sM) y = bitVal (mulBit y))
    (hpos : ∀ x, x < P.mulSlots.length → ∀ ρ, ρ < 3 → ∀ b, b < slotBits ρ →
      mulBit (64 * (16 * x + slotOff ρ + b / 64) + b % 64) = tableBit wTable (P.mulPos x ρ b))
    (hholds : IntMulHolds P wTable) :
    IntMulRel (slotPlan P.mulSlots.length n) sM sK V := by
  intro seg mbit h1 _ g hg x hx
  have hg0 : g = 0 := by
    have : g < 1 := hg
    omega
  subst hg0
  have hx' : x < P.mulSlots.length := hx
  have hpow : 2 ^ (6 + (slotPlan P.mulSlots.length n).m) = 1024 * 2 ^ n := by
    show 2 ^ (6 + (n + 4)) = _
    rw [show 6 + (n + 4) = n + 10 by omega, Nat.pow_add, Nat.mul_comm]
  have hbit : ∀ ρ, ρ < 3 → ∀ s, s < slotBits ρ →
      Shape.wbit seg (16 * x + slotOff ρ + s / 64) (s % 64) = tableBit wTable (P.mulPos x ρ s) := by
    intro ρ hρ s hs
    rw [← hpos x hx' ρ hρ s hs]
    have hoff : slotOff ρ + s / 64 < 16 := by
      rcases (show ρ = 0 ∨ ρ = 1 ∨ ρ = 2 by omega) with rfl | rfl | rfl
      · have e1 : s < 130 := hs
        have e2 : slotOff 0 = 0 := rfl
        omega
      · have e1 : s < 130 := hs
        have e2 : slotOff 1 = 3 := rfl
        omega
      · have e1 : s < 260 := hs
        have e2 : slotOff 2 = 6 := rfl
        omega
    have hy : 64 * (16 * x + slotOff ρ + s / 64) + s % 64
        < 2 ^ (6 + (slotPlan P.mulSlots.length n).m) := by
      rw [hpow]
      have := Nat.mod_lt s (show 0 < 64 by decide)
      omega
    have e := (hseg _ hy).symm.trans (h1 _ hy)
    have hb : mulBit (64 * (16 * x + slotOff ρ + s / 64) + s % 64)
        = Shape.wbit seg ((64 * (16 * x + slotOff ρ + s / 64) + s % 64) / 64)
            ((64 * (16 * x + slotOff ρ + s / 64) + s % 64) % 64) := by
      have hne : (zero : E) ≠ one := LawfulIntegralDomain.zero_ne_one
      have e' : (bitVal (mulBit (64 * (16 * x + slotOff ρ + s / 64) + s % 64)) : E)
          = bitVal (Shape.wbit seg ((64 * (16 * x + slotOff ρ + s / 64) + s % 64) / 64)
            ((64 * (16 * x + slotOff ρ + s / 64) + s % 64) % 64)) := e
      revert e'
      cases mulBit (64 * (16 * x + slotOff ρ + s / 64) + s % 64) <;>
        cases Shape.wbit seg ((64 * (16 * x + slotOff ρ + s / 64) + s % 64) / 64)
          ((64 * (16 * x + slotOff ρ + s / 64) + s % 64) % 64) <;> intro e'
      · rfl
      · exact absurd e' hne
      · exact absurd e'.symm hne
      · rfl
    rw [hb, show (64 * (16 * x + slotOff ρ + s / 64) + s % 64) / 64 = 16 * x + slotOff ρ + s / 64
      by omega, show (64 * (16 * x + slotOff ρ + s / 64) + s % 64) % 64 = s % 64 by omega]
  show ((slotShape P.mulSlots.length).row x).Sat 320 seg
  rw [slotRow_sat _ _ x hx', slot_runVal _ _ _ x hx' hbit 0 (by decide),
    slot_runVal _ _ _ x hx' hbit 1 (by decide), slot_runVal _ _ _ x hx' hbit 2 (by decide)]
  exact congrArg (· % order 320) (hholds x hx')

#assert_std_axioms slotPlan_ok intMulCop_sound intMulCop_fits testBit_natOfBits
#assert_std_axioms bitsVal_eq_natOfBits wbit_segOfBits slot_runVal slotRow_sat
#assert_std_axioms intMul_holds_of_relation intMulRel_of_holds

end Dsig.Compiler.SlabIntMulCop
