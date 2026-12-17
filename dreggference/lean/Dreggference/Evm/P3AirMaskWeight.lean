-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3AirMaskLoop

/-!
# The masks' word the AIR verifiers compute

`P3AirCommon.maskWeight n fields` is the masks' share of the weight extension the AIR verifier
contracts add to the regular and ordinary evaluators' words in `direct`. From the gate point `u`
at `0xd00`, the table point `w` at `v = 0x1000`, the challenges `γ` at `gamma` and `η` at `eta`,
it leaves at `mask` the word

  `basisWord w (n - 15) · maskTail u γ η (tab w[8:15])`,

which with the gate field's monomial basis is the masks' closed form
`P3MaskClosed.maskClosed gateBasis maskAt n u γ η w[0:6] w[6:]`
(`P3MaskBasis.maskClosed_s03`, `maskClosed_exit`), and it restores the running claim at `sigma`.

* `close_run`, `close_tail`: the last five stores (`closeLn`) and the ring identity that turns
  their word into `maskTail`;
* `maskWeight_spec`: the whole evaluator, for every `n` whose mask basis block is well formed
  (`BasisOk`, decided for `n = 22` and `n = 20`);
* `s03_mask`, `exit_mask`: the S03 and ExitP evaluators leave the masks' closed form.

Partial correctness: any exceptional halt is allowed.
-/

namespace Dreggference.Evm.P3AirMaskWeight
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.ViewCall (HaltOk rd upd)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken)
open Dreggference.Evm.P3WideTimes (word word_length)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep rep_lt rep_add)
open Dreggference.Evm.P3OrdinaryNibble (up_apart)
open Dreggference.Evm.P3WideRead (hp hq)
open Dreggference.Evm.P3OrdinaryFront (ap32)
open Dreggference.Evm.P3WideLine (Fx Ln Good Agree ln_spec good_iff assign hoare_and')
open Dreggference.Evm.P3AirMaskTable (small_mod big)
open Dreggference.Evm.P3MaskBasis (basisWord maskTail)
open Dreggference.Evm.P3PolyNorm (Px px_eq two_F)
open Dreggference.Evm.P3OrdinaryTape (tab)
open Dsig.Piop CommRingOps LawfulCommRing
set_option autoImplicit false

/-! ## The last five stores -/

/-- The endpoint and round masks' combination as `closeLn` computes it equals `maskTail`'s. -/
theorem close_tail (u0 E0 E1 E2 g e s : F) :
    add (mul e s) (mul (add E0 (mul g (add E1 (mul g E2)))) (mul u0 (add u0 one))) =
      add (add (mul (add (mul u0 u0) u0) E0) (mul g (add (mul (add (mul u0 u0) u0) E1)
        (mul g (mul (add (mul u0 u0) u0) E2))))) (mul e s) := by
  let ρ : Nat → F := fun i => [u0, E0, E1, E2, g, e, s].getD i zero
  exact px_eq two_F ρ
    (.a (.m (.v 5) (.v 6)) (.m (.a (.v 1) (.m (.v 4) (.a (.v 2) (.m (.v 4) (.v 3))))) (.m (.v 0) (.a (.v 0) .o))))
    (.a (.a (.m (.a (.m (.v 0) (.v 0)) (.v 0)) (.v 1)) (.m (.v 4) (.a (.m (.a (.m (.v 0) (.v 0)) (.v 0)) (.v 2))
      (.m (.v 4) (.m (.a (.m (.v 0) (.v 0)) (.v 0)) (.v 3)))))) (.m (.v 5) (.v 6)))
    (by decide)

/-- What `closeLn` leaves: the mask word at `mask` and the saved claim at `sigma`. -/
theorem close_run (ρ : Nat → F) :
    Ln.run P3AirCommon.closeLn ρ 0x620 = mul (ρ 0x600) (add (mul (ρ 0x4e0) (ρ 0x480))
      (mul (add (ρ 0x1900) (mul (ρ 0x4c0) (add (ρ 0x1920) (mul (ρ 0x4c0) (ρ 0x1940)))))
        (mul (ρ 0xd00) (add (ρ 0xd00) one)))) ∧
    Ln.run P3AirCommon.closeLn ρ 0x480 = ρ 0x5c0 := ⟨rfl, rfl⟩

/-! ## The basis block over `n` coordinates -/

/-- The table point's coordinate addresses. -/
def vAddrs (n : Nat) : List Nat := (List.range n).map fun i => 0x1000 + 32 * i

/-- The mask basis block over `n` coordinates is well formed: its loads are the table point's
coordinates or its own stores and its constants are packed words (`Ln.ok`), it stores `k`, and it
stores only `k`, `tmp` and `a`. -/
structure BasisOk (n : Nat) : Prop where
  ok : (P3AirCommon.basisLn (n - 15)).ok (vAddrs n) = true
  out : ((P3AirCommon.basisLn (n - 15)).out (vAddrs n)).contains 0x600 = true
  wr : (P3AirCommon.basisLn (n - 15)).writes.all (fun a => a == 0x600 || a == 0x5e0 || a == 0x580) = true

theorem basisOk_22 : BasisOk 22 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem basisOk_20 : BasisOk 20 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem copy_run (cd : Bytes) (G : Nat → UInt8) {dst src : Nat} (hd : dst < 2 ^ 64) (hs : src < 2 ^ 64) :
    prun cd (P3AirCommon.put dst (P3AirCommon.g src)) (G, []) = some (upd G dst (word (val G src)), []) := by
  simp only [P3AirCommon.put, P3AirCommon.g, P3AirCommon.c, EvmDsl.mstore, EvmDsl.eMload, EvmDsl.unOp,
    EvmDsl.seqList, prun, prun_pushNat, Option.bind_some, P3OrdinaryProg.pstep_mload,
    P3OrdinaryProg.pstep_mstore, small_mod hd, small_mod hs]

theorem const_run (cd : Bytes) (G : Nat → UInt8) {dst k : Nat} (hd : dst < 2 ^ 64) (hk : k < 2 ^ 64) :
    prun cd (P3AirCommon.put dst (P3AirCommon.c k)) (G, []) = some (upd G dst (word k), []) := by
  simp only [P3AirCommon.put, P3AirCommon.c, EvmDsl.mstore, EvmDsl.seqList, prun, prun_pushNat,
    Option.bind_some, P3OrdinaryProg.pstep_mstore, small_mod hd, small_mod hk]

section Spec
open Dreggference.Evm.P3AirCommon (closeLn basisLn)
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

theorem headD_getD (u : List F) : u.headD zero = u.getD 0 zero := by cases u <;> rfl

/-- What `maskWeight` leaves alone: every byte from 96 on outside the slots `0x400 ..< 0x4a0`,
`0x500 ..< 0x640` and the field table. -/
def Kept (n : Nat) (M G : Nat → UInt8) : Prop :=
  ∀ q, 96 ≤ q → (q < 0x400 ∨ 0x4a0 ≤ q) → (q < 0x500 ∨ 0x640 ≤ q) →
    (q < 0x1900 ∨ 0x1900 + 64 * P3AirMaskTable.cnt (3 * n + 5) 0 ≤ q) → G q = M q

/-- **The masks' word**: from the gate point `u` at `0xd00`, the table point `pt` at `0x1000`,
`γ` at `gamma`, `η` at `eta` and the claim `s0` at `sigma`, `maskWeight n (3n + 5)` leaves
`basisWord pt (n - 15) · maskTail u γ η (tab pt[8:15])` at `mask`, restores `s0` at `sigma`, and
keeps every other word from 96 on outside its slots and the field table. -/
theorem maskWeight_spec (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) (n : Nat) (hn1 : 15 ≤ n) (hn2 : n ≤ 40) (hb : BasisOk n) (u pt : List F)
    (hul : u.length = n) (hpl : pt.length = n) {γ η s0 : F} {M0 : Nat → UInt8}
    (hv : ∀ i, i < n → val M0 (0x1000 + 32 * i) = rep (pt.getD i zero))
    (hu : ∀ j, j < n → val M0 (0xd00 + 32 * j) = rep (u.getD j zero))
    (hg : val M0 0x4c0 = rep γ) (he : val M0 0x4e0 = rep η) (hs : val M0 0x480 = rep s0) :
    EvmHoare fns ctx rank hidden (Line w M0 [])
      (fun st => ∃ G, Line w G [] st ∧
        val G 0x620 = rep (mul (basisWord pt (n - 15)) (maskTail u γ η (tab ((pt.drop 8).take 7)))) ∧
        val G 0x480 = rep s0 ∧ Kept n M0 G) R (P3AirCommon.maskWeight n (3 * n + 5)) := by
  have hcnt : P3AirMaskTable.cnt (3 * n + 5) 0 ≤ 64 := by
    simp only [P3AirMaskTable.cnt, Nat.shiftRight_eq_div_pow]; omega
  have hcf : 3 * n + 5 ≤ 2 * P3AirMaskTable.cnt (3 * n + 5) 0 := by
    simp only [P3AirMaskTable.cnt, Nat.shiftRight_eq_div_pow]; omega
  show EvmHoare _ _ _ _ _ _ _ (.seq (basisLn (n - 15)).stmt (.seq (P3AirCommon.expandMasks (3 * n + 5))
    (.seq (P3AirCommon.put 0x5c0 (P3AirCommon.g 0x480)) (.seq (P3AirCommon.put 0x480 (P3AirCommon.c 0))
      (.seq (P3AirCommon.put 0x420 (P3AirCommon.c (0x1900 + 96))) (.seq _ closeLn.stmt))))))
  -- the basis word
  let ρ1 : Nat → F := fun a => pt.getD ((a - 0x1000) / 32) zero
  have hS1 : ∀ a ∈ vAddrs n, Good a = true := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    have := List.mem_range.1 hi
    exact good_iff.2 ⟨by omega, by omega, by omega⟩
  have hA1 : Agree M0 ρ1 (vAddrs n) := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    rw [hv i (List.mem_range.1 hi)]
    show _ = rep (pt.getD ((0x1000 + 32 * i - 0x1000) / 32) zero)
    rw [show (0x1000 + 32 * i - 0x1000) / 32 = i by omega]
  refine hoare_seq (ln_spec hR hfn hrank (basisLn (n - 15)) (vAddrs n) hS1 hb.ok hA1)
    (P3OrdinaryRun.hoare_ex fun G1 => hoare_and' fun ⟨hk1, hf1⟩ => ?_)
  have vk1 : val G1 0x600 = rep (basisWord pt (n - 15)) := by
    rw [hk1 0x600 (List.contains_iff_mem.1 hb.out)]
    congr 1
    exact P3AirMaskRun.basis_run (n - 15) ρ1 pt fun i hi => by
      show pt.getD ((0x1000 + 32 * i - 0x1000) / 32) zero = _
      rw [show (0x1000 + 32 * i - 0x1000) / 32 = i by omega]
  have f1 : ∀ q, 96 ≤ q → (q < 0x580 ∨ 0x5a0 ≤ q) → (q < 0x5e0 ∨ 0x620 ≤ q) → G1 q = M0 q :=
    fun q q1 q2 q3 => hf1 q q1 fun a ha => by
      have := List.all_eq_true.1 hb.wr a ha
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      omega
  -- the field table
  have hX : ∀ i, i < 7 → val G1 (0x1000 + 32 * (i + 8)) = rep (pt.getD (8 + i) zero) := fun i hi => by
    rw [val_congr fun r r1 r2 => f1 r (by omega) (by omega) (by omega), hv (i + 8) (by omega), Nat.add_comm i 8]
  refine hoare_seq (P3AirMaskTable.expand_spec hR hE hfn hrank (3 * n + 5) (by omega) (by omega) pt
    (by omega) hX) (P3OrdinaryRun.hoare_ex fun G2 => hoare_and' fun ⟨ht2, hf2⟩ => ?_)
  have f21 : ∀ q, 96 ≤ q → (q < 0x400 ∨ 0x420 ≤ q) → (q < 0x500 ∨ 0x640 ≤ q) →
      (q < 0x1900 ∨ 0x1900 + 64 * P3AirMaskTable.cnt (3 * n + 5) 0 ≤ q) → G2 q = M0 q :=
    fun q q1 q2 q3 q4 => (hf2 q q1 ⟨q2, by omega, by omega⟩ q4).trans (f1 q q1 (by omega) (by omega))
  -- the saved claim, claim zero, the first packet
  let G3 := upd (upd (upd G2 0x5c0 (word (val G2 0x480))) 0x480 (word 0)) 0x420 (word (0x1900 + 96))
  refine hp hR (copy_run ctx.calldata G2 (by decide) (by decide))
    (hp hR (const_run ctx.calldata _ (by decide) (by decide))
      (hp hR (const_run ctx.calldata _ (by decide) (by decide)) ?_))
  have f32 : ∀ q, 96 ≤ q → (q < 0x420 ∨ 0x440 ≤ q) → (q < 0x480 ∨ 0x4a0 ≤ q) → (q < 0x5c0 ∨ 0x5e0 ≤ q) →
      G3 q = G2 q := fun q q1 q2 q3 q4 => by
    show upd (upd (upd G2 _ _) _ _) _ _ q = _
    rw [up_apart _ _ _ _ (by omega), up_apart _ _ _ _ (by omega), up_apart _ _ _ _ (by omega)]
  have s2 : val G2 0x480 = rep s0 := by
    rw [val_congr fun r r1 r2 => f21 r (by omega) (by omega) (by omega) (by omega), hs]
  have hfit : P3AirMaskLoop.Fit n (tab ((pt.drop 8).take 7)) u G3 := by
    refine ⟨fun f hf => ?_, fun j hj => ?_, hn2⟩
    · rw [val_congr fun r r1 r2 => f32 r (by omega) (by omega) (by omega) (by omega)]
      exact ht2 f (by omega)
    · rw [val_congr fun r r1 r2 => (f32 r (by omega) (by omega) (by omega) (by omega)).trans
        (f21 r (by omega) (by omega) (by omega) (by omega))]
      exact hu j hj
  have hp3 : val G3 0x420 = 0x1900 + 96 := val_word _ _ (by decide)
  have hs3 : val G3 0x480 = 0 := by
    show val (upd (upd (upd G2 _ _) _ _) _ _) _ = _
    rw [ap32 _ _ _ _ (by omega), val_word _ _ (by decide)]
  -- the rounds
  refine hoare_seq (P3AirMaskLoop.rounds_spec hR hE hfn hrank hfit hp3 hs3)
    (P3OrdinaryRun.hoare_ex fun G4 => hoare_and' fun ⟨hs4, hf4⟩ => ?_)
  have f43 : ∀ q, 96 ≤ q → P3AirMaskLoop.RoundOut q → G4 q = G3 q := hf4
  -- the last five stores
  let E := tab ((pt.drop 8).take 7)
  let ρ5 : Nat → F := fun q =>
    if q = 0x1900 then E 0 else if q = 0x1920 then E 1 else if q = 0x1940 then E 2 else
    if q = 0x4c0 then γ else if q = 0xd00 then u.getD 0 zero else if q = 0x4e0 then η else
    if q = 0x600 then basisWord pt (n - 15) else if q = 0x480 then P3AirMaskLoop.acc
      (P3MaskClosed.maskPacket E) u n else s0
  have r4 : ∀ q, 96 ≤ q → q + 32 ≤ 0x400 ∨ (0x4a0 ≤ q ∧ q + 32 ≤ 0x500) ∨ 0x580 ≤ q → val G4 q = val G3 q :=
    fun q q1 q2 => val_congr fun r r1 r2 => f43 r (by omega) ⟨by omega, by omega⟩
  have hok5 : closeLn.ok [0x1900, 0x1920, 0x1940, 0x4c0, 0xd00, 0x4e0, 0x600, 0x480, 0x5c0] = true := by decide
  have hA5 : Agree G4 ρ5 [0x1900, 0x1920, 0x1940, 0x4c0, 0xd00, 0x4e0, 0x600, 0x480, 0x5c0] := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [r4 _ (by omega) (by omega)]; exact (hfit.hE 0 (by omega)).trans rfl
    · rw [r4 _ (by omega) (by omega)]; exact (hfit.hE 1 (by omega)).trans rfl
    · rw [r4 _ (by omega) (by omega)]; exact (hfit.hE 2 (by omega)).trans rfl
    · rw [r4 _ (by omega) (by omega), val_congr fun r r1 r2 => (f32 r (by omega) (by omega) (by omega) (by omega)).trans
        (f21 r (by omega) (by omega) (by omega) (by omega)), hg]; rfl
    · rw [r4 _ (by omega) (by omega)]; exact (hfit.hu 0 (by omega)).trans rfl
    · rw [r4 _ (by omega) (by omega), val_congr fun r r1 r2 => (f32 r (by omega) (by omega) (by omega) (by omega)).trans
        (f21 r (by omega) (by omega) (by omega) (by omega)), he]; rfl
    · rw [r4 _ (by omega) (by omega), val_congr fun r r1 r2 => (f32 r (by omega) (by omega) (by omega) (by omega)).trans
        (hf2 r (by omega) ⟨by omega, by omega, by omega⟩ (by omega)), vk1]; rfl
    · rw [hs4]; rfl
    · rw [r4 _ (by omega) (by omega)]
      show val (upd (upd (upd G2 _ _) _ _) _ _) _ = _
      rw [ap32 _ _ _ _ (by omega), ap32 _ _ _ _ (by omega), val_word _ _ (by rw [s2]; exact rep_lt _), s2]; rfl
  refine hoare_weaken (fun _ h => h) (fun st ⟨G5, ht, ha5, hf5⟩ => ⟨G5, ht, ?_, ?_, ?_⟩) (fun _ h => h)
    (ln_spec hR hfn hrank closeLn _ (by decide) hok5 hA5)
  · rw [ha5 0x620 (by decide), (close_run ρ5).1]
    show rep (mul (basisWord pt (n - 15)) (add (mul η (P3AirMaskLoop.acc (P3MaskClosed.maskPacket E) u n))
      (mul (add (E 0) (mul γ (add (E 1) (mul γ (E 2))))) (mul (u.getD 0 zero) (add (u.getD 0 zero) one))))) = _
    rw [close_tail, ← hul, ← P3AirMaskLoop.blind_eq, ← headD_getD]
    rfl
  · rw [ha5 0x480 (by decide), (close_run ρ5).2]; rfl
  · intro q q1 q2 q3 q4
    rw [hf5 q q1 fun a ha => by
      simp only [P3AirCommon.closeLn, P3WideLine.Ln.writes, P3WideLine.Ln.writess, List.mem_cons,
        List.mem_append, List.not_mem_nil, or_false, P3AirCommon.a, P3AirCommon.b, P3AirCommon.mask,
        P3AirCommon.sigma] at ha
      omega]
    rw [f43 q q1 ⟨by omega, by omega⟩, f32 q q1 (by omega) (by omega) (by omega)]
    exact f21 q q1 (by omega) q3 q4

/-- **The S03 masks' word** is the masks' closed form with the gate field's monomial basis. -/
theorem s03_mask (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) (u pt : List F) (hul : u.length = 22) (hpl : pt.length = 22) {γ η s0 : F}
    {M0 : Nat → UInt8}
    (hv : ∀ i, i < 22 → val M0 (0x1000 + 32 * i) = rep (pt.getD i zero))
    (hu : ∀ j, j < 22 → val M0 (0xd00 + 32 * j) = rep (u.getD j zero))
    (hg : val M0 0x4c0 = rep γ) (he : val M0 0x4e0 = rep η) (hs : val M0 0x480 = rep s0) :
    EvmHoare fns ctx rank hidden (Line w M0 [])
      (fun st => ∃ G, Line w G [] st ∧
        val G 0x620 = rep (P3MaskClosed.maskClosed P3MaskBasis.gateBasis P3S03Program.maskAt 22 u γ η
          (pt.take 6) (pt.drop 6)) ∧
        val G 0x480 = rep s0 ∧ Kept 22 M0 G) R (P3AirCommon.maskWeight 22 71) := by
  rw [P3MaskBasis.maskClosed_s03 u pt hul hpl γ η]
  exact maskWeight_spec hR hE hfn hrank 22 (by decide) (by decide) basisOk_22 u pt hul hpl hv hu hg he hs

/-- **The ExitP masks' word** is the masks' closed form with the gate field's monomial basis. -/
theorem exit_mask (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) (u pt : List F) (hul : u.length = 20) (hpl : pt.length = 20) {γ η s0 : F}
    {M0 : Nat → UInt8}
    (hv : ∀ i, i < 20 → val M0 (0x1000 + 32 * i) = rep (pt.getD i zero))
    (hu : ∀ j, j < 20 → val M0 (0xd00 + 32 * j) = rep (u.getD j zero))
    (hg : val M0 0x4c0 = rep γ) (he : val M0 0x4e0 = rep η) (hs : val M0 0x480 = rep s0) :
    EvmHoare fns ctx rank hidden (Line w M0 [])
      (fun st => ∃ G, Line w G [] st ∧
        val G 0x620 = rep (P3MaskClosed.maskClosed P3MaskBasis.gateBasis P3ExitGraph.maskAt 20 u γ η
          (pt.take 6) (pt.drop 6)) ∧
        val G 0x480 = rep s0 ∧ Kept 20 M0 G) R (P3AirCommon.maskWeight 20 65) := by
  rw [P3MaskBasis.maskClosed_exit u pt hul hpl γ η]
  exact maskWeight_spec hR hE hfn hrank 20 (by decide) (by decide) basisOk_20 u pt hul hpl hv hu hg he hs

end Spec

#assert_std_axioms close_tail basisOk_22 basisOk_20 maskWeight_spec s03_mask exit_mask

end Dreggference.Evm.P3AirMaskWeight
