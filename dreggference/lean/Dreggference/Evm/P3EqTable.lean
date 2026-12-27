-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3WideEqs
import Dreggference.Evm.P3OrdinaryTables
import Dreggference.Evm.P3ExitExtra

/-!
# The equality table the round evaluators build

`eqs src dst n` writes, at `dst`, the `2^n` multilinear equality weights of the point whose `n`
coordinates sit at `src`: entry `e` is the product over coordinates `i` of `x_i` if bit `i` of
`e` is set and `1 + x_i` if not (`P3OrdinaryTape.tab`). Both round evaluators,
`P3NativeRegular` (S03) and `P3ExitRegular` (ExitP), build their lane, round and port tables with
it. It uses the scratch slots `0xc00`, `0xc20`, `0xc40` and one product per internal node.

`eqs_spec`: from memory holding the packed coordinates at `src`, `eqs src dst n` leaves entry `e`
of the table packed at `dst + 32 e` for every `e < 2^n`, and changes no byte from 96 on outside
the scratch slots and the table; or halts exceptionally.
-/

namespace Dreggference.Evm.P3EqTable
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.ViewCall (HaltOk rd upd)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken)
open Dreggference.Evm.P3WideTimes (word word_length scratch scratch_frame times_rep)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep rep_lt rep_add)
open Dreggference.Evm.P3OrdinaryTape (tab tab_snoc_lo tab_snoc_hi)
open Dsig.Piop CommRingOps LawfulCommRing
set_option autoImplicit false

variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

/-! ## Sequences of stages -/

theorem hoare_stages (P : Nat → Frame.State → Prop) (f : Nat → EvmStmt) :
    ∀ (k m : Nat), (∀ i, m ≤ i → i < m + k → EvmHoare fns ctx rank hidden (P i) (P (i + 1)) R (f i)) →
      EvmHoare fns ctx rank hidden (P m) (P (m + k)) R (EvmDsl.seqList ((List.range' m k).map f))
  | 0, m, _ => Tactics.hoare_skip fun _ h => h
  | 1, m, h => h m (Nat.le_refl _) (by omega)
  | k + 2, m, h => by
    show EvmHoare _ _ _ _ _ _ _ (.seq (f m) (EvmDsl.seqList ((List.range' (m + 1) (k + 1)).map f)))
    refine hoare_seq (h m (Nat.le_refl _) (by omega)) ?_
    rw [show m + (k + 2) = (m + 1) + (k + 1) by omega]
    exact hoare_stages P f (k + 1) (m + 1) fun i h1 h2 => h i (by omega) (by omega)

/-! ## One step of a stage -/

theorem load_run (cd : Bytes) (G : Nat → UInt8) :
    prun cd (EvmDsl.mstore (EvmDsl.pushNat 0xc20) (EvmDsl.eMload (EvmDsl.eMload (EvmDsl.pushNat 0xc00))))
      (G, []) = some (upd G 0xc20 (word (val G (val G 0xc00))), []) := rfl

theorem tail_run (cd : Bytes) (G : Nat → UInt8) (step : Nat) :
    prun cd (.seq (EvmDsl.mstore (EvmDsl.eMload (EvmDsl.pushNat 0xc00))
        (EvmDsl.eXor (EvmDsl.eMload (EvmDsl.pushNat 0xc20)) (EvmDsl.eMload (EvmDsl.pushNat 0xc40))))
      (.seq (EvmDsl.mstore (EvmDsl.eAdd (EvmDsl.eMload (EvmDsl.pushNat 0xc00)) (EvmDsl.pushNat step))
          (EvmDsl.eMload (EvmDsl.pushNat 0xc40)))
        (EvmDsl.mstore (EvmDsl.pushNat 0xc00) (EvmDsl.eAdd (EvmDsl.eMload (EvmDsl.pushNat 0xc00))
          (EvmDsl.pushNat 32))))) (G, []) =
      let G3 := upd G (val G 0xc00) (word (val G 0xc20 ^^^ val G 0xc40))
      let G4 := upd G3 ((val G3 0xc00 + step % 2 ^ 256) % 2 ^ 256) (word (val G3 0xc40))
      some (upd G4 0xc00 (word ((val G4 0xc00 + 32) % 2 ^ 256)), []) := by
  have px (F : Nat → UInt8) (x y : Nat) (st : List Nat) :
      pstep cd (.coreOp 0x18) (F, x :: y :: st) = some (F, (x ^^^ y) :: st) := rfl
  have pa (F : Nat → UInt8) (x y : Nat) (st : List Nat) :
      pstep cd (.coreOp 0x01) (F, x :: y :: st) = some (F, (x + y) % 2 ^ 256 :: st) := rfl
  simp only [EvmDsl.mstore, EvmDsl.eXor, EvmDsl.eAdd, EvmDsl.binOp, EvmDsl.seqList, EvmDsl.eMload,
    EvmDsl.unOp, prun, prun_pushNat, Option.bind_some, P3OrdinaryProg.pstep_mload,
    P3OrdinaryProg.pstep_mstore, px, pa]

theorem more_run (cd : Bytes) (G : Nat → UInt8) (N : Nat) :
    prun cd (EvmDsl.eLt (EvmDsl.eMload (EvmDsl.pushNat 0xc00)) (EvmDsl.pushNat N)) (G, []) =
      some (G, [if val G 0xc00 < N % 2 ^ 256 then 1 else 0]) := by
  simp only [EvmDsl.eLt, EvmDsl.binOp, EvmDsl.seqList, EvmDsl.eMload, EvmDsl.unOp, prun, prun_pushNat,
    Option.bind_some]
  rfl

theorem distrib (o x : F) : add o (mul o x) = mul o (add one x) := by
  rw [LawfulCommRing.left_distrib, LawfulCommRing.mul_one]

variable (src dst n : Nat) (pts : List F) (M : Nat → UInt8)

/-- Every byte from 96 on outside the scratch slots and the table is that of `M`. -/
def Kept (G : Nat → UInt8) : Prop :=
  ∀ k, 96 ≤ k → (k < 0xc00 ∨ 0xc60 ≤ k) → (k < dst ∨ dst + 32 * 2 ^ n ≤ k) → G k = M k

/-- Inside stage `i`, `e` entries split. -/
structure In (i : Nat) (G : Nat → UInt8) (e : Nat) : Prop where
  le : e ≤ 2 ^ i
  pos : val G 0xc00 = dst + 32 * e
  lo : ∀ a, a < e → val G (dst + 32 * a) = rep (tab (pts.take (i + 1)) a)
  todo : ∀ a, e ≤ a → a < 2 ^ i → val G (dst + 32 * a) = rep (tab (pts.take i) a)
  hi : ∀ a, a < e → val G (dst + 32 * (2 ^ i + a)) = rep (tab (pts.take (i + 1)) (2 ^ i + a))
  kept : Kept dst n M G

/-- Where the coordinates and the table may sit, and the coordinates in memory. -/
structure Fit : Prop where
  hlen : pts.length = n
  hdst : 0xc60 ≤ dst
  hroom : dst + 32 * 2 ^ n < 2 ^ 64
  hsrc : 96 ≤ src ∧ (src + 32 * n ≤ 0xc00 ∨ 0xc60 ≤ src) ∧ (src + 32 * n ≤ dst ∨ dst + 32 * 2 ^ n ≤ src) ∧
    src + 32 * n < 2 ^ 64
  hpts : ∀ i, i < n → val M (src + 32 * i) = rep (pts.getD i zero)

theorem take_succ {i : Nat} (hi : i < pts.length) :
    pts.take (i + 1) = pts.take i ++ [pts.getD i zero] := by
  rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

theorem pow_mono {i : Nat} (hi : i < n) : 2 ^ (i + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hi

/-- **One step of stage `i`.** -/
theorem step_spec (hR : HaltOk R) (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank)
    (hf : Fit src dst n pts M) {i : Nat} (hi : i < n) {G : Nat → UInt8} {e : Nat}
    (h : In dst n pts M i G e) (he : e < 2 ^ i) :
    EvmHoare fns ctx rank hidden (Line w G [])
      (fun s => ∃ G', Line w G' [] s ∧ In dst n pts M i G' (e + 1)) R
      (EvmDsl.seqList [
        EvmDsl.mstore (EvmDsl.pushNat 0xc20) (EvmDsl.eMload (EvmDsl.eMload (EvmDsl.pushNat 0xc00))),
        EvmDsl.mstore (EvmDsl.pushNat 0xc40) (P3Wide.times (EvmDsl.eMload (EvmDsl.pushNat 0xc20))
          (EvmDsl.eMload (EvmDsl.pushNat (src + 32 * i)))),
        EvmDsl.mstore (EvmDsl.eMload (EvmDsl.pushNat 0xc00))
          (EvmDsl.eXor (EvmDsl.eMload (EvmDsl.pushNat 0xc20)) (EvmDsl.eMload (EvmDsl.pushNat 0xc40))),
        EvmDsl.mstore (EvmDsl.eAdd (EvmDsl.eMload (EvmDsl.pushNat 0xc00)) (EvmDsl.pushNat (32 * 2 ^ i)))
          (EvmDsl.eMload (EvmDsl.pushNat 0xc40)),
        EvmDsl.mstore (EvmDsl.pushNat 0xc00) (EvmDsl.eAdd (EvmDsl.eMload (EvmDsl.pushNat 0xc00))
          (EvmDsl.pushNat 32))]) := by
  have hpow := pow_mono n hi
  have hroom := hf.hroom
  have hd := hf.hdst
  obtain ⟨hs1, hs2, hs3, hs4⟩ := hf.hsrc
  have hip : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := by rw [Nat.pow_succ]; omega
  -- the entry being split and the coordinate
  let old := tab (pts.take i) e
  let x := pts.getD i zero
  have vold : val G (dst + 32 * e) = rep old := h.todo e (Nat.le_refl _) he
  -- after the load
  let G1 := upd G 0xc20 (word (val G (val G 0xc00)))
  have g1 : val G1 0xc20 = rep old := by
    show val (upd G _ _) _ = _
    rw [val_word _ _ (val_lt _ _), h.pos, vold]
  have g1x : val G1 (src + 32 * i) = rep x := by
    show val (upd G _ _) _ = _
    rw [val_upd_apart _ _ (word_length _) (by omega),
      val_congr fun k h1 h2 => h.kept k (by omega) (by omega) (by omega), hf.hpts i hi]
  show EvmHoare _ _ _ _ _ _ _ (.seq _ (.seq (.seq (P3Wide.times _ _)
    (.seq (EvmDsl.pushNat 0xc40) (.prim (.coreOp 0x52)))) _))
  refine hoare_seq (prun_sound hR _ (load_run ctx.calldata G)) ?_
  have ha := prun_sound (fns := fns) (ctx := ctx) (rank := rank) (hidden := hidden) (w := w) hR
    (EvmDsl.eMload (EvmDsl.pushNat 0xc20)) (F := G1) (st := []) (σ := (G1, [rep old]))
    (by rw [show (rep old) = val G1 (0xc20 % 2 ^ 256) from g1.symm]; rfl)
  have hb := prun_sound (fns := fns) (ctx := ctx) (rank := rank) (hidden := hidden) (w := w) hR
    (EvmDsl.eMload (EvmDsl.pushNat (src + 32 * i))) (F := G1) (st := [rep old]) (σ := (G1, [rep x, rep old]))
    (by
      have hm : (src + 32 * i) % 2 ^ 256 = src + 32 * i := Nat.mod_eq_of_lt (by omega)
      simp only [EvmDsl.eMload, EvmDsl.unOp, prun, prun_pushNat, Option.bind_some,
        P3OrdinaryProg.pstep_mload, hm, g1x])
  let G2 := upd (scratch G1 (rep old) (rep x)) 0xc40 (word (rep (mul old x)))
  refine hoare_seq (hoare_seq (times_rep hR hfn hrank ha hb)
    (hoare_seq (prun_sound hR _ (prun_pushNat ctx.calldata 0xc40 _ _))
      (prun_sound hR (.prim (.coreOp 0x52)) (σ := (G2, [])) rfl))) ?_
  have keep2 (k : Nat) (hk : 96 ≤ k) (hk' : k < 0xc20 ∨ 0xc60 ≤ k) : G2 k = G k := by
    show upd _ _ _ k = _
    rw [upd_apart _ _ _ (by rw [word_length]; omega), scratch_frame _ _ _ _ hk]
    show upd G _ _ k = _
    exact upd_apart _ _ _ (by rw [word_length]; omega)
  have v2c00 : val G2 0xc00 = dst + 32 * e := by
    rw [val_congr fun k h1 h2 => keep2 k (by omega) (by omega), h.pos]
  have v2c20 : val G2 0xc20 = rep old := by
    show val (upd _ _ _) _ = _
    rw [val_upd_apart _ _ (word_length _) (by decide),
      val_congr fun k h1 h2 => scratch_frame _ _ _ _ (by omega), g1]
  have v2c40 : val G2 0xc40 = rep (mul old x) := val_word _ _ (rep_lt _)
  have v2 (a : Nat) (ha1 : 0xc60 ≤ a) : val G2 a = val G a :=
    val_congr fun k h1 h2 => keep2 k (by omega) (by omega)
  refine hoare_weaken (fun _ h => h) (fun t ht => ⟨_, ht, ?_⟩) (fun _ h => h)
    (prun_sound hR _ (tail_run ctx.calldata G2 (32 * 2 ^ i)))
  -- the three stores
  have p0 : dst + 32 * e < 2 ^ 256 := by omega
  rw [v2c00, v2c20, v2c40]
  have hstep : (32 * 2 ^ i) % 2 ^ 256 = 32 * 2 ^ i := Nat.mod_eq_of_lt (by omega)
  rw [hstep]
  let G3 := upd G2 (dst + 32 * e) (word (rep old ^^^ rep (mul old x)))
  have v3c00 : val G3 0xc00 = dst + 32 * e := by
    show val (upd _ _ _) _ = _; rw [val_upd_apart _ _ (word_length _) (by omega), v2c00]
  have v3c40 : val G3 0xc40 = rep (mul old x) := by
    show val (upd _ _ _) _ = _; rw [val_upd_apart _ _ (word_length _) (by omega), v2c40]
  rw [v3c00, v3c40, Nat.mod_eq_of_lt (show dst + 32 * e + 32 * 2 ^ i < 2 ^ 256 by omega)]
  let G4 := upd G3 (dst + 32 * e + 32 * 2 ^ i) (word (rep (mul old x)))
  have v4c00 : val G4 0xc00 = dst + 32 * e := by
    show val (upd _ _ _) _ = _; rw [val_upd_apart _ _ (word_length _) (by omega), v3c00]
  rw [v4c00, Nat.mod_eq_of_lt (show dst + 32 * e + 32 < 2 ^ 256 by omega)]
  have hlen : i < pts.length := by rw [hf.hlen]; exact hi
  have tlen : (pts.take i).length = i := by rw [List.length_take]; omega
  have lo_new : tab (pts.take (i + 1)) e = mul old (add one x) := by
    rw [take_succ pts hlen]; exact tab_snoc_lo _ _ (by rw [tlen]; exact he)
  have hi_new : tab (pts.take (i + 1)) (2 ^ i + e) = mul old x := by
    rw [take_succ pts hlen]
    have := tab_snoc_hi x (pts.take i) (i := e) (by rw [tlen]; exact he)
    rwa [tlen] at this
  -- reading the final memory
  have fin (a : Nat) (ha : a + 32 ≤ 0xc00 ∨ 0xc20 ≤ a) :
      val (upd G4 0xc00 (word (dst + 32 * e + 32))) a = val G4 a :=
    val_upd_apart _ _ (word_length _) (by omega)
  refine ⟨by omega, ?_, fun a ha => ?_, fun a ha1 ha2 => ?_, fun a ha => ?_, fun k hk hk' hk'' => ?_⟩
  · rw [val_word _ _ (by omega)]; omega
  · rw [fin _ (by omega)]
    by_cases ea : a = e
    · subst ea
      show val (upd G3 _ _) _ = _
      rw [val_upd_apart _ _ (word_length _) (by omega)]
      show val (upd G2 _ _) _ = _
      rw [val_word _ _ (Nat.xor_lt_two_pow (rep_lt _) (rep_lt _)), ← rep_add, distrib, lo_new]
    · show val (upd (upd G2 _ _) _ _) _ = _
      rw [val_upd_apart _ _ (word_length _) (by omega), val_upd_apart _ _ (word_length _) (by omega),
        v2 _ (by omega), h.lo a (by omega)]
  · rw [fin _ (by omega)]
    show val (upd (upd G2 _ _) _ _) _ = _
    rw [val_upd_apart _ _ (word_length _) (by omega), val_upd_apart _ _ (word_length _) (by omega),
      v2 _ (by omega), h.todo a (by omega) ha2]
  · rw [fin _ (by omega)]
    by_cases ea : a = e
    · subst ea
      show val (upd G3 _ _) _ = _
      rw [show dst + 32 * (2 ^ i + a) = dst + 32 * a + 32 * 2 ^ i by omega,
        val_word _ _ (rep_lt _), hi_new]
    · show val (upd (upd G2 _ _) _ _) _ = _
      rw [val_upd_apart _ _ (word_length _) (by omega), val_upd_apart _ _ (word_length _) (by omega),
        v2 _ (by omega), h.hi a (by omega)]
  · show upd (upd (upd G2 _ _) _ _) _ _ k = _
    rw [upd_apart _ _ _ (by rw [word_length]; omega), upd_apart _ _ _ (by rw [word_length]; omega),
      upd_apart _ _ _ (by rw [word_length]; omega), keep2 k hk (by omega)]
    exact h.kept k hk hk' hk''

/-- After stage `i`: the first `2^i` entries hold the table of the first `i` coordinates. -/
def Tab (i : Nat) (G : Nat → UInt8) : Prop :=
  ∀ e, e < 2 ^ i → val G (dst + 32 * e) = rep (tab (pts.take i) e)

/-- The initial store of one is the equality table of the empty prefix. -/
theorem table_seed :
    Tab dst pts 0 (upd M dst (word 1)) ∧ Kept dst n M (upd M dst (word 1)) := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have t0 : Tab dst pts 0 (upd M dst (word 1)) := by
    intro e he
    obtain rfl : e = 0 := by simpa using he
    rw [Nat.mul_zero, Nat.add_zero, val_word _ _ (by decide), List.take_zero]
    exact P3OrdinaryFront.rep_one.symm
  have k0 : Kept dst n M (upd M dst (word 1)) := fun k hk1 hk2 hk3 =>
    upd_apart _ _ _ (by rw [word_length]; omega)
  exact ⟨t0, k0⟩

/-- Resetting the cursor keeps the preceding stage's entries as the unsplit half. -/
theorem stage_entry (hd : 0xc60 ≤ dst) (bound : dst < 2 ^ 256) {i : Nat} {G : Nat → UInt8}
    (ht : Tab dst pts i G) (hk : Kept dst n M G) :
    In dst n pts M i (upd G 0xc00 (word dst)) 0 := by
  have h0 : In dst n pts M i (upd G 0xc00 (word dst)) 0 := by
    refine ⟨Nat.zero_le _, ?_, fun a ha => absurd ha (Nat.not_lt_zero _), fun a _ ha => ?_,
      fun a ha => absurd ha (Nat.not_lt_zero _), fun k hk1 hk2 hk3 => ?_⟩
    · rw [val_word _ _ (by omega)]; rfl
    · rw [val_upd_apart _ _ (word_length _) (by omega), ht a ha]
    · rw [upd_apart _ _ _ (by rw [word_length]; omega)]; exact hk k hk1 hk2 hk3
  exact h0

/-- **Stage `i`** doubles the table. -/
theorem stage_spec (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) (hf : Fit src dst n pts M) {i : Nat} (hi : i < n) :
    EvmHoare fns ctx rank hidden (fun s => ∃ G, Line w G [] s ∧ Tab dst pts i G ∧ Kept dst n M G)
      (fun s => ∃ G, Line w G [] s ∧ Tab dst pts (i + 1) G ∧ Kept dst n M G) R (stage src dst i) := by
  have hpow := pow_mono n hi
  have hroom := hf.hroom
  have hd := hf.hdst
  have hip : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [Nat.pow_succ]; omega
  refine P3OrdinaryRun.hoare_ex fun G => ?_
  intro s ⟨hs, ht, hk⟩
  refine (show EvmHoare fns ctx rank hidden (Line w G []) _ R
    (.seq (EvmDsl.mstore (EvmDsl.pushNat 0xc00) (EvmDsl.pushNat dst)) (.whileNz
      (EvmDsl.eLt (EvmDsl.eMload (EvmDsl.pushNat 0xc00)) (EvmDsl.pushNat (dst + 32 * 2 ^ i))) _)) from ?_) s hs
  have h0 := stage_entry dst n pts M hd (by omega) ht hk
  have hput := P3ExitExtra.put_hoare (fns := fns) (ctx := ctx) (rank := rank) (hidden := hidden) (w := w)
    hR 0xc00 dst (by decide) (by omega) (G := G)
  refine hoare_seq hput (hoare_weaken (P := fun s => ∃ G e, Line w G [] s ∧ In dst n pts M i G e)
    (fun t ht' => ⟨_, 0, ht', h0⟩) (fun _ h => h) (fun _ h => h) ?_)
  refine hoare_while hR hE
    (Ib := fun s => ∃ G e, Line w G [] s ∧ In dst n pts M i G e ∧ e < 2 ^ i)
    (fun s t ⟨G, e, hs, ha⟩ k e' => ⟨G, e, line_stable w G [] s t hs k e', ha⟩) ?_ ?_
  · refine P3OrdinaryRun.hoare_ex fun G => P3OrdinaryRun.hoare_ex fun e => ?_
    intro s ⟨hs, ha⟩
    have spec := prun_sound (fns := fns) (rank := rank) (hidden := hidden) (w := w) hR _
      (more_run ctx.calldata G (dst + 32 * 2 ^ i)) s hs
    revert spec
    cases evalStmt fns ctx rank (EvmDsl.eLt (EvmDsl.eMload (EvmDsl.pushNat 0xc00))
        (EvmDsl.pushNat (dst + 32 * 2 ^ i))) hidden s with
    | halt out => exact id
    | cont s' =>
      intro spec
      rw [ha.pos, Nat.mod_eq_of_lt (show dst + 32 * 2 ^ i < 2 ^ 256 by omega)] at spec
      refine P3OrdinaryRun.branch_of_line (fun hc t ht => ⟨G, e, ht, ha, ?_⟩)
        (fun hc t ht => ⟨G, ht, ?_, ha.kept⟩) spec
      · by_cases h' : dst + 32 * e < dst + 32 * 2 ^ i
        · omega
        · rw [ite_eq_right h'] at hc; exact absurd rfl hc
      · have he : 2 ^ i ≤ e := by
          by_cases h' : dst + 32 * e < dst + 32 * 2 ^ i
          · rw [ite_eq_left h'] at hc; exact absurd hc (by decide)
          · omega
        have := ha.le
        obtain rfl : e = 2 ^ i := by omega
        intro a hA
        by_cases hlo : a < 2 ^ i
        · exact ha.lo a hlo
        · have := ha.hi (a - 2 ^ i) (by omega)
          rwa [show 2 ^ i + (a - 2 ^ i) = a by omega] at this
  · refine P3OrdinaryRun.hoare_ex fun G => P3OrdinaryRun.hoare_ex fun e => ?_
    intro s ⟨hs, ha, he⟩
    exact hoare_weaken (fun _ h => h) (fun t ⟨G', ht, hg⟩ => ⟨G', e + 1, ht, hg⟩) (fun _ h => h)
      (step_spec src dst n pts M hR hfn hrank hf hi ha he) s hs

/-- **The equality table.** From memory `M` holding the `n` packed coordinates `pts` at `src`,
`eqs src dst n` leaves `rep (tab pts e)` at `dst + 32 e` for every `e < 2^n`, keeping every byte
from 96 on outside the scratch slots `0xc00` to `0xc60` and the table; or halts exceptionally. -/
theorem eqs_spec (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) (hf : Fit src dst n pts M) :
    EvmHoare fns ctx rank hidden (Line w M [])
      (fun s => ∃ G, Line w G [] s ∧ (∀ e, e < 2 ^ n → val G (dst + 32 * e) = rep (tab pts e)) ∧
        Kept dst n M G) R (eqs src dst n) := by
  have hroom := hf.hroom
  have hd := hf.hdst
  obtain ⟨t0, k0⟩ := table_seed dst n pts M
  show EvmHoare _ _ _ _ _ _ _ (.seq (EvmDsl.mstore (EvmDsl.pushNat dst) (EvmDsl.pushNat 1))
    (EvmDsl.seqList ((List.range n).map (stage src dst))))
  refine hoare_seq (P3ExitExtra.put_hoare hR dst 1 (by omega) (by decide))
    (hoare_weaken (P := fun s => ∃ G, Line w G [] s ∧ Tab dst pts 0 G ∧ Kept dst n M G)
      (Q := fun s => ∃ G, Line w G [] s ∧ Tab dst pts n G ∧ Kept dst n M G)
      (fun t ht => ⟨_, ht, t0, k0⟩) (fun t ⟨G, ht, hg, hk⟩ => ⟨G, ht, ?_, hk⟩) (fun _ h => h) ?_)
  · intro e he
    have := hg e he
    rwa [List.take_of_length_le (by rw [hf.hlen])] at this
  · rw [List.range_eq_range']
    have := hoare_stages (fns := fns) (ctx := ctx) (rank := rank) (hidden := hidden) (R := R)
      (fun i s => ∃ G, Line w G [] s ∧ Tab dst pts i G ∧ Kept dst n M G) (stage src dst) n 0
      (fun i _ h2 => stage_spec src dst n pts M hR hE hfn hrank hf (by omega))
    rwa [Nat.zero_add] at this

#assert_std_axioms table_seed stage_entry eqs_spec

end Dreggference.Evm.P3EqTable
