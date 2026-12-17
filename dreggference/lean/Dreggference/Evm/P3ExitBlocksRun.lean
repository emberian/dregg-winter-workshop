-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3ExitRoundsLoop
import Dreggference.Evm.P3RegularS03Run

/-!
# What ExitP's two round blocks leave

`P3ExitRegular.blockRounds true` (the 16 path ports) and `blockRounds false` (the four
auxiliary ports) each weigh their ports, build the round weights of their round coordinates
(`eqs`), run the round loop (`P3ExitRoundsLoop.loop_spec`) and close with the terminal successor.
From memory holding the gate point `u` at `0x400` and the table point `v` at `0x680`:

* `core_spec`: the equality tables and the loop of a block;
* `wide_spec`, `narrow_spec`: each block's additions to the same-round sum at `0xa00` and the
  successor sum at `0xa20`, the per-round weights at `0x3400`; for the path block the dummy ports'
  two round sums at registers 115 and 116 of the kernel's bank and their round weights (rows 3 to
  26 of the path ports' round table) at `0x3840`, and for the auxiliary block the active-port
  weight at `0x3820`.
-/

namespace Dreggference.Evm.P3ExitBlocksRun
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.ViewCall (HaltOk rd upd)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken)
open Dreggference.Evm.P3WideTimes (word word_length)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep rep_lt)
open Dreggference.Evm.P3WideLine (Fx Ln Good)
open Dreggference.Evm.P3RegularS03Run
open Dreggference.Evm.P3ExitRoundsLoop (LFit LIn newW loop_spec blockRounds_eq)
open Dreggference.Evm.P3OrdinaryTape (tab total)
open Dsig.Piop CommRingOps
set_option autoImplicit false

section Vals
variable (u v : List F) (g : F)

/-- The points where `readPoints` leaves them for ExitP. -/
structure EPts (G : Nat → UInt8) : Prop where
  u : Words G 0x400 20 fun i => u.getD i zero
  v : Words G 0x680 20 fun i => v.getD i zero
  gam : val G 0x900 = rep g
  g2 : val G 0x920 = rep (mul g g)

/-- The round weights of a block whose round coordinates start at `start`. -/
def rw (start : Nat) : Nat → F := tab ((u.drop start).take 5)

variable {u v g}

theorem EPts.keep {G G' : Nat → UInt8} {out : Nat → Prop} (h : EPts u v g G) (hk : Keeps G G' out)
    (ho : ∀ a, 0x400 ≤ a → a + 32 ≤ 0x940 → out a) : EPts u v g G' :=
  ⟨h.u.keep hk (by decide) fun e he => ho _ (by omega) (by omega),
    h.v.keep hk (by decide) fun e he => ho _ (by omega) (by omega),
    one_keep h.gam hk (by decide) (ho _ (by decide) (by decide)),
    one_keep h.g2 hk (by decide) (ho _ (by decide) (by decide))⟩

end Vals

/-- What a block's tables and loop leave. -/
def CorePost (wide : Bool) (u v : List F) (W : Nat → F) (A : F) (M G : Nat → UInt8) : Prop :=
  val G 0xc60 = rep (total ((List.range 24).map fun r =>
      mul (rw u (if wide then 15 else 13) r) (rw v (if wide then 15 else 13) r))) ∧
    val G 0xc80 = rep (total ((List.range 24).map fun r =>
      mul (rw u (if wide then 15 else 13) r) (rw v (if wide then 15 else 13) (r + 1)))) ∧
    Words G 0x3400 24 (newW wide (rw u (if wide then 15 else 13)) W A) ∧
    Words G 0x2c00 32 (rw u (if wide then 15 else 13)) ∧ Words G 0x3000 32 (rw v (if wide then 15 else 13)) ∧
    Keeps M G fun a => (a + 32 ≤ 0xc00 ∨ 0xca0 ≤ a) ∧ (a + 32 ≤ 0x2c00 ∨ 0x3700 ≤ a)

section Core
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}
variable (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank)
include hR hE hfn hrank

/-- **A block's tables and loop.** From memory holding the points (and for the auxiliary block
the old per-round weights `W` and the active-port weight `A`), the two equality tables, the
pointer set-up and the loop leave the two round sums at `0xc60` and `0xc80` and the new per-round
weights, keeping every word outside the slots and the tables at `0x2c00 ..< 0x3700`. -/
theorem core_spec (wide : Bool) {u v : List F} {g : F} (hu : u.length = 20) (hv : v.length = 20)
    {W : Nat → F} {A : F} {M : Nat → UInt8} (hP : EPts u v g M)
    (hW : wide = false → Words M 0x3400 24 W ∧ val M 0x3820 = rep A) {Q : Frame.State → Prop} {K : EvmStmt}
    (hK : EvmHoare fns ctx rank hidden (fun s => ∃ G, Line w G [] s ∧ CorePost wide u v W A M G) Q R K) :
    EvmHoare fns ctx rank hidden (Line w M []) Q R
      (EvmDsl.seqList [
        P3EqTable.eqs (0x400 + 32 * (if wide then 15 else 13)) 0x2c00 5,
        P3EqTable.eqs (0x400 + 32 * 20 + 32 * (if wide then 15 else 13)) 0x3000 5,
        EvmDsl.mstore (EvmDsl.pushNat (0xc00 + 32 * 0)) (EvmDsl.pushNat 0x2c00),
        EvmDsl.mstore (EvmDsl.pushNat (0xc00 + 32 * 1)) (EvmDsl.pushNat 0x3000),
        EvmDsl.mstore (EvmDsl.pushNat (0xc00 + 32 * 2)) (EvmDsl.pushNat 0x3400),
        (P3WideLine.Ln.put (0xc00 + 32 * 3) .zero).stmt, (P3WideLine.Ln.put (0xc00 + 32 * 4) .zero).stmt,
        EvmDsl.whileDo (EvmDsl.eLt (EvmDsl.eMload (EvmDsl.pushNat (0xc00 + 32 * 0)))
          (EvmDsl.pushNat (0x2c00 + 32 * 24))) (P3ExitRoundsLoop.body wide), K]) := by
  unfold CorePost at hK
  generalize hs : (if wide then 15 else 13) = st at hK
  have hst : st + 5 ≤ 20 := by cases wide <;> simp at hs <;> omega
  have l5 : ∀ (l : List F), l.length = 20 → ((l.drop st).take 5).length = 5 := fun l hl => by simp [hl]; omega
  show EvmHoare _ _ _ _ _ _ _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ _))))))))
  refine hoare_seq (eqs_at hR hE hfn hrank (src := 0x400 + 32 * st) (dst := 0x2c00) (n := 5)
    (pts := (u.drop st).take 5) (l5 u hu) (by decide) (by decide) (by omega) (by omega) (by omega)
    (src_words hP.u st 5 (by omega) _ fun i hi => getD_td u st 5 i hi)) (hoare_lift fun G1 ⟨tu1, k1⟩ => ?_)
  have p1 := hP.keep k1 fun a h1 h2 => ⟨.inl (by omega), .inl (by omega)⟩
  refine hoare_seq (eqs_at hR hE hfn hrank (src := 0x400 + 32 * 20 + 32 * st) (dst := 0x3000) (n := 5)
    (pts := (v.drop st).take 5) (l5 v hv) (by decide) (by decide) (by omega) (by omega) (by omega)
    (fun i hi => by
      rw [show 0x400 + 32 * 20 + 32 * st + 32 * i = 0x680 + 32 * (st + i) by omega, getD_td v st 5 i hi]
      exact p1.v _ (by omega))) (hoare_lift fun G2 ⟨tv2, k2⟩ => ?_)
  have tu2 := tu1.keep k2 (by decide) fun e he => ⟨.inr (by omega), .inl (by omega)⟩
  have hW2 : wide = false → Words G2 0x3400 24 W ∧ val G2 0x3820 = rep A := fun hw => by
    obtain ⟨h1, h2⟩ := hW hw
    have kk : Keeps M G2 fun a => (a + 32 ≤ 0xc00 ∨ 0xc60 ≤ a) ∧ (a + 32 ≤ 0x2c00 ∨ 0x3400 ≤ a) := fun a ha ho =>
      (k2 a ha ⟨ho.1, by omega⟩).trans (k1 a ha ⟨ho.1, by omega⟩)
    exact ⟨h1.keep kk (by decide) fun e he => ⟨.inr (by omega), .inr (by omega)⟩,
      one_keep h2 kk (by decide) ⟨.inr (by decide), .inr (by decide)⟩⟩
  -- the pointers and the two sums
  let G3 := upd (upd (upd (upd (upd G2 0xc00 (word 0x2c00)) 0xc20 (word 0x3000)) 0xc40 (word 0x3400))
    0xc60 (word 0)) 0xc80 (word 0)
  refine hoare_seq (P3ExitExtra.put_hoare hR _ _ (by decide) (by decide))
    (hoare_seq (P3ExitExtra.put_hoare hR _ _ (by decide) (by decide))
      (hoare_seq (P3ExitExtra.put_hoare hR _ _ (by decide) (by decide))
        (hoare_seq (P3ExitExtra.put_hoare hR (0xc00 + 32 * 3) 0 (by decide) (by decide))
          (hoare_seq (P3ExitExtra.put_hoare hR (0xc00 + 32 * 4) 0 (by decide) (by decide)) ?_))))
  have k3 : ∀ q, 96 ≤ q → (q < 0xc00 ∨ 0xca0 ≤ q) → G3 q = G2 q := fun q h1 h2 => by
    show upd _ _ _ q = _
    rw [P3OrdinaryNibble.up_apart _ _ _ _ (by omega), P3OrdinaryNibble.up_apart _ _ _ _ (by omega),
      P3OrdinaryNibble.up_apart _ _ _ _ (by omega), P3OrdinaryNibble.up_apart _ _ _ _ (by omega),
      P3OrdinaryNibble.up_apart _ _ _ _ (by omega)]
  have k3v : ∀ a, 96 ≤ a → (a + 32 ≤ 0xc00 ∨ 0xca0 ≤ a) → val G3 a = val G2 a := fun a h1 h2 =>
    val_congr fun q q1 q2 => k3 q (by omega) (by omega)
  have hf : LFit wide (rw u st) (rw v st) W A G3 := by
    refine ⟨fun r hr => (k3v _ (by omega) (.inr (by omega))).trans (tu2 r (by simpa using hr)),
      fun r hr => (k3v _ (by omega) (.inr (by omega))).trans (tv2 r (by simpa using hr)),
      fun hw r hr => (k3v _ (by omega) (.inr (by omega))).trans ((hW2 hw).1 r hr),
      fun hw => (k3v _ (by omega) (.inr (by decide))).trans (hW2 hw).2⟩
  have h0 : LIn wide (rw u st) (rw v st) W A G3 G3 0 := by
    refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, fun r hr => absurd hr (by omega), fun _ _ _ _ => rfl⟩
    · show val (upd _ _ _) _ = _
      rw [P3OrdinaryFront.ap32 _ _ _ _ (by decide), P3OrdinaryFront.ap32 _ _ _ _ (by decide),
        P3OrdinaryFront.ap32 _ _ _ _ (by decide), P3OrdinaryFront.ap32 _ _ _ _ (by decide), val_word _ _ (by decide)]
    · show val (upd _ _ _) _ = _
      rw [P3OrdinaryFront.ap32 _ _ _ _ (by decide), P3OrdinaryFront.ap32 _ _ _ _ (by decide),
        P3OrdinaryFront.ap32 _ _ _ _ (by decide), val_word _ _ (by decide)]
    · show val (upd _ _ _) _ = _
      rw [P3OrdinaryFront.ap32 _ _ _ _ (by decide), P3OrdinaryFront.ap32 _ _ _ _ (by decide), val_word _ _ (by decide)]
    · show val (upd _ _ _) _ = _
      rw [P3OrdinaryFront.ap32 _ _ _ _ (by decide), val_word _ _ (by decide)]
      exact P3OrdinaryFront.rep_zero.symm
    · show val (upd _ _ _) _ = _
      rw [val_word _ _ (by decide)]
      exact P3OrdinaryFront.rep_zero.symm
  refine hoare_seq (hoare_weaken (fun _ h => h) (fun t ⟨G, ht, hl⟩ => ⟨G, ht, hl.s3, hl.s4, fun r hr => hl.done r hr,
    ?_, ?_, ?_⟩) (fun _ h => h) (loop_spec hR hE hfn hrank hf h0)) hK
  · exact fun e he => (val_congr fun q q1 q2 => (hl.kept q (by omega) (.inr (by omega)) (.inl (by omega))).trans
      (k3 q (by omega) (.inr (by omega)))).trans (tu2 e he)
  · exact fun e he => (val_congr fun q q1 q2 => (hl.kept q (by omega) (.inr (by omega)) (.inl (by omega))).trans
      (k3 q (by omega) (.inr (by omega)))).trans (tv2 e he)
  · intro a h96 ho
    have e3 : val G a = val G3 a := val_congr fun q q1 q2 => hl.kept q (by omega) (by omega) (by omega)
    exact e3.trans ((k3v a h96 ho.1).trans ((k2 a h96 ⟨by omega, by omega⟩).trans (k1 a h96 ⟨by omega, by omega⟩)))

end Core

#assert_std_axioms core_spec

/-! ## The two blocks -/

section Blocks
open Dreggference.Evm.P3PolyNorm (Px toPx lsub ln_px)
variable (u v : List F)

/-- Port bit `i`'s agreement `1 + u_{11+i} + v_{11+i}`. -/
def mB (i : Nat) : F := add one (add (u.getD (11 + i) zero) (v.getD (11 + i) zero))
/-- The path ports' weight. -/
def portsW : F := mul (mul (mB u v 0) (mB u v 1)) (mul (mB u v 2) (mB u v 3))
/-- The two high cell coordinates of a point, both one in the auxiliary block. -/
def hi2 (x : List F) : F := mul (x.getD 18 zero) (x.getD 19 zero)
/-- The auxiliary ports' weight. -/
def portsN : F := mul (mul (mB u v 0) (mB u v 1)) (mul (hi2 u) (hi2 v))
/-- The same-round sum of a block. -/
def sameR (st : Nat) : F := total ((List.range 24).map fun r => mul (rw u st r) (rw v st r))
/-- The successor sum of a block whose last round leads to row `t`. -/
def nextR (st t : Nat) : F :=
  add (total ((List.range 24).map fun r => mul (rw u st r) (rw v st (r + 1))))
    (mul (rw u st 23) (add (rw v st 24) (rw v st t)))
/-- The auxiliary ports' extra successor: ports 2 and 3 end their first twelve rounds at row 30. -/
def extraN : F :=
  mul (mul (mul (mul (hi2 u) (u.getD 12 zero)) (mul (hi2 v) (v.getD 12 zero)))
      (add one (add (u.getD 11 zero) (v.getD 11 zero))))
    (mul (rw u 13 11) (add (rw v 13 12) (rw v 13 30)))

/-- The dummy ports' same-round sum as the path block saves it: rows 3 to 26 of the path ports'
round coordinates are the path block's rows 0 to 23 with rows 0 to 2 and 24 to 26 added. -/
def dummySame : F := add (sameR u v 15)
  (total (P3ExitRegular.dummyRows.map fun r => mul (rw u 15 r) (rw v 15 r)))

/-- The dummy ports' successor sum as the path block saves it. -/
def dummyNext : F := add (total ((List.range 24).map fun r => mul (rw u 15 r) (rw v 15 (r + 1))))
  (total (P3ExitRegular.dummyRows.map fun r => mul (rw u 15 r) (rw v 15 (r + 1))))

def ptA (i : Nat) : Nat := 0x400 + 32 * i
def ptB (i : Nat) : Nat := 0x680 + 32 * i
def mPx (i : Nat) : Px := .a .o (.a (.v (ptA (11 + i))) (.v (ptB (11 + i))))
def lowPx : Px := .m (mPx 0) (mPx 1)
def hiPx (pt : Nat → Nat) : Px := .m (.v (pt 18)) (.v (pt 19))

def SP : List Nat := (List.range 20).map (fun e => 0x400 + 32 * e) ++ (List.range 20).map (fun e => 0x680 + 32 * e)
def SW : List Nat := [0xc60] ++ [0xc80] ++ (List.range 32).map (fun e => 0x2c00 + 32 * e) ++
  (List.range 32).map (fun e => 0x3000 + 32 * e) ++ [0xa00] ++ [0xa20] ++ [0x3800]
def SN : List Nat := SW ++ [0x3820] ++ SP

theorem goodP : ∀ a ∈ SP, Good a = true := by decide +kernel
theorem goodW : ∀ a ∈ SW, Good a = true := by decide +kernel
theorem goodN : ∀ a ∈ SN, Good a = true := by decide +kernel

theorem okPW : (P3ExitRegular.portWeights true).ok SP = true := by decide +kernel
theorem okPN : (P3ExitRegular.portWeights false).ok SP = true := by decide +kernel
theorem okCW : (P3ExitRegular.blockClose true).ok SW = true := by decide +kernel
theorem okCN : (P3ExitRegular.blockClose false).ok SN = true := by decide +kernel

theorem outPW : 0x3800 ∈ (P3ExitRegular.portWeights true).out SP := by decide +kernel
theorem outPN : 0x3800 ∈ (P3ExitRegular.portWeights false).out SP ∧ 0x3820 ∈ (P3ExitRegular.portWeights false).out SP := by
  decide +kernel
theorem outCW : 0xa00 ∈ (P3ExitRegular.blockClose true).out SW ∧ 0xa20 ∈ (P3ExitRegular.blockClose true).out SW ∧
    0x4e60 ∈ (P3ExitRegular.blockClose true).out SW ∧ 0x4e80 ∈ (P3ExitRegular.blockClose true).out SW ∧
    ∀ k : Fin 24, 0x3840 + 32 * k.val ∈ (P3ExitRegular.blockClose true).out SW := by
  decide +kernel
theorem outCN : 0xa00 ∈ (P3ExitRegular.blockClose false).out SN ∧ 0xa20 ∈ (P3ExitRegular.blockClose false).out SN := by
  decide +kernel

theorem writesPW : ∀ b ∈ (P3ExitRegular.portWeights true).writes, b = 0x3800 ∨ b = 0x3820 := by decide +kernel
theorem writesPN : ∀ b ∈ (P3ExitRegular.portWeights false).writes,
    b = 0xca0 ∨ b = 0xcc0 ∨ b = 0x3800 ∨ b = 0x3820 := by decide +kernel
theorem writesCW : ∀ b ∈ (P3ExitRegular.blockClose true).writes,
    b = 0xc80 ∨ b = 0xa00 ∨ b = 0xa20 ∨ b = 0x4e60 ∨ b = 0x4e80 ∨ (0x3840 ≤ b ∧ b + 32 ≤ 0x3b40) := by
  decide +kernel
theorem writesCN : ∀ b ∈ (P3ExitRegular.blockClose false).writes,
    b = 0xc80 ∨ b = 0xca0 ∨ b = 0xcc0 ∨ b = 0xa00 ∨ b = 0xa20 := by decide +kernel

theorem pw_nf : (toPx (lsub (P3ExitRegular.portWeights true) .ld 0x3800)).nf = (Px.m lowPx (.m (mPx 2) (mPx 3))).nf := by
  decide +kernel
theorem pn_nf : (toPx (lsub (P3ExitRegular.portWeights false) .ld 0x3800)).nf =
      (Px.m lowPx (.m (hiPx ptA) (hiPx ptB))).nf ∧
    (toPx (lsub (P3ExitRegular.portWeights false) .ld 0x3820)).nf = (hiPx ptA).nf := by
  decide +kernel
theorem cw_nf : (toPx (lsub (P3ExitRegular.blockClose true) .ld 0xa00)).nf =
      (Px.a (.v 0xa00) (.m (.v 0xc60) (.v 0x3800))).nf ∧
    (toPx (lsub (P3ExitRegular.blockClose true) .ld 0xa20)).nf =
      (Px.a (.v 0xa20) (.m (.a (.v 0xc80) (.m (.v (0x2c00 + 32 * 23)) (.a (.v (0x3000 + 32 * 24))
        (.v (0x3000 + 32 * 30))))) (.v 0x3800))).nf := by
  decide +kernel
/-- The dummy ports' round sums and round weights the path block saves. -/
def uA (r : Nat) : Nat := 0x2c00 + 32 * r
def vA (r : Nat) : Nat := 0x3000 + 32 * r
theorem cw_dummy : (toPx (lsub (P3ExitRegular.blockClose true) .ld 0x4e60)).nf =
      (Px.a (.v 0xc60) (Px.sum (P3ExitRegular.dummyRows.map fun r => .m (.v (uA r)) (.v (vA r))))).nf ∧
    (toPx (lsub (P3ExitRegular.blockClose true) .ld 0x4e80)).nf =
      (Px.a (.v 0xc80) (Px.sum (P3ExitRegular.dummyRows.map fun r => .m (.v (uA r)) (.v (vA (r + 1)))))).nf ∧
    ∀ k : Fin 24, (toPx (lsub (P3ExitRegular.blockClose true) .ld (0x3840 + 32 * k.val))).nf =
      (Px.v (uA (k.val + 3))).nf := by
  decide +kernel
/-- The auxiliary block's successor sum after its terminal row. -/
def t4N : Px := .a (.v 0xc80) (.m (.v (0x2c00 + 32 * 23)) (.a (.v (0x3000 + 32 * 24)) (.v (0x3000 + 32 * 31))))
def extraPx : Px :=
  .m (.m (.m (.m (.v 0x3820) (.v (ptA 12))) (.m (hiPx ptB) (.v (ptB 12)))) (.a .o (.a (.v (ptA 11)) (.v (ptB 11)))))
    (.m (.v (0x2c00 + 32 * 11)) (.a (.v (0x3000 + 32 * 12)) (.v (0x3000 + 32 * 30))))
theorem cn_nf : (toPx (lsub (P3ExitRegular.blockClose false) .ld 0xa00)).nf =
      (Px.a (.v 0xa00) (.m (.v 0xc60) (.v 0x3800))).nf ∧
    (toPx (lsub (P3ExitRegular.blockClose false) .ld 0xa20)).nf =
      (Px.a (.a (.v 0xa20) extraPx) (.m t4N (.v 0x3800))).nf := by
  decide +kernel

#assert_std_axioms pw_nf pn_nf cw_nf cw_dummy cn_nf

end Blocks

/-! ## The blocks on the EVM -/

section Run
open Dreggference.Evm.P3PolyNorm (Px toPx lsub ln_px)
variable {u v : List F} {g : F}

theorem mPx_val {G : Nat → UInt8} (hP : EPts u v g G) (i : Nat) (hi : 11 + i < 20) :
    (mPx i).eval (vals G) = mB u v i := by
  show add one (add (vals G (0x400 + 32 * (11 + i))) (vals G (0x680 + 32 * (11 + i)))) = _
  rw [vals_words hP.u hi, vals_words hP.v hi]
  rfl

theorem hiA_val {G : Nat → UInt8} (hP : EPts u v g G) : (hiPx ptA).eval (vals G) = hi2 u := by
  show mul (vals G (0x400 + 32 * 18)) (vals G (0x400 + 32 * 19)) = _
  rw [vals_words hP.u (by decide), vals_words hP.u (by decide)]
  rfl

theorem hiB_val {G : Nat → UInt8} (hP : EPts u v g G) : (hiPx ptB).eval (vals G) = hi2 v := by
  show mul (vals G (0x680 + 32 * 18)) (vals G (0x680 + 32 * 19)) = _
  rw [vals_words hP.v (by decide), vals_words hP.v (by decide)]
  rfl

variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}
variable (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank)
include hR hE hfn hrank

/-- The words the auxiliary block keeps. -/
def BlockOut (a : Nat) : Prop :=
  a + 32 ≤ 0xa00 ∨ (0xa40 ≤ a ∧ a + 32 ≤ 0xc00) ∨ (0xce0 ≤ a ∧ a + 32 ≤ 0x2c00) ∨
    (0x3700 ≤ a ∧ a + 32 ≤ 0x3800) ∨ 0x3840 ≤ a

/-- The words the path block keeps: also not the dummy ports' sums and round weights. -/
def WideOut (a : Nat) : Prop :=
  a + 32 ≤ 0xa00 ∨ (0xa40 ≤ a ∧ a + 32 ≤ 0xc00) ∨ (0xce0 ≤ a ∧ a + 32 ≤ 0x2c00) ∨
    (0x3700 ≤ a ∧ a + 32 ≤ 0x3800) ∨ (0x3b40 ≤ a ∧ a + 32 ≤ 0x4e60) ∨ 0x4ea0 ≤ a

/-- **The path block** adds its same-round and successor sums, weighted by the path ports, leaves
its round weights as the per-round weights, and saves the dummy ports' two round sums at
registers 115 and 116 and their round weights at `0x3840`. -/
theorem wide_spec (hu : u.length = 20) (hv : v.length = 20) {M : Nat → UInt8} (hP : EPts u v g M) {s0 n0 : F}
    (hs0 : val M 0xa00 = rep s0) (hn0 : val M 0xa20 = rep n0) :
    EvmHoare fns ctx rank hidden (Line w M [])
      (fun s => ∃ G, Line w G [] s ∧ EPts u v g G ∧
        val G 0xa00 = rep (add s0 (mul (sameR u v 15) (portsW u v))) ∧
        val G 0xa20 = rep (add n0 (mul (nextR u v 15 30) (portsW u v))) ∧
        Words G 0x3400 24 (rw u 15) ∧
        val G (0x4000 + 32 * 115) = rep (dummySame u v) ∧ val G (0x4000 + 32 * 116) = rep (dummyNext u v) ∧
        Words G 0x3840 24 (fun k => rw u 15 (k + 3)) ∧ Keeps M G WideOut) R
      (P3ExitRegular.blockRounds true) := by
  rw [blockRounds_eq]
  show EvmHoare _ _ _ _ _ _ _ (.seq _ _)
  refine hoare_seq (ln_at hR hfn hrank (P3ExitRegular.portWeights true) SP goodP okPW
    (ex_app (ex_words hP.u) (ex_words hP.v))) (hoare_lift fun G1 ⟨o1, k1⟩ => ?_)
  have w1 : ∀ a, (a + 32 ≤ 0x3800 ∨ 0x3840 ≤ a) → ∀ b ∈ (P3ExitRegular.portWeights true).writes,
      a + 32 ≤ b ∨ b + 32 ≤ a := fun a ha b hb => by have := writesPW b hb; omega
  have p1 := hP.keep k1 fun a h1 h2 => w1 a (.inl (by omega))
  have pw1 : val G1 0x3800 = rep (portsW u v) := by
    rw [o1 _ outPW, ln_px _ _ _ _ pw_nf]
    show rep (mul (mul ((mPx 0).eval (vals M)) ((mPx 1).eval (vals M))) (mul ((mPx 2).eval (vals M))
      ((mPx 3).eval (vals M)))) = _
    rw [mPx_val hP 0 (by decide), mPx_val hP 1 (by decide), mPx_val hP 2 (by decide), mPx_val hP 3 (by decide)]
    rfl
  have s1 := one_keep hs0 k1 (by decide) (w1 _ (.inl (by decide)))
  have n1 := one_keep hn0 k1 (by decide) (w1 _ (.inl (by decide)))
  refine core_spec hR hE hfn hrank true hu hv (W := fun _ => zero) (A := zero) p1 (fun h => absurd h (by decide))
    (hoare_lift fun G2 ⟨c3, c4, wt2, tu2, tv2, k2⟩ => ?_)
  have k2' : ∀ a, 96 ≤ a → BlockOut a → val G2 a = val G1 a := fun a h96 ho => k2 a h96 (by unfold BlockOut at ho; omega)
  have p2 := p1.keep k2 fun a h1 h2 => ⟨.inl (by omega), .inl (by omega)⟩
  have s2 := one_keep s1 k2 (by decide) ⟨.inl (by decide), .inl (by decide)⟩
  have n2 := one_keep n1 k2 (by decide) ⟨.inl (by decide), .inl (by decide)⟩
  have pw2 := one_keep pw1 k2 (by decide) ⟨.inr (by decide), .inr (by decide)⟩
  have w3 : ∀ a, ((a + 32 ≤ 0xa00 ∨ (0xa40 ≤ a ∧ a + 32 ≤ 0xc80) ∨ 0xca0 ≤ a) ∧
      (a + 32 ≤ 0x3840 ∨ 0x3b40 ≤ a) ∧ (a + 32 ≤ 0x4e60 ∨ 0x4ea0 ≤ a)) →
      ∀ b ∈ (P3ExitRegular.blockClose true).writes, a + 32 ≤ b ∨ b + 32 ≤ a := fun a ha b hb => by
    have := writesCW b hb; omega
  have vU : ∀ r, r < 32 → vals G2 (uA r) = rw u 15 r := fun r hr => vals_words tu2 hr
  have vV : ∀ r, r < 32 → vals G2 (vA r) = rw v 15 r := fun r hr => vals_words tv2 hr
  refine hoare_weaken (fun _ h => h) (fun t ⟨G3, ht, o3, k3⟩ => ⟨G3, ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    (fun _ h => h)
    (ln_at hR hfn hrank (P3ExitRegular.blockClose true) SW goodW okCW
      (ex_app (ex_app (ex_app (ex_app (ex_app (ex_app (ex_one c3) (ex_one c4)) (ex_words tu2))
        (ex_words tv2)) (ex_one s2)) (ex_one n2)) (ex_one pw2)))
  · exact p2.keep k3 fun a h1 h2 => w3 a ⟨.inl (by omega), .inl (by omega), .inl (by omega)⟩
  · rw [o3 _ outCW.1, ln_px _ _ _ _ cw_nf.1]
    show rep (add (vals G2 0xa00) (mul (vals G2 0xc60) (vals G2 0x3800))) = _
    rw [vals_of s2, vals_of c3, vals_of pw2]
    rfl
  · rw [o3 _ outCW.2.1, ln_px _ _ _ _ cw_nf.2]
    show rep (add (vals G2 0xa20) (mul (add (vals G2 0xc80) (mul (vals G2 (0x2c00 + 32 * 23))
      (add (vals G2 (0x3000 + 32 * 24)) (vals G2 (0x3000 + 32 * 30))))) (vals G2 0x3800))) = _
    rw [vals_of n2, vals_of c4, vals_of pw2, vals_of (tu2 23 (by decide)), vals_of (tv2 24 (by decide)),
      vals_of (tv2 30 (by decide))]
    rfl
  · exact wt2.keep k3 (by decide) fun e he => w3 _ ⟨.inr (.inr (by omega)), .inl (by omega), .inl (by omega)⟩
  · rw [o3 _ outCW.2.2.1, ln_px _ _ _ _ cw_dummy.1]
    show rep (add (vals G2 0xc60) (Px.eval (vals G2) (Px.sum _))) = _
    rw [vals_of c3, P3PolyNorm.eval_sum, List.map_map]
    refine congrArg rep (congrArg (add _) (P3OrdinaryTape.total_map_congr fun r hr => ?_))
    have hr : r < 27 := by simp [P3ExitRegular.dummyRows] at hr; omega
    show mul (vals G2 (uA r)) (vals G2 (vA r)) = _
    rw [vU r (by omega), vV r (by omega)]
  · rw [o3 _ outCW.2.2.2.1, ln_px _ _ _ _ cw_dummy.2.1]
    show rep (add (vals G2 0xc80) (Px.eval (vals G2) (Px.sum _))) = _
    rw [vals_of c4, P3PolyNorm.eval_sum, List.map_map]
    refine congrArg rep (congrArg (add _) (P3OrdinaryTape.total_map_congr fun r hr => ?_))
    have hr : r < 27 := by simp [P3ExitRegular.dummyRows] at hr; omega
    show mul (vals G2 (uA r)) (vals G2 (vA (r + 1))) = _
    rw [vU r (by omega), vV (r + 1) (by omega)]
  · intro k hk
    rw [o3 _ (outCW.2.2.2.2 ⟨k, hk⟩), ln_px _ _ _ _ (cw_dummy.2.2 ⟨k, hk⟩)]
    show rep (vals G2 (uA (k + 3))) = _
    rw [vU (k + 3) (by omega)]
  · intro a h96 ho
    unfold WideOut at ho
    exact (k3 a h96 (w3 a (by omega))).trans ((k2' a h96 (by unfold BlockOut; omega)).trans
      (k1 a h96 (w1 a (by omega))))

/-- **The auxiliary block** adds its sums weighted by the auxiliary ports and the extra successor
of ports 2 and 3, and adds its round weights times the active-port weight to the per-round
weights. -/
theorem narrow_spec (hu : u.length = 20) (hv : v.length = 20) {M : Nat → UInt8} (hP : EPts u v g M) {s0 n0 : F}
    {W : Nat → F} (hs0 : val M 0xa00 = rep s0) (hn0 : val M 0xa20 = rep n0) (hW : Words M 0x3400 24 W) :
    EvmHoare fns ctx rank hidden (Line w M [])
      (fun s => ∃ G, Line w G [] s ∧ EPts u v g G ∧
        val G 0xa00 = rep (add s0 (mul (sameR u v 13) (portsN u v))) ∧
        val G 0xa20 = rep (add (add n0 (extraN u v)) (mul (nextR u v 13 31) (portsN u v))) ∧
        Words G 0x3400 24 (fun r => add (W r) (mul (rw u 13 r) (hi2 u))) ∧
        Words G 0x2c00 32 (rw u 13) ∧ val G 0x3820 = rep (hi2 u) ∧
        Keeps M G BlockOut) R
      (P3ExitRegular.blockRounds false) := by
  rw [blockRounds_eq]
  show EvmHoare _ _ _ _ _ _ _ (.seq _ _)
  refine hoare_seq (ln_at hR hfn hrank (P3ExitRegular.portWeights false) SP goodP okPN
    (ex_app (ex_words hP.u) (ex_words hP.v))) (hoare_lift fun G1 ⟨o1, k1⟩ => ?_)
  have w1 : ∀ a, ((a + 32 ≤ 0xca0 ∨ 0xce0 ≤ a) ∧ (a + 32 ≤ 0x3800 ∨ 0x3840 ≤ a)) →
      ∀ b ∈ (P3ExitRegular.portWeights false).writes, a + 32 ≤ b ∨ b + 32 ≤ a := fun a ha b hb => by
    have := writesPN b hb; omega
  have p1 := hP.keep k1 fun a h1 h2 => w1 a ⟨.inl (by omega), .inl (by omega)⟩
  have pn1 : val G1 0x3800 = rep (portsN u v) := by
    rw [o1 _ outPN.1, ln_px _ _ _ _ pn_nf.1]
    show rep (mul (mul ((mPx 0).eval (vals M)) ((mPx 1).eval (vals M))) (mul ((hiPx ptA).eval (vals M))
      ((hiPx ptB).eval (vals M)))) = _
    rw [mPx_val hP 0 (by decide), mPx_val hP 1 (by decide), hiA_val hP, hiB_val hP]
    rfl
  have a1 : val G1 0x3820 = rep (hi2 u) := by
    rw [o1 _ outPN.2, ln_px _ _ _ _ pn_nf.2, hiA_val hP]
  have s1 := one_keep hs0 k1 (by decide) (w1 _ ⟨.inl (by decide), .inl (by decide)⟩)
  have n1 := one_keep hn0 k1 (by decide) (w1 _ ⟨.inl (by decide), .inl (by decide)⟩)
  have wt1 := hW.keep k1 (by decide) fun e he => w1 _ ⟨.inr (by omega), .inl (by omega)⟩
  refine core_spec hR hE hfn hrank false hu hv (W := W) (A := hi2 u) p1 (fun _ => ⟨wt1, a1⟩)
    (hoare_lift fun G2 ⟨c3, c4, wt2, tu2, tv2, k2⟩ => ?_)
  have k2' : ∀ a, 96 ≤ a → BlockOut a → val G2 a = val G1 a := fun a h96 ho => k2 a h96 (by unfold BlockOut at ho; omega)
  have p2 := p1.keep k2 fun a h1 h2 => ⟨.inl (by omega), .inl (by omega)⟩
  have s2 := one_keep s1 k2 (by decide) ⟨.inl (by decide), .inl (by decide)⟩
  have n2 := one_keep n1 k2 (by decide) ⟨.inl (by decide), .inl (by decide)⟩
  have pn2 := one_keep pn1 k2 (by decide) ⟨.inr (by decide), .inr (by decide)⟩
  have a2 := one_keep a1 k2 (by decide) ⟨.inr (by decide), .inr (by decide)⟩
  have w3 : ∀ a, (a + 32 ≤ 0xa00 ∨ (0xa40 ≤ a ∧ a + 32 ≤ 0xc80) ∨ 0xce0 ≤ a) →
      ∀ b ∈ (P3ExitRegular.blockClose false).writes, a + 32 ≤ b ∨ b + 32 ≤ a := fun a ha b hb => by
    have := writesCN b hb; omega
  have vU : ∀ r, r < 32 → vals G2 (0x2c00 + 32 * r) = rw u 13 r := fun r hr => vals_words tu2 hr
  have vV : ∀ r, r < 32 → vals G2 (0x3000 + 32 * r) = rw v 13 r := fun r hr => vals_words tv2 hr
  refine hoare_weaken (fun _ h => h) (fun t ⟨G3, ht, o3, k3⟩ => ⟨G3, ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    (fun _ h => h)
    (ln_at hR hfn hrank (P3ExitRegular.blockClose false) SN goodN okCN
      (ex_app (ex_app (ex_app (ex_app (ex_app (ex_app (ex_app (ex_app (ex_one c3) (ex_one c4)) (ex_words tu2))
        (ex_words tv2)) (ex_one s2)) (ex_one n2)) (ex_one pn2)) (ex_one a2))
        (ex_app (ex_words p2.u) (ex_words p2.v))))
  · exact p2.keep k3 fun a h1 h2 => w3 a (.inl (by omega))
  · rw [o3 _ outCN.1, ln_px _ _ _ _ cn_nf.1]
    show rep (add (vals G2 0xa00) (mul (vals G2 0xc60) (vals G2 0x3800))) = _
    rw [vals_of s2, vals_of c3, vals_of pn2]
    rfl
  · rw [o3 _ outCN.2, ln_px _ _ _ _ cn_nf.2]
    show rep (add (add (vals G2 0xa20)
      (mul (mul (mul (mul (vals G2 0x3820) (vals G2 (ptA 12))) (mul ((hiPx ptB).eval (vals G2)) (vals G2 (ptB 12))))
          (add one (add (vals G2 (ptA 11)) (vals G2 (ptB 11)))))
        (mul (vals G2 (0x2c00 + 32 * 11)) (add (vals G2 (0x3000 + 32 * 12)) (vals G2 (0x3000 + 32 * 30))))))
      (mul (add (vals G2 0xc80) (mul (vals G2 (0x2c00 + 32 * 23)) (add (vals G2 (0x3000 + 32 * 24))
        (vals G2 (0x3000 + 32 * 31))))) (vals G2 0x3800))) = _
    rw [vals_of n2, vals_of c4, vals_of pn2, vals_of a2, hiB_val p2, vU 11 (by decide), vU 23 (by decide),
      vV 12 (by decide), vV 24 (by decide), vV 30 (by decide), vV 31 (by decide),
      show vals G2 (ptA 12) = u.getD 12 zero from vals_words p2.u (e := 12) (by decide),
      show vals G2 (ptB 12) = v.getD 12 zero from vals_words p2.v (e := 12) (by decide),
      show vals G2 (ptA 11) = u.getD 11 zero from vals_words p2.u (e := 11) (by decide),
      show vals G2 (ptB 11) = v.getD 11 zero from vals_words p2.v (e := 11) (by decide)]
    rfl
  · exact wt2.keep k3 (by decide) fun e he => w3 _ (.inr (.inr (by omega)))
  · exact tu2.keep k3 (by decide) fun e he => w3 _ (.inr (.inr (by omega)))
  · exact one_keep a2 k3 (by decide) (w3 _ (.inr (.inr (by decide))))
  · intro a h96 ho
    unfold BlockOut at ho
    exact (k3 a h96 (w3 a (by omega))).trans ((k2' a h96 (by unfold BlockOut; omega)).trans
      (k1 a h96 (w1 a (by omega))))

#assert_std_axioms wide_spec narrow_spec

end Run

end Dreggference.Evm.P3ExitBlocksRun
