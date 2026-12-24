-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentMachineReg
import PanZk.Zkvm.TransparentOpeningLeaf
import Dsig.Tactics.StdAxioms

/-! # The gates of a segment hold of its register file

A lane of `gatesSrc` reads two gate words and, for each, the registers they name, multiplies once and compares the words
of the right side with those of the next register, or of register `0` for a check. `tri_gateProg` says what one gate's
part of the lane establishes, `tri_gatesProg` what a lane does, and `gates_sound` follows the chain: every gate between the
two cells holds of the file, each at the register after those the gates before it took. -/

namespace PanZk.Zkvm.TransparentMachine

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SpTri PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun (heapStream extAt extAt_bin320)
open PanZk.Zkvm.TransparentReplay (cellWord maskOf_bit)
open PanZk.Zkvm.SemVmTranscript (cellWord_ofNat)
open PanZk.Zkvm.TransparentOpeningClimb
open PanZk.Zkvm.TransparentOpeningLeaf0 (tri_consReadI)
open PanZk.Zkvm.TransparentOpeningLeaf (tri_callNextRI)
open PanZk.Zkvm.TransparentOpeningQuery (CalledR)
open PanZk.Zkvm.TransparentOpeningSponge (ids_mono)
open PanZk.Zkvm.WordCompile (ShiftOp)
open Dsig.BinField

set_option autoImplicit false

/-! ## The program -/

/-- The five words of the register that a field of the gate's word names. -/
def opnd (one file field g : Nat) (sh : ShiftOp) : SP (List Nat) := do
  let a ← SP.shift g sh
  let b ← SP.and a field
  let c ← SP.add file b
  readReg one c

/-- One gate of a lane: the bit that is clear when it holds, and the cell of the next register. -/
def gateProg (one four file field g r : Nat) : SP (Nat × Nat) := do
  let x ← opnd one file field g (.sll 2)
  let y ← opnd one file field g (.srl 17)
  let w ← opnd one file field g (.srl 36)
  let s ← SP.bit0 (← SP.shr g 58)
  let t ← SP.bit0 (← SP.shr g 59)
  let z ← SP.bit0 (← SP.shr g 60)
  let k ← SP.and (← SP.shr g 57) one
  let ns ← SP.not s
  let nt ← SP.not t
  let y1 ← y.mapM fun a => SP.and ns a
  let w1 ← w.mapM fun a => SP.and nt a
  let one' ← SP.and t one
  let f ← (x.zip y1).mapM fun p => SP.xor p.1 p.2
  let f0 ← SP.xor (f.getD 0 0) k
  let h0 ← SP.xor (w1.getD 0 0) one'
  let fe ← SP.extFromWords (f.set 0 f0)
  let he ← SP.extFromWords (w1.set 0 h0)
  let pe ← SP.extMul fe he
  let prod ← SP.extToWords pe
  let yw ← ((y.zip y1).zip (w.zip w1)).mapM fun q => do SP.xor (← SP.xor q.1.1 q.1.2) (← SP.xor q.2.1 q.2.2)
  let val ← (prod.zip yw).mapM fun p => SP.xor p.1 p.2
  let at_ ← SP.mux z file r
  let bad ← neqWords val (← readReg one at_)
  let r' ← SP.add r (← SP.and (← SP.not z) four)
  pure (bad, r')

/-- A lane. -/
def gatesProg : SP Nat := do
  let one ← SP.const 1#64
  let four ← SP.const 4#64
  let self ← SP.const (BitVec.ofNat 64 gatesId)
  let field ← SP.const 0x1FFFFC#64
  let uv ← SP.consRead one 0
  let a ← gateProg one four 2 field uv.1 3
  let b ← gateProg one four 2 field uv.2 a.2
  let bads ← orAll [a.1, b.1]
  SP.trapIf bads
  let p1 ← SP.addK 0 1#64
  let more ← SP.ltu p1 1
  let ret ← SP.callNext more self p1 1 [2, b.2]
  SP.mux more ret b.2

theorem gatesSrc_eq : gatesSrc = SP.regionC gatesId "verifier_gates" 1 2 gatesProg := by
  unfold gatesSrc
  refine congrArg (SP.regionC gatesId "verifier_gates" 1 2) ?_
  unfold gatesProg gateProg opnd
  simp only [SP.arg0, SP.arg1, SP.carryIn, List.forIn_cons, List.forIn_nil, pure_bind, bind_assoc, List.nil_append,
    List.cons_append]

/-! ## Words -/

/-- The bits `2 .. 20` of a word. -/
theorem and_field (w : BitVec 64) : w &&& 0x1FFFFC#64 = BitVec.ofNat 64 (4 * (w.toNat / 4 % 2 ^ 19)) := by
  have hm : ∀ i < 64, (0x1FFFFC#64).getLsbD i = (decide (2 ≤ i) && decide (i - 2 < 19)) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, hm i hi, BitVec.getLsbD_ofNat, show 4 = 2 ^ 2 from rfl, Nat.testBit_two_pow_mul,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, BitVec.getLsbD]
  by_cases h : 2 ≤ i
  · rw [show i - 2 + 2 = i by omega]; simp [h, hi, Bool.and_comm]
  · simp [h]

theorem operand_x (g : BitVec 64) :
    (ShiftOp.sll 2).eval g &&& 0x1FFFFC#64 = BitVec.ofNat 64 (4 * (g.toNat % 2 ^ 19)) := by
  rw [and_field, show (ShiftOp.sll 2).eval g = g <<< 2 from rfl, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  congr 2; omega

theorem operand_y (g : BitVec 64) :
    (ShiftOp.srl 17).eval g &&& 0x1FFFFC#64 = BitVec.ofNat 64 (4 * (g.toNat / 2 ^ 19 % 2 ^ 19)) := by
  rw [and_field, show (ShiftOp.srl 17).eval g = g >>> 17 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  congr 2; omega

theorem operand_w (g : BitVec 64) :
    (ShiftOp.srl 36).eval g &&& 0x1FFFFC#64 = BitVec.ofNat 64 (4 * (g.toNat / 2 ^ 38 % 2 ^ 19)) := by
  rw [and_field, show (ShiftOp.srl 36).eval g = g >>> 36 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  congr 2; omega

theorem flag_bit (g : BitVec 64) (i : Nat) : (g >>> i).getLsbD 0 = g.getLsbD i := by
  rw [BitVec.getLsbD_ushiftRight, Nat.add_zero]

theorem k_word (g : BitVec 64) : (ShiftOp.srl 57).eval g &&& 1#64 = if g.getLsbD 57 then 1#64 else 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [show (ShiftOp.srl 57).eval g = g >>> 57 from rfl, TransparentOpeningFe.getLsbD_and_one]
  split <;> rfl

/-! ## Field values as five words -/

open PanZk.Zkvm.BinExtVole (limbOf limbOf_ofWords coord ext_coord coord_add)

theorem ofW_xor (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : BitVec 64) :
    ofW [a0 ^^^ b0, a1 ^^^ b1, a2 ^^^ b2, a3 ^^^ b3, a4 ^^^ b4] = ofW [a0, a1, a2, a3, a4] + ofW [b0, b1, b2, b3, b4] := by
  apply ext_coord
  intro c hc
  rw [coord_add]
  unfold coord ofW
  have e : ∀ x : BitVec 64, x.toNat % 2 ^ 64 = x.toNat := fun x => Nat.mod_eq_of_lt x.isLt
  obtain h | h | h | h | h : c / 64 = 0 ∨ c / 64 = 1 ∨ c / 64 = 2 ∨ c / 64 = 3 ∨ c / 64 = 4 := by omega
  · rw [h, BinExtVole.limbOf_ofWords_0, BinExtVole.limbOf_ofWords_0, BinExtVole.limbOf_ofWords_0, e, e, e]
    simp only [List.getD_cons_zero, BitVec.toNat_xor, Nat.testBit_xor]
  · rw [h, BinExtVole.limbOf_ofWords_1, BinExtVole.limbOf_ofWords_1, BinExtVole.limbOf_ofWords_1, e, e, e]
    simp only [List.getD_cons_zero, List.getD_cons_succ, BitVec.toNat_xor, Nat.testBit_xor]
  · rw [h, BinExtVole.limbOf_ofWords_2, BinExtVole.limbOf_ofWords_2, BinExtVole.limbOf_ofWords_2, e, e, e]
    simp only [List.getD_cons_zero, List.getD_cons_succ, BitVec.toNat_xor, Nat.testBit_xor]
  · rw [h, BinExtVole.limbOf_ofWords_3, BinExtVole.limbOf_ofWords_3, BinExtVole.limbOf_ofWords_3, e, e, e]
    simp only [List.getD_cons_zero, List.getD_cons_succ, BitVec.toNat_xor, Nat.testBit_xor]
  · rw [h, BinExtVole.limbOf_ofWords_4, BinExtVole.limbOf_ofWords_4, BinExtVole.limbOf_ofWords_4, e, e, e]
    simp only [List.getD_cons_zero, List.getD_cons_succ, BitVec.toNat_xor, Nat.testBit_xor]

theorem ofW_one : ofW [1#64, 0#64, 0#64, 0#64, 0#64] = 1 := by decide +kernel
theorem ofW_zero : ofW [0#64, 0#64, 0#64, 0#64, 0#64] = 0 := by decide +kernel

/-- The five words of a register. -/
def regWords (heap : Heap) (p : Nat) : List (BitVec 64) :=
  [word heap (2 * p), word heap (2 * p + 1), word heap (2 * p + 2), word heap (2 * p + 3), word heap (2 * p + 4)]

theorem fileAt_eq (heap : Heap) (file i : Nat) : fileAt heap file i = ofW (regWords heap (file + 4 * i)) := by
  unfold fileAt valueAt
  rw [extAt_bin320, show 2 * file + 8 * i = 2 * (file + 4 * i) by omega]
  rfl

/-- A gate's right side as the lane computes it. -/
theorem gate_alg (k s t : Bool) (x y w : BinExt320) :
    ((if k then 1 else 0) + x + if s then 0 else y) * (if t then 1 else w) + (if s then y else 0) + (if t then w else 0) =
      (x + (if s then 0 else y) + if k then 1 else 0) * ((if t then 0 else w) + if t then 1 else 0) +
        ((if s then y else 0) + if t then w else 0) := by
  cases k <;> cases s <;> cases t <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> grind

/-- **The check of a gate, on words**: `P` the product's words, the target's words equal to them xored with what of `y`
and `w` is added. -/
theorem holds_of_words (g : BitVec 64) (M : Nat → BinExt320) (r : Nat) (X Y W T : List (BitVec 64))
    (hX : X.length = 5) (hY : Y.length = 5) (hW : W.length = 5)
    (eX : ofW X = M (gateOf g).x) (eY : ofW Y = M (gateOf g).y) (eW : ofW W = M (gateOf g).w)
    (eT : ofW T = if (gateOf g).z then M 0 else M r)
    (Y1 W1 F : List (BitVec 64)) (k t : BitVec 64) (hk : k = if g.getLsbD 57 then 1#64 else 0#64)
    (ht : t = if g.getLsbD 59 then 1#64 else 0#64)
    (hY1 : Y1 = Y.map (~~~maskOf (g.getLsbD 58) &&& ·)) (hW1 : W1 = W.map (~~~maskOf (g.getLsbD 59) &&& ·))
    (hF : F = List.zipWith (· ^^^ ·) X Y1)
    (hT : List.zipWith (· ^^^ ·) (limbs (ofW (F.set 0 (F.getD 0 0#64 ^^^ k)) * ofW (W1.set 0 (W1.getD 0 0#64 ^^^ t))))
      (List.zipWith (· ^^^ ·) (List.zipWith (· ^^^ ·) Y Y1) (List.zipWith (· ^^^ ·) W W1)) = T) :
    (gateOf g).Holds (F := bin320) M r := by
  match X, hX with
  | [x0, x1, x2, x3, x4], _ =>
  match Y, hY with
  | [y0, y1, y2, y3, y4], _ =>
  match W, hW with
  | [w0, w1, w2, w3, w4], _ =>
  subst hY1 hW1 hF hk ht hT
  have hl : ∀ (P : BinExt320) (a0 a1 a2 a3 a4 : BitVec 64),
      ofW (List.zipWith (· ^^^ ·) (limbs P) [a0, a1, a2, a3, a4]) = P + ofW [a0, a1, a2, a3, a4] := by
    intro P a0 a1 a2 a3 a4
    have e := TransparentOpeningFe.ofW_limbs P []
    rw [List.append_nil] at e
    conv => rhs; rw [← e]
    exact ofW_xor ..
  have low : ∀ a0 a1 a2 a3 a4 c : BitVec 64, ofW [a0 ^^^ c, a1, a2, a3, a4] = ofW [a0, a1, a2, a3, a4] + ofW [c, 0#64, 0#64, 0#64, 0#64] := by
    intro a0 a1 a2 a3 a4 c
    rw [← ofW_xor]; simp only [BitVec.xor_zero]
  have m0 : ~~~maskOf true = 0#64 := by decide
  have m1 : ~~~maskOf false = BitVec.allOnes 64 := by decide
  have keep : ∀ (b : Bool) (a0 a1 a2 a3 a4 : BitVec 64), ofW [~~~maskOf b &&& a0, ~~~maskOf b &&& a1, ~~~maskOf b &&& a2,
      ~~~maskOf b &&& a3, ~~~maskOf b &&& a4] = if b then 0 else ofW [a0, a1, a2, a3, a4] := by
    intro b a0 a1 a2 a3 a4
    cases b
    · simp only [m1, BitVec.allOnes_and, Bool.false_eq_true, ite_false]
    · simp only [m0, BitVec.zero_and, ite_true, ofW_zero]
  have rest : ∀ (b : Bool) (a0 a1 a2 a3 a4 : BitVec 64), ofW [a0 ^^^ (~~~maskOf b &&& a0), a1 ^^^ (~~~maskOf b &&& a1),
      a2 ^^^ (~~~maskOf b &&& a2), a3 ^^^ (~~~maskOf b &&& a3), a4 ^^^ (~~~maskOf b &&& a4)] =
        if b then ofW [a0, a1, a2, a3, a4] else 0 := by
    intro b a0 a1 a2 a3 a4
    cases b
    · simp only [m1, BitVec.allOnes_and, BitVec.xor_self, Bool.false_eq_true, ite_false, ofW_zero]
    · simp only [m0, BitVec.zero_and, BitVec.xor_zero, ite_true]
  have unit : ∀ b : Bool, ofW [if b then 1#64 else 0#64, 0#64, 0#64, 0#64, 0#64] = if b then 1 else 0 := by
    intro b; cases b
    · exact ofW_zero
    · exact ofW_one
  simp only [List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_right, List.set_cons_zero,
    List.getD_cons_zero, hl] at eT
  rw [low _ _ _ _ _ (if g.getLsbD 57 then 1#64 else 0#64), low _ _ _ _ _ (if g.getLsbD 59 then 1#64 else 0#64), ofW_xor,
    ofW_xor, rest, rest, keep, keep, unit, unit] at eT
  unfold Gate.Holds Gate.val
  rw [← eX, ← eY, ← eW]
  exact (gate_alg _ _ _ _ _ _).trans eT

/-! ## Rules -/

theorem getD0_mem {l I : List Nat} (h0 : 0 ∈ I) (h : ∀ x ∈ l, x ∈ I) : l.getD 0 0 ∈ I := by
  cases l with
  | nil => exact h0
  | cons a l => exact h a List.mem_cons_self

theorem set0_mem {l I : List Nat} {a : Nat} (ha : a ∈ I) (h : ∀ x ∈ l, x ∈ I) : ∀ x ∈ l.set 0 a, x ∈ I := fun x hx =>
  (List.mem_or_eq_of_mem_set hx).elim (h x) fun e => e ▸ ha

theorem getD0_map (w : Nat → BitVec 64) (l : List Nat) (h : (l.map w).length = 5) :
    w (l.getD 0 0) = (l.map w).getD 0 0#64 := by
  cases l with
  | nil => simp at h
  | cons a l => rfl

theorem map_eq_of_zip (w : Nat → BitVec 64) : ∀ (l l' : List Nat), l.length = l'.length →
    (∀ p ∈ l.zip l', w p.1 = w p.2) → l.map w = l'.map w
  | [], [], _, _ => rfl
  | a :: l, b :: l', hl, h => by
    rw [List.map_cons, List.map_cons, h (a, b) List.mem_cons_self,
      map_eq_of_zip w l l' (by simpa using hl) fun p hp => h p (List.mem_cons_of_mem _ hp)]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

section Rules

variable (E : Env)

/-- One word operation an element. -/
private theorem tri_mapMI {α : Type} (f : α → SP Nat) (val : α → BitVec 64) : ∀ (l : List α) (I : List Nat),
    (∀ a ∈ l, ∀ J : List Nat, (∀ x ∈ I, x ∈ J) →
      Tri E (fun n _ => Ids J n) (f a) (fun b n _ => Ids (b :: J) n ∧ E.w b = val a)) →
    Tri E (fun n _ => Ids I n) (l.mapM f) (fun ys n _ => Ids (ys ++ I) n ∧ ys.map E.w = l.map val)
  | [], _, _ => tri_ret E [] fun _ _ h => ⟨h, rfl⟩
  | a :: l, I, hf => by
    rw [List.mapM_cons]
    refine tri_thenK E (hf a List.mem_cons_self I fun _ h => h) fun b => ?_
    refine tri_bind E (tri_mapMI f val l (b :: I) fun a' ha' J hJ =>
      hf a' (List.mem_cons_of_mem _ ha') J fun x hx => hJ x (List.mem_cons_of_mem _ hx)) fun ys => ?_
    exact tri_ret E _ fun _ _ ⟨hI, h⟩ hb => ⟨ids_append_cons hI, by rw [List.map_cons, List.map_cons, hb, h]⟩

theorem tri_andMapI (I : List Nat) (m : Nat) (l : List Nat) (hm : m ∈ I) (hl : ∀ x ∈ l, x ∈ I) :
    Tri E (fun n _ => Ids I n) (l.mapM fun a => SP.and m a)
      (fun ys n _ => Ids (ys ++ I) n ∧ ys.map E.w = (l.map E.w).map (E.w m &&& ·)) := by
  rw [List.map_map]
  exact tri_mapMI E _ _ l I fun a ha J hJ => tri_andI E J m a (hJ _ hm) (hJ _ (hl a ha))

theorem tri_xorZipI (I : List Nat) (l l' : List Nat) (hl : ∀ x ∈ l, x ∈ I) (hl' : ∀ x ∈ l', x ∈ I) :
    Tri E (fun n _ => Ids I n) ((l.zip l').mapM fun p => SP.xor p.1 p.2)
      (fun ys n _ => Ids (ys ++ I) n ∧ ys.map E.w = List.zipWith (· ^^^ ·) (l.map E.w) (l'.map E.w)) := by
  rw [show List.zipWith (· ^^^ ·) (l.map E.w) (l'.map E.w) = (l.zip l').map (fun p => E.w p.1 ^^^ E.w p.2) by
    simp [List.zip, List.map_zipWith, List.zipWith_map]]
  exact tri_mapMI E _ _ _ I fun p hp J hJ =>
    tri_xorI E J p.1 p.2 (hJ _ (hl _ (List.of_mem_zip hp).1)) (hJ _ (hl' _ (List.of_mem_zip hp).2))

theorem tri_xor4I (I : List Nat) (a b c d : List Nat) (ha : ∀ x ∈ a, x ∈ I) (hb : ∀ x ∈ b, x ∈ I) (hc : ∀ x ∈ c, x ∈ I)
    (hd : ∀ x ∈ d, x ∈ I) :
    Tri E (fun n _ => Ids I n)
      (((a.zip b).zip (c.zip d)).mapM fun q => do SP.xor (← SP.xor q.1.1 q.1.2) (← SP.xor q.2.1 q.2.2))
      (fun ys n _ => Ids (ys ++ I) n ∧ ys.map E.w = List.zipWith (· ^^^ ·)
        (List.zipWith (· ^^^ ·) (a.map E.w) (b.map E.w)) (List.zipWith (· ^^^ ·) (c.map E.w) (d.map E.w))) := by
  rw [show List.zipWith (· ^^^ ·) (List.zipWith (· ^^^ ·) (a.map E.w) (b.map E.w))
      (List.zipWith (· ^^^ ·) (c.map E.w) (d.map E.w)) = ((a.zip b).zip (c.zip d)).map
        (fun q => (E.w q.1.1 ^^^ E.w q.1.2) ^^^ (E.w q.2.1 ^^^ E.w q.2.2)) by
    rw [show List.zipWith (· ^^^ ·) (a.map E.w) (b.map E.w) = (a.zip b).map (fun p => E.w p.1 ^^^ E.w p.2) by
        simp [List.zip, List.map_zipWith, List.zipWith_map],
      show List.zipWith (· ^^^ ·) (c.map E.w) (d.map E.w) = (c.zip d).map (fun p => E.w p.1 ^^^ E.w p.2) by
        simp [List.zip, List.map_zipWith, List.zipWith_map], List.zipWith_map]
    simp [List.map_zipWith, List.zip]]
  refine tri_mapMI E _ _ _ I fun q hq J hJ => ?_
  have h1 := List.of_mem_zip (List.of_mem_zip hq).1
  have h2 := List.of_mem_zip (List.of_mem_zip hq).2
  refine tri_thenK E (tri_xorI E J _ _ (hJ _ (ha _ h1.1)) (hJ _ (hb _ h1.2))) fun u => ?_
  refine tri_thenK E (tri_xorI E _ _ _ (List.mem_cons_of_mem _ (hJ _ (hc _ h2.1)))
    (List.mem_cons_of_mem _ (hJ _ (hd _ h2.2)))) fun v => ?_
  refine tri_conseq E (tri_xorI E _ u v (by simp) (by simp)) (fun _ _ h => h) fun a n _ ⟨hI, h⟩ hv hu =>
    ⟨ids_cons_drop (ids_cons_drop hI), by rw [h, hv, hu]⟩

/-- A product of two values of five words each, as words. -/
theorem tri_mulWordsI (I : List Nat) (a b : List Nat) (ha : ∀ x ∈ a, x ∈ I) (hb : ∀ x ∈ b, x ∈ I) {β : Type}
    {f : List Nat → SP β} {Q : β → Nat → Nat → Prop}
    (hf : ∀ ws, Tri E (fun n _ => Ids (ws ++ I) n) (f ws)
      (fun r n e => ws.map E.w = limbs (ofW (a.map E.w) * ofW (b.map E.w)) → Q r n e)) :
    Tri E (fun n _ => Ids I n) (do
      let fe ← SP.extFromWords a
      let he ← SP.extFromWords b
      let pe ← SP.extMul fe he
      let ws ← SP.extToWords pe
      f ws) Q := by
  refine tri_bind E (tri_extFromWords E _ a) fun fe => ?_
  refine tri_bind E (tri_extFromWords E _ b) fun he => ?_
  refine tri_bind E (tri_extMul E _ fe he) fun pe => ?_
  refine tri_bind E (tri_extToWords E _ pe) fun ws => ?_
  refine tri_conseq E (tri_frame E (hf ws) (fun _ _ => ws.map E.w = limbs (ofW (a.map E.w) * ofW (b.map E.w)))
    fun _ _ _ _ _ _ h => h) (fun n e h => ?_) fun _ _ _ h => h.1 h.2
  obtain ⟨m, ⟨⟨⟨hI, h1, hfe⟩, h2, hhe⟩, h3, hpe⟩, rfl, hn, hw⟩ := h
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [List.cons_append, List.nil_append, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | hx <;> try omega
    have := hI x hx; omega
  · rw [TransparentOpeningFe.map_limbs E m (E.x pe) (hw (by omega)), hpe (by omega) (by omega),
      hfe fun i hi => hI i (ha i hi), hhe fun i hi => hI i (hb i hi)]

theorem map_regWords (heap : Heap) (ws : List Nat) (t : Nat) (hl : ws.length = 5)
    (h : ∀ j < 5, E.w (ws.getD j 0) = word heap (2 * t + j)) : ws.map E.w = regWords heap t := by
  match ws, hl with
  | [a, b, c, d, e], _ =>
    simp only [List.map_cons, List.map_nil, regWords]
    rw [show word heap (2 * t) = _ from (h 0 (by decide)).symm, ← h 1 (by decide), ← h 2 (by decide), ← h 3 (by decide), ← h 4 (by decide)]
    rfl

theorem tri_opndI (I : List Nat) (one file field g : Nat) (sh : ShiftOp) (h1 : one ∈ I) (hf : file ∈ I)
    (hm : field ∈ I) (hg : g ∈ I) :
    Tri E (fun n _ => Ids I n) (opnd one file field g sh) (fun ws n _ => Ids (ws ++ I) n ∧
      (E.w one = 1#64 → E.w field = 0x1FFFFC#64 → ∀ F m, E.w file = BitVec.ofNat 64 F → 4 ∣ F → F + 4 * m < 2 ^ 60 →
        sh.eval (E.w g) &&& 0x1FFFFC#64 = BitVec.ofNat 64 (4 * m) → ws.map E.w = regWords E.heap (F + 4 * m))) := by
  unfold opnd
  refine tri_thenK E (tri_shiftI E I g sh hg) fun a => ?_
  refine tri_thenK E (tri_andI E _ a field (by simp) (by simp [hm])) fun b => ?_
  refine tri_thenK E (tri_addI E _ file b (by simp [hf]) (by simp)) fun c => ?_
  refine tri_conseq E (tri_readReg E _ one c (by simp [h1]) (by simp)) (fun _ _ h => h) ?_
  intro ws n _ ⟨hI, hl, hr⟩ hc hb ha
  refine ⟨ids_mono hI fun x hx => ?_, fun e1 em F m eF h4 hlt he => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx <;> simp [hx]
  · refine map_regWords E _ ws _ hl (hr (by rw [e1]; rfl) _ ?_ (by omega) hlt)
    rw [hc, hb, ha, em, he, eF, BitVec.ofNat_add]

/-- **One gate**: with its bit clear the gate of the word `E.w g` holds at the register the cell `E.w r` is, and the
cell after it is the next free one. -/
theorem tri_gateProg (I : List Nat) (one four file field g r : Nat) (h1 : one ∈ I) (h4 : four ∈ I) (hf : file ∈ I)
    (hm : field ∈ I) (hg : g ∈ I) (hr : r ∈ I) (hz : 0 ∈ I) :
    Tri E (fun n _ => Ids I n) (gateProg one four file field g r) (fun q n _ => Ids (q.1 :: q.2 :: I) n ∧
      (E.w one = 1#64 → E.w four = 4#64 → E.w field = 0x1FFFFC#64 → ∀ F i, E.w file = BitVec.ofNat 64 F →
        E.w r = BitVec.ofNat 64 (F + 4 * i) → 4 ∣ F → F < 2 ^ 58 → i < 2 ^ 57 →
        ((E.w q.1).getLsbD 0 = false → (gateOf (E.w g)).Holds (F := bin320) (fileAt E.heap F) i) ∧
          E.w q.2 = BitVec.ofNat 64 (F + 4 * if (gateOf (E.w g)).z then i else i + 1))) := by
  unfold gateProg
  refine tri_thenK E (tri_opndI E I one file field g _ h1 hf hm hg) fun x => ?_
  refine tri_thenK E (tri_opndI E _ one file field g _ (by simp [h1]) (by simp [hf]) (by simp [hm]) (by simp [hg])) fun y => ?_
  refine tri_thenK E (tri_opndI E _ one file field g _ (by simp [h1]) (by simp [hf]) (by simp [hm]) (by simp [hg])) fun w => ?_
  refine tri_thenK E (tri_shiftI E _ g _ (by simp [hg])) fun s' => ?_
  refine tri_thenK E (tri_bit0I E _ s' (by simp)) fun s => ?_
  refine tri_thenK E (tri_shiftI E _ g _ (by simp [hg])) fun t' => ?_
  refine tri_thenK E (tri_bit0I E _ t' (by simp)) fun t => ?_
  refine tri_thenK E (tri_shiftI E _ g _ (by simp [hg])) fun z' => ?_
  refine tri_thenK E (tri_bit0I E _ z' (by simp)) fun z => ?_
  refine tri_thenK E (tri_shiftI E _ g _ (by simp [hg])) fun k' => ?_
  refine tri_thenK E (tri_andI E _ k' one (by simp) (by simp [h1])) fun k => ?_
  refine tri_thenK E (tri_notI E _ s (by simp)) fun ns => ?_
  refine tri_thenK E (tri_notI E _ t (by simp)) fun nt => ?_
  refine tri_thenK E (tri_andMapI E _ ns y (by simp) (fun a ha => by simp [ha])) fun y1 => ?_
  refine tri_thenK E (tri_andMapI E _ nt w (by simp) (fun a ha => by simp [ha])) fun w1 => ?_
  refine tri_thenK E (tri_andI E _ t one (by simp) (by simp [h1])) fun o => ?_
  refine tri_thenK E (tri_xorZipI E _ x y1 (fun a ha => by simp [ha]) (fun a ha => by simp [ha])) fun f => ?_
  refine tri_thenK E (tri_xorI E _ (f.getD 0 0) k (getD0_mem (by simp [hz]) fun a ha => by simp [ha]) (by simp)) fun f0 => ?_
  refine tri_thenK E (tri_xorI E _ (w1.getD 0 0) o (getD0_mem (by simp [hz]) fun a ha => by simp [ha]) (by simp)) fun h0 => ?_
  refine tri_mulWordsI E _ (f.set 0 f0) (w1.set 0 h0) (set0_mem (by simp) fun a ha => by simp [ha])
    (set0_mem (by simp) fun a ha => by simp [ha]) fun prod => ?_
  refine tri_thenK E (tri_xor4I E _ y y1 w w1 (fun a ha => by simp [ha]) (fun a ha => by simp [ha])
    (fun a ha => by simp [ha]) (fun a ha => by simp [ha])) fun yw => ?_
  refine tri_thenK E (tri_xorZipI E _ prod yw (fun a ha => by simp [ha]) (fun a ha => by simp [ha])) fun val => ?_
  refine tri_thenK E (tri_muxI E _ z file r (by simp) (by simp [hf]) (by simp [hr])) fun at_ => ?_
  refine tri_thenK E (tri_readReg E _ one at_ (by simp [h1]) (by simp)) fun tgt => ?_
  refine tri_thenK E (tri_neqI E _ val tgt fun a ha => by
    rcases List.mem_append.mp ha with ha | ha <;> simp [ha]) fun bad => ?_
  refine tri_thenK E (tri_notI E _ z (by simp)) fun nz => ?_
  refine tri_thenK E (tri_andI E _ nz four (by simp) (by simp [h4])) fun st => ?_
  refine tri_thenK E (tri_addI E _ r st (by simp [hr]) (by simp)) fun r' => ?_
  refine tri_ret E _ fun n _ hI => ?_
  intro hr' hst hnz hbad htgt hat hval hyw hprod hh0 hf0 hff ho hw1 hy1 hnt hns hk hk' hz1 hz' ht1 ht' hs1 hs' hw hy hx
  refine ⟨ids_mono hI fun a ha => ?_, fun e1 e4 em F i eF er d4 hF hi => ?_⟩
  · simp only [List.mem_cons] at ha
    rcases ha with rfl | rfl | ha
    · simp
    · simp
    · simp [ha]
  · have bx : (E.w g).toNat % 2 ^ 19 < 2 ^ 19 := Nat.mod_lt _ (by decide)
    have bys : (E.w g).toNat / 2 ^ 19 % 2 ^ 19 < 2 ^ 19 := Nat.mod_lt _ (by decide)
    have bw : (E.w g).toNat / 2 ^ 38 % 2 ^ 19 < 2 ^ 19 := Nat.mod_lt _ (by decide)
    have hX := hx e1 em F _ eF d4 (by omega) (operand_x _)
    have hY := hy e1 em F _ eF d4 (by omega) (operand_y _)
    have hW := hw e1 em F _ eF d4 (by omega) (operand_w _)
    have vz : E.w z = maskOf ((E.w g).getLsbD 60) := by rw [hz1, hz']; exact congrArg _ (flag_bit _ 60)
    have vs : E.w s = maskOf ((E.w g).getLsbD 58) := by rw [hs1, hs']; exact congrArg _ (flag_bit _ 58)
    have vt : E.w t = maskOf ((E.w g).getLsbD 59) := by rw [ht1, ht']; exact congrArg _ (flag_bit _ 59)
    refine ⟨fun hb => ?_, ?_⟩
    · have ha : E.w at_ = BitVec.ofNat 64 (F + 4 * if (gateOf (E.w g)).z then 0 else i) := by
        rw [hat, vz, maskOf_bit, eF, er]
        show (if (E.w g).getLsbD 60 then _ else _) = BitVec.ofNat 64 (F + 4 * if (E.w g).getLsbD 60 then 0 else i)
        split <;> rfl
      have hT := map_regWords E _ tgt _ htgt.1 (htgt.2 (by rw [e1]; rfl) _ ha (by split <;> omega) (by split <;> omega))
      have L1 : (y1.map E.w).length = 5 := by rw [hy1, hY]; rfl
      have L2 : (w1.map E.w).length = 5 := by rw [hw1, hW]; rfl
      have L3 : (f.map E.w).length = 5 := by rw [hff, hX, hy1, hY]; rfl
      have L4 : (val.map E.w).length = 5 := by rw [hval, hprod, hyw, hw1, hW, hy1, hY]; rfl
      have hv := map_eq_of_zip E.w val tgt (by rw [htgt.1, ← L4, List.length_map]) (hbad hb)
      rw [hval, hprod, hyw, List.map_set, List.map_set, hf0, hh0, getD0_map E.w f L3, getD0_map E.w w1 L2] at hv
      refine holds_of_words (E.w g) (fileAt E.heap F) i (x.map E.w) (y.map E.w) (w.map E.w) (tgt.map E.w)
        (by rw [hX]; rfl) (by rw [hY]; rfl) (by rw [hW]; rfl) (by rw [hX, fileAt_eq]; rfl) (by rw [hY, fileAt_eq]; rfl)
        (by rw [hW, fileAt_eq]; rfl) ?_ (y1.map E.w) (w1.map E.w) (f.map E.w) (E.w k) (E.w o) ?_ ?_ ?_ ?_ hff hv
      · rw [hT, fileAt_eq, fileAt_eq]; split <;> rfl
      · rw [hk, hk', e1]; exact k_word _
      · rw [ho, vt, e1]; cases (E.w g).getLsbD 59 <;> decide
      · rw [hy1, hns, vs]
      · rw [hw1, hnt, vt]
    · rw [hr', hst, hnz, vz, e4, er]
      show _ = BitVec.ofNat 64 (F + 4 * if (E.w g).getLsbD 60 then i else i + 1)
      cases (E.w g).getLsbD 60
      · rw [show ~~~maskOf false &&& 4#64 = BitVec.ofNat 64 4 by decide, ← BitVec.ofNat_add]
        congr 1
      · rw [show ~~~maskOf true &&& 4#64 = 0#64 by decide, BitVec.add_zero]; rfl

/-! ## A lane -/

/-- **What a lane establishes** on the cells `p ..< n`, the file at `F` and the next register `i`: its two gates hold,
the second at the register after the first's, and the lane returns the cell after its last register, or what the next
lane returns. -/
theorem tri_gatesProg (p n F i : Nat) (hp : p < n) (hn : n < 2 ^ 60) (hF : F < 2 ^ 58) (hi : i + 2 < 2 ^ 57) (d4 : 4 ∣ F) :
    Tri E (fun n _ => Ids (List.range 4) n) gatesProg (fun a _ _ =>
      E.w 0 = BitVec.ofNat 64 p → E.w 1 = BitVec.ofNat 64 n → E.w 2 = BitVec.ofNat 64 F →
      E.w 3 = BitVec.ofNat 64 (F + 4 * i) →
      let u := gateOf (word E.heap (2 * p))
      let v := gateOf (word E.heap (2 * p + 1))
      let i1 := if u.z then i else i + 1
      let i2 := if v.z then i1 else i1 + 1
      u.Holds (F := bin320) (fileAt E.heap F) i ∧ v.Holds (F := bin320) (fileAt E.heap F) i1 ∧
        if p + 1 < n then CalledR E (BitVec.ofNat 64 gatesId) (BitVec.ofNat 64 (p + 1)) (BitVec.ofNat 64 n)
            [BitVec.ofNat 64 F, BitVec.ofNat 64 (F + 4 * i2)] (E.w a)
          else E.w a = BitVec.ofNat 64 (F + 4 * i2)) := by
  unfold gatesProg
  refine tri_thenK E (tri_constI E _ 1#64) fun one => ?_
  refine tri_thenK E (tri_constI E _ 4#64) fun four => ?_
  refine tri_thenK E (tri_constI E _ _) fun self => ?_
  refine tri_thenK E (tri_constI E _ _) fun field => ?_
  refine tri_thenK E (tri_consReadI E _ one 0 (by simp) (by simp)) fun uv => ?_
  refine tri_thenK E (tri_gateProg E _ one four 2 field uv.1 3 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp)) fun a => ?_
  refine tri_thenK E (tri_gateProg E _ one four 2 field uv.2 a.2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp)) fun b => ?_
  refine tri_thenK E (tri_orAllI E _ [a.1, b.1] (by simp)) fun bads => ?_
  refine tri_thenK E (tri_trapI E _ bads (by simp)) fun _ => ?_
  refine tri_thenK E (tri_addKI E _ 0 1#64 (by simp)) fun p1 => ?_
  refine tri_thenK E (tri_ltuI E _ p1 1 (by simp) (by simp)) fun more => ?_
  refine tri_thenK E (tri_callNextRI E _ more self p1 1 [2, b.2] (by simp) (by simp) (by simp) (by simp) (by simp))
    fun ret => ?_
  refine tri_conseq E (tri_muxI E _ more ret b.2 (by simp) (by simp) (by simp)) (fun _ _ h => h) ?_
  intro o _ _ ⟨_, ho⟩ hret hmore hp1 htrap hbads hb ha huv hfield hself hfour hone e0 e1 e2 e3
  have hr := huv (by rw [hone]; rfl)
  rw [e0, (heap_word _ _).1, (heap_word _ _).2] at hr
  obtain ⟨hA, hA2⟩ := ha hone hfour hfield F i e2 e3 d4 hF (by omega)
  rw [hr.1] at hA hA2
  obtain ⟨hB, hB2⟩ := hb hone hfour hfield F _ e2 hA2 d4 hF (by split <;> omega)
  rw [hr.2] at hB hB2
  have hz := hbads htrap
  refine ⟨hA (hz _ (by simp)), hB (hz _ (by simp)), ?_⟩
  have hp1' : E.w p1 = BitVec.ofNat 64 (p + 1) := by rw [hp1, e0, BitVec.ofNat_add]
  have hm : (E.w more).getLsbD 0 = decide (p + 1 < n) := by
    rw [hmore, maskOf_bit, hp1', e1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [hm] at ho hret
  by_cases h : p + 1 < n
  · have := hret (by simpa using h)
    rw [hself, hp1', e1, List.map_cons, List.map_cons, List.map_nil, e2, hB2] at this
    simp only [h, decide_true, ite_true] at ho ⊢
    rw [ho]; exact this
  · simp only [h, decide_false, Bool.false_eq_true, ite_false] at ho ⊢
    rw [ho]; exact hB2

end Rules

/-! ## The chain -/

theorem wordsOf_cons2 (heap : Heap) (p n : Nat) (h : p < n) :
    wordsOf heap (2 * p) (2 * n) = word heap (2 * p) :: word heap (2 * p + 1) :: wordsOf heap (2 * (p + 1)) (2 * n) := by
  unfold wordsOf
  rw [show 2 * n - 2 * p = (2 * n - 2 * (p + 1)) + 1 + 1 by omega, List.range_succ_eq_map, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Nat.add_zero, List.cons.injEq, true_and, Nat.zero_add, Nat.succ_eq_add_one]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp]
  congr 1; omega

theorem wordsOf_nil (heap : Heap) (a : Nat) : wordsOf heap a a = [] := by simp [wordsOf]

theorem taken_cons (g : Gate) (gs : List Gate) (i : Nat) :
    i + taken (g :: gs) = (if g.z then i else i + 1) + taken gs := by
  unfold taken
  cases h : g.z <;> simp [h] <;> omega

attribute [local irreducible] SP.regionC in
/-- **The gates** of a segment hold of its register file: `gatesSrc`, in any book, over any heap and sponge. -/
theorem gates_sound (b : SemBook) (heap : Heap) (sponge : Sponge) : GatesSound b heap sponge := by
  intro hsrc
  have key := region_ind b heap sponge gatesId "verifier_gates" 1 2 gatesProg
    (fun src hs hid => (hsrc src hs hid).trans gatesSrc_eq)
    (fun r => ∀ p n file i : Nat, p < n → n < 2 ^ 60 → file < 2 ^ 58 → i + 2 * (n - p) < 2 ^ 57 → 4 ∣ file →
      r.arg0 = BitVec.ofNat 64 p → r.arg1 = BitVec.ofNat 64 n →
      r.carry = [BitVec.ofNat 64 file, BitVec.ofNat 64 (file + 4 * i)] →
      r.ret = BitVec.ofNat 64 (file + 4 * (i + taken ((wordsOf heap (2 * p) (2 * n)).map gateOf))) ∧
        GatesHold (F := bin320) (fileAt heap file) i ((wordsOf heap (2 * p) (2 * n)).map gateOf)) ?_
  · intro p n file i r h1 h2 h3 h4 h5 hr
    exact key r hr.derives hr.region hr.status p n file i h1 h2 h3 h4 h5 hr.arg0 hr.arg1 hr.carry
  intro r _ _ _ E hE1 _ _ _ hIH htri p n F i hp hn hF hi d4 h0 h1 hc
  let Hin : Prop := ∀ j < 2 + 2, E.w j = ([r.arg0, r.arg1] ++ r.carry).getD j 0#64
  obtain ⟨a, _, _, ⟨hlane, hin⟩, hret⟩ := htri _ _ (tri_frame E (tri_gatesProg E p n F i hp hn hF (by omega) d4)
    (fun _ _ => Hin) fun _ _ _ _ _ _ h => h) fun hin => ⟨fun x hx => List.mem_range.mp hx, hin⟩
  have hin' : ∀ j < 4, E.w j = [BitVec.ofNat 64 p, BitVec.ofNat 64 n, BitVec.ofNat 64 F, BitVec.ofNat 64 (F + 4 * i)].getD j 0#64 :=
    fun j hj => by rw [hin j hj, h0, h1, hc]; rfl
  obtain ⟨hu, hv, hnext⟩ := hlane (hin' 0 (by decide)) (hin' 1 (by decide)) (hin' 2 (by decide)) (hin' 3 (by decide))
  rw [hE1] at hu hv hnext
  rw [wordsOf_cons2 heap p n hp, List.map_cons, List.map_cons, taken_cons, taken_cons]
  unfold GatesHold GatesHold
  rw [← hret]
  by_cases h : p + 1 < n
  · rw [ite_eq_left h] at hnext
    obtain ⟨f, rep, hmem, hst, hrr⟩ := hnext
    obtain ⟨g1, g2⟩ := hIH _ _ _ _ _ _ hmem rfl hst (p + 1) n F _ h hn hF (by split <;> split <;> omega) d4 rfl rfl rfl
    exact ⟨hrr.symm.trans g1, hu, hv, g2⟩
  · rw [ite_eq_right h] at hnext
    obtain rfl : n = p + 1 := by omega
    rw [wordsOf_nil]
    exact ⟨hnext, hu, hv, trivial⟩

#assert_std_axioms gatesSrc_eq holds_of_words tri_gateProg tri_gatesProg gates_sound

end PanZk.Zkvm.TransparentMachine
