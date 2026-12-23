-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Policy.GuardrailTree
import Dsig.LastProof.K192Row
import Dsig.Compiler.SlabGf64
import Dsig.Compiler.SlabHashBank

/-!
# `Dsig.Emit.GuardrailSlab` — the guardrail's turn and genesis circuits

The word circuits behind `Dsig.Policy.StatefulGuardrail`, with one-block `TurboSHAKE256` for its hash.

* `turnCircuit`: the prover holds a state whose commitment is a leaf of the accumulator with the
  public root; the turn's integer rules hold; the public nullifier, successor commitment, tier bit and
  slash tag are the ones that state determines (`turn_sound`, `turn_opens`).
* `genesisCircuit`: the public commitment opens to a state with zero counters and the public
  capabilities, whose secret the public deposit key names (`genesis_sound`).

The counters are range-checked here, so a turn's statement needs no hypothesis on the state it starts
from. The averages take two 64-bit multiplication rows each; the slash tag is a product in
`GF(2^192)` of nine products in `GF(2^64)` (`SlabGf64.mulW`); the hashes share one uniform block
(`SlabHashBank`).
-/

namespace Dsig.Emit.GuardrailSlab

open Dsig.BinField Dsig.Piop
open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabGf64 (mulW mulW_sound mulW_pubIoRev)
open Dsig.Compiler.SlabHashBank
open Dsig.Compiler.SlabKeccak (emitTurboShake12OneBlock)
open Dsig.Policy.StatefulGuardrail

set_option autoImplicit false

/-- One-block `TurboSHAKE256(tag ‖ words)`, 32 bytes. -/
def tsHash : Hash := fun q => turboShake1Block32 q.1 q.2

theorem tsHash_four : tsHash.Four := fun _ => rfl

/-! ## Wires of a vector -/

def wordAt {n : Nat} (v : WVec n) (j : Nat) : WWord := ⟨v.indices.getD j 0⟩

theorem vals_eq {n : Nat} (v : WVec n) (w : Nat → BitVec 64) :
    v.vals w = (List.range n).map fun j => (wordAt v j).val w := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    have hj : j < v.indices.length := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, wordAt, WWord.val, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj, Option.getD_some]
    simp [WVec.vals, WVec.indices, WWord.val]

/-- `n` of a vector's wires from `off`. -/
def sub {m : Nat} (v : WVec m) (off n : Nat) : WVec n := ⟨(List.range n).map fun j => wordAt v (off + j), by simp⟩

theorem sub_vals {m : Nat} (v : WVec m) (off n : Nat) (w : Nat → BitVec 64) :
    (sub v off n).vals w = (List.range n).map fun j => (wordAt v (off + j)).val w := by
  simp [sub, WVec.vals, Function.comp_def]

/-! ## Gadgets -/

/-- `((2^16 - α) e + α s) >> 16`. -/
def ewmaW (α e s : WWord) : SlabM WWord := do
  let m1 ← allocPrivWord
  emitMulRow ⟨α.lin, e.lin, m1.lin, SlabLin.zero⟩
  let m2 ← allocPrivWord
  emitMulRow ⟨α.lin, s.lin, m2.lin, SlabLin.zero⟩
  let u ← allocPrivWord
  emitRow (SlabAndRow.eqLin u.lin (e.shift (.sll 16)))
  let v ← addNoOverflowW u m2
  let t ← allocPrivWord
  assertAddNoOverflowW t m1 v
  let n ← allocPrivWord
  emitRow (SlabAndRow.eqLin n.lin (t.shift (.srl 16)))
  return n

@[simp] theorem ewmaW_pubIoRev (α e s : WWord) (st : SlabSt) : ((ewmaW α e s).run st).2.pubIoRev = st.pubIoRev := rfl

theorem mulRow_word {w : Nat → BitVec 64} {a b p : WWord}
    (h : SlabMul64Row.Sat ⟨a.lin, b.lin, p.lin, SlabLin.zero⟩ w) :
    (a.val w).toNat * (b.val w).toNat = (p.val w).toNat := by
  have h' := h
  simp only [SlabMul64Row.Sat, WWord.eval_lin, eval_zero] at h'
  simpa using h'

theorem ewmaW_sound (w : Nat → BitVec 64) (α e s : WWord)
    (hα : (α.val w).toNat ≤ 65536) (he : (e.val w).toNat < 2 ^ 16) :
    SlabSound w (ewmaW α e s) fun n => (n.val w).toNat = ewmaNext (α.val w).toNat (e.val w).toNat (s.val w).toNat := by
  unfold ewmaW
  apply (allocPrivWord_sound w).step; intro m1 _
  apply (emitMulRow_sound w _).step; intro _ h1
  apply (allocPrivWord_sound w).step; intro m2 _
  apply (emitMulRow_sound w _).step; intro _ h2
  apply (allocPrivWord_sound w).step; intro u _
  apply (emitRow_sound w _).step; intro _ hu
  apply (addNoOverflowW_sound w u m2).step; intro v hv
  apply (allocPrivWord_sound w).step; intro t _
  apply (assertAddNoOverflowW_sound w t m1 v).step; intro _ ht
  apply (allocPrivWord_sound w).step; intro n _
  apply (emitRow_sound w _).step; intro _ hn
  apply SlabSound.pure
  have h1 := mulRow_word h1
  have h2 := mulRow_word h2
  rw [eqLin_sat_iff, WWord.eval_lin, WWord.eval_shift, eval_sll _ _ (by decide)] at hu
  rw [eqLin_sat_iff, WWord.eval_lin, WWord.eval_shift, eval_srl _ _ (by decide)] at hn
  have hu' : (u.val w).toNat = (e.val w).toNat * 65536 := by
    rw [hu, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by show _ * 2 ^ 16 < 2 ^ 64; omega)
  have hn' : (n.val w).toNat = (t.val w).toNat / 65536 := by
    rw [hn, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have hsplit : (65536 - (α.val w).toNat) * (e.val w).toNat + (α.val w).toNat * (e.val w).toNat =
      (e.val w).toNat * 65536 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hα, Nat.mul_comm]
  rw [hn', ewmaNext]
  congr 1
  omega

/-- `tier` is `1` when `cut ≤ n` and `0` otherwise. -/
def tierW (cut n tier : WWord) : SlabM Unit := do
  let c ← allocPrivWord
  emitRow (carryRow n.lin cut.lin.not (SlabLin.const 1#64) c.idx)
  emitRow (SlabAndRow.eqLin (c.shift (.srl 63)) tier.lin)

@[simp] theorem tierW_pubIoRev (cut n tier : WWord) (st : SlabSt) :
    ((tierW cut n tier).run st).2.pubIoRev = st.pubIoRev := rfl

theorem tierW_sound (w : Nat → BitVec 64) (cut n tier : WWord) :
    SlabSound w (tierW cut n tier) fun _ =>
      (tier.val w).toNat = if (cut.val w).toNat ≤ (n.val w).toNat then 1 else 0 := by
  unfold tierW
  apply (allocPrivWord_sound w).step; intro c _
  apply (emitRow_sound w _).step; intro _ hc
  refine (emitRow_sound w _).weaken fun _ ht => ?_
  rw [eqLin_sat_iff, WWord.eval_lin, WWord.eval_shift, eval_srl _ _ (by decide)] at ht
  have hrow : ((n.val w ^^^ ((c.val w <<< 1) ^^^ 1#64)) &&& (~~~ cut.val w ^^^ ((c.val w <<< 1) ^^^ 1#64))) ^^^
      (c.val w ^^^ ((c.val w <<< 1) ^^^ 1#64)) = 0#64 := by
    have h := hc
    simp only [SlabAndRow.Sat, carryRow, eval_xor, eval_not, WWord.eval_lin, eval_sl1, eval_const, eval_word] at h
    exact h
  have h1 : ∀ i, 0 < i → (1#64 : BitVec 64).getLsbD i = false := by
    intro i hi
    rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hi))]
    simp
  have hs := (carry_spec h1 hrow).1
  rw [← ht, show ((63 : UInt8).toNat) = 63 from rfl, hs, BitVec.toNat_not]
  have hb := (cut.val w).isLt
  have : (Bool.toNat ((1#64 : BitVec 64).getLsbD 0)) = 1 := by decide
  rw [this]
  by_cases h : (cut.val w).toNat ≤ (n.val w).toNat
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- One level of a path: whether the running digest is the right child, its sibling, and the node. -/
structure StepW where
  dir : WWord
  sib : WVec 4

def StepW.eval (s : StepW) (w : Nat → BitVec 64) : PathStep := (decide (s.dir.val w = BitVec.allOnes 64), s.sib.vals w)

/-- The two children in order, four words each. -/
def swapRows (m : WWord) (cur sib l r : WVec 4) : List SlabAndRow :=
  (List.range 4).flatMap fun j =>
    let d := (wordAt cur j).lin.xor (wordAt sib j).lin
    [⟨m.lin, d, (wordAt l j).lin.xor (wordAt cur j).lin⟩, SlabAndRow.eqLin (wordAt r j).lin (d.xor (wordAt l j).lin)]

theorem swapRows_sound {w : Nat → BitVec 64} {m : WWord} {cur sib l r : WVec 4}
    (hm : m.val w = 0#64 ∨ m.val w = BitVec.allOnes 64) (h : ∀ x ∈ swapRows m cur sib l r, x.Sat w) :
    l.vals w ++ r.vals w = if m.val w = BitVec.allOnes 64 then sib.vals w ++ cur.vals w else cur.vals w ++ sib.vals w := by
  have each : ∀ j, j < 4 → (wordAt l j).val w = (if m.val w = BitVec.allOnes 64 then (wordAt sib j).val w else (wordAt cur j).val w) ∧
      (wordAt r j).val w = (if m.val w = BitVec.allOnes 64 then (wordAt cur j).val w else (wordAt sib j).val w) := by
    intro j hj
    have hmem := fun x hx => h x (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, hx⟩)
    have h1 := hmem _ (List.mem_cons_self ..)
    have h2 := hmem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [eqLin_sat_iff] at h2
    simp only [SlabAndRow.Sat, eval_xor, WWord.eval_lin] at h1 h2
    have hx := BitVec.xor_eq_zero_iff.1 h1
    have cancel : ∀ a b : BitVec 64, a ^^^ b ^^^ a = b := fun a b => by
      rw [BitVec.xor_comm a b, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    have back : ∀ a b c : BitVec 64, a = b ^^^ c → b = a ^^^ c := fun a b c e => by
      rw [e, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    have hl := back _ _ _ hx
    rcases hm with h0 | h1'
    · have hne : ¬ (0#64 : BitVec 64) = BitVec.allOnes 64 := by decide
      rw [h0, BitVec.zero_and, BitVec.zero_xor] at hl
      rw [h0, ite_eq_right hne, ite_eq_right hne, h2, hl]
      exact ⟨rfl, cancel _ _⟩
    · rw [h1', BitVec.allOnes_and, cancel] at hl
      rw [h1', ite_eq_left rfl, ite_eq_left rfl, h2, hl]
      exact ⟨rfl, by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]⟩
  simp only [vals_eq]
  by_cases hd : m.val w = BitVec.allOnes 64
  · rw [ite_eq_left hd]
    congr 1 <;> exact List.map_congr_left fun j hj => by
      have := each j (List.mem_range.1 hj); simp only [ite_eq_left hd] at this; first | exact this.1 | exact this.2
  · rw [ite_eq_right hd]
    congr 1 <;> exact List.map_congr_left fun j hj => by
      have := each j (List.mem_range.1 hj); simp only [ite_eq_right hd] at this; first | exact this.1 | exact this.2

def climbW (at_ : Nat) (cur : WVec 4) : SlabM (WVec 4 × StepW) := do
  let m ← allocPrivWord
  assertBoolW m
  let sib ← allocPrivVec 4
  let l ← allocPrivVec 4
  let r ← allocPrivVec 4
  emitRows (swapRows m cur sib l r)
  let out ← hashW at_ nodeTag (l ++w r)
  return (out, ⟨m, sib⟩)

@[simp] theorem climbW_pubIoRev (at_ : Nat) (cur : WVec 4) (st : SlabSt) :
    ((climbW at_ cur).run st).2.pubIoRev = st.pubIoRev := rfl

theorem climbW_sound (w : Nat → BitVec 64) (at_ : Nat) (cur : WVec 4)
    (hperm : ∀ r ∈ emitTurboShake12OneBlock at_, r.Sat w) :
    SlabSound w (climbW at_ cur) fun o => o.1.vals w = tsHash (stepInput (cur.vals w) (o.2.eval w)) := by
  unfold climbW
  apply (allocPrivWord_sound w).step; intro m _
  apply (assertBoolW_sound w m).step; intro _ hm
  apply (allocPrivVec_sound w 4).step; intro sib _
  apply (allocPrivVec_sound w 4).step; intro l _
  apply (allocPrivVec_sound w 4).step; intro r _
  apply (emitRows_sound w _).step; intro _ hs
  apply (hashW_sound w at_ nodeTag (l ++w r) hperm).step; intro out ho
  apply SlabSound.pure
  have hs := swapRows_sound hm hs
  show out.vals w = turboShake1Block32 _ _
  rw [ho, WVec.vals_append, hs]
  simp only [StepW.eval, stepInput, nodeInput, decide_eq_true_eq]
  split <;> rfl

/-- `n` levels from `leaf`, level `z` in slot `first + z`. -/
def pathW (bank first : Nat) (leaf : WVec 4) : Nat → SlabM (WVec 4 × List StepW)
  | 0 => pure (leaf, [])
  | n + 1 => do
    let p ← pathW bank first leaf n
    let o ← climbW (slot bank (first + n)) p.1
    return (o.1, p.2 ++ [o.2])

theorem pathW_pubIoRev (bank first : Nat) (leaf : WVec 4) : ∀ (n : Nat) (st : SlabSt),
    ((pathW bank first leaf n).run st).2.pubIoRev = st.pubIoRev
  | 0, _ => rfl
  | n + 1, st => by
    simp only [pathW, SlabM.run_bind, SlabM.run_pure, climbW_pubIoRev]
    exact pathW_pubIoRev bank first leaf n st

theorem pathW_sound (w : Nat → BitVec 64) (bank first : Nat) (leaf : WVec 4) : ∀ (n : Nat),
    (∀ z, z < n → ∀ r ∈ emitTurboShake12OneBlock (slot bank (first + z)), r.Sat w) →
    SlabSound w (pathW bank first leaf n) fun p =>
      p.2.length = n ∧ p.1.vals w = treeFold tsHash (leaf.vals w) (p.2.map (·.eval w))
  | 0, _ => SlabSound.pure w _ ⟨rfl, rfl⟩
  | n + 1, h => by
    unfold pathW
    apply (pathW_sound w bank first leaf n fun z hz => h z (by omega)).step; intro p ⟨hlen, hp⟩
    apply (climbW_sound w _ p.1 (h n (by omega))).step; intro o ho
    apply SlabSound.pure
    refine ⟨by simp [hlen], ?_⟩
    simp only [List.map_append, List.map_singleton, treeFold, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ho, hp]; rfl

/-! ### The slash tag -/

theorem gf_xor (a b : BitVec 64) :
    GF2_64.ofNat (a ^^^ b).toNat = CommRingOps.add (GF2_64.ofNat a.toNat) (GF2_64.ofNat b.toNat) := by
  apply GF2_64.ext
  show (a ^^^ b).toNat % 2 ^ 64 = (a.toNat % 2 ^ 64) ^^^ (b.toNat % 2 ^ 64)
  rw [Nat.mod_eq_of_lt (BitVec.isLt _), Nat.mod_eq_of_lt (BitVec.isLt _), Nat.mod_eq_of_lt (BitVec.isLt _),
    BitVec.toNat_xor]

/-- `tag = base + slope x` in `GF(2^192)`. -/
def tagW (b0 b1 b2 s0 s1 s2 x0 x1 x2 t0 t1 t2 : WWord) : SlabM Unit := do
  let p00 ← mulW s0 x0
  let p12 ← mulW s1 x2
  let p21 ← mulW s2 x1
  let p01 ← mulW s0 x1
  let p10 ← mulW s1 x0
  let p22 ← mulW s2 x2
  let p02 ← mulW s0 x2
  let p11 ← mulW s1 x1
  let p20 ← mulW s2 x0
  emitRows
    [SlabAndRow.eqLin t0.lin (b0.lin.xor ((p00.lin.xor p12.lin).xor p21.lin)),
     SlabAndRow.eqLin t1.lin (b1.lin.xor ((((p01.lin.xor p10.lin).xor p12.lin).xor p21.lin).xor p22.lin)),
     SlabAndRow.eqLin t2.lin (b2.lin.xor (((p02.lin.xor p11.lin).xor p20.lin).xor p22.lin))]

@[simp] theorem tagW_pubIoRev (b0 b1 b2 s0 s1 s2 x0 x1 x2 t0 t1 t2 : WWord) (st : SlabSt) :
    ((tagW b0 b1 b2 s0 s1 s2 x0 x1 x2 t0 t1 t2).run st).2.pubIoRev = st.pubIoRev := by
  simp [tagW, SlabM.run_bind]

theorem tagW_sound (w : Nat → BitVec 64) (b0 b1 b2 s0 s1 s2 x0 x1 x2 t0 t1 t2 : WWord) :
    SlabSound w (tagW b0 b1 b2 s0 s1 s2 x0 x1 x2 t0 t1 t2) fun _ =>
      K192.ofW3 (t0.val w) (t1.val w) (t2.val w) =
        slashTag (K192.ofW3 (b0.val w) (b1.val w) (b2.val w)) (K192.ofW3 (s0.val w) (s1.val w) (s2.val w))
          (K192.ofW3 (x0.val w) (x1.val w) (x2.val w)) := by
  unfold tagW
  apply (mulW_sound w s0 x0).step; intro p00 h00
  apply (mulW_sound w s1 x2).step; intro p12 h12
  apply (mulW_sound w s2 x1).step; intro p21 h21
  apply (mulW_sound w s0 x1).step; intro p01 h01
  apply (mulW_sound w s1 x0).step; intro p10 h10
  apply (mulW_sound w s2 x2).step; intro p22 h22
  apply (mulW_sound w s0 x2).step; intro p02 h02
  apply (mulW_sound w s1 x1).step; intro p11 h11
  apply (mulW_sound w s2 x0).step; intro p20 h20
  refine (emitRows_sound w _).weaken fun _ h => ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, eqLin_sat_iff,
    eval_xor, WWord.eval_lin] at h
  obtain ⟨e0, e1, e2⟩ := h
  unfold slashTag K192.ofW3 K192.ofWords
  rw [Dsig.LastProof.mk3_mul, Dsig.LastProof.mk3_add, e0, e1, e2]
  simp only [gf_xor, h00, h12, h21, h01, h10, h22, h02, h11, h20]

/-! ## The turn -/

/-- The accumulator's depth. -/
def treeDepth : Nat := 20

/-- Word `j` of a public statement. -/
def io (l : List (BitVec 64)) (j : Nat) : BitVec 64 := l.getD j 0#64

def ioWords (l : List (BitVec 64)) (off n : Nat) : List (BitVec 64) := (List.range n).map fun j => io l (off + j)

/-- The 28 public words of a turn: nullifier (4), successor commitment (4), root (4), slash tag (3),
call point (3), score, cost, the two weights, the two thresholds, the tier boundary, the spend cap, the
tier bit and the mask with the tool's bit. -/
def turnPubWords : Nat := 28

def ioPolicy (l : List (BitVec 64)) : Policy where
  alphaF := (io l 20).toNat
  alphaS := (io l 21).toNat
  tauF := (io l 22).toNat
  tauS := (io l 23).toNat
  tierCut := (io l 24).toNat
  spendCap := (io l 25).toNat

def ioScore (l : List (BitVec 64)) : Nat := (io l 18).toNat
def ioCost (l : List (BitVec 64)) : Nat := (io l 19).toNat
def ioTag (l : List (BitVec 64)) : K192 := K192.ofW3 (io l 12) (io l 13) (io l 14)
def ioPoint (l : List (BitVec 64)) : K192 := K192.ofW3 (io l 15) (io l 16) (io l 17)

/-- The private wires a turn's statement is about. -/
structure TurnW where
  epoch : WWord
  spend : WWord
  fast : WWord
  slow : WWord
  cap : WWord
  base : WVec 3
  salt : WVec 4
  nextSalt : WVec 4
  path : List StepW

def secretOf (l : List (BitVec 64)) : Secret := ⟨l.getD 0 0#64, l.getD 1 0#64, l.getD 2 0#64⟩

theorem secretOf_words (v : WVec 3) (w : Nat → BitVec 64) : (secretOf (v.vals w)).words = v.vals w := by
  rw [vals_eq]; rfl

def TurnW.state (t : TurnW) (w : Nat → BitVec 64) : State where
  epoch := (t.epoch.val w).toNat
  spend := (t.spend.val w).toNat
  ewmaFast := (t.fast.val w).toNat
  ewmaSlow := (t.slow.val w).toNat
  capMask := (t.cap.val w).toNat
  slashBase := secretOf (t.base.vals w)

/-- A state's words before its salt. -/
def stateVec (epoch spend fast slow cap : WWord) (base : WVec 3) (salt : WVec 4) : WVec 12 :=
  (WVec.ofSingle epoch ++w WVec.ofSingle spend ++w WVec.ofSingle fast ++w WVec.ofSingle slow ++w WVec.ofSingle cap) ++w
    base ++w salt

theorem ofNat_val (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := BitVec.eq_of_toNat_eq (by simp)

/-- A state's commitment as the circuit hashes it. -/
theorem stateVec_commit {w : Nat → BitVec 64} {epoch spend fast slow cap : WWord} {base : WVec 3} {salt : WVec 4}
    {S : State} (h1 : (epoch.val w).toNat = S.epoch) (h2 : (spend.val w).toNat = S.spend)
    (h3 : (fast.val w).toNat = S.ewmaFast) (h4 : (slow.val w).toNat = S.ewmaSlow)
    (h5 : (cap.val w).toNat = S.capMask) (h6 : secretOf (base.vals w) = S.slashBase) :
    turboShake1Block32 stateTag ((stateVec epoch spend fast slow cap base salt).vals w) =
      commitment tsHash S (salt.vals w) := by
  show _ = turboShake1Block32 _ _
  simp only [commitInput, stateVec, WVec.vals_append, WVec.vals_ofSingle, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6,
    ofNat_val, secretOf_words, List.cons_append, List.nil_append]

/-- The state after a turn. -/
def nextState (P : Policy) (S : State) (score cost : Nat) : State where
  epoch := S.epoch + 1
  spend := S.spend + cost
  ewmaFast := ewmaNext P.alphaF S.ewmaFast score
  ewmaSlow := ewmaNext P.alphaS S.ewmaSlow score
  capMask := S.capMask
  slashBase := S.slashBase

/-- What a satisfying trace of the turn circuit says of its own state, salts and path. -/
structure TurnHolds (l : List (BitVec 64)) (S : State) (salt nextSalt : Salt) (path : List PathStep) : Prop where
  inv : S.Inv
  fast : ewmaNext (ioPolicy l).alphaF S.ewmaFast (ioScore l) < (ioPolicy l).tauF
  slow : ewmaNext (ioPolicy l).alphaS S.ewmaSlow (ioScore l) < (ioPolicy l).tauS
  spend : S.spend + ioCost l ≤ (ioPolicy l).spendCap
  epoch : S.epoch + 1 < 2 ^ 40
  cap : BitVec.ofNat 64 S.capMask &&& io l 27 = io l 27
  tier : (io l 26).toNat = tierOf (ioPolicy l) (ewmaNext (ioPolicy l).alphaF S.ewmaFast (ioScore l))
  nul : ioWords l 0 4 = nullifier tsHash S.slashBase S.epoch
  next : ioWords l 4 4 = commitment tsHash (nextState (ioPolicy l) S (ioScore l) (ioCost l)) nextSalt
  tag : ioTag l = slashTag S.slashBase.elt (slope tsHash S.slashBase S.epoch) (ioPoint l)
  steps : path.length = treeDepth
  root : ioWords l 8 4 = treeFold tsHash (commitment tsHash S salt) path

/-- The slots' first word: the bank follows the public words. -/
def turnBank : Nat := turnPubWords
def turnHashes : Nat := 4 + treeDepth

def turnBody (p : WVec turnPubWords) : SlabM TurnW := do
  let _ ← allocBank turnHashes
  let epoch ← allocPrivWord
  let spend ← allocPrivWord
  let fast ← allocPrivWord
  let slow ← allocPrivWord
  let cap ← allocPrivWord
  let base ← allocPrivVec 3
  let salt ← allocPrivVec 4
  let nextSalt ← allocPrivVec 4
  let one ← allocPrivWord
  assertEqConstW one 1#64
  assertShiftRightZeroW spend 40
  assertShiftRightZeroW fast 16
  assertShiftRightZeroW slow 16
  assertShiftRightZeroW cap 32
  let nEpoch ← addNoOverflowW epoch one
  assertShiftRightZeroW nEpoch 40
  let nSpend ← addNoOverflowW spend (wordAt p 19)
  assertLeW nSpend (wordAt p 25)
  let nFast ← ewmaW (wordAt p 20) fast (wordAt p 18)
  assertLtW nFast (wordAt p 22)
  let nSlow ← ewmaW (wordAt p 21) slow (wordAt p 18)
  assertLtW nSlow (wordAt p 23)
  emitRow ⟨cap.lin, (wordAt p 27).lin, (wordAt p 27).lin⟩
  tierW (wordAt p 24) nFast (wordAt p 26)
  let cold ← hashW (slot turnBank 0) stateTag (stateVec epoch spend fast slow cap base salt)
  let nul ← hashW (slot turnBank 1) nullifierTag (WVec.ofSingle epoch ++w base)
  assertEqVec (sub p 0 4) nul
  let slopeV ← hashW (slot turnBank 2) slopeTag (WVec.ofSingle epoch ++w base)
  let next ← hashW (slot turnBank 3) stateTag (stateVec nEpoch nSpend nFast nSlow cap base nextSalt)
  assertEqVec (sub p 4 4) next
  tagW (wordAt base 0) (wordAt base 1) (wordAt base 2) (wordAt slopeV 0) (wordAt slopeV 1) (wordAt slopeV 2)
    (wordAt p 15) (wordAt p 16) (wordAt p 17) (wordAt p 12) (wordAt p 13) (wordAt p 14)
  let path ← pathW turnBank 4 cold treeDepth
  assertEqVec (sub p 8 4) path.1
  return ⟨epoch, spend, fast, slow, cap, base, salt, nextSalt, path.2⟩

theorem ewmaW_noPub (α e s : WWord) : NoPub (ewmaW α e s) := ewmaW_pubIoRev α e s
theorem tagW_noPub (b0 b1 b2 s0 s1 s2 x0 x1 x2 t0 t1 t2 : WWord) :
    NoPub (tagW b0 b1 b2 s0 s1 s2 x0 x1 x2 t0 t1 t2) := tagW_pubIoRev b0 b1 b2 s0 s1 s2 x0 x1 x2 t0 t1 t2
theorem pathW_noPub (bank first : Nat) (leaf : WVec 4) (n : Nat) : NoPub (pathW bank first leaf n) :=
  pathW_pubIoRev bank first leaf n

theorem turnBody_noPub (p : WVec turnPubWords) : NoPub (turnBody p) := by
  unfold turnBody
  repeat' first
    | with_reducible exact NoPub.pure _
    | with_reducible exact ewmaW_noPub _ _ _
    | with_reducible exact tagW_noPub _ _ _ _ _ _ _ _ _ _ _ _
    | with_reducible exact pathW_noPub _ _ _ _
    | with_reducible refine NoPub.bind ?_ fun _ => ?_
    | exact fun _ => rfl

def TurnW.pathAt (t : TurnW) (w : Nat → BitVec 64) : List PathStep := t.path.map (·.eval w)

theorem wordAt_io {n : Nat} (p : WVec n) (w : Nat → BitVec 64) {j : Nat} (hj : j < n) :
    (wordAt p j).val w = io (p.vals w) j := by
  rw [io, vals_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; rfl

theorem sub_io {n : Nat} (p : WVec n) (w : Nat → BitVec 64) {off k : Nat} (h : off + k ≤ n) :
    (sub p off k).vals w = ioWords (p.vals w) off k := by
  rw [sub_vals, ioWords]
  exact List.map_congr_left fun j hj => wordAt_io p w (by have := List.mem_range.1 hj; omega)

theorem turnBody_sound (w : Nat → BitVec 64) (p : WVec turnPubWords)
    (hbank : ∀ i, i < turnHashes → ∀ r ∈ emitTurboShake12OneBlock (slot turnBank i), r.Sat w)
    (hαF : (ioPolicy (p.vals w)).alphaF ≤ 65536) (hαS : (ioPolicy (p.vals w)).alphaS ≤ 65536) :
    SlabSound w (turnBody p) fun t =>
      TurnHolds (p.vals w) (t.state w) (t.salt.vals w) (t.nextSalt.vals w) (t.pathAt w) := by
  have pw : ∀ j, j < 28 → (wordAt p j).val w = io (p.vals w) j := fun j hj => wordAt_io p w hj
  unfold turnBody
  apply SlabSound.step (P := fun _ => True) ⟨fun _ _ => trivial⟩; intro _ _
  apply (allocPrivWord_sound w).step; intro epoch _
  apply (allocPrivWord_sound w).step; intro spend _
  apply (allocPrivWord_sound w).step; intro fast _
  apply (allocPrivWord_sound w).step; intro slow _
  apply (allocPrivWord_sound w).step; intro cap _
  apply (allocPrivVec_sound w 3).step; intro base _
  apply (allocPrivVec_sound w 4).step; intro salt _
  apply (allocPrivVec_sound w 4).step; intro nextSalt _
  apply (allocPrivWord_sound w).step; intro one _
  apply (assertEqConstW_sound w one 1#64).step; intro _ hone
  apply (assertShiftRightZeroW_sound w spend 40 (by decide)).step; intro _ hspend
  apply (assertShiftRightZeroW_sound w fast 16 (by decide)).step; intro _ hfast
  apply (assertShiftRightZeroW_sound w slow 16 (by decide)).step; intro _ hslow
  apply (assertShiftRightZeroW_sound w cap 32 (by decide)).step; intro _ hcap
  apply (addNoOverflowW_sound w epoch one).step; intro nEpoch hnE
  apply (assertShiftRightZeroW_sound w nEpoch 40 (by decide)).step; intro _ hnE40
  apply (addNoOverflowW_sound w spend _).step; intro nSpend hnS
  apply (assertLeW_sound w nSpend _).step; intro _ hle
  apply (ewmaW_sound w (wordAt p 20) fast (wordAt p 18) (by rw [pw 20 (by decide)]; exact hαF) hfast).step; intro nFast hnF
  apply (assertLtW_sound w nFast _).step; intro _ hltF
  apply (ewmaW_sound w (wordAt p 21) slow (wordAt p 18) (by rw [pw 21 (by decide)]; exact hαS) hslow).step; intro nSlow hnSl
  apply (assertLtW_sound w nSlow _).step; intro _ hltS
  apply (emitRow_sound w _).step; intro _ htool
  apply (tierW_sound w _ nFast _).step; intro _ htier
  apply (hashW_sound w _ stateTag _ (hbank 0 (by decide))).step; intro cold hcold
  apply (hashW_sound w _ nullifierTag _ (hbank 1 (by decide))).step; intro nul hnul
  apply (assertEqVec_sound w (sub p 0 4) nul).step; intro _ enul
  apply (hashW_sound w _ slopeTag _ (hbank 2 (by decide))).step; intro slopeV hslope
  apply (hashW_sound w _ stateTag _ (hbank 3 (by decide))).step; intro next hnext
  apply (assertEqVec_sound w (sub p 4 4) next).step; intro _ enext
  apply (tagW_sound w _ _ _ _ _ _ _ _ _ _ _ _).step; intro _ htag
  apply (pathW_sound w turnBank 4 cold treeDepth
    (fun z hz => hbank (4 + z) (by have : z < 20 := hz; show 4 + z < 24; omega))).step; intro path ⟨hplen, hpath⟩
  apply (assertEqVec_sound w (sub p 8 4) path.1).step; intro _ eroot
  apply SlabSound.pure
  rw [hone] at hnE
  rw [pw 19 (by decide)] at hnS
  rw [pw 25 (by decide)] at hle
  rw [pw 20 (by decide), pw 18 (by decide)] at hnF
  rw [pw 21 (by decide), pw 18 (by decide)] at hnSl
  rw [pw 22 (by decide)] at hltF
  rw [pw 23 (by decide)] at hltS
  rw [pw 24 (by decide), pw 26 (by decide), hnF] at htier
  rw [sub_io p w (by decide)] at enul enext eroot
  have h1 : (1#64 : BitVec 64).toNat = 1 := by decide
  rw [h1] at hnE
  have keyed : ∀ tag, turboShake1Block32 tag ((WVec.ofSingle epoch ++w base).vals w) =
      tsHash (keyedInput tag (secretOf (base.vals w)) (epoch.val w).toNat) := by
    intro tag
    show _ = turboShake1Block32 _ _
    simp only [keyedInput, WVec.vals_append, WVec.vals_ofSingle, ofNat_val, secretOf_words, List.cons_append,
      List.nil_append]
  let S : State := ⟨(epoch.val w).toNat, (spend.val w).toNat, (fast.val w).toNat, (slow.val w).toNat, (cap.val w).toNat,
    secretOf (base.vals w)⟩
  have hc : cold.vals w = commitment tsHash S (salt.vals w) := hcold.trans (stateVec_commit rfl rfl rfl rfl rfl rfl)
  show TurnHolds (p.vals w) S (salt.vals w) (nextSalt.vals w) (path.2.map (·.eval w))
  exact {
    inv := ⟨hfast, hslow, hspend, hcap, by show (epoch.val w).toNat < _; omega⟩
    fast := by show ewmaNext (io _ 20).toNat (fast.val w).toNat (io _ 18).toNat < (io _ 22).toNat; rw [← hnF]; exact hltF
    slow := by show ewmaNext (io _ 21).toNat (slow.val w).toNat (io _ 18).toNat < (io _ 23).toNat; rw [← hnSl]; exact hltS
    spend := by show (spend.val w).toNat + (io _ 19).toNat ≤ (io _ 25).toNat; rw [hnS]; exact hle
    epoch := by show (epoch.val w).toNat + 1 < _; rw [hnE]; exact hnE40
    cap := by
      have h := htool
      simp only [SlabAndRow.Sat, WWord.eval_lin, pw 27 (by decide)] at h
      show BitVec.ofNat 64 (cap.val w).toNat &&& _ = _
      rw [ofNat_val]; exact BitVec.xor_eq_zero_iff.1 h
    tier := htier
    nul := enul.trans (hnul.trans (keyed _))
    next := enext.trans (hnext.trans (stateVec_commit hnE.symm hnS.symm hnF hnSl rfl rfl))
    tag := by
      show K192.ofW3 (io _ 12) (io _ 13) (io _ 14) = slashTag (K192.ofW3 _ _ _)
        (digestElt (tsHash (keyedInput slopeTag (secretOf (base.vals w)) (epoch.val w).toNat))) (K192.ofW3 (io _ 15) (io _ 16) (io _ 17))
      rw [← keyed, ← hslope, ← pw 12 (by decide), ← pw 13 (by decide), ← pw 14 (by decide), ← pw 15 (by decide),
        ← pw 16 (by decide), ← pw 17 (by decide), htag]
      have hb : ∀ j, j < 3 → (wordAt base j).val w = (base.vals w).getD j 0#64 := fun j hj => wordAt_io base w hj
      have hs : ∀ j, j < 4 → (wordAt slopeV j).val w = (slopeV.vals w).getD j 0#64 := fun j hj => wordAt_io slopeV w hj
      rw [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hs 0 (by decide), hs 1 (by decide), hs 2 (by decide)]
      rfl
    steps := by rw [List.length_map]; exact hplen
    root := by rw [eroot, hpath, hc] }

def turnCircuit : SlabCircuit := withBank turnPubWords turnBody turnBank turnHashes

/-- The private wires of `turnCircuit`. -/
def turnW : TurnW := wiresOf turnPubWords turnBody

/-- **A satisfying trace of the turn circuit**, for a policy whose weights are at most `2^16`: its
own state, salts and path are those of the public turn. -/
theorem turn_sound {l : List (BitVec 64)} {w : Nat → BitVec 64} (hαF : (ioPolicy l).alphaF ≤ 65536)
    (hαS : (ioPolicy l).alphaS ≤ 65536) (h : turnCircuit.Sat l w) :
    TurnHolds l (turnW.state w) (turnW.salt.vals w) (turnW.nextSalt.vals w) (turnW.pathAt w) :=
  withBank_sound (Q := fun t => TurnHolds l (t.state w) (t.salt.vals w) (t.nextSalt.vals w) (t.pathAt w))
    turnBody_noPub (fun p hp hbank => by subst hp; exact turnBody_sound w p hbank hαF hαS) h

/-- The mask the verifier puts in word 27 for `tool`. -/
def toolMask (tool : Nat) : BitVec 64 := 1#64 <<< tool

theorem capMask_of_tool {m tool : Nat} (ht : tool < 32)
    (h : BitVec.ofNat 64 m &&& toolMask tool = toolMask tool) : m.testBit tool = true := by
  have hb := congrArg (·.getLsbD tool) h
  have h1 : (toolMask tool).getLsbD tool = true := by
    simp [toolMask, show tool < 64 by omega]
  simp only [BitVec.getLsbD_and, h1, Bool.and_true] at hb
  rw [BitVec.getLsbD_ofNat] at hb
  simpa [show tool < 64 by omega] using hb

/-- **The turn of the specification succeeds** on the trace's state, to the state whose commitment is
public, and the tier bit is that state's. -/
theorem turn_step {l : List (BitVec 64)} {S : State} {s s' : Salt} {path : List PathStep} {tool : Nat}
    (ht : tool < 32) (hm : io l 27 = toolMask tool) (h : TurnHolds l S s s' path) :
    step (ioPolicy l) S (ioScore l) (ioCost l) tool = some (nextState (ioPolicy l) S (ioScore l) (ioCost l)) := by
  have hc := h.cap
  rw [hm] at hc
  exact ite_eq_left ⟨h.fast, h.slow, h.spend, ht, capMask_of_tool ht hc, h.epoch⟩

/-- A policy in range keeps the invariant. -/
theorem next_inv {l : List (BitVec 64)} {S : State} {s s' : Salt} {path : List PathStep} (hP : (ioPolicy l).WF)
    (h : TurnHolds l S s s' path) : (nextState (ioPolicy l) S (ioScore l) (ioCost l)).Inv := by
  obtain ⟨_, _, _, _, h5, h6, _, h8⟩ := hP
  exact ⟨Nat.lt_of_lt_of_le h.fast h5, Nat.lt_of_lt_of_le h.slow h6, Nat.lt_of_le_of_lt h.spend h8, h.inv.2.2.2.1, h.epoch⟩

/-- What a turn's path and an accumulator over `leaves` hash. -/
def turnTreeInputs (leaves : List Digest) (S : State) (s : Salt) (path : List PathStep) : List Query :=
  foldInputs tsHash (commitment tsHash S s) path ++ treeInputs tsHash leaves treeDepth 0

/-- **A verified turn opens the specification's statement** (`Opens`). For a call challenge `c` whose
call point is the public one, and an accumulator over `leaves` with the public root: the trace's state is
committed in a leaf, the turn succeeds on it, and the public words are its view; or two of the node inputs
that the trace's path and the accumulator hash collide. -/
theorem turn_opens {l : List (BitVec 64)} {w : Nat → BitVec 64} {leaves : List Digest} {tool : Nat} {c : K192}
    (hP : (ioPolicy l).WF) (ht : tool < 32) (hm : io l 27 = toolMask tool) (hc : callPoint c = ioPoint l)
    (hl : ∀ x ∈ leaves, x.length = 4) (hroot : ioWords l 8 4 = treeRoot tsHash treeDepth leaves)
    (h : turnCircuit.Sat l w) :
    Opens tsHash (ioPolicy l) (fun d => ∃ i, i < 2 ^ treeDepth ∧ d = leaves.getD i zeroDigest) (ioScore l) (ioCost l) tool c
        ⟨ioWords l 0 4, ioWords l 4 4, (io l 26).toNat, ioPoint l, ioTag l⟩
        (turnW.state w) (turnW.salt.vals w) (nextState (ioPolicy l) (turnW.state w) (ioScore l) (ioCost l))
        (turnW.nextSalt.vals w) ∨
      CollisionIn tsHash (turnTreeInputs leaves (turnW.state w) (turnW.salt.vals w) (turnW.pathAt w)) := by
  have hw : (ioPolicy l).alphaF ≤ 65536 ∧ (ioPolicy l).alphaS ≤ 65536 := by
    obtain ⟨_, h2, _, h4, _⟩ := hP; omega
  have H := turn_sound hw.1 hw.2 h
  have hsib : ∀ s ∈ turnW.pathAt w, s.2.length = 4 := by
    intro s hs
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hs
    exact WVec.vals_length _ _
  rcases tree_extract tsHash_four hl treeDepth (turnW.pathAt w) _ 0 H.steps rfl hsib (H.root.symm.trans hroot) with hleaf | hcol
  · refine .inl ⟨H.inv, ⟨_, ?_, hleaf⟩, turn_step ht hm H, ?_⟩
    · rw [Nat.zero_mul, Nat.zero_add]
      have hlt := pathIndex_lt ((turnW.pathAt w).map Prod.fst)
      rwa [List.length_map, H.steps] at hlt
    · show (⟨_, _, _, _, _⟩ : TurnView) = turnView _ _ _ _ _ _
      simp only [turnView, H.nul, H.next, H.tier, H.tag, hc]; rfl
  · exact .inr hcol

/-- **When every leaf commits a state in range**, the trace's state and salt are a leaf's, or two of the
hash inputs named here collide. -/
theorem turn_state_was_admitted {l : List (BitVec 64)} {w : Nat → BitVec 64} {entries : List (State × Salt)}
    (hP : (ioPolicy l).WF) (hinv : ∀ e ∈ entries, e.1.Inv) (hlen : entries.length = 2 ^ treeDepth)
    (hroot : ioWords l 8 4 = treeRoot tsHash treeDepth (entries.map fun e => commitment tsHash e.1 e.2))
    (h : turnCircuit.Sat l w) :
    (turnW.state w, turnW.salt.vals w) ∈ entries ∨
      CollisionIn tsHash (turnTreeInputs (entries.map fun e => commitment tsHash e.1 e.2) (turnW.state w)
          (turnW.salt.vals w) (turnW.pathAt w) ++
        commitInput (turnW.state w) (turnW.salt.vals w) :: entries.map fun e => commitInput e.1 e.2) := by
  have hw : (ioPolicy l).alphaF ≤ 65536 ∧ (ioPolicy l).alphaS ≤ 65536 := by
    obtain ⟨_, h2, _, h4, _⟩ := hP; omega
  have H := turn_sound hw.1 hw.2 h
  have hsib : ∀ s ∈ turnW.pathAt w, s.2.length = 4 := by
    intro s hs
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hs
    exact WVec.vals_length _ _
  have hl : ∀ x ∈ entries.map (fun e => commitment tsHash e.1 e.2), x.length = 4 := by
    intro x hx
    obtain ⟨e, _, rfl⟩ := List.mem_map.1 hx
    rfl
  rcases tree_extract tsHash_four hl treeDepth (turnW.pathAt w) _ 0 H.steps rfl hsib (H.root.symm.trans hroot) with hleaf | hcol
  · have hlt := pathIndex_lt ((turnW.pathAt w).map Prod.fst)
    rw [List.length_map, H.steps, ← hlen] at hlt
    rw [Nat.zero_mul, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt] at hleaf
    have hmem := List.getElem_mem hlt
    rcases commitment_binding tsHash H.inv (hinv _ hmem) hleaf with ⟨h1, h2⟩ | hc
    · left
      rw [h1, h2]; exact hmem
    · refine .inr (hc.mono fun q hq => List.mem_append_right _ ?_)
      rcases List.mem_cons.1 hq with rfl | hq
      · exact List.mem_cons_self ..
      · rw [List.mem_singleton.1 hq]
        exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, hmem, rfl⟩)
  · exact .inr (hcol.append_left _)

/-! ## Genesis -/

/-- The 9 public words of a registration: the first commitment, the deposit key and the capabilities. -/
def genesisPubWords : Nat := 9

def genesisBody (p : WVec genesisPubWords) : SlabM (WVec 3 × WVec 4) := do
  let _ ← allocBank 2
  let base ← allocPrivVec 3
  let salt ← allocPrivVec 4
  let zero ← allocPrivWord
  assertEqConstW zero 0#64
  let c ← hashW (slot genesisPubWords 0) stateTag (stateVec zero zero zero zero (wordAt p 8) base salt)
  assertEqVec (sub p 0 4) c
  let k ← hashW (slot genesisPubWords 1) depositTag base
  assertEqVec (sub p 4 4) k
  return (base, salt)

def genesisCircuit : SlabCircuit := withBank genesisPubWords genesisBody genesisPubWords 2

def genesisW : WVec 3 × WVec 4 := wiresOf genesisPubWords genesisBody

def genesisState (cap : Nat) (base : Secret) : State := ⟨0, 0, 0, 0, cap, base⟩

/-- The key a deposit is registered under. -/
def depositKey (H : Hash) (b : Secret) : Digest := H (depositTag, b.words)

/-- **A registration's commitment opens to a fresh state** with the public capabilities, and its
deposit key is that state's secret's. -/
theorem genesis_sound {l : List (BitVec 64)} {w : Nat → BitVec 64} (h : genesisCircuit.Sat l w) :
    let b := secretOf (genesisW.1.vals w)
    ioWords l 0 4 = commitment tsHash (genesisState (io l 8).toNat b) (genesisW.2.vals w) ∧
      ioWords l 4 4 = depositKey tsHash b := by
  refine withBank_sound (Q := fun t : WVec 3 × WVec 4 =>
      ioWords l 0 4 = commitment tsHash (genesisState (io l 8).toNat (secretOf (t.1.vals w))) (t.2.vals w) ∧
        ioWords l 4 4 = depositKey tsHash (secretOf (t.1.vals w))) ?_ ?_ h
  · intro p
    unfold genesisBody
    repeat' first
      | exact NoPub.pure _
      | refine NoPub.bind ?_ fun _ => ?_
      | exact fun _ => rfl
  · intro p hp hbank
    subst hp
    unfold genesisBody
    apply SlabSound.step (P := fun _ => True) ⟨fun _ _ => trivial⟩; intro _ _
    apply (allocPrivVec_sound w 3).step; intro base _
    apply (allocPrivVec_sound w 4).step; intro salt _
    apply (allocPrivWord_sound w).step; intro zero _
    apply (assertEqConstW_sound w zero 0#64).step; intro _ hz
    apply (hashW_sound w _ stateTag _ (hbank 0 (by decide))).step; intro c hc
    apply (assertEqVec_sound w (sub p 0 4) c).step; intro _ ec
    apply (hashW_sound w _ depositTag _ (hbank 1 (by decide))).step; intro k hk
    apply (assertEqVec_sound w (sub p 4 4) k).step; intro _ ek
    apply SlabSound.pure
    rw [sub_io p w (by decide)] at ec ek
    have hz0 : (zero.val w).toNat = 0 := by rw [hz]; rfl
    refine ⟨ec.trans (hc.trans (stateVec_commit hz0 hz0 hz0 hz0 (by rw [wordAt_io p w (by decide)]; rfl) rfl)), ek.trans ?_⟩
    rw [hk]
    show turboShake1Block32 _ _ = turboShake1Block32 _ _
    rw [secretOf_words]

/-! ## Artifacts -/

/-- Every word a circuit reads is one of its words. -/
def inRange (c : SlabCircuit) : Bool :=
  let ok (l : SlabLin) := l.terms.all (·.1 < c.numWords)
  c.pubIoWords.all (· < c.numWords) && c.andRows.all (fun r => ok r.a && ok r.b && ok r.c) &&
    c.mulRows.all fun r => ok r.lhs && ok r.rhs && ok r.lo && ok r.hi

#guard inRange turnCircuit && inRange genesisCircuit
#guard turnCircuit.pubIoWords == List.range turnPubWords && genesisCircuit.pubIoWords == List.range genesisPubWords

def slbcArtifacts : List (String × ByteArray) :=
  [("guardrail_turn.slbc", encodeSlabCircuitSlbc turnCircuit),
   ("guardrail_genesis.slbc", encodeSlabCircuitSlbc genesisCircuit)]

#assert_std_axioms Dsig.Emit.GuardrailSlab.turn_sound Dsig.Emit.GuardrailSlab.turn_step
  Dsig.Emit.GuardrailSlab.next_inv Dsig.Emit.GuardrailSlab.turn_opens
  Dsig.Emit.GuardrailSlab.turn_state_was_admitted Dsig.Emit.GuardrailSlab.genesis_sound

end Dsig.Emit.GuardrailSlab
