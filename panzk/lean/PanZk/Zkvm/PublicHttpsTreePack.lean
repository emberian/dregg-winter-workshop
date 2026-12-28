-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsTreeSpec
import PanZk.Zkvm.SolanaSquaredKvLegBwp

/-! # Byte packing for the single-block response tree calls

Only whole-byte fields occur in these calls. The loop retains a partial
word below its current bit count and emits each filled word once.
-/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Tree

open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book (Word w64 DW)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.Zkvm.SolanaSquared.KvLeg (bwp_forIn_list)
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook
open PanZk.WitnessedCall (Bytes toU8 leBytes wordBytes)
open PanZk.WitnessedCall.RecordBook (leBytes_add leBytes_mod leBytes_zero bytesOfWords leBytes_length)

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

def enc (V : Nat → Word) (xs : List (Nat × U)) : Bytes :=
  xs.flatMap fun x => leBytes (x.1 / 8) (V x.2.id).toNat

def fits (V : Nat → Word) (xs : List (Nat × U)) : Prop :=
  ∀ x ∈ xs, (V x.2.id).toNat < 256 ^ (x.1 / 8)

def aligned (xs : List (Nat × U)) (n : Nat) : Prop :=
  ∀ x ∈ xs, x.2.id < n ∧ x.1 % 8 = 0 ∧ x.1 ≤ 64

theorem lenWords (ws : List Word) : (bytesOfWords ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change (wordBytes w ++ bytesOfWords ws).length = _
    rw [List.length_append, wordBytes, leBytes_length, ih, List.length_cons]; omega

theorem enc_append (V : Nat → Word) (a b : List (Nat × U)) :
    enc V (a ++ b) = enc V a ++ enc V b := List.flatMap_append

theorem joinBytes (b c x y : Nat) (hx : x < 256^b) :
    leBytes b x ++ leBytes c y = leBytes (b+c) (x + 256^b*y) := by
  have h : 0 < 256^b := Nat.pow_pos (by decide)
  rw [leBytes_add, Nat.add_mul_div_left _ _ h, Nat.div_eq_of_lt hx, Nat.zero_add]
  conv => rhs; lhs; rw [← leBytes_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem lowXor {x y : Word} {b : Nat} (hx : x.toNat < 256^b) :
    x ^^^ (y <<< (8*b)) = w64 (x.toNat + 256^b*y.toNat) := by
  have pow : 2^(8*b) = 256^b := Nat.pow_mul 2 8 b
  have dis : x &&& (y <<< (8*b)) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    by_cases h : i < 8*b
    · simp [h]
    have low : x.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le (by rw [pow]; exact hx) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h))
    rw [← BitVec.testBit_toNat, Nat.testBit_lt_two_pow low, Bool.false_and]
  rw [xor_disjoint _ _ dis, shl_word, pow, Nat.mul_comm y.toNat, w64, BitVec.ofNat_add,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem boundSum {b c : Nat} {x y : Word} (hx : x.toNat < 256^b)
    (hy : y.toNat < 256^c) : x.toNat + 256^b*y.toNat < 256^(b+c) := by
  have a := Nat.mul_le_mul_left (256^b) (show y.toNat + 1 ≤ 256^c from hy)
  rw [Nat.mul_add, Nat.mul_one] at a
  rw [Nat.pow_add]; omega

private theorem packPartial {b c : Nat} {x y : Word} (hx : x.toNat < 256^b)
    (hy : y.toNat < 256^c) (small : b+c < 8) :
    let w := x ^^^ (y <<< (8*b))
    w.toNat < 256^(b+c) ∧
    leBytes (b+c) w.toNat = leBytes b x.toNat ++ leBytes c y.toNat := by
  have bd := boundSum hx hy
  have lt : x.toNat + 256^b*y.toNat < 2^64 :=
    Nat.lt_trans bd (show 256^(b+c) < 256^8 from Nat.pow_lt_pow_right (by decide) small)
  dsimp only
  rw [lowXor hx, w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, joinBytes _ _ _ _ hx]
  exact ⟨bd, rfl⟩

private theorem overflow {b c : Nat} {x y : Word} (hx : x.toNat < 256^b)
    (hy : y.toNat < 256^c) (hb : b < 8) (large : 8 ≤ b+c) :
    let next := y >>> (64 - 8*b)
    next.toNat < 256^(b+c-8) ∧
    wordBytes (x ^^^ (y <<< (8*b))) ++ leBytes (b+c-8) next.toNat =
      leBytes b x.toNat ++ leBytes c y.toNat := by
  have bd := boundSum hx hy
  have e : (x.toNat + 256^b*y.toNat) / 256^8 = (y >>> (64 - 8*b)).toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show 64 - 8*b = 8*(8-b) by omega, Nat.pow_mul]
    have t : 256^8 = 256^b * 256^(8-b) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    rw [t, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt hx, Nat.zero_add]
  dsimp only
  constructor
  · rw [← e, Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_add, Nat.sub_add_cancel large]
    exact bd
  · rw [joinBytes _ _ _ _ hx, lowXor hx, wordBytes, w64, BitVec.toNat_ofNat, ← e]
    change leBytes 8 ((_ + _) % 256^8) ++ _ = _
    rw [leBytes_mod, ← leBytes_add, Nat.add_sub_of_le large]

theorem zeroTail {x : Word} {b : Nat} (hx : x.toNat < 256^b) (hb : b ≤ 8) :
    wordBytes x = leBytes b x.toNat ++ List.replicate (8-b) 0 := by
  rw [wordBytes, show 8 = b+(8-b) from (Nat.add_sub_of_le hb).symm,
    leBytes_add, Nat.div_eq_of_lt hx, leBytes_zero, Nat.add_sub_cancel_left]

private theorem high_bwp {m : Heap} {sp : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {gv : Bool} {n : Nat} {es : ESt}
    {y : U} {bits : Nat} (hy : y.id < n) (h : bits < 64) :
    SemBWP m sp C V g gv n es
      (if bits == 0 then pure y else shlW y (UInt8.ofNat bits))
      (fun w n' _ => n ≤ n' ∧ w.id < n' ∧ V w.id = V y.id <<< bits) := by
  by_cases z : bits = 0
  · subst bits
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, hy, by simp⟩
  simp only [z, beq_iff_eq, ↓reduceIte]
  refine (SemBWP.of_semWP (wp_shlW hy)).weaken ?_
  intro w _ _ _ ⟨_, hw, _, eq⟩
  exact ⟨by omega, hw, by rw [eq, ofNat8 (by omega)]⟩

private theorem next_bwp {m : Heap} {sp : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {gv : Bool} {n : Nat} {es : ESt}
    {y : U} {bits width : Nat} (hy : y.id < n) :
    SemBWP m sp C V g gv n es
      (if bits + width == 64 then constW 0#64 else shrW y (UInt8.ofNat (64-bits)))
      (fun w n' _ => n ≤ n' ∧ w.id < n' ∧
        ((V y.id).toNat < 2 ^ width → V w.id = V y.id >>> (64-bits))) := by
  split
  · rename_i h
    have e := beq_iff_eq.mp h
    refine (SemBWP.of_semWP (wp_constW _)).weaken ?_
    intro w _ _ _ ⟨_, hw, _, eq⟩
    refine ⟨by omega, hw, fun lt => ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show 64-bits = width by omega, Nat.div_eq_of_lt lt]; rfl
  · refine (SemBWP.of_semWP (wp_shrW hy)).weaken ?_
    intro w _ _ _ ⟨_, hw, _, eq⟩
    exact ⟨by omega, hw, fun _ => by rw [eq, ofNat8 (by omega)]⟩

private theorem branch {α β : Type} (p : Prop) [Decidable p] (a b : SemM α) (f : α → SemM β) :
    (if p then a >>= f else b >>= f) = ((if p then a else b) >>= f) := by
  split <;> rfl

theorem pack_bwp {m : Heap} {sp : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {gv : Bool} {n : Nat} {es : ESt}
    {xs : List (Nat × U)} (ax : aligned xs n) :
    SemBWP m sp C V g gv n es (packFields xs) (fun ws n' _ =>
      n ≤ n' ∧ Below ws n' ∧ (fits V xs →
        ∃ z, z < 8 ∧ bytesOfWords (vs V ws) = enc V xs ++ List.replicate z 0)) := by
  unfold packFields lit
  dsimp only
  mstep zero hz
  let I := fun (pre : List (Nat × U)) (acc : List U × Nat × U) (k : Nat) =>
    n ≤ k ∧ Below acc.1 k ∧ acc.2.2.id < k ∧
    ∃ b, b < 8 ∧ acc.2.1 = 8*b ∧
      (fits V xs → (V acc.2.2.id).toNat < 256^b ∧
        enc V pre = bytesOfWords (vs V acc.1.reverse) ++ leBytes b (V acc.2.2.id).toNat)
  refine (bwp_forIn_list xs _ I [] ([],0,zero)
    ⟨by omega, below_nil, by widx, 0, by decide, rfl, fun _ => ⟨by change (V zero.id).toNat < 1; rw [hz]; decide, rfl⟩⟩ ?_).step ?_
  · rintro pre ⟨width,y⟩ post ⟨ws,bits,x⟩ k es' eq ⟨le,bws,bx,b,hb,eb,hv⟩
    have hy : (width,y) ∈ xs := by rw [List.nil_append] at eq; rw [eq]; simp
    obtain ⟨by', m8, wle⟩ := ax _ hy
    dsimp only at by' m8 wle bx eb hv bws ⊢
    have big : y.id < k := by omega
    let c := width / 8
    have cw : width = 8*c := by unfold c; omega
    rw [branch]
    refine (high_bwp big (bits := bits) (by omega)).step ?_
    intro high _ _ _ ⟨_, _, hh⟩
    mstep w hw
    rw [hh, eb] at hw
    have add : enc V (pre ++ [(width,y)]) = enc V pre ++ leBytes c (V y.id).toNat := by
      rw [enc_append]; simp [enc,c]
    split
    · rename_i small
      refine .pure fun _ _ _ => ⟨by omega, by omega, Below.mono' bws (by omega), by widx,
        b+c, by omega, by dsimp only <;> omega, fun fit => ?_⟩
      obtain ⟨hx,old⟩ := hv fit
      have good := packPartial (y := V y.id) (c := c) hx (fit _ hy) (by omega)
      dsimp only
      rw [hw, add, old, List.append_assoc, good.2]
      exact ⟨good.1, rfl⟩
    · rename_i large
      rw [branch]
      refine (next_bwp (y := y) (bits := bits) (width := width) (by widx)).step ?_
      intro next _ _ _ ⟨_, bn, eqn⟩
      refine .pure fun _ _ _ => ⟨by omega, by omega, List.forall_mem_cons.mpr
        ⟨by widx, Below.mono' bws (by omega)⟩, bn, b+c-8, by omega, by dsimp only <;> omega, fun fit => ?_⟩
      obtain ⟨hx,old⟩ := hv fit
      have hy' : (V y.id).toNat < 256^c := fit _ hy
      have good := overflow hx hy' hb (by omega)
      have hy2 : (V y.id).toNat < 2 ^ width := by rw [cw, Nat.pow_mul]; exact hy'
      dsimp only
      rw [eqn hy2, eb, add, old, List.reverse_cons, vs_append]
      simp only [vs, bytesOfWords, List.flatMap_append, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, hw]
      exact ⟨good.1, congrArg (fun z => bytesOfWords (vs V ws.reverse) ++ z) good.2.symm⟩
  rintro ⟨ws,bits,x⟩ k _ _ ⟨_, _, bws, bx, b, hb, eb, hv⟩
  dsimp only at bws bx eb hv ⊢
  refine .pure fun _ _ _ => ⟨by omega, ?_, fun fit => ?_⟩
  · split
    · exact fun u h => bws u (List.mem_reverse.mp h)
    · have bc : Below (x :: ws) k := List.forall_mem_cons.mpr ⟨bx, bws⟩
      exact fun u h => bc u (List.mem_reverse.mp h)
  · obtain ⟨hx, old⟩ := hv fit
    rw [List.nil_append] at old
    split
    · rename_i z
      have bz : b = 0 := by have := beq_iff_eq.mp z; omega
      exact ⟨0, by decide, by simp [old, bz, leBytes]⟩
    · rename_i z
      have bp : b ≠ 0 := by intro h; simp [eb,h] at z
      refine ⟨8-b, by omega, ?_⟩
      rw [old, List.reverse_cons, vs_append]
      simp only [vs, bytesOfWords, List.flatMap_append, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, zeroTail hx (by omega)]

#assert_std_axioms pack_bwp
#print axioms pack_bwp
end PanZk.Zkvm.SolanaSquared.PublicHttps.Tree
