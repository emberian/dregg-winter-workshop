-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfSyscalls
import PanZk.Zkvm.SbpfChipletSound.Rodata
import PanZk.Zkvm.SbpfChipletSound.Runs

/-!
# `PanZk.Zkvm.SbpfChipletSound.SysCommon`: the pieces the syscall loops share

Rules for the pieces of `SbpfSyscalls`, stated with the words of `SbpfWordChunk`: `turnW` is `turn`,
`spanW` is `spanMask`, a window of an operand is `splice` of its two words (`WindowIs`).
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SbpfSyscalls
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SbpfZkExec
open PanZk.Zkvm.SbpfWordSem (bitOff alignW and7_toNat alignW_toNat turn spanMask splice)

set_option autoImplicit false

namespace SysM

theorem notM (b : Bool) : ~~~maskOf b = maskOf (!b) := by cases b <;> decide
theorem andM (a b : Bool) : maskOf a &&& maskOf b = maskOf (a && b) := by cases a <;> cases b <;> decide
theorem orM (a b : Bool) : maskOf a ||| maskOf b = maskOf (a || b) := by cases a <;> cases b <;> decide
theorem zeroM {p : Bool} (h : maskOf p = 0#64) : p = false := by
  cases p
  · rfl
  · exact absurd h (by decide)

end SysM

open SysM

section
variable {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem wp_low3W {x : W .u64} (hx : x.id < n) :
    SemWP V g gVal n es (low3W x) (fun p n' es' =>
      n < n' ∧ es'.log = es.log ∧ p.1.id < n' ∧ p.2.1.id < n' ∧ p.2.2.id < n' ∧
        V p.1.id = maskOf ((V x.id).getLsbD 0) ∧ V p.2.1.id = maskOf ((V x.id).getLsbD 1) ∧
        V p.2.2.id = maskOf ((V x.id).getLsbD 2)) := by
  unfold low3W
  refine (wp_flagW (by omega) hx).step ?_
  intro m0 n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_flagW (by omega) (by omega)).step ?_
  intro m1 n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_flagW (by omega) (by omega)).step ?_
  intro m2 n3 e3 _ ⟨a3, b3, l3, v3⟩
  exact SemWP.pure fun _ _ _ => ⟨by omega, by rw [l3, l2, l1], by dsimp only; omega, by dsimp only; omega, b3, v1, v2, v3⟩

/-- A mask's bit `k`. -/
theorem wp_bitW {m : W .mask} {b : Bool} {k : Nat} (hk : k < 4) (hm : m.id < n) (hv : V m.id = maskOf b) :
    SemWP V g gVal n es (bitW m k) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = if b then BitVec.ofNat 64 (2 ^ k) else 0#64) := by
  unfold bitW
  refine (wp_shrW (a := ⟨m.id⟩) hm).step ?_
  intro x n1 e1 _ ⟨a1, b1, l1, v1⟩
  dsimp only at v1
  by_cases h0 : k = 0
  · simp only [h0, ↓reduceIte]
    refine SemWP.pure fun _ _ _ => ⟨a1, b1, l1, ?_⟩
    rw [v1, hv, h0]
    cases b <;> rfl
  · simp only [h0, ↓reduceIte]
    refine (wp_shrW (a := ⟨m.id⟩) (by dsimp only; omega)).step ?_
    intro y n2 e2 _ ⟨a2, b2, l2, v2⟩
    refine (wp_xorW (by omega) b2).weaken ?_
    intro w n3 e3 _ ⟨a3, b3, l3, v3⟩
    refine ⟨by omega, b3, by rw [l3, l2, l1], ?_⟩
    dsimp only at v2
    rw [v3, v2, v1, hv]
    have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with e | e | e <;> subst e <;> cases b <;> decide

theorem top_bit (x : BitVec 64) : x <<< 63 = if x.getLsbD 0 then 0x8000000000000000#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_shiftLeft]
  by_cases h : i = 63
  · subst h
    simp only [Nat.sub_self, Nat.lt_irrefl, decide_false, Bool.not_false, Bool.and_true]
    cases x.getLsbD 0 <;> rfl
  · have : i < 63 := by omega
    simp only [this, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
    split
    · rw [show (0x8000000000000000#64 : BitVec 64) = BitVec.twoPow 64 63 from by decide, BitVec.getLsbD_twoPow]
      simp [show ¬ 63 = i by omega]
    · simp

theorem wp_toByteW {x : W .u64} (hx : x.id < n) :
    SemWP V g gVal n es (toByteW x) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = BitVec.allOnes 64 >>> (56 - bitOff (V x.id))) := by
  unfold toByteW
  refine (wp_shlW hx).step ?_
  intro t n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_constW _).step ?_
  intro c0 n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_sarW (a := t) (by omega)).step ?_
  intro s0 n3 e3 _ ⟨a3, b3, l3, v3⟩
  refine (wp_xorW (by omega) (by omega)).step ?_
  intro h0 n4 e4 _ ⟨a4, b4, l4, v4⟩
  refine (wp_constW _).step ?_
  intro c1 n5 e5 _ ⟨a5, b5, l5, v5⟩
  refine (wp_sarW (a := t) (by omega)).step ?_
  intro s1 n6 e6 _ ⟨a6, b6, l6, v6⟩
  refine (wp_xorW (by omega) (by omega)).step ?_
  intro h1 n7 e7 _ ⟨a7, b7, l7, v7⟩
  refine (wp_sarW (a := t) (by omega)).step ?_
  intro s2 n8 e8 _ ⟨a8, b8, l8, v8⟩
  refine (wp_xorW (by omega) (by omega)).step ?_
  intro h2 n9 e9 _ ⟨a9, b9, l9, v9⟩
  refine (wp_flagW (by omega) (by omega)).step ?_
  intro m1 n10 e10 _ ⟨a10, b10, l10, v10⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_
  intro h3 n11 e11 _ ⟨a11, b11, l11, v11⟩
  refine (wp_flagW (by omega) (by omega)).step ?_
  intro m2 n12 e12 _ ⟨a12, b12, l12, v12⟩
  refine (wp_shrW (by omega)).step ?_
  intro h4 n13 e13 _ ⟨a13, b13, l13, v13⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).weaken ?_
  intro w n14 e14 _ ⟨a14, b14, l14, v14⟩
  refine ⟨by omega, b14, by rw [l14, l13, l12, l11, l10, l9, l8, l7, l6, l5, l4, l3, l2, l1], ?_⟩
  have v1 : V t.id = if (V x.id).getLsbD 0 then 0x8000000000000000#64 else 0#64 := v1.trans (top_bit _)
  rw [v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, maskOf_getLsbD_zero, maskOf_getLsbD_zero, bitOff_bits]
  cases (V x.id).getLsbD 0 <;> cases (V x.id).getLsbD 1 <;> cases (V x.id).getLsbD 2 <;> decide

theorem wp_fromW {x : W .u64} (hx : x.id < n) :
    SemWP V g gVal n es (fromByteW x) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = BitVec.allOnes 64 <<< bitOff (V x.id)) := by
  unfold fromByteW
  refine (wp_toByteW hx).step ?_
  intro t n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_shrW b1).step ?_
  intro s n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_notW b2).weaken ?_
  intro w n3 e3 _ ⟨a3, b3, l3, v3⟩
  refine ⟨by omega, b3, by rw [l3, l2, l1], ?_⟩
  rw [v3, v2, v1, bitOff_bits]
  cases (V x.id).getLsbD 0 <;> cases (V x.id).getLsbD 1 <;> cases (V x.id).getLsbD 2 <;> decide

theorem wp_spanW {lo hi : W .u64} (hl : lo.id < n) (hh : hi.id < n) :
    SemWP V g gVal n es (spanW lo hi) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = spanMask (V lo.id) (V hi.id)) := by
  unfold spanW
  refine (wp_fromW hl).step ?_
  intro a n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_toByteW (by omega)).step ?_
  intro b n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_andW (by omega) b2).weaken ?_
  intro w n3 e3 _ ⟨a3, b3, l3, v3⟩
  exact ⟨by omega, b3, by rw [l3, l2, l1], by rw [v3, v2, v1]; rfl⟩

private theorem rot_ite' (x : BitVec 64) (b : Bool) (s : Nat) :
    (if b then x.rotateRight s else x) = x.rotateRight (if b then s else 0) := by
  cases b
  · exact (rotr_zero x).symm
  · rfl

theorem wp_turnW {k x : W .u64} (hk : k.id < n) (hx : x.id < n) :
    SemWP V g gVal n es (turnW k x) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = turn (V k.id) (V x.id)) := by
  unfold turnW
  refine (wp_low3W hk).step ?_
  intro ⟨m0, m1, m2⟩ n0 e0 _ ⟨a0, l0, c0, c1, c2, w0, w1, w2⟩
  dsimp only at c0 c1 c2 w0 w1 w2 ⊢
  refine (wp_rotr64W (by omega)).step ?_
  intro r0 n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_muxW (by omega) b1 (by omega)).step ?_
  intro x1 n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_rotr64W b2).step ?_
  intro r1 n3 e3 _ ⟨a3, b3, l3, v3⟩
  refine (wp_muxW (by omega) b3 (by omega)).step ?_
  intro x2 n4 e4 _ ⟨a4, b4, l4, v4⟩
  refine (wp_rotr64W b4).step ?_
  intro r2 n5 e5 _ ⟨a5, b5, l5, v5⟩
  refine (wp_muxW (by omega) b5 (by omega)).weaken ?_
  intro x3 n6 e6 _ ⟨a6, b6, l6, v6⟩
  refine ⟨by omega, b6, by rw [l6, l5, l4, l3, l2, l1, l0], ?_⟩
  rw [w0, maskOf_getLsbD_zero, v1, rot_ite'] at v2
  rw [w1, maskOf_getLsbD_zero, v3, rot_ite', v2, rotr_rotr] at v4
  rw [w2, maskOf_getLsbD_zero, v5, rot_ite', v4, rotr_rotr] at v6
  rw [v6, turn, bitOff_bits]
  rfl

/-- The past-the-end check: zero only if a tagged word is used before the input's end. -/
theorem wp_pastW {tag : W .mask} {last fin : W .u64} {b : Bool} (ht : tag.id < n) (hl : last.id < n)
    (hf : fin.id < n) (hv : V tag.id = maskOf b) :
    SemWP V g gVal n es (pastW tag last fin) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧
        (V w.id = 0#64 → b = true → (V last.id).toNat < (V fin.id).toNat)) := by
  unfold pastW badBit
  refine (wp_ltW hl hf).step ?_
  intro lt n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_notW b1).step ?_
  intro nl n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_andW (by omega) b2).step ?_
  intro w n3 e3 _ ⟨a3, b3, l3, v3⟩
  refine SemWP.pure fun _ _ _ => ⟨by omega, b3, by rw [l3, l2, l1], fun h hb => ?_⟩
  dsimp only at h
  rw [v3, v2, v1, hv, notM, andM, hb] at h
  simpa using zeroM h

private theorem or_zero {x y : BitVec 64} (h : x ||| y = 0#64) : x = 0#64 ∧ y = 0#64 := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    have := congrArg (fun z => z.getLsbD i) h <;>
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this ⊢ <;> simp [this]

private theorem wp_orAll (xs : List (W .u64)) : ∀ {n : Nat} {es : ESt} {acc : W .u64}, acc.id < n → (∀ x ∈ xs, x.id < n) →
    SemWP V g gVal n es (xs.foldlM (fun acc x => (acc ||w x)) acc) (fun w n' es' =>
      n ≤ n' ∧ w.id < n' ∧ es'.log = es.log ∧ (V w.id = 0#64 → V acc.id = 0#64 ∧ ∀ x ∈ xs, V x.id = 0#64)) := by
  induction xs with
  | nil =>
    intro n es acc ha _
    simp only [List.foldlM_nil]
    exact SemWP.pure fun _ _ _ => ⟨Nat.le_refl _, ha, rfl, fun h => ⟨h, fun x hx => absurd hx List.not_mem_nil⟩⟩
  | cons x xs ih =>
    intro n es acc ha hxs
    simp only [List.foldlM_cons]
    refine (wp_orW ha (hxs x List.mem_cons_self)).step ?_
    intro o n1 e1 _ ⟨a1, b1, l1, v1⟩
    refine (ih b1 (fun y hy => Nat.lt_trans (hxs y (List.mem_cons_of_mem _ hy)) a1)).weaken ?_
    intro w n' e' _ ⟨a, b, l, v⟩
    refine ⟨by omega, b, l.trans l1, fun h0 => ?_⟩
    have h2 := v h0
    rw [v1] at h2
    have h3 := or_zero h2.1
    refine ⟨h3.1, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with e | e
    · subst e; exact h3.2
    · exact h2.2 y e

theorem wp_anyW {on : W .mask} {x : W .u64} {xs : List (W .u64)} {b : Bool} (ho : on.id < n) (hx : x.id < n)
    (hxs : ∀ y ∈ xs, y.id < n) (hv : V on.id = maskOf b) :
    SemWP V g gVal n es (anyW on x xs) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧
        (V w.id = 0#64 → b = true → V x.id = 0#64 ∧ ∀ y ∈ xs, V y.id = 0#64)) := by
  unfold anyW
  refine (wp_orAll xs hx hxs).step ?_
  intro acc n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_andW (b := ⟨on.id⟩) b1 (by dsimp only; omega)).weaken ?_
  intro w n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine ⟨by omega, b2, l2.trans l1, fun h hb => v1 ?_⟩
  dsimp only at v2
  rw [v2, hv, hb, show maskOf true = BitVec.allOnes 64 from rfl, BitVec.and_allOnes] at h
  exact h

/-- The checks that make the record at `own` an access of `addr` or of its tagged form. -/
theorem wp_linkW {recBase own addr addr1 at_ pAddr pNext : W .u64} (h1 : recBase.id < n) (h2 : own.id < n)
    (h3 : addr.id < n) (h4 : addr1.id < n) (h5 : at_.id < n) (h6 : pAddr.id < n) (h7 : pNext.id < n) :
    SemWP V g gVal n es (linkW recBase own addr addr1 at_ pAddr pNext) (fun p n' es' =>
      n < n' ∧ es'.log = es.log ∧ p.1.id < n' ∧ (∀ w ∈ p.2, w.id < n') ∧
      (V p.1.id = 0#64 → (∀ w ∈ p.2, V w.id = 0#64) →
        V addr1.id >>> 1 = V addr.id >>> 1 ∧ V pAddr.id = V addr1.id ∧ V pNext.id = V own.id ∧
          (V recBase.id).toNat ≤ (V at_.id).toNat ∧ (V at_.id).toNat < (V own.id).toNat)) := by
  unfold linkW badBit
  refine (wp_xorW h4 h3).step ?_
  intro z0 n0 e0 _ ⟨a0, b0, l0, v0⟩
  refine (wp_shrW b0).step ?_
  intro z1 n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_xorW (by omega) (by omega)).step ?_
  intro z2 n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_xorW (by omega) (by omega)).step ?_
  intro z3 n3 e3 _ ⟨a3, b3, l3, v3⟩
  refine (wp_ltW (by omega) (by omega)).step ?_
  intro z4 n4 e4 _ ⟨a4, b4, l4, v4⟩
  simp only [sem_pure_bind]
  refine (wp_ltW (by omega) (by omega)).step ?_
  intro lt n5 e5 _ ⟨a5, b5, l5, v5⟩
  refine (wp_notW b5).step ?_
  intro z5 n6 e6 _ ⟨a6, b6, l6, v6⟩
  refine SemWP.pure fun _ _ _ => ⟨by omega, by rw [l6, l5, l4, l3, l2, l1, l0], by dsimp only; omega, ?_, ?_⟩
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with e | e | e | e <;> subst e <;> (try dsimp only) <;> omega
  · intro k1 hz
    have k2 := hz z2 (by simp)
    have k3 := hz z3 (by simp)
    have k4 := hz ⟨z4.id⟩ (by simp)
    have k5 := hz ⟨z5.id⟩ (by simp)
    dsimp only at k1 k4 k5 ⊢
    rw [v2, BitVec.xor_eq_zero_iff] at k2
    rw [v3, BitVec.xor_eq_zero_iff] at k3
    rw [v4] at k4
    rw [v6, v5, notM] at k5
    have k4 := of_decide_eq_false (zeroM k4)
    have k5 : (V at_.id).toNat < (V own.id).toNat := by simpa using zeroM k5
    refine ⟨?_, k2, k3, by omega, k5⟩
    rw [v1, v0] at k1
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := congrArg (fun z => z.getLsbD i) k1
    rw [show ((1 : UInt8).toNat) = 1 from rfl] at this
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at this ⊢
    revert this
    cases (V addr1.id).getLsbD (1 + i) <;> cases (V addr.id).getLsbD (1 + i) <;> simp

end

/-! ## Words of an operand -/

/-- A record at `own` that reads `v` from the aligned word `addr`; if the input ends in that word,
`last` is before the end `fin`. -/
def OneRead (mem : Heap) (recBase own addr fin last v : BitVec 64) : Prop :=
  ∃ key : BitVec 64, Access mem recBase own key v v ∧ key >>> 1 = addr >>> 1 ∧
    (key.getLsbD 0 = true → last.toNat < fin.toNat)

/-- Whether the bytes `cs ..= cs + t1` reach the next aligned word. -/
def crosses (cs t1 : BitVec 64) : Bool := ((cs + t1) ^^^ cs).getLsbD 3

/-- `z` has the bytes `cs ..= cs + t1` of an operand at their positions modulo 8: from RAM, by one
record or two, or from the read-only data at `roBase`. -/
def WindowIs (mem : Heap) (ram : Bool) (recBase own roBase fin cs t1 z : BitVec 64) : Prop :=
  ∃ lo hi : BitVec 64, z = splice lo hi cs ∧
    if ram then
      OneRead mem recBase own (alignW cs) fin (cs + t1) lo ∧
        (crosses cs t1 = true → OneRead mem recBase (own + 2#64) (alignW cs + 8#64) fin (cs + t1) hi)
    else lo = cellWord mem roBase cs ∧ (crosses cs t1 = true → hi = cellWord mem roBase (alignW cs + 8#64))

/-- The cells of the records a window consumes. -/
def windowRecs (ram : Bool) (cs t1 : BitVec 64) : BitVec 64 :=
  if ram then (if crosses cs t1 then 4#64 else 2#64) else 0#64

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt}

/-- The four reads of a record, from the checks of `linkW`. -/
theorem access_of_link {recBase own key after p old : BitVec 64} (h1 : mem own = (key, after))
    (h2 : p = recBase + (mem (own + 1#64)).1 <<< 1) (h3 : mem p = (key, old)) (h4 : (mem (p + 1#64)).2 = own)
    (h5 : recBase.toNat ≤ p.toNat) (h6 : p.toNat < own.toNat) : Access mem recBase own key old after :=
  ⟨h1, p, h2, h3, h4, h5, h6⟩

theorem bwp_operandW {ram on odd : W .mask} {recBase own addr cell : W .u64} {r o d : Bool}
    (h1 : ram.id < n) (h2 : on.id < n) (h3 : recBase.id < n) (h4 : own.id < n) (h5 : addr.id < n) (h6 : cell.id < n)
    (h7 : odd.id < n) (v1 : V ram.id = maskOf r) (v2 : V on.id = maskOf o) (v3 : V odd.id = maskOf d)
    (hro : r = true → o = true) :
    SemBWP mem sponge CallOk V g true n es (operandW ram on recBase own addr cell odd) (fun w n' _ =>
      n < n' ∧ w.val.id < n' ∧ w.tag.id < n' ∧ w.bad0.id < n' ∧ (∀ x ∈ w.bad, x.id < n') ∧
      ∃ t : Bool, V w.tag.id = maskOf t ∧
      (r = true → V w.bad0.id = 0#64 → (∀ x ∈ w.bad, V x.id = 0#64) → ∃ key : BitVec 64,
        Access mem (V recBase.id) (V own.id) key (V w.val.id) (V w.val.id) ∧ key >>> 1 = V addr.id >>> 1 ∧
          t = key.getLsbD 0) ∧
      (r = false → t = false ∧
        (o = true → V w.val.id = if d then (mem (V cell.id)).2 else (mem (V cell.id)).1))) := by
  unfold operandW
  refine bwp_withGuard_bind h2 ?_
  intro g0 n0 e0 a0 _
  rw [v2, maskOf_getLsbD_zero]
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro c n1 e1 _ ⟨a1, b1, _, w1⟩
  refine (bwp_consReadW (p := c.toConsPtr) b1).weaken ?_
  intro ⟨f, s⟩ n2 e2 _ ⟨a2, b2, c2, w2, _⟩
  dsimp only at b2 c2 w2 ⊢
  refine bwp_withGuard_bind (by omega) ?_
  intro g1 n3 e3 a3 _
  rw [v1, maskOf_getLsbD_zero]
  refine (SemBWP.of_semWP (wp_addKW (a := own) (by omega))).step ?_
  intro o1 n4 e4 _ ⟨a4, b4, _, w4⟩
  refine (bwp_consReadW (p := o1.toConsPtr) b4).weaken ?_
  intro ⟨prev, u⟩ n5 e5 _ ⟨a5, b5, c5, w5, _⟩
  dsimp only at b5 c5 w5 ⊢
  refine (SemBWP.of_semWP (wp_shlW b5)).step ?_
  intro ps n6 e6 _ ⟨a6, b6, _, w6⟩
  refine (SemBWP.of_semWP (wp_addW (a := recBase) (b := ps) (by omega) b6)).step ?_
  intro p n7 e7 _ ⟨a7, b7, _, w7⟩
  refine bwp_withGuard_bind (by omega) ?_
  intro g2 n8 e8 a8 _
  rw [v1, maskOf_getLsbD_zero]
  refine (bwp_consReadW (p := p.toConsPtr) (show p.id < n8 by omega)).weaken ?_
  intro ⟨pAddr, old⟩ n9 e9 _ ⟨a9, b9, c9, w9, _⟩
  dsimp only at b9 c9 w9 ⊢
  refine bwp_withGuard_bind (by omega) ?_
  intro g3 n10 e10 a10 _
  rw [v1, maskOf_getLsbD_zero]
  refine (SemBWP.of_semWP (wp_addKW (a := p) (by omega))).step ?_
  intro p1 n11 e11 _ ⟨a11, b11, _, w11⟩
  refine (bwp_consReadW (p := p1.toConsPtr) b11).weaken ?_
  intro ⟨u', pNext⟩ n12 e12 _ ⟨a12, b12, c12, w12, _⟩
  dsimp only at b12 c12 w12 ⊢
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro ro n13 e13 _ ⟨a13, b13, _, w13⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro val n14 e14 _ ⟨a14, b14, _, w14⟩
  refine (SemBWP.of_semWP (wp_linkW (recBase := recBase) (own := own) (addr := addr) (addr1 := f) (at_ := p)
    (pAddr := pAddr) (pNext := pNext) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))).step ?_
  intro ⟨bad0, bad⟩ n15 e15 _ ⟨a15, _, b15, c15, w15⟩
  dsimp only at b15 c15 w15 ⊢
  refine (SemBWP.of_semWP (wp_flagW (k := 0) (by decide) (by omega))).step ?_
  intro tg n16 e16 _ ⟨a16, b16, _, w16⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro tag n17 e17 _ ⟨a17, b17, _, w17⟩
  refine (SemBWP.of_semWP (wp_xorW (a := s) (b := old) (by omega) (by omega))).step ?_
  intro same n18 e18 _ ⟨a18, b18, _, w18⟩
  rw [v1, maskOf_getLsbD_zero] at w1 w14
  rw [v3, maskOf_getLsbD_zero] at w13
  rw [w16, v1, andM] at w17
  refine SemBWP.pure fun _ _ _ => ⟨by omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_,
    _, w17, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact Nat.lt_trans (c15 x h) (by omega)
    · rw [List.mem_singleton.1 h]; exact b18
  · intro hr hz0 hz
    dsimp only at hz0 hz ⊢
    subst hr
    obtain ⟨k1, k2, k3, k4, k5⟩ := w15 hz0 fun x hx => hz x (List.mem_append_left _ hx)
    have ks := hz same (List.mem_append_right _ (List.mem_singleton.2 rfl))
    rw [w18, BitVec.xor_eq_zero_iff] at ks
    obtain ⟨j1, j2⟩ := w2 (by rw [hro rfl]; rfl)
    obtain ⟨j3, _⟩ := w5 rfl
    obtain ⟨j5, j6⟩ := w9 rfl
    obtain ⟨_, j8⟩ := w12 rfl
    simp only [↓reduceIte] at w1 w14
    have jc : V c.toConsPtr.id = V own.id := w1
    rw [jc] at j1 j2
    refine ⟨V f.id, ?_, k1, Bool.and_true _⟩
    rw [w14]
    refine access_of_link (p := V p.id) (Prod.ext j1.symm (j2.symm.trans ks)) ?_ (Prod.ext (j5.symm.trans k2) j6.symm) ?_ k4 k5
    · rw [w7, w6, j3, show V o1.toConsPtr.id = V own.id + 1#64 from w4]; rfl
    · rw [show V p.id + 1#64 = V p1.toConsPtr.id from w11.symm]; exact j8.symm.trans k3
  · intro hr
    subst hr
    refine ⟨Bool.and_false _, fun ho => ?_⟩
    dsimp only
    obtain ⟨j1, j2⟩ := w2 (by rw [ho]; rfl)
    simp only [Bool.false_eq_true, ↓reduceIte] at w1 w14
    have jc : V c.toConsPtr.id = V cell.id := w1
    rw [jc] at j1 j2
    rw [w14, w13, j1, j2]

theorem bwp_storeW {recBase own addr : W .u64} (h1 : recBase.id < n) (h2 : own.id < n) (h3 : addr.id < n) :
    SemBWP mem sponge CallOk V g true n es (storeW recBase own addr) (fun p n' _ =>
      n < n' ∧ p.1.id < n' ∧ p.2.1.id < n' ∧ p.2.2.1.id < n' ∧ (∀ x ∈ p.2.2.2, x.id < n') ∧
      ∃ key : BitVec 64, V p.2.2.1.id = maskOf (key.getLsbD 0) ∧ ((∀ x ∈ p.2.2.2, V x.id = 0#64) →
        Access mem (V recBase.id) (V own.id) key (V p.1.id) (V p.2.1.id) ∧ key >>> 1 = V addr.id >>> 1)) := by
  unfold storeW
  refine (bwp_consReadW (p := own.toConsPtr) h2).step ?_
  intro ⟨f, s⟩ n2 e2 _ ⟨a2, b2, c2, w2, _⟩
  dsimp only at b2 c2 w2 ⊢
  refine (SemBWP.of_semWP (wp_addKW (a := own) (by omega))).step ?_
  intro o1 n4 e4 _ ⟨a4, b4, _, w4⟩
  refine (bwp_consReadW (p := o1.toConsPtr) b4).step ?_
  intro ⟨prev, u⟩ n5 e5 _ ⟨a5, b5, c5, w5, _⟩
  dsimp only at b5 c5 w5 ⊢
  refine (SemBWP.of_semWP (wp_shlW b5)).step ?_
  intro ps n6 e6 _ ⟨a6, b6, _, w6⟩
  refine (SemBWP.of_semWP (wp_addW (a := recBase) (b := ps) (by omega) b6)).step ?_
  intro p n7 e7 _ ⟨a7, b7, _, w7⟩
  refine (bwp_consReadW (p := p.toConsPtr) b7).step ?_
  intro ⟨pAddr, old⟩ n9 e9 _ ⟨a9, b9, c9, w9, _⟩
  dsimp only at b9 c9 w9 ⊢
  refine (SemBWP.of_semWP (wp_addKW (a := p) (by omega))).step ?_
  intro p1 n11 e11 _ ⟨a11, b11, _, w11⟩
  refine (bwp_consReadW (p := p1.toConsPtr) b11).step ?_
  intro ⟨u', pNext⟩ n12 e12 _ ⟨a12, b12, c12, w12, _⟩
  dsimp only at b12 c12 w12 ⊢
  refine (SemBWP.of_semWP (wp_linkW (recBase := recBase) (own := own) (addr := addr) (addr1 := f) (at_ := p)
    (pAddr := pAddr) (pNext := pNext) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))).step ?_
  intro ⟨bad0, bad⟩ n15 e15 _ ⟨a15, _, b15, c15, w15⟩
  dsimp only at b15 c15 w15 ⊢
  refine (SemBWP.of_semWP (wp_flagW (k := 0) (by decide) (by omega))).step ?_
  intro tg n16 e16 _ ⟨a16, b16, _, w16⟩
  refine SemBWP.pure fun _ _ _ => ⟨by omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_,
    V f.id, w16, fun hz => ?_⟩
  · intro x hx
    rcases List.mem_cons.1 hx with h | h
    · rw [h]; omega
    · exact Nat.lt_trans (c15 x h) (by omega)
  · obtain ⟨k1, k2, k3, k4, k5⟩ := w15 (hz _ List.mem_cons_self) fun x hx => hz x (List.mem_cons_of_mem _ hx)
    obtain ⟨j1, j2⟩ := w2 rfl
    obtain ⟨j3, _⟩ := w5 rfl
    obtain ⟨j5, j6⟩ := w9 rfl
    obtain ⟨_, j8⟩ := w12 rfl
    refine ⟨access_of_link (p := V p.id) (Prod.ext j1.symm j2.symm) ?_ (Prod.ext (j5.symm.trans k2) j6.symm) ?_ k4 k5, k1⟩
    · rw [w7, w6, j3, show V o1.toConsPtr.id = V own.id + 1#64 from w4]; rfl
    · rw [show V p.id + 1#64 = V p1.toConsPtr.id from w11.symm]; exact j8.symm.trans k3

/-- **A window.** Where the lane's three checks hold, the window is that of the operand. -/
theorem bwp_windowW {ram on : W .mask} {recBase own roBase fin cs t1 : W .u64} {r o : Bool}
    (h1 : ram.id < n) (h2 : on.id < n) (h3 : recBase.id < n) (h4 : own.id < n) (h5 : roBase.id < n) (h6 : fin.id < n)
    (h7 : cs.id < n) (h8 : t1.id < n) (v1 : V ram.id = maskOf r) (v2 : V on.id = maskOf o)
    (hro : r = true → o = true) :
    SemBWP mem sponge CallOk V g true n es (windowW ram on recBase own roBase fin cs t1) (fun w n' _ =>
      n < n' ∧ w.val.id < n' ∧ w.last.id < n' ∧ w.next.id < n' ∧ (∀ x ∈ w.bad, x.id < n') ∧
      V w.last.id = V cs.id + V t1.id ∧ V w.next.id = V own.id + windowRecs r (V cs.id) (V t1.id) ∧
      ((∀ x ∈ w.bad, V x.id = 0#64) → o = true →
        WindowIs mem r (V recBase.id) (V own.id) (V roBase.id) (V fin.id) (V cs.id) (V t1.id) (V w.val.id))) := by
  unfold windowW
  refine (SemBWP.of_semWP (wp_addW h7 h8)).step ?_
  intro last n1 e1 _ ⟨a1, b1, _, w1⟩
  refine (SemBWP.of_semWP (wp_xorW b1 (by omega))).step ?_
  intro df n2 e2 _ ⟨a2, b2, _, w2⟩
  refine (SemBWP.of_semWP (wp_flagW (k := 3) (by decide) b2)).step ?_
  intro two n3 e3 _ ⟨a3, b3, _, w3⟩
  have w3 : V two.id = maskOf (crosses (V cs.id) (V t1.id)) := by rw [w3, w2, w1]; rfl
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro c7 n4 e4 _ ⟨a4, b4, _, w4⟩
  refine (SemBWP.of_semWP (wp_andW (a := cs) (by omega) b4)).step ?_
  intro addr n5 e5 _ ⟨a5, b5, _, w5⟩
  have w5 : V addr.id = alignW (V cs.id) := by rw [w5, w4]; rfl
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro addr8 n6 e6 _ ⟨a6, b6, _, w6⟩
  refine (SemBWP.of_semWP (wp_addKW (a := own) (by omega))).step ?_
  intro own1 n7 e7 _ ⟨a7, b7, _, w7⟩
  refine (SemBWP.of_semWP (wp_shrW (a := cs) (by omega))).step ?_
  intro s4 n8 e8 _ ⟨a8, b8, _, w8⟩
  refine (SemBWP.of_semWP (wp_addW (a := roBase) (by omega) b8)).step ?_
  intro cl n9 e9 _ ⟨a9, b9, _, w9⟩
  refine (SemBWP.of_semWP (wp_flagW (d := cs) (k := 3) (by decide) (by omega))).step ?_
  intro od n10 e10 _ ⟨a10, b10, _, w10⟩
  refine (bwp_operandW (r := r) (o := o) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) v1 v2 w10
    hro).step ?_
  intro ⟨val0, tag0, bz0, bad0⟩ n11 e11 _ ⟨a11, p1, p2, p3, p4, tb0, pt, p5, p6⟩
  dsimp only at p1 p2 p3 p4 pt p5 p6 ⊢
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro ram1 n12 e12 _ ⟨a12, b12, _, w12⟩
  rw [v1, w3, andM] at w12
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro on1 n13 e13 _ ⟨a13, b13, _, w13⟩
  rw [v2, w3, andM] at w13
  refine (SemBWP.of_semWP (wp_shrW (a := addr8) (by omega))).step ?_
  intro s5 n14 e14 _ ⟨a14, b14, _, w14⟩
  refine (SemBWP.of_semWP (wp_addW (a := roBase) (by omega) b14)).step ?_
  intro cl1 n15 e15 _ ⟨a15, b15, _, w15⟩
  refine (SemBWP.of_semWP (wp_flagW (d := addr8) (k := 3) (by decide) (by omega))).step ?_
  intro od1 n16 e16 _ ⟨a16, b16, _, w16⟩
  refine (bwp_operandW (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w12 w13 w16
    (fun h => by rw [Bool.and_eq_true] at h ⊢; exact ⟨hro h.1, h.2⟩)).step ?_
  intro ⟨val1, tag1, bz1, bad1⟩ n17 e17 _ ⟨a17, q1, q2, q3, q4, tb1, qt, q5, q6⟩
  dsimp only at q1 q2 q3 q4 qt q5 q6 ⊢
  refine (SemBWP.of_semWP (wp_fromW (x := cs) (by omega))).step ?_
  intro h n18 e18 _ ⟨a18, b18, _, w18⟩
  refine (SemBWP.of_semWP (wp_xorW (a := val0) (b := val1) (by omega) (by omega))).step ?_
  intro d0 n19 e19 _ ⟨a19, b19, _, w19⟩
  refine (SemBWP.of_semWP (wp_andW (a := h) (by omega) (by omega))).step ?_
  intro d1 n20 e20 _ ⟨a20, b20, _, w20⟩
  refine (SemBWP.of_semWP (wp_xorW (a := val1) (by omega) (by omega))).step ?_
  intro z n21 e21 _ ⟨a21, b21, _, w21⟩
  have w21 : V z.id = splice (V val0.id) (V val1.id) (V cs.id) := by rw [w21, w20, w19, w18]; rfl
  refine (SemBWP.of_semWP (wp_orW (a := tag0) (b := tag1) (by omega) (by omega))).step ?_
  intro tg n22 e22 _ ⟨a22, b22, _, w22⟩
  rw [pt, qt, orM] at w22
  refine (SemBWP.of_semWP (wp_pastW b22 (by omega) (by omega) w22)).step ?_
  intro past n23 e23 _ ⟨a23, b23, _, w23⟩
  refine (SemBWP.of_semWP (wp_bitW (k := 1) (by decide) (by omega) v1)).step ?_
  intro x1 n24 e24 _ ⟨a24, b24, _, w24⟩
  refine (SemBWP.of_semWP (wp_bitW (k := 1) (by decide) (by omega) w12)).step ?_
  intro x2 n25 e25 _ ⟨a25, b25, _, w25⟩
  refine (SemBWP.of_semWP (wp_bitW (k := 2) (by decide) (by omega) w12)).step ?_
  intro x3 n26 e26 _ ⟨a26, b26, _, w26⟩
  refine (SemBWP.of_semWP (wp_xorW (by omega) b26)).step ?_
  intro x4 n27 e27 _ ⟨a27, b27, _, w27⟩
  refine (SemBWP.of_semWP (wp_xorW (by omega) b27)).step ?_
  intro x5 n28 e28 _ ⟨a28, b28, _, w28⟩
  refine (SemBWP.of_semWP (wp_addW (a := own) (by omega) b28)).step ?_
  intro nx n29 e29 _ ⟨a29, b29, _, w29⟩
  refine (SemBWP.of_semWP (wp_anyW (by omega) (by omega) (fun y hy => Nat.lt_trans (p4 y hy) (by omega)) v1)).step ?_
  intro y0 n30 e30 _ ⟨a30, b30, _, w30⟩
  refine (SemBWP.of_semWP (wp_anyW (by omega) (by omega) (fun y hy => Nat.lt_trans (q4 y hy) (by omega)) w12)).step ?_
  intro y1 n31 e31 _ ⟨a31, b31, _, w31⟩
  refine SemBWP.pure fun _ _ _ => ⟨by omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_, w1, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with e | e | e <;> subst e <;> omega
  · dsimp only
    rw [w29, w28, w27, w26, w25, w24]
    unfold windowRecs
    cases r <;> cases crosses (V cs.id) (V t1.id) <;> rfl
  · intro hz ho
    have hz0 := hz y0 (by simp)
    have hz1 := hz y1 (by simp)
    have hz2 := hz past (by simp)
    refine ⟨V val0.id, V val1.id, w21, ?_⟩
    have w23 := w23 hz2
    rw [w1] at w23
    cases r
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, fun hx => ?_⟩
      · rw [(p6 rfl).2 ho, w9, w8]; rfl
      · rw [(q6 (by rw [hx]; rfl)).2 (by rw [ho, hx]; rfl), w15, w14, w6, w5]; rfl
    · simp only [↓reduceIte]
      refine ⟨?_, fun hx => ?_⟩
      · obtain ⟨k0, k1⟩ := w30 hz0 rfl
        obtain ⟨key, j1, j2, j3⟩ := p5 rfl k0 k1
        rw [w5] at j2
        exact ⟨key, j1, j2, fun hk => w23 (by rw [j3, hk]; rfl)⟩
      · obtain ⟨k0, k1⟩ := w31 hz1 (by rw [hx]; rfl)
        obtain ⟨key, j1, j2, j3⟩ := q5 (by rw [hx]; rfl) k0 k1
        rw [w6, w5] at j2
        rw [w7] at j1
        exact ⟨key, j1, j2, fun hk => w23 (by rw [j3, hk, Bool.or_true])⟩

end

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.bwp_storeW
  PanZk.Zkvm.SbpfChipletSound.bwp_windowW
