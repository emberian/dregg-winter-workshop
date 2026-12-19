import SolanaLift.Path.Lower

/-!
# Lowering the executor's branch conditions to asserted rows

`compileCond ver ins c` asserts the condition `c` a path recorded at a branch: after it, every
witness satisfying the rows makes `c.holds ρ` true (`compileCond_sound`). The two operands are
lowered by `compileE`; a 32-bit condition compares the operands' low halves shifted to the top
(`jcc32_shift`: every 32-bit condition is the 64-bit one on `a <<< 32`, `b <<< 32`), which is
wiring on a bare-word form. Then, for the eleven `JmpCond`s:

* `eq`, `ne`: equal is one row equating the forms, unequal is `assertNonZeroL` of their XOR
  (one carry word, two rows);
* `lt`, `ge`, `gt`, `le`: the carry out of `x + ¬y + 1` (one carry word, two rows);
* `slt`, `sge`, `sgt`, `sle`: the same on the operands with the sign bit flipped (`flipL`, a
  constant XOR; `ilt`, `ile`);
* `set`: not taken is one AND row asserting `x &&& y = 0`, taken is one AND word asserted nonzero.
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf Trjitt.Decompile Trjitt.Decompile.Sym
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256

set_option autoImplicit false

/-! ## Order and sign -/

theorem two63_add_bit (m i : Nat) (hm : m < 2 ^ 63) :
    (2 ^ 63 + m).testBit i = (m.testBit i ^^ decide (i = 63)) := by
  rcases Nat.lt_trichotomy i 63 with h | h | h
  · rw [Nat.testBit_two_pow_add_gt h]; simp [show i ≠ 63 by omega]
  · subst h; rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hm]; rfl
  · have h1 : 2 ^ 63 + m < 2 ^ i := by
      have : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h
      omega
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow (by
      have : 2 ^ 63 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      omega)]
    simp [show i ≠ 63 by omega]
theorem xor63 (n : Nat) (h : n < 2 ^ 64) : n ^^^ 2 ^ 63 = (n + 2 ^ 63) % 2 ^ 64 := by
  by_cases hn : n < 2 ^ 63
  · rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor, Nat.testBit_two_pow, two63_add_bit n i hn]
    by_cases hi : i = 63 <;> simp [hi, eq_comm]
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 ^ 63 + m := ⟨n - 2 ^ 63, by omega⟩
    rw [show 2 ^ 63 + m + 2 ^ 63 = m + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor, Nat.testBit_two_pow, two63_add_bit m i (by omega)]
    by_cases hi : i = 63 <;> simp [hi, eq_comm]
theorem flip_toNat (A : BitVec 64) : (A ^^^ 0x8000000000000000#64).toNat = (A.toNat + 2 ^ 63) % 2 ^ 64 := by
  rw [BitVec.toNat_xor, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl, xor63 _ A.isLt]
theorem shl32_toNat (a : UInt64) : (a <<< 32).toNat = a.toUInt32.toNat * 2 ^ 32 := by
  rw [UInt64.toNat_shiftLeft]
  simp
  omega
theorem int32_toInt (r : UInt32) : (Int32.ofUInt32 r).toInt =
    if 2 ^ 31 ≤ r.toNat then (r.toNat : Int) - 2 ^ 32 else (r.toNat : Int) := by
  show r.toBitVec.toInt = _
  rw [BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide]
  by_cases h : 2 ^ 31 ≤ r.toNat <;> simp [h] <;> omega
theorem int64_toInt (r : UInt64) : (Int64.ofUInt64 r).toInt =
    if 2 ^ 63 ≤ r.toNat then (r.toNat : Int) - 2 ^ 64 else (r.toNat : Int) := by
  show r.toBitVec.toInt = _
  rw [BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide]
  by_cases h : 2 ^ 63 ≤ r.toNat <;> simp [h] <;> omega
theorem jcc32_shift (c : JmpCond) (a b : UInt64) :
    evalJcc32 c a b = evalJcc64 c (a <<< 32) (b <<< 32) := by
  have ha := shl32_toNat a
  have hb := shl32_toNat b
  have ha' := a.toUInt32.toNat_lt
  have hb' := b.toUInt32.toNat_lt
  have hand : (a <<< 32) &&& (b <<< 32) = (a &&& b) <<< 32 := by
    apply UInt64.eq_of_toBitVec_eq
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.shiftLeft_and_distrib]
  have hand32 : a.toUInt32 &&& b.toUInt32 = (a &&& b).toUInt32 := by
    apply UInt32.eq_of_toBitVec_eq
    simp only [UInt32.toBitVec_and, UInt64.toBitVec_toUInt32, UInt64.toBitVec_and, BitVec.setWidth_and]
  have hab := shl32_toNat (a &&& b)
  have hab' := (a &&& b).toUInt32.toNat_lt
  cases c <;> simp only [evalJcc32, evalJcc64]
  · rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, ← UInt32.toNat_inj, ← UInt64.toNat_inj]; omega
  · rw [decide_eq_decide]; simp only [GT.gt, UInt32.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt]; omega
  · rw [decide_eq_decide]; simp only [GE.ge, UInt32.le_iff_toNat_le, UInt64.le_iff_toNat_le]; omega
  · rw [hand, hand32, Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq, ← UInt32.toNat_inj, ← UInt64.toNat_inj, UInt32.toNat_zero,
      UInt64.toNat_zero]
    omega
  · rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq, ← UInt32.toNat_inj, ← UInt64.toNat_inj]; omega
  · rw [decide_eq_decide]
    simp only [GT.gt, Int32.lt_iff_toInt_lt, Int64.lt_iff_toInt_lt, int32_toInt, int64_toInt]
    split <;> split <;> split <;> split <;> omega
  · rw [decide_eq_decide]
    simp only [GE.ge, Int32.le_iff_toInt_le, Int64.le_iff_toInt_le, int32_toInt, int64_toInt]
    split <;> split <;> split <;> split <;> omega
  · rw [decide_eq_decide]; simp only [UInt32.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt]; omega
  · rw [decide_eq_decide]; simp only [UInt32.le_iff_toNat_le, UInt64.le_iff_toNat_le]; omega
  · rw [decide_eq_decide]
    simp only [Int32.lt_iff_toInt_lt, Int64.lt_iff_toInt_lt, int32_toInt, int64_toInt]
    split <;> split <;> split <;> split <;> omega
  · rw [decide_eq_decide]
    simp only [Int32.le_iff_toInt_le, Int64.le_iff_toInt_le, int32_toInt, int64_toInt]
    split <;> split <;> split <;> split <;> omega

theorem ilt (a b : UInt64) : Int64.ofUInt64 a < Int64.ofUInt64 b ↔
    (a.toBitVec ^^^ 0x8000000000000000#64).toNat < (b.toBitVec ^^^ 0x8000000000000000#64).toNat := by
  rw [flip_toNat, flip_toNat, Int64.lt_iff_toInt_lt, int64_toInt, int64_toInt]
  have := a.toNat_lt; have := b.toNat_lt
  show _ ↔ (a.toNat + 2 ^ 63) % 2 ^ 64 < (b.toNat + 2 ^ 63) % 2 ^ 64
  split <;> split <;> omega

theorem ile (a b : UInt64) : Int64.ofUInt64 a ≤ Int64.ofUInt64 b ↔
    ¬ (b.toBitVec ^^^ 0x8000000000000000#64).toNat < (a.toBitVec ^^^ 0x8000000000000000#64).toNat := by
  rw [flip_toNat, flip_toNat, Int64.le_iff_toInt_le, int64_toInt, int64_toInt]
  have := a.toNat_lt; have := b.toNat_lt
  show _ ↔ ¬ (b.toNat + 2 ^ 63) % 2 ^ 64 < (a.toNat + 2 ^ 63) % 2 ^ 64
  split <;> split <;> omega

theorem dec_iff {p q : Prop} [Decidable p] [Decidable q] {t : Bool} (h : q ↔ p) (ht : decide p = t) :
    decide q = t := by rw [← ht]; exact decide_eq_decide.mpr h

theorem dec_not {p q : Prop} [Decidable p] [Decidable q] {t : Bool} (h : q ↔ ¬ p)
    (ht : decide p = !t) : decide q = t := by
  cases t <;> simp_all


/-! ## Assertions -/

/-- Assert `l ≠ 0`: the carry out of `l + (2^64 - 1)`. One word, two rows. -/
def assertNonZeroL (l : SlabLin) : SlabM Unit := do
  let c ← allocPrivWord
  emitRows [carryRow l (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero c.idx,
    topBitRow .always c.idx 1#64]

theorem assertNonZeroL_noPub (l : SlabLin) : NoPub (assertNonZeroL l) :=
  NoPub.bind noPub_alloc fun _ => noPub_emitRows _

theorem assertNonZeroL_sound (w : Nat → BitVec 64) (l : SlabLin) :
    SlabSound w (assertNonZeroL l) (fun _ => l.eval w ≠ 0#64) := by
  unfold assertNonZeroL
  apply (allocPrivWord_sound w).step; intro c _
  refine (emitRows_sound w _).weaken fun _ h => ?_
  have hc := (carryRow_spec (fun i hi => by rw [eval_zero]; exact zero_bits i hi)
    (h _ List.mem_cons_self)).1
  have ht := topBitRow_sound (h _ (List.mem_cons_of_mem _ List.mem_cons_self)) trivial
  rw [ht, eval_const, eval_zero, show ((0#64).getLsbD 0).toNat = 0 from rfl,
    BitVec.toNat_allOnes] at hc
  intro hz
  rw [hz] at hc
  simp at hc

/-- Assert `(x < y) = lt` (unsigned): the carry out of `x + ¬y + 1`. One word, two rows. -/
def assertLtL (x y : SlabLin) (lt : Bool) : SlabM Unit := do
  let c ← allocPrivWord
  emitRows [carryRow x y.not (SlabLin.const 1#64) c.idx,
    topBitRow .always c.idx (if lt then 0#64 else 1#64)]

theorem assertLtL_noPub (x y : SlabLin) (lt : Bool) : NoPub (assertLtL x y lt) :=
  NoPub.bind noPub_alloc fun _ => noPub_emitRows _

theorem assertLtL_sound (w : Nat → BitVec 64) (x y : SlabLin) (lt : Bool) :
    SlabSound w (assertLtL x y lt) (fun _ => decide ((x.eval w).toNat < (y.eval w).toNat) = lt) := by
  unfold assertLtL
  apply (allocPrivWord_sound w).step; intro c _
  refine (emitRows_sound w _).weaken fun _ h => ?_
  have hc := (carryRow_spec (fun i hi => by rw [eval_const]; exact one_bits i hi)
    (h _ List.mem_cons_self)).1
  have ht := topBitRow_sound (h _ (List.mem_cons_of_mem _ List.mem_cons_self)) trivial
  rw [eval_not, eval_const, show ((1#64).getLsbD 0).toNat = 1 from rfl] at hc
  have hiff := lt_iff_no_carry hc
  cases lt
  · rw [ht] at hiff
    simp only [Bool.false_eq_true, ite_false] at hiff
    have : ¬ (x.eval w).toNat < (y.eval w).toNat := fun h' => by
      have := hiff.mpr h'
      simp at this
    simp [this]
  · rw [ht] at hiff
    simp only [ite_true] at hiff
    simp [hiff.mp rfl]

/-- Assert `(x = y) = eq`. -/
def assertEqL (x y : SlabLin) (eq : Bool) : SlabM Unit :=
  if eq then emitRow (SlabAndRow.eqLin x y) else assertNonZeroL (x.xor y)

theorem assertEqL_noPub (x y : SlabLin) (eq : Bool) : NoPub (assertEqL x y eq) := by
  unfold assertEqL; split
  · exact noPub_emitRow _
  · exact assertNonZeroL_noPub _

theorem assertEqL_sound (w : Nat → BitVec 64) (x y : SlabLin) (eq : Bool) :
    SlabSound w (assertEqL x y eq) (fun _ => decide (x.eval w = y.eval w) = eq) := by
  unfold assertEqL
  cases eq
  · refine (assertNonZeroL_sound w _).weaken fun _ h => ?_
    rw [eval_xor] at h
    simp only [decide_eq_false_iff_not]
    intro he
    exact h (by rw [he, BitVec.xor_self])
  · refine (emitRow_sound w _).weaken fun _ h => ?_
    simpa [eqLin_sat_iff] using h

/-- Assert `(x &&& y ≠ 0) = nz`: not taken is one AND row, taken one AND word asserted nonzero. -/
def assertAndL (x y : SlabLin) (nz : Bool) : SlabM Unit :=
  if nz then do
    let v ← andL x y
    assertNonZeroL v
  else emitRow ⟨x, y, SlabLin.zero⟩

theorem assertAndL_noPub (x y : SlabLin) (nz : Bool) : NoPub (assertAndL x y nz) := by
  unfold assertAndL; split
  · exact NoPub.bind (andL_noPub _ _) fun _ => assertNonZeroL_noPub _
  · exact noPub_emitRow _

theorem assertAndL_sound (w : Nat → BitVec 64) (x y : SlabLin) (nz : Bool) :
    SlabSound w (assertAndL x y nz) (fun _ => decide (x.eval w &&& y.eval w ≠ 0#64) = nz) := by
  unfold assertAndL
  cases nz
  · refine (emitRow_sound w _).weaken fun _ h => ?_
    rw [andZero_sat_iff] at h
    simp [h]
  · apply (andL_sound w x y).step; intro v hv
    refine (assertNonZeroL_sound w v).weaken fun _ h => ?_
    rw [hv] at h
    simp [h]

/-- The sign bit flipped: signed order is the unsigned order of the flipped values (`ilt`). -/
def flipL (l : SlabLin) : SlabLin := l.xor (SlabLin.const 0x8000000000000000#64)

theorem eval_flipL (w : Nat → BitVec 64) (l : SlabLin) :
    (flipL l).eval w = l.eval w ^^^ 0x8000000000000000#64 := by
  rw [flipL, eval_xor, eval_const]

/-! ## Conditions -/

/-- Assert the 64-bit condition `c` on `x`, `y` is `t`. -/
def jcc64W (c : JmpCond) (x y : SlabLin) (t : Bool) : SlabM Unit :=
  match c with
  | .eq => assertEqL x y t
  | .ne => assertEqL x y (!t)
  | .lt => assertLtL x y t
  | .ge => assertLtL x y (!t)
  | .gt => assertLtL y x t
  | .le => assertLtL y x (!t)
  | .slt => assertLtL (flipL x) (flipL y) t
  | .sge => assertLtL (flipL x) (flipL y) (!t)
  | .sgt => assertLtL (flipL y) (flipL x) t
  | .sle => assertLtL (flipL y) (flipL x) (!t)
  | .set => assertAndL x y t

theorem jcc64W_noPub (c : JmpCond) (x y : SlabLin) (t : Bool) : NoPub (jcc64W c x y t) := by
  cases c
  all_goals first
    | exact assertEqL_noPub _ _ _
    | exact assertLtL_noPub _ _ _
    | exact assertAndL_noPub _ _ _

theorem beq_dec (a b : UInt64) : (a == b) = decide (a.toBitVec = b.toBitVec) := by
  by_cases h : a = b
  · subst h; simp
  · have : a.toBitVec ≠ b.toBitVec := fun e => h (UInt64.eq_of_toBitVec_eq e)
    simp [h, this]

theorem bne_eq_not_beq (a b : UInt64) : (a != b) = !(a == b) := rfl

theorem bne0 (z : UInt64) : (z != 0) = decide (z.toBitVec ≠ 0#64) := by
  by_cases hz : z = 0
  · subst hz; rfl
  · have : z.toBitVec ≠ 0#64 := fun e => hz (UInt64.eq_of_toBitVec_eq e)
    simp [hz, this]

theorem toNat_bv (a : UInt64) : a.toBitVec.toNat = a.toNat := rfl

theorem jcc64W_sound (w : Nat → BitVec 64) (c : JmpCond) (x y : SlabLin) (a b : UInt64) (t : Bool)
    (hx : x.eval w = a.toBitVec) (hy : y.eval w = b.toBitVec) :
    SlabSound w (jcc64W c x y t) (fun _ => evalJcc64 c a b = t) := by
  have hlt : a < b ↔ (x.eval w).toNat < (y.eval w).toNat := by
    rw [hx, hy, toNat_bv, toNat_bv]; exact UInt64.lt_iff_toNat_lt
  have hgt : b < a ↔ (y.eval w).toNat < (x.eval w).toNat := by
    rw [hx, hy, toNat_bv, toNat_bv]; exact UInt64.lt_iff_toNat_lt
  cases c with
  | eq =>
    refine (assertEqL_sound w x y t).weaken fun _ h => ?_
    show (a == b) = t
    rw [beq_dec, ← hx, ← hy]
    exact h
  | ne =>
    refine (assertEqL_sound w x y _).weaken fun _ h => ?_
    show (a != b) = t
    rw [bne_eq_not_beq, beq_dec, ← hx, ← hy, h, Bool.not_not]
  | lt =>
    refine (assertLtL_sound w x y t).weaken fun _ h => ?_
    exact dec_iff hlt h
  | ge =>
    refine (assertLtL_sound w x y _).weaken fun _ h => ?_
    exact dec_not (by rw [← hlt]; exact UInt64.not_lt.symm) h
  | gt =>
    refine (assertLtL_sound w y x t).weaken fun _ h => ?_
    exact dec_iff hgt h
  | le =>
    refine (assertLtL_sound w y x _).weaken fun _ h => ?_
    exact dec_not (by rw [← hgt]; exact UInt64.not_lt.symm) h
  | slt =>
    refine (assertLtL_sound w _ _ t).weaken fun _ h => ?_
    simp only [evalJcc64]
    exact dec_iff (by rw [eval_flipL, eval_flipL, hx, hy]; exact ilt a b) h
  | sge =>
    refine (assertLtL_sound w _ _ _).weaken fun _ h => ?_
    simp only [evalJcc64]
    exact dec_not (by rw [eval_flipL, eval_flipL, hx, hy]; exact ile b a) h
  | sgt =>
    refine (assertLtL_sound w _ _ t).weaken fun _ h => ?_
    simp only [evalJcc64]
    exact dec_iff (by rw [eval_flipL, eval_flipL, hx, hy]; exact ilt b a) h
  | sle =>
    refine (assertLtL_sound w _ _ _).weaken fun _ h => ?_
    simp only [evalJcc64]
    exact dec_not (by rw [eval_flipL, eval_flipL, hx, hy]; exact ile a b) h
  | set =>
    refine (assertAndL_sound w x y t).weaken fun _ h => ?_
    show (a &&& b != 0) = t
    rw [bne0, ← h, hx, hy, UInt64.toBitVec_and]

/-- A 32-bit comparison reads the low halves: shift them to the top. -/
def liftW (w32 : Bool) (l : SlabLin) : SlabM SlabLin := if w32 then shiftW (.sll 32) l else pure l

theorem liftW_noPub (w32 : Bool) (l : SlabLin) : NoPub (liftW w32 l) := by
  unfold liftW; split
  · exact shiftW_noPub _ _
  · exact NoPub.pure _

theorem liftW_sound (w : Nat → BitVec 64) (w32 : Bool) (l : SlabLin) (a : UInt64)
    (hl : l.eval w = a.toBitVec) :
    SlabSound w (liftW w32 l) (fun r => r.eval w = (if w32 then a <<< 32 else a).toBitVec) := by
  unfold liftW
  cases w32
  · exact SlabSound.pure w _ hl
  · refine (shiftW_sound w _ (sll_linear 32) l).weaken fun r h => ?_
    have h32 : ((32 : UInt64).toBitVec % (64 : BitVec 64)).toNat = 32 := by decide
    rw [h, eval_sll _ _ (by decide), hl]
    simp only [ite_true]
    rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', h32]
    rfl

/-- Assert the recorded condition, lowering its operands with sharing; returns the held forms
for the rest of the path. -/
def compileCond (ver : Version) (ins : Inputs) : Cond → SlabM Inputs
  | .jcc w32 c a b t => do
    let x ← shareE ver ins a
    let y ← shareE ver x.2 b
    let x' ← liftW w32 x.1
    let y' ← liftW w32 y.1
    jcc64W c x' y' t
    return y.2
  | .call _ => pure ins

def Cond.isCall : Cond → Bool
  | .call _ => true
  | _ => false

/-- The words a call record publishes as its request to the hash coprocessor and the curve
sidecar (`PathSpec.reqs`): its message bytes, its four digest words and its curve word. -/
def callWords (c : Call) : List E := c.msg ++ (List.range 5).map fun i => .var (c.out + i)

/-- The conditions the path circuit lowers when `keys` are held: a comparison whose operands are
both `Supported`, whose rows `compileCond` asserts; a call record whose request words are all
`Supported`, which the path circuit publishes (`PathSpec.reqs`) and the receiver's `ReqsHold`
states the meaning of. -/
def CondSupported (keys : List E) : Cond → Bool
  | .jcc _ _ a b _ => Supported keys a && Supported keys b
  | .call c => (callWords c).all (Supported keys)

theorem CondSupported_mono {keys keys' : List E} (hk : ∀ k ∈ keys, k ∈ keys') :
    ∀ c : Cond, CondSupported keys c = true → CondSupported keys' c = true
  | .jcc _ _ a b _, h => by
    simp only [CondSupported, Bool.and_eq_true] at h ⊢
    exact ⟨Supported_mono hk a h.1, Supported_mono hk b h.2⟩
  | .call _, h => by
    simp only [CondSupported, List.all_eq_true] at h ⊢
    exact fun e he => Supported_mono hk e (h e he)

theorem compileCond_noPub (ver : Version) (ins : Inputs) (c : Cond) : NoPub (compileCond ver ins c) := by
  cases c
  case call => exact NoPub.pure _
  exact NoPub.bind (shareE_noPub _ _ _) fun _ => NoPub.bind (shareE_noPub _ _ _) fun _ =>
    NoPub.bind (liftW_noPub _ _) fun _ => NoPub.bind (liftW_noPub _ _) fun _ =>
    NoPub.bind (jcc64W_noPub _ _ _ _) fun _ => NoPub.pure _

/-- **A lowered comparison holds.** For every witness satisfying the rows, under held forms that
hold their expressions' values in `ρ` (`hins`, discharged by the path circuit from its input
words) and `ρ` of version `ver` (`hver`). The returned forms hold their values too. A call record
asserts no row here: its meaning comes from its published request (`PathSpec.reqs`, `ReqsHold`). -/
theorem compileCond_sound (w : Nat → BitVec 64) (ver : Version) (ρ : Env) (hver : ρ.ver = ver)
    (ins : Inputs) (hins : InputsHold w ρ ins) (c : Cond) (hs : CondSupported (ins.map Prod.fst) c = true) :
    SlabSound w (compileCond ver ins c) (fun ins' => (Cond.isCall c = false → c.holds ρ) ∧ Grows w ρ ins ins') := by
  cases c with
  | jcc w32 jc a b t =>
    simp only [CondSupported, Bool.and_eq_true] at hs
    apply (shareE_sound w ver ρ hver ins hins a hs.1).step; intro x hx
    apply (shareE_sound w ver ρ hver x.2 hx.2.1 b (Supported_mono hx.2.2 b hs.2)).step; intro y hy
    apply (liftW_sound w w32 x.1 _ hx.1).step; intro x' hx'
    apply (liftW_sound w w32 y.1 _ hy.1).step; intro y' hy'
    apply (jcc64W_sound w jc x' y' _ _ t hx' hy').step; intro _ h
    refine SlabSound.pure w _ ⟨fun _ => ?_, hx.2.trans hy.2⟩
    show evalJcc w32 jc (a.eval ρ) (b.eval ρ) = t
    unfold evalJcc
    cases w32
    · exact h
    · rw [jcc32_shift]; exact h
  | call => exact SlabSound.pure w _ ⟨fun h => (Bool.noConfusion h : False).elim, Grows.refl hins⟩

end SolanaLift.Path
