import PanZk.Zkvm.Word256Mul
import Dsig.Compiler.SlabMask

/-!
# One-word gadgets for lowering sBPF expressions

A 64-bit value is one `SlabLin`: a `GF(2)`-linear form over witness words. Linear work (XOR,
constants, shifts by a constant of a form whose terms are bare words) is a new form and costs
no word and no row. A word is committed only for the result of a relation that is not linear:

| gadget              | words | AND rows | multiplication rows | value                           |
|---------------------|-------|----------|---------------------|---------------------------------|
| `shiftW op l`       | 0 (1) | 0 (1)    | 0                   | `op` applied to `l`             |
| `andL a b`          | 1 (0) | 1 (0)    | 0                   | `a &&& b`                       |
| `orL a b`           | 1     | 1        | 0                   | `a ||| b`                       |
| `addL a b cin`      | 1     | 1        | 0                   | `a + b + cin` and its carry out |
| `mulL a b`          | 2     | 0        | 1                   | the low and high product words  |
| `zextL t`           | 0 (1) | 0 (1)    | 0                   | low 32 bits of `t`, zero-filled |
| `sextL t`           | 0 (1) | 0 (1)    | 0                   | low 32 bits of `t`, sign-filled |

An AND with a constant side, zero and sign extension, and a shift of a form whose terms are
shifted are selections of bits: each term's operation followed by them is one operation
(`Dsig.Compiler.SlabMask`: `SlabLin.andConst?`, `SlabLin.shift?`, `SlabShiftOp.sext32`) whenever
the selection is a rotation or signed field masked by a periodic run, and then they cost nothing.
Only otherwise is a word committed (the parenthesized cost).

`NoPub` says a builder publishes nothing; every gadget here satisfies it, so a path circuit can
allocate its public words first and know where they are.
-/

namespace SolanaLift.Path
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256

set_option autoImplicit false

/-! ## Builders that publish nothing -/

def NoPub {α : Type} (m : SlabM α) : Prop := ∀ s, (m.run s).2.pubIoRev = s.pubIoRev

theorem NoPub.pure {α : Type} (a : α) : NoPub (Pure.pure a : SlabM α) := fun _ => rfl

theorem NoPub.bind {α β : Type} {m : SlabM α} {k : α → SlabM β} (hm : NoPub m)
    (hk : ∀ a, NoPub (k a)) : NoPub (m >>= k) := by
  intro s
  simp only [SlabM.run_bind]
  rw [hk, hm]

theorem noPub_alloc : NoPub allocPrivWord := fun _ => rfl
theorem noPub_emitRow (r : SlabAndRow) : NoPub (emitRow r) := fun _ => rfl
theorem noPub_emitRows (rs : List SlabAndRow) : NoPub (emitRows rs) := fun _ => rfl
theorem noPub_emitMulRow (r : SlabMul64Row) : NoPub (emitMulRow r) := fun _ => rfl
theorem noPub_asWordW (l : SlabLin) : NoPub (asWordW l) := asWordW_pubIoRev l

/-! ## Shifts of linear forms -/

/-- A shift op that distributes over XOR. -/
def ShiftLinear (op : SlabShiftOp) : Prop :=
  ∀ a b : BitVec 64, op.eval (a ^^^ b) = op.eval a ^^^ op.eval b

theorem sll_linear (s : UInt8) : ShiftLinear (.sll s) := by
  intro a b
  simp only [SlabShiftOp.eval]
  split
  · simp
  · exact BitVec.shiftLeft_xor_distrib a b _

theorem srl_linear (s : UInt8) : ShiftLinear (.srl s) := by
  intro a b
  simp only [SlabShiftOp.eval]
  split
  · simp
  · exact BitVec.ushiftRight_xor_distrib a b _

theorem sar_linear (s : UInt8) : ShiftLinear (.sar s) := by
  intro a b
  exact BitVec.sshiftRight_xor_distrib a b _

/-- Every term of the form is a bare word. -/
def idTerms (l : SlabLin) : Bool := l.terms.all (·.2 == .id)

/-- The form `op` applied termwise. -/
def shiftBy (op : SlabShiftOp) (l : SlabLin) : SlabLin :=
  ⟨op.eval l.constWord, l.terms.map fun t => (t.1, op)⟩

theorem foldl_shiftBy (w : Nat → BitVec 64) (op : SlabShiftOp) (hop : ShiftLinear op) :
    ∀ (ts : List (Nat × SlabShiftOp)) (c : BitVec 64), (∀ t ∈ ts, t.2 = .id) →
      (ts.map fun t => (t.1, op)).foldl (fun acc t => acc ^^^ t.2.eval (w t.1)) (op.eval c) =
        op.eval (ts.foldl (fun acc t => acc ^^^ t.2.eval (w t.1)) c)
  | [], _, _ => rfl
  | t :: ts, c, h => by
    simp only [List.map_cons, List.foldl_cons]
    have ht : t.2 = .id := h t List.mem_cons_self
    rw [ht, eval_id, ← hop]
    exact foldl_shiftBy w op hop ts _ fun u hu => h u (List.mem_cons_of_mem _ hu)

theorem eval_shiftBy (w : Nat → BitVec 64) (op : SlabShiftOp) (hop : ShiftLinear op)
    (l : SlabLin) (hl : idTerms l = true) : (shiftBy op l).eval w = op.eval (l.eval w) := by
  unfold idTerms at hl
  rw [List.all_eq_true] at hl
  exact foldl_shiftBy w op hop l.terms l.constWord fun t ht => by
    have := hl t ht
    simpa using this

/-- `op` applied to the value of `l`: termwise when every term of `l` is a bare word, else on
one committed word holding `l`. -/
def shiftW (op : SlabShiftOp) (l : SlabLin) : SlabM SlabLin :=
  if idTerms l then pure (shiftBy op l) else
    match l.shift? op with
    | some l' => pure l'
    | none => do
      let i ← asWordW l
      return SlabLin.shift i op

theorem shiftW_sound (w : Nat → BitVec 64) (op : SlabShiftOp) (hop : ShiftLinear op)
    (l : SlabLin) : SlabSound w (shiftW op l) (fun r => r.eval w = op.eval (l.eval w)) := by
  unfold shiftW
  split
  · exact SlabSound.pure w _ (eval_shiftBy w op hop l (by assumption))
  · split
    · exact SlabSound.pure w _ (SlabLin.shift?_eval (by assumption) w)
    · apply (asWordW_sound w l).step; intro i hi
      apply SlabSound.pure
      rw [eval_shift, hi]

theorem shiftW_noPub (op : SlabShiftOp) (l : SlabLin) : NoPub (shiftW op l) := by
  unfold shiftW
  split
  · exact NoPub.pure _
  · split
    · exact NoPub.pure _
    · exact NoPub.bind (noPub_asWordW l) fun _ => NoPub.pure _

theorem uint8_ofNat_toNat {r : Nat} (h : r < 256) : (UInt8.ofNat r).toNat = r := by
  rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt h

theorem eval_sll' {s : Nat} (h : s < 64) (x : BitVec 64) :
    (SlabShiftOp.sll (UInt8.ofNat s)).eval x = x <<< s := by
  rw [eval_sll _ _ (by rw [uint8_ofNat_toNat (by omega)]; exact h), uint8_ofNat_toNat (by omega)]

theorem eval_srl' {s : Nat} (h : s < 64) (x : BitVec 64) :
    (SlabShiftOp.srl (UInt8.ofNat s)).eval x = x >>> s := by
  rw [eval_srl _ _ (by rw [uint8_ofNat_toNat (by omega)]; exact h), uint8_ofNat_toNat (by omega)]

theorem eval_sar' {s : Nat} (h : s < 64) (x : BitVec 64) :
    (SlabShiftOp.sar (UInt8.ofNat s)).eval x = x.sshiftRight s := by
  show x.sshiftRight (min (UInt8.ofNat s).toNat 63) = _
  rw [uint8_ofNat_toNat (by omega)]
  by_cases hs : s ≤ 63
  · rw [Nat.min_eq_left hs]
  · omega

/-! ## AND and OR -/

/-- `a &&& b` as a form when one side is a constant: the other side's terms masked
(`SlabLin.andConst?`). -/
def andConstForm? (a b : SlabLin) : Option SlabLin :=
  if b.terms.isEmpty then a.andConst? b.constWord
  else if a.terms.isEmpty then b.andConst? a.constWord
  else none

theorem eval_of_isEmpty {l : SlabLin} (h : l.terms.isEmpty = true) (w : Nat → BitVec 64) :
    l.eval w = l.constWord := by
  rcases l with ⟨c, ts⟩
  cases ts with
  | nil => rfl
  | cons => cases h

theorem andConstForm?_eval {a b l : SlabLin} (h : andConstForm? a b = some l) (w : Nat → BitVec 64) :
    l.eval w = a.eval w &&& b.eval w := by
  unfold andConstForm? at h
  split at h
  · rename_i hb
    rw [SlabLin.andConst?_eval h w, eval_of_isEmpty (l := b) hb w]
  · split at h
    · rename_i ha
      rw [SlabLin.andConst?_eval h w, eval_of_isEmpty (l := a) ha w, BitVec.and_comm]
    · cases h

theorem andConstForm?_terms {a b l : SlabLin} (h : andConstForm? a b = some l) :
    ∀ t ∈ l.terms, ∃ t0 ∈ a.terms ++ b.terms, t0.1 = t.1 := by
  unfold andConstForm? at h
  split at h
  · intro t ht
    obtain ⟨t0, h0, he⟩ := SlabLin.andConst?_terms h t ht
    exact ⟨t0, List.mem_append_left _ h0, he⟩
  · split at h
    · intro t ht
      obtain ⟨t0, h0, he⟩ := SlabLin.andConst?_terms h t ht
      exact ⟨t0, List.mem_append_right _ h0, he⟩
    · cases h

/-- `a &&& b`: with a constant side, the other side's terms masked and no word
(`andConstForm?`); else a committed word. -/
def andL (a b : SlabLin) : SlabM SlabLin :=
  match andConstForm? a b with
  | some l => pure l
  | none => do
    let v ← allocPrivWord
    emitRow ⟨a, b, v.lin⟩
    return v.lin

theorem andL_sound (w : Nat → BitVec 64) (a b : SlabLin) :
    SlabSound w (andL a b) (fun r => r.eval w = a.eval w &&& b.eval w) := by
  unfold andL
  split
  · exact SlabSound.pure w _ (andConstForm?_eval (by assumption) w)
  · apply (allocPrivWord_sound w).step; intro v _
    apply (emitRow_sound w _).step; intro _ h
    apply SlabSound.pure
    simp only [SlabAndRow.Sat, WWord.eval_lin] at h ⊢
    exact (BitVec.xor_eq_zero_iff.1 h).symm

theorem andL_noPub (a b : SlabLin) : NoPub (andL a b) := by
  unfold andL
  split
  · exact NoPub.pure _
  · exact NoPub.bind noPub_alloc fun _ => NoPub.bind (noPub_emitRow _) fun _ => NoPub.pure _

/-- `a ||| b` as `a ⊕ b ⊕ (a &&& b)`: one committed word. -/
def orL (a b : SlabLin) : SlabM SlabLin := do
  let v ← andL a b
  return (a.xor b).xor v

theorem orL_sound (w : Nat → BitVec 64) (a b : SlabLin) :
    SlabSound w (orL a b) (fun r => r.eval w = a.eval w ||| b.eval w) := by
  unfold orL
  apply (andL_sound w a b).step; intro v hv
  apply SlabSound.pure
  rw [eval_xor, eval_xor, hv, or_eq_xor_and]

theorem orL_noPub (a b : SlabLin) : NoPub (orL a b) :=
  NoPub.bind (andL_noPub a b) fun _ => NoPub.pure _

/-! ## Addition and the carry out -/

/-- `a + b + cin` (`cin` worth `0` or `1`): the sum as a linear form over one committed carry
word, and that word, whose top bit is the carry out. -/
def addL (a b cin : SlabLin) : SlabM (SlabLin × Nat) := do
  let c ← allocPrivWord
  emitRow (carryRow a b cin c.idx)
  return ((a.xor b).xor ((sl1 c.idx).xor cin), c.idx)

theorem addL_noPub (a b cin : SlabLin) : NoPub (addL a b cin) :=
  NoPub.bind noPub_alloc fun _ => NoPub.bind (noPub_emitRow _) fun _ => NoPub.pure _

theorem addL_sound (w : Nat → BitVec 64) (a b cin : SlabLin)
    (hcin : ∀ i, 0 < i → (cin.eval w).getLsbD i = false) :
    SlabSound w (addL a b cin) (fun r =>
      (r.1.eval w).toNat =
        ((a.eval w).toNat + (b.eval w).toNat + ((cin.eval w).getLsbD 0).toNat) % 2 ^ 64 ∧
      (w r.2 >>> 63).toNat =
        if 2 ^ 64 ≤ (a.eval w).toNat + (b.eval w).toNat + ((cin.eval w).getLsbD 0).toNat
        then 1 else 0) := by
  unfold addL
  apply (allocPrivWord_sound w).step; intro c _
  apply (emitRow_sound w _).step; intro _ h
  apply SlabSound.pure
  have hs := carryRow_spec hcin h
  refine ⟨?_, hs.1⟩
  rw [eval_xor, eval_xor, eval_xor, eval_sl1]
  exact hs.2

/-- `a + b` modulo `2 ^ 64`. -/
def add64 (a b : SlabLin) : SlabM SlabLin := do
  let r ← addL a b SlabLin.zero
  return r.1

theorem add64_noPub (a b : SlabLin) : NoPub (add64 a b) :=
  NoPub.bind (addL_noPub _ _ _) fun _ => NoPub.pure _

theorem add64_sound (w : Nat → BitVec 64) (a b : SlabLin) :
    SlabSound w (add64 a b) (fun r => r.eval w = a.eval w + b.eval w) := by
  unfold add64
  apply (addL_sound w a b SlabLin.zero (fun i hi => by rw [eval_zero]; exact zero_bits i hi)).step
  intro r ⟨hv, _⟩
  apply SlabSound.pure
  apply BitVec.eq_of_toNat_eq
  rw [hv, BitVec.toNat_add, eval_zero]
  rfl

/-- `a - b` modulo `2 ^ 64`, as `a + ¬b + 1`. -/
def sub64 (a b : SlabLin) : SlabM SlabLin := do
  let r ← addL a b.not (SlabLin.const 1#64)
  return r.1

theorem sub64_noPub (a b : SlabLin) : NoPub (sub64 a b) :=
  NoPub.bind (addL_noPub _ _ _) fun _ => NoPub.pure _

theorem sub64_sound (w : Nat → BitVec 64) (a b : SlabLin) :
    SlabSound w (sub64 a b) (fun r => r.eval w = a.eval w - b.eval w) := by
  unfold sub64
  apply (addL_sound w a b.not (SlabLin.const 1#64)
    (fun i hi => by rw [eval_const]; exact one_bits i hi)).step
  intro r ⟨hv, _⟩
  apply SlabSound.pure
  apply BitVec.eq_of_toNat_eq
  rw [hv, BitVec.toNat_sub, eval_not, eval_const, BitVec.toNat_not]
  have ha := (a.eval w).isLt
  have hb := (b.eval w).isLt
  have h1 : ((1#64).getLsbD 0).toNat = 1 := rfl
  rw [h1]
  congr 1
  omega

/-! ## Multiplication -/

/-- The low and high words of the 128-bit product: one multiplication row on four bare words (an
operand that is not one word is committed first, `asWordW`), as a lane's multiplier proves it and
as `Dsig.Compiler.SlabCall.Def.mul` defines its result words. -/
def mulL (a b : SlabLin) : SlabM (SlabLin × SlabLin) := do
  let i ← asWordW a
  let j ← asWordW b
  let lo ← allocPrivWord
  let hi ← allocPrivWord
  emitMulRow ⟨SlabLin.word i, SlabLin.word j, lo.lin, hi.lin⟩
  return (lo.lin, hi.lin)

theorem mulL_noPub (a b : SlabLin) : NoPub (mulL a b) :=
  NoPub.bind (noPub_asWordW _) fun _ => NoPub.bind (noPub_asWordW _) fun _ =>
  NoPub.bind noPub_alloc fun _ => NoPub.bind noPub_alloc fun _ =>
    NoPub.bind (noPub_emitMulRow _) fun _ => NoPub.pure _

theorem mulL_sound (w : Nat → BitVec 64) (a b : SlabLin) :
    SlabSound w (mulL a b) (fun r => r.1.eval w = a.eval w * b.eval w ∧
      (r.2.eval w).toNat = (a.eval w).toNat * (b.eval w).toNat / 2 ^ 64) := by
  unfold mulL
  apply (asWordW_sound w a).step; intro i hi'
  apply (asWordW_sound w b).step; intro j hj
  apply (allocPrivWord_sound w).step; intro lo _
  apply (allocPrivWord_sound w).step; intro hi _
  apply (emitMulRow_sound w _).step; intro _ h
  apply SlabSound.pure
  simp only [SlabMul64Row.Sat, WWord.eval_lin, eval_word, hi', hj] at h ⊢
  have hl := (lo.val w).isLt
  refine ⟨BitVec.eq_of_toNat_eq ?_, ?_⟩
  · rw [BitVec.toNat_mul, h]
    omega
  · rw [h]
    omega

/-! ## The low half, zero- or sign-extended -/

theorem mask_bit (n i : Nat) (hn : n ≤ 64) :
    (BitVec.ofNat 64 (2 ^ n - 1)).getLsbD i = decide (i < n) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h : i < n
  · simp [h, show i < 64 by omega]
  · simp [h]

theorem zext_eq (t : BitVec 64) : t &&& 0xFFFFFFFF#64 = (t.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, show (0xFFFFFFFF#64) = BitVec.ofNat 64 (2 ^ 32 - 1) from rfl,
    mask_bit 32 i (by omega), BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  by_cases h : i < 32
  · simp [h]; intro; omega
  · simp [h]

theorem sext_eq (t : BitVec 64) : (t <<< 32).sshiftRight 32 = (t.setWidth 32).signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend]
  by_cases h : i < 32
  · simp [h, hi, show 32 + i < 64 by omega, show ¬ (64 ≤ i) by omega,
      show ¬ (32 + i < 32) by omega]
  · simp [h, hi, BitVec.msb, BitVec.getMsbD, show ¬ (32 + i < 64) by omega,
      show ¬ (64 ≤ i) by omega]

/-- The low 32 bits of `t`, zero-extended: `t`'s terms masked (`andL` with a constant side). -/
def zextL (t : SlabLin) : SlabM SlabLin := andL t (SlabLin.const 0xFFFFFFFF#64)

theorem zextL_noPub (t : SlabLin) : NoPub (zextL t) := andL_noPub _ _

theorem zextL_sound (w : Nat → BitVec 64) (t : SlabLin) :
    SlabSound w (zextL t) (fun r => r.eval w = ((t.eval w).setWidth 32).setWidth 64) :=
  (andL_sound w _ _).weaken fun r h => by rw [h, eval_const, zext_eq]

/-- The low 32 bits of `t`, sign-extended: each term followed by `SlabShiftOp.sext32` as one
operation when it is one; else `t` shifted to the top half, committed, shifted back
arithmetically. -/
def sextL (t : SlabLin) : SlabM SlabLin :=
  match t.shift? .sext32 with
  | some l => pure l
  | none => do
    let u ← shiftW (.sll 32) t
    let i ← asWordW u
    return SlabLin.shift i (.sar 32)

theorem sextL_noPub (t : SlabLin) : NoPub (sextL t) := by
  unfold sextL
  split
  · exact NoPub.pure _
  · exact NoPub.bind (shiftW_noPub _ _) fun _ => NoPub.bind (noPub_asWordW _) fun _ => NoPub.pure _

theorem sextL_sound (w : Nat → BitVec 64) (t : SlabLin) :
    SlabSound w (sextL t) (fun r => r.eval w = ((t.eval w).setWidth 32).signExtend 64) := by
  unfold sextL
  split
  · rename_i l hl
    exact SlabSound.pure w _ (by rw [SlabLin.shift?_eval hl w, SlabShiftOp.sext32_eval])
  apply (shiftW_sound w _ (sll_linear 32) t).step; intro u hu
  apply (asWordW_sound w u).step; intro i hi
  apply SlabSound.pure
  rw [eval_shift, hi, hu, ← sext_eq]
  have h1 : (SlabShiftOp.sll 32).eval (t.eval w) = t.eval w <<< 32 := eval_sll _ _ (by decide)
  rw [h1]
  rfl

/-- Extend the low half of `t`: sign-filled when `signed`. -/
def ext32L (signed : Bool) (t : SlabLin) : SlabM SlabLin := if signed then sextL t else zextL t

theorem ext32L_noPub (signed : Bool) (t : SlabLin) : NoPub (ext32L signed t) := by
  unfold ext32L; split
  · exact sextL_noPub t
  · exact zextL_noPub t

theorem ext32L_sound (w : Nat → BitVec 64) (signed : Bool) (t : SlabLin) :
    SlabSound w (ext32L signed t) (fun r => r.eval w =
      if signed then ((t.eval w).setWidth 32).signExtend 64
      else ((t.eval w).setWidth 32).setWidth 64) := by
  unfold ext32L
  cases signed
  · exact (zextL_sound w t).weaken fun r h => by rw [h]; rfl
  · exact (sextL_sound w t).weaken fun r h => by rw [h]; rfl

end SolanaLift.Path
