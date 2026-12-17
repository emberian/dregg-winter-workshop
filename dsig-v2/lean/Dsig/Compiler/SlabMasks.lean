import Dsig.Compiler.SlabLinElim

/-!
# `Dsig.Compiler.SlabMasks` — rows that pin bits of one word, as wiring

A row `(op w_i) & K = c` with constant `K` and `c`, and `op` the identity or a right shift, says
only that some bits of word `i` hold constants: `w_i & M = V` (`Pin`). Such a row costs a lane
prover a row like any other; wiring can state the same bits with no row (a `StridedZero` for
zeros, `Dsig.Verifier.WiringForms.Wiring.pin` for a pattern with ones, the same in every lane).

* `pinOf r`: the pin a row states, when it has that shape; `pinOf_sat`: the row holds exactly
  when the pin does.
* `maskSplit c`: the circuit without those rows, and their pins; `maskSplit_sat`: `c` holds
  exactly when the rest holds and every pin holds. No word is dropped: a word only pins read is
  still committed, and the wiring reads it.
* `Pin.holds_iff_bits`: a pin is its masked bits, one fixed bit each, plus the static check that
  `V` has no bit outside `M`.
-/

namespace Dsig.Compiler.SlabMasks

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabCall

set_option autoImplicit false

/-- Bits of one word pinned to constants: `w word & mask = value`. -/
structure Pin where
  word : Nat
  mask : BitVec 64
  value : BitVec 64
  deriving DecidableEq, Repr

def Pin.Holds (w : Nat → BitVec 64) (p : Pin) : Prop := w p.word &&& p.mask = p.value

theorem Pin.holds_iff_bits (w : Nat → BitVec 64) (p : Pin) :
    p.Holds w ↔ (p.value &&& ~~~p.mask = 0#64) ∧
      ∀ b, b < 64 → p.mask.getLsbD b = true → (w p.word).getLsbD b = p.value.getLsbD b := by
  unfold Pin.Holds
  constructor
  · intro h
    refine ⟨?_, fun b _ hm => ?_⟩
    · rw [← h]; ext j hj; simp
    · have := congrArg (·.getLsbD b) h
      simpa [hm] using this
  · rintro ⟨hv, hb⟩
    ext j hj
    have hvj := congrArg (·.getLsbD j) hv
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hj,
      decide_true, Bool.true_and] at hvj
    simp only [BitVec.getElem_and]
    cases hm : p.mask[j]
    · have : p.mask.getLsbD j = false := by simpa [BitVec.getLsbD_eq_getElem hj] using hm
      rw [this] at hvj
      simp only [Bool.not_false, Bool.and_true] at hvj
      simp [← BitVec.getLsbD_eq_getElem hj, hvj]
    · have hm' : p.mask.getLsbD j = true := by simpa [BitVec.getLsbD_eq_getElem hj] using hm
      have := hb j hj hm'
      simp [← BitVec.getLsbD_eq_getElem hj, this]

/-- `(x >>> s) & K = c` is `x & (K << s) = c << s` when `c` has no bit the left side cannot set. -/
theorem srl_mask (x K c : BitVec 64) (s : Nat) (hs : s < 64)
    (hc : c &&& ~~~(K &&& (BitVec.allOnes 64 >>> s)) = 0#64) :
    (x >>> s) &&& K = c ↔ x &&& (K <<< s) = c <<< s := by
  have hcb : ∀ b, b < 64 → c.getLsbD b = (c.getLsbD b && K.getLsbD b && decide (b + s < 64)) := by
    intro b hb
    have := congrArg (·.getLsbD b) hc
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_allOnes, BitVec.getLsbD_zero, hb, decide_true, Bool.true_and] at this
    cases hcb : c.getLsbD b <;> cases hkb : K.getLsbD b <;> simp_all <;> omega
  constructor
  · intro h
    ext j hj
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft]
    by_cases hjs : j < s
    · simp [hjs]
    · simp only [hjs, decide_false, Bool.not_false, Bool.true_and]
      have := congrArg (·.getLsbD (j - s)) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight] at this
      rw [show s + (j - s) = j by omega, BitVec.getLsbD_eq_getElem hj,
        BitVec.getLsbD_eq_getElem (show j - s < 64 by omega),
        BitVec.getLsbD_eq_getElem (show j - s < 64 by omega)] at this
      exact this
  · intro h
    ext b hb
    simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight]
    by_cases hbs : b + s < 64
    · have := congrArg (·.getLsbD (b + s)) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hbs, decide_true,
        Bool.true_and, show ¬ (b + s < s) by omega, decide_false, Bool.not_false,
        Nat.add_sub_cancel] at this
      rw [← BitVec.getLsbD_eq_getElem hb, ← BitVec.getLsbD_eq_getElem hb, ← this,
        Nat.add_comm s b]
    · rw [← BitVec.getLsbD_eq_getElem (x := c) hb, hcb b hb, BitVec.getLsbD_of_ge x (s + b) (by omega)]
      simp [hbs]

/-- `a` read as `op w_i` with no constant, `b` as a constant `K`. -/
def side (a b : SlabLin) : Option (Nat × SlabShiftOp × BitVec 64) :=
  match a.terms, b.terms with
  | [(i, op)], [] => if a.constWord == 0#64 then some (i, op, b.constWord) else none
  | _, _ => none

theorem side_eval {a b : SlabLin} {i : Nat} {op : SlabShiftOp} {K : BitVec 64}
    (h : side a b = some (i, op, K)) (w : Nat → BitVec 64) :
    a.eval w = op.eval (w i) ∧ b.eval w = K := by
  unfold side at h
  split at h
  · rename_i i' op' ha hb
    by_cases h0 : a.constWord = 0#64
    · simp only [h0, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [eval_eq, eval_eq, ha, hb, h0, termsXor_cons, termsXor_nil]
      simp
    · simp [h0] at h
  · cases h

/-- The pin a row states, when it is `(op w_i) & K = c` (either side order) with `op` the
identity, or a right shift and `c` within the bits the left side can set. -/
def pinOf (r : SlabAndRow) : Option Pin :=
  if r.c.terms.isEmpty then
    let cv := r.c.constWord
    match (side r.a r.b).orElse fun _ => side r.b r.a with
    | some (i, .id, K) => some ⟨i, K, cv⟩
    | some (i, .srl s, K) =>
      if s.toNat < 64 && (cv &&& ~~~(K &&& (BitVec.allOnes 64 >>> s.toNat))) == 0#64 then
        some ⟨i, K <<< s.toNat, cv <<< s.toNat⟩
      else none
    | _ => none
  else none

theorem pinOf_sat {r : SlabAndRow} {p : Pin} (h : pinOf r = some p) (w : Nat → BitVec 64) :
    r.Sat w ↔ p.Holds w := by
  unfold pinOf at h
  split at h
  · rename_i hc
    have hce : r.c.eval w = r.c.constWord := by
      rw [eval_eq, List.isEmpty_iff.1 hc, termsXor_nil, BitVec.xor_zero]
    -- the row as `A & K = c`, for `A = op w_i`
    have key : ∀ i op K, (side r.a r.b).orElse (fun _ => side r.b r.a) = some (i, op, K) →
        (r.Sat w ↔ op.eval (w i) &&& K = r.c.constWord) := by
      intro i op K hs
      unfold SlabAndRow.Sat
      rw [hce, BitVec.xor_eq_zero_iff]
      cases h1 : side r.a r.b with
      | some q =>
        rw [h1] at hs
        simp only [Option.orElse_some, Option.some.injEq] at hs
        subst hs
        obtain ⟨ea, eb⟩ := side_eval h1 w
        rw [ea, eb]
      | none =>
        rw [h1] at hs
        simp only [Option.orElse_none] at hs
        obtain ⟨eb, ea⟩ := side_eval hs w
        rw [ea, eb, BitVec.and_comm]
    split at h
    · rename_i i K hs
      cases h
      rw [key i .id K hs]
      rfl
    · rename_i i s K hs
      dsimp only at h
      split at h
      · rename_i hk
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
        rw [key i (.srl s) K hs]
        unfold Pin.Holds SlabShiftOp.eval
        simp only [show ¬ (s.toNat ≥ 64) by omega, ↓reduceIte]
        exact srl_mask _ _ _ _ hk.1 hk.2
      · cases h
    · cases h
  · cases h

/-- The circuit without its pin rows, and their pins. -/
def maskSplit (c : Circuit) : Circuit × List Pin :=
  ({ c with base := { c.base with andRows := c.base.andRows.filter fun r => (pinOf r).isNone } },
    c.base.andRows.filterMap pinOf)

/-- **The pins replace their rows.** For a circuit without blocks, `c` holds exactly when the
rest holds and every pin holds. A pin is wiring the receiver checks per lane
(`Pin.holds_iff_bits`; `Dsig.Verifier.WiringForms.pin_sound` for a pattern in every lane). -/
theorem maskSplit_sat {c : Circuit} (hb : c.base.blocks = []) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) :
    c.Sat pubIo w ↔ (maskSplit c).1.Sat pubIo w ∧ ∀ p ∈ (maskSplit c).2, p.Holds w := by
  have rows : (∀ r ∈ c.base.andRows, r.Sat w) ↔
      (∀ r ∈ c.base.andRows.filter (fun r => (pinOf r).isNone), r.Sat w) ∧
        ∀ p ∈ c.base.andRows.filterMap pinOf, p.Holds w := by
    constructor
    · intro h
      refine ⟨fun r hr => h r (List.mem_filter.1 hr).1, fun p hp => ?_⟩
      obtain ⟨r, hr, hp⟩ := List.mem_filterMap.1 hp
      exact (pinOf_sat hp w).1 (h r hr)
    · rintro ⟨h1, h2⟩ r hr
      cases hp : pinOf r with
      | none => exact h1 r (List.mem_filter.2 ⟨hr, by simp [hp]⟩)
      | some p => exact (pinOf_sat hp w).2 (h2 p (List.mem_filterMap.2 ⟨r, hr, hp⟩))
  simp only [Circuit.Sat, SlabCircuit.Sat, SlabCircuit.allAndRows, maskSplit, hb,
    List.flatMap_nil, List.nil_append, SlabCircuit.allShoutReads]
  rw [rows]
  constructor
  · rintro ⟨⟨h1, h2, ⟨h3, h3'⟩, h4, h5⟩, h6⟩
    exact ⟨⟨⟨h1, h2, h3, h4, h5⟩, h6⟩, h3'⟩
  · rintro ⟨⟨⟨h1, h2, h3, h4, h5⟩, h6⟩, h3'⟩
    exact ⟨⟨h1, h2, ⟨h3, h3'⟩, h4, h5⟩, h6⟩

end Dsig.Compiler.SlabMasks
