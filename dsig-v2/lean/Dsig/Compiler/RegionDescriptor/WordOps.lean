import Dsig.Compiler.RegionDescriptor.Builder
import Dsig.Compiler.PanCatenaWeld

/-! # `Dsig.Compiler.RegionDescriptor.WordOps` — 64-bit word builders

A 64-bit word is a list of 64 wires, least significant first. `WordR` says the wires carry the
bits of a `BitVec 64`; the builders are specified against `BitVec` operations. `primG` builds
one `BOp` of `Dsig.Compiler.PanCatenaWeld`, and `primG_spec` with `evalBOp_word` says its wires
carry `evalBOp` of the operand values. -/

namespace Dsig.Compiler.PanCatenaWeld

set_option autoImplicit false

/-- The `BOp`s lowered by the `RegionDescriptor` bit-gate and word-gate backends
(every operation except restoring unsigned `div`/`rem`). -/
def BOp.IsWord : BOp → Prop
  | .div | .rem => False
  | _ => True

end Dsig.Compiler.PanCatenaWeld

namespace Dsig.Compiler.RegionDescriptor

open Dsig.Compiler.PanCatenaWeld

set_option autoImplicit false

/-- The wires `w` carry the bits of `v`. -/
def WordR (pin : Nat → Bool) (gs : Gs) (w : List Nat) (v : BitVec 64) : Prop :=
  BitsR pin gs w (bitsN 64 v.getLsbD)

section
variable {pin : Nat → Bool}

theorem WordR.mono {gs gs' : Gs} {w : List Nat} {v : BitVec 64} (h : WordR pin gs w v)
    (s : Step gs gs') : WordR pin gs' w v :=
  BitsR.mono h s

theorem WordR.cast {gs : Gs} {w : List Nat} {v v' : BitVec 64} (h : WordR pin gs w v)
    (e : v = v') : WordR pin gs w v' := e ▸ h

theorem WordR.length {gs : Gs} {w : List Nat} {v : BitVec 64} (h : WordR pin gs w v) :
    w.length = 64 := by
  rw [ListR.length_eq h, bitsN_length]

theorem WordR.bit {gs : Gs} {w : List Nat} {v : BitVec 64} (h : WordR pin gs w v) {i : Nat}
    (hi : i < 64) : BitR pin gs (w.getD i 0) (v.getLsbD i) := by
  have := ListR.getD 0 false h i (by rw [h.length]; exact hi)
  rwa [getD_bitsN _ hi] at this

theorem wordR_of_bits {gs : Gs} {w : List Nat} {f : Nat → Bool} {v : BitVec 64}
    (h : BitsR pin gs w (bitsN 64 f)) (hf : ∀ i, i < 64 → f i = v.getLsbD i) : WordR pin gs w v := by
  unfold WordR
  rw [← bitsN_congr hf]
  exact h

/-- The word whose bit `i` is wire `g i`. -/
def wireWord (g : Nat → Nat) : List Nat := (List.range 64).map g

theorem wireWord_spec {gs : Gs} {g : Nat → Nat} {v : BitVec 64}
    (h : ∀ i, i < 64 → BitR pin gs (g i) (v.getLsbD i)) : WordR pin gs (wireWord g) v := by
  unfold WordR wireWord
  rw [bitsN_eq_map]
  exact ListR.map g _ _ (fun i hi => h i (List.mem_range.mp hi))

/-- A bit builder with a pointwise specification, applied along two words. -/
theorem wZip_spec {f : Nat → Nat → Gs → Nat × Gs} {op : Bool → Bool → Bool} {gs : Gs}
    (hf : ∀ gs', Step gs gs' → ∀ x y a b, BitR pin gs' x a → BitR pin gs' y b →
      Step gs' (f x y gs').2 ∧ BitR pin (f x y gs').2 (f x y gs').1 (op a b))
    {a b : List Nat} {x y v : BitVec 64} (ha : WordR pin gs a x) (hb : WordR pin gs b y)
    (hv : ∀ i, i < 64 → op (x.getLsbD i) (y.getLsbD i) = v.getLsbD i) :
    Step gs (zipG f a b gs).2 ∧ WordR pin (zipG f a b gs).2 (zipG f a b gs).1 v := by
  obtain ⟨s, h⟩ := zipG_spec pin hf a b _ _ gs (Step.refl gs) ha hb
  rw [zipWith_bitsN] at h
  exact ⟨s, wordR_of_bits h hv⟩

def wAnd (a b : List Nat) : Gs → List Nat × Gs := zipG bAnd a b
def wOr (a b : List Nat) : Gs → List Nat × Gs := zipG bOr a b
def wXor (a b : List Nat) : Gs → List Nat × Gs := zipG bXor a b
def wNot (a : List Nat) : Gs → List Nat × Gs := zipG (fun x _ => bNot x) a a
def wMux (c : Nat) (a b : List Nat) : Gs → List Nat × Gs := zipG (bMux c) a b

theorem wAnd_spec {gs : Gs} {a b : List Nat} {x y : BitVec 64} (ha : WordR pin gs a x)
    (hb : WordR pin gs b y) :
    Step gs (wAnd a b gs).2 ∧ WordR pin (wAnd a b gs).2 (wAnd a b gs).1 (x &&& y) :=
  wZip_spec (fun _ _ _ _ _ _ hx hy => bAnd_spec pin hx hy) ha hb (fun i _ => by simp)

theorem wOr_spec {gs : Gs} {a b : List Nat} {x y : BitVec 64} (ha : WordR pin gs a x)
    (hb : WordR pin gs b y) :
    Step gs (wOr a b gs).2 ∧ WordR pin (wOr a b gs).2 (wOr a b gs).1 (x ||| y) :=
  wZip_spec (fun _ _ _ _ _ _ hx hy => bOr_spec pin hx hy) ha hb (fun i _ => by simp)

theorem wXor_spec {gs : Gs} {a b : List Nat} {x y : BitVec 64} (ha : WordR pin gs a x)
    (hb : WordR pin gs b y) :
    Step gs (wXor a b gs).2 ∧ WordR pin (wXor a b gs).2 (wXor a b gs).1 (x ^^^ y) :=
  wZip_spec (fun _ _ _ _ _ _ hx hy => bXor_spec pin hx hy) ha hb (fun i _ => by simp)

theorem wNot_spec {gs : Gs} {a : List Nat} {x : BitVec 64} (ha : WordR pin gs a x) :
    Step gs (wNot a gs).2 ∧ WordR pin (wNot a gs).2 (wNot a gs).1 (~~~x) :=
  wZip_spec (op := fun p _ => !p) (fun _ _ _ _ _ _ hx _ => bNot_spec pin hx) ha ha
    (fun i hi => by simp [hi])

theorem wMux_spec {gs : Gs} {c : Nat} {cb : Bool} {a b : List Nat} {x y : BitVec 64}
    (hc : BitR pin gs c cb) (ha : WordR pin gs a x) (hb : WordR pin gs b y) :
    Step gs (wMux c a b gs).2 ∧ WordR pin (wMux c a b gs).2 (wMux c a b gs).1 (if cb then x else y) :=
  wZip_spec (op := fun p q => if cb then p else q)
    (fun _ s _ _ _ _ hx hy => bMux_spec pin (hc.mono s) hx hy) ha hb
    (fun i _ => by cases cb <;> simp)

theorem carryF_eq_carry (x y : BitVec 64) (c : Bool) : ∀ i : Nat,
    carryF x.getLsbD y.getLsbD c i = BitVec.carry i x y c
  | 0 => by simp [carryF]
  | i + 1 => by rw [carryF, carryF_eq_carry x y c i, BitVec.carry_succ]

/-- Add two words and a carry-in bit: the sum and the carry out of bit 63. -/
def wAddC (c : Nat) (a b : List Nat) : Gs → (List Nat × Nat) × Gs := addG c a b

theorem wAddC_spec {gs : Gs} {c : Nat} {cb : Bool} {a b : List Nat} {x y : BitVec 64}
    (hc : BitR pin gs c cb) (ha : WordR pin gs a x) (hb : WordR pin gs b y) :
    Step gs (wAddC c a b gs).2 ∧
      WordR pin (wAddC c a b gs).2 (wAddC c a b gs).1.1
        (x + y + BitVec.setWidth 64 (BitVec.ofBool cb)) ∧
      BitR pin (wAddC c a b gs).2 (wAddC c a b gs).1.2 (BitVec.carry 64 x y cb) := by
  obtain ⟨s, hs, hco⟩ := addG_spec pin a b _ _ c cb gs ha hb hc
  have e : addB cb (bitsN 64 x.getLsbD) (bitsN 64 y.getLsbD) =
      (bitsN 64 (fun i => x.getLsbD i ^^ (y.getLsbD i ^^ carryF x.getLsbD y.getLsbD cb i)),
        carryF x.getLsbD y.getLsbD cb 64) :=
    addB_bitsFrom x.getLsbD y.getLsbD cb 64 0
  rw [e] at hs hco
  dsimp only at hs hco
  refine ⟨s, wordR_of_bits hs (fun i hi => ?_), hco.cast (carryF_eq_carry x y cb 64)⟩
  rw [carryF_eq_carry, BitVec.getLsbD_add_add_bool hi]

theorem any_bits_eq_ne_zero (x : BitVec 64) : (bitsN 64 x.getLsbD).any id = (x != 0#64) := by
  rw [Bool.eq_iff_iff, bitsN, any_bitsFrom]
  simp only [Nat.zero_le, Nat.zero_add, true_and, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨i, _, hb⟩ h0
    subst h0
    simp at hb
  · intro hne
    apply Classical.byContradiction
    intro hno
    apply hne
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : x.getLsbD i ≠ true := fun hb => hno ⟨i, hi, hb⟩
    simpa using this

/-- Whether a word is nonzero. `ff` is a wire carrying `false`. -/
def wNonzero (ff : Nat) (a : List Nat) : Gs → Nat × Gs := orG ff a

theorem wNonzero_spec {gs : Gs} {ff : Nat} {a : List Nat} {x : BitVec 64}
    (hff : BitR pin gs ff false) (ha : WordR pin gs a x) :
    Step gs (wNonzero ff a gs).2 ∧ BitR pin (wNonzero ff a gs).2 (wNonzero ff a gs).1 (x != 0#64) := by
  obtain ⟨s, h⟩ := orG_spec pin a _ ff false gs hff ha
  exact ⟨s, h.cast (by rw [Bool.false_or, any_bits_eq_ne_zero])⟩

theorem add_ofBool_false (x y : BitVec 64) :
    x + y + BitVec.setWidth 64 (BitVec.ofBool false) = x + y := by
  simp

theorem add_not_ofBool_true (x y : BitVec 64) :
    x + ~~~y + BitVec.setWidth 64 (BitVec.ofBool true) = x - y := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]
  rfl

end

/-! ## Constant wires and words without gates -/

/-- Wires carrying `true` and `false`. -/
structure Consts where
  tt : Nat
  ff : Nat

def ConstsR (pin : Nat → Bool) (gs : Gs) (k : Consts) : Prop :=
  BitR pin gs k.tt true ∧ BitR pin gs k.ff false

theorem ConstsR.mono {pin : Nat → Bool} {gs gs' : Gs} {k : Consts} (h : ConstsR pin gs k)
    (s : Step gs gs') : ConstsR pin gs' k :=
  ⟨h.1.mono s, h.2.mono s⟩


/-- The word `1` or `0` of a truth value. -/
def boolWord (b : Bool) : BitVec 64 := if b then 1 else 0

section
variable {pin : Nat → Bool}

def wConst (k : Consts) (w : BitVec 64) : List Nat :=
  wireWord (fun i => if w.getLsbD i then k.tt else k.ff)

theorem wConst_spec {gs : Gs} {k : Consts} (hk : ConstsR pin gs k) (w : BitVec 64) :
    WordR pin gs (wConst k w) w :=
  wireWord_spec (fun i _ => by cases h : w.getLsbD i <;> simp [hk.1, hk.2])

/-- The word `1` or `0` of a bit. -/
def wBool (k : Consts) (b : Nat) : List Nat := wireWord (fun i => if i = 0 then b else k.ff)

theorem wBool_spec {gs : Gs} {k : Consts} (hk : ConstsR pin gs k) {b : Nat} {bb : Bool}
    (hb : BitR pin gs b bb) : WordR pin gs (wBool k b) (boolWord bb) :=
  wireWord_spec (fun i hi => by
    by_cases h0 : i = 0
    · subst h0; simp only [↓reduceIte]; exact hb.cast (by cases bb <;> simp [-BitVec.getLsbD_eq_getElem, boolWord])
    · simp only [h0, ↓reduceIte]; exact hk.2.cast (by cases bb <;> simp [-BitVec.getLsbD_eq_getElem, boolWord, h0]))

/-- The word with every bit equal to one wire. -/
def wRep (b : Nat) : List Nat := wireWord (fun _ => b)

theorem wRep_spec {gs : Gs} {b : Nat} {bb : Bool} (hb : BitR pin gs b bb) :
    WordR pin gs (wRep b) (if bb then BitVec.allOnes 64 else 0#64) :=
  wireWord_spec (fun i hi => hb.cast (by
    cases bb
    · simp
    · simp only [↓reduceIte, BitVec.getLsbD_allOnes, hi, decide_true]))

/-- `a <<< n`: bit `i` is `false` below `n` and bit `i - n` of `a` above. -/
def wShl (k : Consts) (a : List Nat) (n : Nat) : List Nat :=
  wireWord (fun i => if i < n then k.ff else a.getD (i - n) 0)

/-- `a >>> n`: bit `i` is bit `n + i` of `a`, and `false` from bit `64 - n` up. -/
def wLsr (k : Consts) (a : List Nat) (n : Nat) : List Nat :=
  wireWord (fun i => if n + i < 64 then a.getD (n + i) 0 else k.ff)

/-- `a.sshiftRight n`: bit `i` is bit `n + i` of `a`, and the sign bit (bit 63) from bit `64 - n` up. -/
def wAsr (a : List Nat) (n : Nat) : List Nat :=
  wireWord (fun i => if n + i < 64 then a.getD (n + i) 0 else a.getD 63 0)

theorem wShl_spec {gs : Gs} {k : Consts} (hk : ConstsR pin gs k) {a : List Nat}
    {x : BitVec 64} (ha : WordR pin gs a x) (n : Nat) : WordR pin gs (wShl k a n) (x <<< n) := by
  refine wireWord_spec (fun i hi => ?_)
  by_cases h : i < n
  · simp only [h, ↓reduceIte]; exact hk.2.cast (by simp [-BitVec.getLsbD_eq_getElem, h])
  · simp only [h, ↓reduceIte]
    exact (ha.bit (i := i - n) (by omega)).cast (by simp [-BitVec.getLsbD_eq_getElem, h, hi])

theorem wLsr_spec {gs : Gs} {k : Consts} (hk : ConstsR pin gs k) {a : List Nat}
    {x : BitVec 64} (ha : WordR pin gs a x) (n : Nat) : WordR pin gs (wLsr k a n) (x >>> n) := by
  refine wireWord_spec (fun i hi => ?_)
  by_cases h : n + i < 64
  · simp only [h, ↓reduceIte]; exact (ha.bit h).cast (by simp [-BitVec.getLsbD_eq_getElem])
  · simp only [h, ↓reduceIte]
    exact hk.2.cast (by
      have : x.getLsbD (n + i) = false := BitVec.getLsbD_of_ge x (n + i) (by omega)
      simp [-BitVec.getLsbD_eq_getElem, this])

theorem wAsr_spec {gs : Gs} {a : List Nat} {x : BitVec 64} (ha : WordR pin gs a x) (n : Nat) :
    WordR pin gs (wAsr a n) (x.sshiftRight n) := by
  refine wireWord_spec (fun i hi => ?_)
  by_cases h : n + i < 64
  · simp only [h, ↓reduceIte]
    exact (ha.bit h).cast (by simp [-BitVec.getLsbD_eq_getElem, BitVec.getLsbD_sshiftRight, hi, h])
  · simp only [h, ↓reduceIte]
    exact (ha.bit (i := 63) (by decide)).cast (by
      simp [-BitVec.getLsbD_eq_getElem, BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last, hi, h])

/-! ## Arithmetic and comparisons -/

/-- `x - y`, with the carry out of `x + ~~~y + 1`. -/
def wSubC (k : Consts) (a b : List Nat) (gs : Gs) : (List Nat × Nat) × Gs :=
  let n := wNot b gs
  wAddC k.tt a n.1 n.2

theorem wSubC_spec {gs : Gs} {k : Consts} (hk : ConstsR pin gs k) {a b : List Nat}
    {x y : BitVec 64} (ha : WordR pin gs a x) (hb : WordR pin gs b y) :
    Step gs (wSubC k a b gs).2 ∧ WordR pin (wSubC k a b gs).2 (wSubC k a b gs).1.1 (x - y) ∧
      BitR pin (wSubC k a b gs).2 (wSubC k a b gs).1.2 (BitVec.carry 64 x (~~~y) true) := by
  obtain ⟨s1, n1⟩ := wNot_spec hb
  obtain ⟨s2, r2, c2⟩ := wAddC_spec (hk.1.mono s1) (ha.mono s1) n1
  exact ⟨s1.trans s2, r2.cast (add_not_ofBool_true x y), c2⟩

def wEq (k : Consts) (a b : List Nat) (gs : Gs) : Nat × Gs :=
  let x := wXor a b gs
  let nz := wNonzero k.ff x.1 x.2
  bNot nz.1 nz.2

theorem wEq_spec {gs : Gs} {k : Consts} (hk : ConstsR pin gs k) {a b : List Nat}
    {x y : BitVec 64} (ha : WordR pin gs a x) (hb : WordR pin gs b y) :
    Step gs (wEq k a b gs).2 ∧ BitR pin (wEq k a b gs).2 (wEq k a b gs).1 (x == y) := by
  obtain ⟨s1, r1⟩ := wXor_spec ha hb
  obtain ⟨s2, r2⟩ := wNonzero_spec (hk.2.mono s1) r1
  obtain ⟨s3, r3⟩ := bNot_spec pin r2
  refine ⟨s1.trans (s2.trans s3), r3.cast ?_⟩
  rw [Bool.eq_iff_iff]
  simp [BitVec.xor_eq_zero_iff]

/-! ## Multiplication -/

/-- Shift-and-add: `acc + (if b[s] then a <<< s else 0)` for `s` from the given index. -/
def mulLoop (k : Consts) (a b : List Nat) : Nat → Nat → List Nat → Gs → List Nat × Gs
  | 0, _, acc, gs => (acc, gs)
  | n + 1, s, acc, gs =>
    let m := wAnd (wShl k a s) (wRep (b.getD s 0)) gs
    let r := wAddC k.ff acc m.1 m.2
    mulLoop k a b n (s + 1) r.1.1 r.2

def mulG (k : Consts) (a b : List Nat) (gs : Gs) : List Nat × Gs :=
  let m := wAnd a (wRep (b.getD 0 0)) gs
  mulLoop k a b 63 1 m.1 m.2

theorem and_mask (x : BitVec 64) (b : Bool) :
    (x &&& if b then BitVec.allOnes 64 else 0#64) = if b then x else 0#64 := by
  cases b
  · simp
  · simp only [↓reduceIte]; exact BitVec.and_allOnes

theorem mulRec_63 (x y : BitVec 64) : BitVec.mulRec x y 63 = x * y := by
  rw [BitVec.mulRec_eq_mul_signExtend_setWidth]
  simp

theorem mulLoop_spec {k : Consts} {a b : List Nat} {x y : BitVec 64} :
    ∀ (n s t : Nat) (acc : List Nat) (gs : Gs), s = t + 1 → t + 1 + n ≤ 64 → ConstsR pin gs k →
      WordR pin gs a x → WordR pin gs b y → WordR pin gs acc (BitVec.mulRec x y t) →
      Step gs (mulLoop k a b n s acc gs).2 ∧
        WordR pin (mulLoop k a b n s acc gs).2 (mulLoop k a b n s acc gs).1
          (BitVec.mulRec x y (t + n))
  | 0, _, _, _, gs, _, _, _, _, _, hacc => ⟨Step.refl gs, hacc⟩
  | n + 1, s, t, acc, gs, hs, hle, hk, ha, hb, hacc => by
    subst hs
    obtain ⟨s1, m1⟩ := wAnd_spec (wShl_spec hk ha (t + 1))
      (wRep_spec (hb.bit (i := t + 1) (by omega)))
    obtain ⟨s2, r2, _⟩ := wAddC_spec (hk.2.mono s1) (hacc.mono s1) m1
    have s12 := s1.trans s2
    have r2' : WordR pin _ _ (BitVec.mulRec x y (t + 1)) := r2.cast (by
      rw [add_ofBool_false, BitVec.mulRec_succ_eq, and_mask]
      rfl)
    obtain ⟨s3, r3⟩ := mulLoop_spec n (t + 1 + 1) (t + 1) _ _ rfl (by omega) (hk.mono s12)
      (ha.mono s12) (hb.mono s12) r2'
    exact ⟨s12.trans s3, r3.cast (by rw [show t + 1 + n = t + (n + 1) by omega])⟩

attribute [local irreducible] mulLoop in
theorem mulG_spec {gs : Gs} {k : Consts} (hk : ConstsR pin gs k) {a b : List Nat}
    {x y : BitVec 64} (ha : WordR pin gs a x) (hb : WordR pin gs b y) :
    Step gs (mulG k a b gs).2 ∧ WordR pin (mulG k a b gs).2 (mulG k a b gs).1 (x * y) := by
  obtain ⟨s1, m1⟩ := wAnd_spec ha (wRep_spec (hb.bit (i := 0) (by omega)))
  have m1' : WordR pin _ _ (BitVec.mulRec x y 0) := m1.cast (by
    rw [BitVec.mulRec_zero_eq, and_mask]; rfl)
  obtain ⟨s2, r2⟩ := mulLoop_spec 63 1 0 _ _ rfl (by omega) (hk.mono s1) (ha.mono s1) (hb.mono s1) m1'
  exact ⟨s1.trans s2, r2.cast (mulRec_63 x y)⟩

/-! ## The `BOp`s -/

/-- `evalBOp` on words. Shifts ignore their second operand; comparisons return `1`/`0`. -/
def wordBOp : BOp → BitVec 64 → BitVec 64 → BitVec 64
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => if y == 0#64 then BitVec.allOnes 64 else x / y
  | .rem, x, y => if y == 0#64 then x else x % y
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y
  | .xor, x, y => x ^^^ y
  | .shl n, x, _ => x <<< n
  | .lsr n, x, _ => x >>> n
  | .asr n, x, _ => x.sshiftRight n
  | .ltu, x, y => boolWord (!BitVec.carry 64 x (~~~y) true)
  | .notLower, x, y => boolWord (BitVec.carry 64 x (~~~y) true)
  | .eq, x, y => boolWord (x == y)
  | .ne, x, y => boolWord (!(x == y))

/-- The gates of one `BOp` on two words. -/
def primG (k : Consts) : BOp → List Nat → List Nat → Gs → List Nat × Gs
  | .add, a, b, gs => let r := wAddC k.ff a b gs; (r.1.1, r.2)
  | .sub, a, b, gs => let r := wSubC k a b gs; (r.1.1, r.2)
  | .mul, a, b, gs => mulG k a b gs
  | .div, _, _, gs | .rem, _, _, gs => (wConst k 0#64, gs)
  | .and, a, b, gs => wAnd a b gs
  | .or, a, b, gs => wOr a b gs
  | .xor, a, b, gs => wXor a b gs
  | .shl n, a, _, gs => (wShl k a n, gs)
  | .lsr n, a, _, gs => (wLsr k a n, gs)
  | .asr n, a, _, gs => (wAsr a n, gs)
  | .ltu, a, b, gs => let r := wSubC k a b gs; let c := bNot r.1.2 r.2; (wBool k c.1, c.2)
  | .notLower, a, b, gs => let r := wSubC k a b gs; (wBool k r.1.2, r.2)
  | .eq, a, b, gs => let e := wEq k a b gs; (wBool k e.1, e.2)
  | .ne, a, b, gs => let e := wEq k a b gs; let c := bNot e.1 e.2; (wBool k c.1, c.2)

theorem primG_spec {gs : Gs} {k : Consts} (hk : ConstsR pin gs k) (op : BOp) (hop : op.IsWord)
    {a b : List Nat} {x y : BitVec 64} (ha : WordR pin gs a x) (hb : WordR pin gs b y) :
    Step gs (primG k op a b gs).2 ∧
      WordR pin (primG k op a b gs).2 (primG k op a b gs).1 (wordBOp op x y) := by
  cases op with
  | add =>
    obtain ⟨s, r, _⟩ := wAddC_spec hk.2 ha hb
    exact ⟨s, r.cast (add_ofBool_false x y)⟩
  | sub =>
    obtain ⟨s, r, _⟩ := wSubC_spec hk ha hb
    exact ⟨s, r⟩
  | mul => exact mulG_spec hk ha hb
  | div => exact False.elim hop
  | rem => exact False.elim hop
  | and => exact wAnd_spec ha hb
  | or => exact wOr_spec ha hb
  | xor => exact wXor_spec ha hb
  | shl n => exact ⟨Step.refl gs, wShl_spec hk ha n⟩
  | lsr n => exact ⟨Step.refl gs, wLsr_spec hk ha n⟩
  | asr n => exact ⟨Step.refl gs, wAsr_spec ha n⟩
  | ltu =>
    obtain ⟨s1, _, c1⟩ := wSubC_spec hk ha hb
    obtain ⟨s2, r2⟩ := bNot_spec pin c1
    exact ⟨s1.trans s2, wBool_spec (hk.mono (s1.trans s2)) r2⟩
  | notLower =>
    obtain ⟨s1, _, c1⟩ := wSubC_spec hk ha hb
    exact ⟨s1, wBool_spec (hk.mono s1) c1⟩
  | eq =>
    obtain ⟨s1, r1⟩ := wEq_spec hk ha hb
    exact ⟨s1, wBool_spec (hk.mono s1) r1⟩
  | ne =>
    obtain ⟨s1, r1⟩ := wEq_spec hk ha hb
    obtain ⟨s2, r2⟩ := bNot_spec pin r1
    exact ⟨s1.trans s2, wBool_spec (hk.mono (s1.trans s2)) r2⟩

end

/-! ## `evalBOp` on naturals below `W64` is `wordBOp` on their words -/

theorem ofNat_inj {a b : Nat} (ha : a < W64) (hb : b < W64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    simp only [W64] at ha hb
    omega
  · rintro rfl; rfl

theorem ofNat_eq_zero_iff {n : Nat} (h : n < W64) : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
  rw [← BitVec.toNat_inj]
  simp only [W64] at h
  simp
  omega

theorem testBit_add_two_pow_mul (x q m i : Nat) (hx : x < 2 ^ m) :
    (x + 2 ^ m * q).testBit i = if i < m then x.testBit i else q.testBit (i - m) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : i < m
  · simp only [h, ↓reduceIte]
    have hm : 2 ^ m = 2 ^ (m - i) * 2 ^ i := by
      rw [← Nat.pow_add, show m - i + i = m by omega]
    have hdiv : (x + 2 ^ m * q) / 2 ^ i = x / 2 ^ i + 2 ^ (m - i) * q := by
      rw [hm, Nat.mul_assoc, Nat.mul_comm (2 ^ i), ← Nat.mul_assoc,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    have heven : 2 ^ (m - i) = 2 * 2 ^ (m - i - 1) := by
      rw [← Nat.pow_succ']
      congr 1
      omega
    rw [hdiv, heven, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  · simp only [h, ↓reduceIte]
    have hi : 2 ^ i = 2 ^ m * 2 ^ (i - m) := by
      rw [← Nat.pow_add, show m + (i - m) = i by omega]
    have hdiv : (x + 2 ^ m * q) / 2 ^ i = q / 2 ^ (i - m) := by
      rw [hi, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos m),
        Nat.div_eq_of_lt hx, Nat.zero_add]
    rw [hdiv]

theorem evalBOp_word (op : BOp) (a b : Nat) (ha : a < W64) (hb : b < W64) :
    BitVec.ofNat 64 (evalBOp op a b) = wordBOp op (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) := by
  have hW : W64 = 2 ^ 64 := by decide
  have ha' : a < 2 ^ 64 := hW ▸ ha
  have hb' : b < 2 ^ 64 := hW ▸ hb
  cases op with
  | add =>
    apply BitVec.eq_of_toNat_eq; simp [evalBOp, wordBOp, W64]
  | sub =>
    apply BitVec.eq_of_toNat_eq
    simp only [evalBOp, wordBOp, BitVec.toNat_sub, BitVec.toNat_ofNat, W64]
    omega
  | mul =>
    apply BitVec.eq_of_toNat_eq
    simp only [evalBOp, wordBOp, BitVec.toNat_mul, BitVec.toNat_ofNat, W64]
    rw [Nat.mod_mod, ← Nat.mul_mod]
  | div =>
    apply BitVec.eq_of_toNat_eq
    by_cases hb0 : b = 0
    · subst hb0
      simp [evalBOp, wordBOp, W64]
    · have hne : (BitVec.ofNat 64 b == 0#64) = false := by
        simp [ofNat_eq_zero_iff hb, hb0]
      have hdiv : a / b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha'
      simp [evalBOp, wordBOp, hne, W64, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb', hb0,
        Nat.mod_eq_of_lt hdiv]
  | rem =>
    apply BitVec.eq_of_toNat_eq
    by_cases hb0 : b = 0
    · subst hb0
      simp [evalBOp, wordBOp, W64, Nat.mod_eq_of_lt ha']
    · have hne : (BitVec.ofNat 64 b == 0#64) = false := by
        simp [ofNat_eq_zero_iff hb, hb0]
      have hrem : a % b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha'
      simp [evalBOp, wordBOp, hne, W64, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb', hb0,
        Nat.mod_eq_of_lt hrem]
  | and =>
    apply BitVec.eq_of_toNat_eq
    have h := Nat.and_lt_two_pow a hb'
    simp [evalBOp, wordBOp, W64, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt h]
  | or =>
    apply BitVec.eq_of_toNat_eq
    have h := Nat.or_lt_two_pow ha' hb'
    simp [evalBOp, wordBOp, W64, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt h]
  | xor =>
    apply BitVec.eq_of_toNat_eq
    have h := Nat.xor_lt_two_pow ha' hb'
    simp [evalBOp, wordBOp, W64, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt h]
  | shl k =>
    apply BitVec.eq_of_toNat_eq
    simp only [evalBOp, wordBOp, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, W64, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt ha']
    simp
  | lsr k =>
    apply BitVec.eq_of_toNat_eq
    have h : a / 2 ^ k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha'
    simp only [evalBOp, wordBOp, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, W64,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt h]
  | asr k =>
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hni : ¬ (64 ≤ i) := by omega
    simp only [evalBOp, wordBOp, W64, Nat.mod_eq_of_lt ha']
    rw [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
    simp only [BitVec.getLsbD_ofNat, hi, hni, decide_true, decide_false, Bool.not_false,
      Bool.true_and]
    have hmsb : a.testBit 63 = decide (9223372036854775808 ≤ a) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have h63 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
      rw [h63]
      have hq : a / 9223372036854775808 < 2 := by omega
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega
    by_cases hneg : a < 9223372036854775808
    · simp only [hneg, ↓reduceIte, Nat.testBit_div_two_pow]
      have hmf : a.testBit 63 = false := by rw [hmsb]; simp; omega
      by_cases hki : k + i < 64
      · simp [hki, Nat.add_comm]
      · simp only [hki, ↓reduceIte, show (63 : Nat) < 64 by decide, decide_true, Bool.true_and, hmf]
        have hlt : a < 2 ^ (k + i) :=
          Nat.lt_of_lt_of_le ha' (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.add_comm, Nat.testBit_lt_two_pow hlt]
    · simp only [hneg, ↓reduceIte]
      have hmt : a.testBit 63 = true := by rw [hmsb]; simp; omega
      by_cases hk : 64 ≤ k
      · have hsub : 64 - k = 0 := by omega
        have hpow : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
        have hdiv : a / 2 ^ k = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha' hpow)
        have hki : ¬ (k + i < 64) := by omega
        rw [hsub, hdiv]
        simp only [Nat.pow_zero, Nat.zero_add, hki, ↓reduceIte, show (63 : Nat) < 64 by decide,
          decide_true, Bool.true_and, hmt]
        have hW' : (18446744073709551616 : Nat) = 2 ^ 64 := by decide
        rw [hW', Nat.testBit_two_pow_sub_one]; simp [hi]
      · have hW' : (18446744073709551616 : Nat) = 2 ^ 64 := by decide
        have hdivlt : a / 2 ^ k < 2 ^ (64 - k) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add,
            show 64 - k + k = 64 by omega]
          exact ha'
        have hmul : 2 ^ 64 - 2 ^ (64 - k) = 2 ^ (64 - k) * (2 ^ k - 1) := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.pow_add, show 64 - k + k = 64 by omega]
        rw [hW', hmul, testBit_add_two_pow_mul _ _ _ _ hdivlt]
        by_cases hki : k + i < 64
        · have hil : i < 64 - k := by omega
          simp [hki, hil, Nat.testBit_div_two_pow, Nat.add_comm]
        · have hil : ¬ (i < 64 - k) := by omega
          simp only [hki, hil, ↓reduceIte, show (63 : Nat) < 64 by decide, decide_true,
            Bool.true_and, hmt, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
          omega
  | ltu =>
    have hult : decide ((BitVec.ofNat 64 a).toNat < (BitVec.ofNat 64 b).toNat) =
        !BitVec.carry 64 (BitVec.ofNat 64 a) (~~~BitVec.ofNat 64 b) true :=
      BitVec.ult_eq_not_carry _ _
    simp only [evalBOp, wordBOp, ← hult, boolWord, BitVec.toNat_ofNat, W64, Nat.mod_eq_of_lt ha',
      Nat.mod_eq_of_lt hb', decide_eq_true_eq]
    split <;> rfl
  | notLower =>
    have hult : decide ((BitVec.ofNat 64 a).toNat < (BitVec.ofNat 64 b).toNat) =
        !BitVec.carry 64 (BitVec.ofNat 64 a) (~~~BitVec.ofNat 64 b) true :=
      BitVec.ult_eq_not_carry _ _
    have hge : BitVec.carry 64 (BitVec.ofNat 64 a) (~~~BitVec.ofNat 64 b) true =
        !decide ((BitVec.ofNat 64 a).toNat < (BitVec.ofNat 64 b).toNat) := by
      rw [hult, Bool.not_not]
    simp only [evalBOp, wordBOp, hge, boolWord, BitVec.toNat_ofNat, W64, Nat.mod_eq_of_lt ha',
      Nat.mod_eq_of_lt hb']
    by_cases h : b ≤ a
    · have h' : ¬ (a < b) := by omega
      simp [h, h']
    · have h' : a < b := by omega
      simp [h, h']
  | eq =>
    simp only [evalBOp, wordBOp, boolWord, W64, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb',
      beq_iff_eq, ofNat_inj ha hb]
    split <;> rfl
  | ne =>
    simp only [evalBOp, wordBOp, boolWord, W64, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb',
      Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ofNat_inj ha hb]
    split <;> simp_all

/-! ## Gate counts -/

theorem wireWord_length (g : Nat → Nat) : (wireWord g).length = 64 := by simp [wireWord]

theorem zipG_fst_length {f : Nat → Nat → Gs → Nat × Gs} :
    ∀ (xs ys : List Nat) (gs : Gs), (zipG f xs ys gs).1.length ≤ xs.length
  | [], _, _ => by simp [zipG]
  | _ :: _, [], _ => by simp [zipG]
  | x :: xs, y :: ys, gs => by
    have := zipG_fst_length (f := f) xs ys (f x y gs).2
    simp only [zipG, List.length_cons]; omega

theorem addG_fst_length : ∀ (c : Nat) (xs ys : List Nat) (gs : Gs),
    (addG c xs ys gs).1.1.length ≤ xs.length
  | _, [], _, _ => by simp [addG]
  | _, _ :: _, [], _ => by simp [addG]
  | c, x :: xs, y :: ys, gs => by
    have := addG_fst_length (fullAdd x y c gs).1.2 xs ys (fullAdd x y c gs).2
    simp only [addG, List.length_cons]; omega

theorem wAnd_length (a b : List Nat) (gs : Gs) : (wAnd a b gs).2.length ≤ gs.length + a.length := by
  have := zipG_length (f := bAnd) (n := 1) (fun x y gs => Nat.le_of_eq (bAnd_length x y gs)) a b gs
  simpa [wAnd] using this

theorem wOr_length (a b : List Nat) (gs : Gs) : (wOr a b gs).2.length ≤ gs.length + a.length := by
  have := zipG_length (f := bOr) (n := 1) (fun x y gs => Nat.le_of_eq (bOr_length x y gs)) a b gs
  simpa [wOr] using this

theorem wXor_length (a b : List Nat) (gs : Gs) : (wXor a b gs).2.length ≤ gs.length + a.length := by
  have := zipG_length (f := bXor) (n := 1) (fun x y gs => Nat.le_of_eq (bXor_length x y gs)) a b gs
  simpa [wXor] using this

theorem wNot_length (a : List Nat) (gs : Gs) : (wNot a gs).2.length ≤ gs.length + a.length := by
  have := zipG_length (f := fun x _ => bNot x) (n := 1)
    (fun x _ gs => Nat.le_of_eq (bNot_length x gs)) a a gs
  simpa [wNot] using this

theorem wMux_length (c : Nat) (a b : List Nat) (gs : Gs) :
    (wMux c a b gs).2.length ≤ gs.length + 3 * a.length :=
  zipG_length (f := bMux c) (n := 3) (fun x y gs => Nat.le_of_eq (bMux_length c x y gs)) a b gs

theorem wNonzero_length (ff : Nat) (a : List Nat) (gs : Gs) :
    (wNonzero ff a gs).2.length = gs.length + a.length := orG_length ff a gs

theorem wSubC_length (k : Consts) (a b : List Nat) (gs : Gs) :
    (wSubC k a b gs).2.length ≤ gs.length + b.length + 5 * a.length := by
  have h1 := wNot_length b gs
  have h2 := addG_length k.tt a (wNot b gs).1 (wNot b gs).2
  simp only [wSubC, wAddC]; omega

theorem wEq_length (k : Consts) (a b : List Nat) (gs : Gs) :
    (wEq k a b gs).2.length ≤ gs.length + 2 * a.length + 1 := by
  have h1 := wXor_length a b gs
  have h2 := wNonzero_length k.ff (wXor a b gs).1 (wXor a b gs).2
  have h3 : (wXor a b gs).1.length ≤ a.length := zipG_fst_length a b gs
  simp only [wEq, bNot_length]; omega

theorem mulLoop_length (k : Consts) (a b : List Nat) : ∀ (n s : Nat) (acc : List Nat) (gs : Gs),
    acc.length ≤ 64 → (mulLoop k a b n s acc gs).2.length ≤ gs.length + n * 384
  | 0, _, _, gs, _ => by simp [mulLoop]
  | n + 1, s, acc, gs, hacc => by
    have h1 := wAnd_length (wShl k a s) (wRep (b.getD s 0)) gs
    rw [wShl, wireWord_length] at h1
    have h2 := addG_length k.ff acc (wAnd (wShl k a s) (wRep (b.getD s 0)) gs).1
      (wAnd (wShl k a s) (wRep (b.getD s 0)) gs).2
    have h3 := addG_fst_length k.ff acc (wAnd (wShl k a s) (wRep (b.getD s 0)) gs).1
      (wAnd (wShl k a s) (wRep (b.getD s 0)) gs).2
    have h4 := mulLoop_length k a b n (s + 1) _ (addG k.ff acc
      (wAnd (wShl k a s) (wRep (b.getD s 0)) gs).1 (wAnd (wShl k a s) (wRep (b.getD s 0)) gs).2).2
      (Nat.le_trans h3 hacc)
    simp only [mulLoop, wAddC]
    rw [wShl] at h4 h2
    simp only [wShl]
    omega

theorem mulG_length (k : Consts) (a b : List Nat) (gs : Gs) (ha : a.length ≤ 64) :
    (mulG k a b gs).2.length ≤ gs.length + 24256 := by
  have h1 := wAnd_length a (wRep (b.getD 0 0)) gs
  have h2 : (wAnd a (wRep (b.getD 0 0)) gs).1.length ≤ a.length := zipG_fst_length _ _ gs
  have h3 := mulLoop_length k a b 63 1 _ (wAnd a (wRep (b.getD 0 0)) gs).2 (Nat.le_trans h2 ha)
  simp only [mulG]; omega

/-- The number of gates `primG` appends for words of 64 wires. -/
def primCost : BOp → Nat
  | .add => 320
  | .sub => 384
  | .mul => 24256
  | .div | .rem => 0
  | .and | .or | .xor => 64
  | .shl _ | .lsr _ | .asr _ => 0
  | .ltu => 385
  | .notLower => 384
  | .eq => 129
  | .ne => 130

theorem primG_length (k : Consts) (op : BOp) (a b : List Nat) (gs : Gs) (ha : a.length = 64)
    (hb : b.length = 64) : (primG k op a b gs).2.length ≤ gs.length + primCost op := by
  cases op with
  | add => have := addG_length k.ff a b gs; simp only [primG, wAddC, primCost]; omega
  | sub => have := wSubC_length k a b gs; simp only [primG, primCost]; omega
  | mul => exact mulG_length k a b gs (Nat.le_of_eq ha)
  | div => simp [primG, primCost]
  | rem => simp [primG, primCost]
  | and => have := wAnd_length a b gs; simp only [primG, primCost]; omega
  | or => have := wOr_length a b gs; simp only [primG, primCost]; omega
  | xor => have := wXor_length a b gs; simp only [primG, primCost]; omega
  | shl n => simp [primG, primCost]
  | lsr n => simp [primG, primCost]
  | asr n => simp [primG, primCost]
  | ltu => have := wSubC_length k a b gs; simp only [primG, primCost, bNot_length]; omega
  | notLower => have := wSubC_length k a b gs; simp only [primG, primCost]; omega
  | eq => have := wEq_length k a b gs; simp only [primG, primCost]; omega
  | ne => have := wEq_length k a b gs; simp only [primG, primCost, bNot_length]; omega

end Dsig.Compiler.RegionDescriptor
