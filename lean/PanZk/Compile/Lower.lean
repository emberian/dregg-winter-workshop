import PanZk.Compile.WordOps
import PanZk.Compile.Frag

/-! # Lowering the fragment to gates

`lowerE` and `lowerS` build the gates of an expression and of a statement under an enable wire.
They follow `FExp.eval` and `mexec` constructor by constructor, and `lowerE_spec` and
`lowerS_spec` say the wires they return carry exactly the values those functions compute. -/

namespace PanZk.Compile

open PanZk.Pancake

set_option autoImplicit false

/-- Wires carrying `true` and `false`. -/
structure Consts where
  tt : Nat
  ff : Nat

def ConstsR (pin : Nat → Bool) (gs : Gs) (k : Consts) : Prop :=
  BitR pin gs k.tt true ∧ BitR pin gs k.ff false

theorem ConstsR.mono {pin : Nat → Bool} {gs gs' : Gs} {k : Consts} (h : ConstsR pin gs k)
    (s : Step gs gs') : ConstsR pin gs' k :=
  ⟨h.1.mono s, h.2.mono s⟩

section
variable {pin : Nat → Bool}

/-! ## Words without gates -/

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

def wShift (k : Consts) (sh : Shift) (a : List Nat) (n : Nat) : List Nat :=
  match sh with
  | .Lsl => wireWord (fun i => if i < n then k.ff else a.getD (i - n) 0)
  | .Lsr => wireWord (fun i => if n + i < 64 then a.getD (n + i) 0 else k.ff)
  | .Asr => wireWord (fun i => if n + i < 64 then a.getD (n + i) 0 else a.getD 63 0)
  | .Ror => wireWord (fun i => if i < 64 - n then a.getD (n + i) 0 else a.getD (i - (64 - n)) 0)

theorem wShift_spec {gs : Gs} {k : Consts} (hk : ConstsR pin gs k) (sh : Shift) {a : List Nat}
    {x : BitVec 64} (ha : WordR pin gs a x) {n : Nat} (hn : n < 64) :
    WordR pin gs (wShift k sh a n) (shiftW sh x n) := by
  cases sh with
  | Lsl =>
    refine wireWord_spec (fun i hi => ?_)
    by_cases h : i < n
    · simp only [h, ↓reduceIte]; exact hk.2.cast (by simp [-BitVec.getLsbD_eq_getElem, shiftW, h])
    · simp only [h, ↓reduceIte]
      exact (ha.bit (i := i - n) (by omega)).cast (by simp [-BitVec.getLsbD_eq_getElem, shiftW, h, hi])
  | Lsr =>
    refine wireWord_spec (fun i hi => ?_)
    by_cases h : n + i < 64
    · simp only [h, ↓reduceIte]; exact (ha.bit h).cast (by simp [-BitVec.getLsbD_eq_getElem, shiftW])
    · simp only [h, ↓reduceIte]
      exact hk.2.cast (by
        have : x.getLsbD (n + i) = false := BitVec.getLsbD_of_ge x (n + i) (by omega)
        simp [-BitVec.getLsbD_eq_getElem, shiftW, this])
  | Asr =>
    refine wireWord_spec (fun i hi => ?_)
    by_cases h : n + i < 64
    · simp only [h, ↓reduceIte]
      exact (ha.bit h).cast (by simp [-BitVec.getLsbD_eq_getElem, shiftW, BitVec.getLsbD_sshiftRight, h, hi])
    · simp only [h, ↓reduceIte]
      exact (ha.bit (i := 63) (by omega)).cast (by
        simp [-BitVec.getLsbD_eq_getElem, shiftW, BitVec.getLsbD_sshiftRight, h, hi, BitVec.msb_eq_getLsbD_last])
  | Ror =>
    refine wireWord_spec (fun i hi => ?_)
    have hm : n % 64 = n := Nat.mod_eq_of_lt hn
    by_cases h : i < 64 - n
    · simp only [h, ↓reduceIte]
      exact (ha.bit (i := n + i) (by omega)).cast (by
        simp [-BitVec.getLsbD_eq_getElem, shiftW, BitVec.getLsbD_rotateRight, hm, h])
    · simp only [h, ↓reduceIte]
      exact (ha.bit (i := i - (64 - n)) (by omega)).cast (by
        simp [-BitVec.getLsbD_eq_getElem, shiftW, BitVec.getLsbD_rotateRight, hm, h, hi])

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

def binG (k : Consts) : Binop → List Nat → List Nat → Gs → List Nat × Gs
  | .Add, a, b, gs => let r := wAddC k.ff a b gs; (r.1.1, r.2)
  | .Sub, a, b, gs => let r := wSubC k a b gs; (r.1.1, r.2)
  | .And, a, b, gs => wAnd a b gs
  | .Or, a, b, gs => wOr a b gs
  | .Xor, a, b, gs => wXor a b gs

theorem binG_spec {gs : Gs} {k : Consts} (hk : ConstsR pin gs k) (o : Binop) {a b : List Nat}
    {x y : BitVec 64} (ha : WordR pin gs a x) (hb : WordR pin gs b y) :
    Step gs (binG k o a b gs).2 ∧ WordR pin (binG k o a b gs).2 (binG k o a b gs).1 (binopW o x y) := by
  cases o with
  | Add =>
    obtain ⟨s, r, _⟩ := wAddC_spec hk.2 ha hb
    exact ⟨s, r.cast (add_ofBool_false x y)⟩
  | Sub =>
    obtain ⟨s, r, _⟩ := wSubC_spec hk ha hb
    exact ⟨s, r⟩
  | And => exact wAnd_spec ha hb
  | Or => exact wOr_spec ha hb
  | Xor => exact wXor_spec ha hb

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

def cmpG (k : Consts) : Cmp → List Nat → List Nat → Gs → Nat × Gs
  | .Equal, a, b, gs => wEq k a b gs
  | .NotEqual, a, b, gs => let e := wEq k a b gs; bNot e.1 e.2
  | .Lower, a, b, gs => let r := wSubC k a b gs; bNot r.1.2 r.2
  | .NotLower, a, b, gs => let r := wSubC k a b gs; (r.1.2, r.2)
  | .Less, a, b, gs =>
    let r := wSubC k a b gs
    let t := bXor (a.getD 63 0) (b.getD 63 0) r.2
    let u := bXor t.1 r.1.2 t.2
    bNot u.1 u.2
  | .NotLess, a, b, gs =>
    let r := wSubC k a b gs
    let t := bXor (a.getD 63 0) (b.getD 63 0) r.2
    bXor t.1 r.1.2 t.2
  | .Test, a, b, gs =>
    let w := wAnd a b gs
    let nz := wNonzero k.ff w.1 w.2
    bNot nz.1 nz.2
  | .NotTest, a, b, gs =>
    let w := wAnd a b gs
    wNonzero k.ff w.1 w.2

theorem slt_bits (x y : BitVec 64) :
    x.slt y = !((x.getLsbD 63 ^^ y.getLsbD 63) ^^ BitVec.carry 64 x (~~~y) true) := by
  rw [BitVec.slt_eq_not_carry, BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
  generalize BitVec.carry 64 x (~~~y) true = c
  show (x.getLsbD 63 == y.getLsbD 63).xor c = _
  cases x.getLsbD 63 <;> cases y.getLsbD 63 <;> cases c <;> rfl

theorem cmpG_spec {gs : Gs} {k : Consts} (hk : ConstsR pin gs k) (c : Cmp) {a b : List Nat}
    {x y : BitVec 64} (ha : WordR pin gs a x) (hb : WordR pin gs b y) :
    Step gs (cmpG k c a b gs).2 ∧ BitR pin (cmpG k c a b gs).2 (cmpG k c a b gs).1 (wordCmp c x y) := by
  have hult : decide (x.toNat < y.toNat) = !BitVec.carry 64 x (~~~y) true :=
    BitVec.ult_eq_not_carry x y
  cases c with
  | Equal => exact wEq_spec hk ha hb
  | NotEqual =>
    obtain ⟨s1, r1⟩ := wEq_spec hk ha hb
    obtain ⟨s2, r2⟩ := bNot_spec pin r1
    exact ⟨s1.trans s2, r2.cast (by simp [wordCmp, bne])⟩
  | Lower =>
    obtain ⟨s1, _, c1⟩ := wSubC_spec hk ha hb
    obtain ⟨s2, r2⟩ := bNot_spec pin c1
    exact ⟨s1.trans s2, r2.cast (by simp only [wordCmp]; exact hult.symm)⟩
  | NotLower =>
    obtain ⟨s1, _, c1⟩ := wSubC_spec hk ha hb
    exact ⟨s1, c1.cast (by simp only [wordCmp]; rw [hult, Bool.not_not])⟩
  | Less =>
    obtain ⟨s1, _, c1⟩ := wSubC_spec hk ha hb
    obtain ⟨s2, r2⟩ := bXor_spec pin ((ha.bit (i := 63) (by omega)).mono s1)
      ((hb.bit (i := 63) (by omega)).mono s1)
    obtain ⟨s3, r3⟩ := bXor_spec pin r2 (c1.mono s2)
    obtain ⟨s4, r4⟩ := bNot_spec pin r3
    exact ⟨s1.trans (s2.trans (s3.trans s4)), r4.cast (by simp only [wordCmp]; exact (slt_bits x y).symm)⟩
  | NotLess =>
    obtain ⟨s1, _, c1⟩ := wSubC_spec hk ha hb
    obtain ⟨s2, r2⟩ := bXor_spec pin ((ha.bit (i := 63) (by omega)).mono s1)
      ((hb.bit (i := 63) (by omega)).mono s1)
    obtain ⟨s3, r3⟩ := bXor_spec pin r2 (c1.mono s2)
    exact ⟨s1.trans (s2.trans s3), r3.cast (by simp only [wordCmp]; rw [slt_bits, Bool.not_not])⟩
  | Test =>
    obtain ⟨s1, r1⟩ := wAnd_spec ha hb
    obtain ⟨s2, r2⟩ := wNonzero_spec (hk.2.mono s1) r1
    obtain ⟨s3, r3⟩ := bNot_spec pin r2
    exact ⟨s1.trans (s2.trans s3), r3.cast (by simp [wordCmp, bne])⟩
  | NotTest =>
    obtain ⟨s1, r1⟩ := wAnd_spec ha hb
    obtain ⟨s2, r2⟩ := wNonzero_spec (hk.2.mono s1) r1
    exact ⟨s1.trans s2, r2.cast (by simp [wordCmp])⟩

end

end PanZk.Compile
