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

/-! ## Multiplication -/

/-- Shift-and-add: `acc + (if b[s] then a <<< s else 0)` for `s` from the given index. -/
def mulLoop (k : Consts) (a b : List Nat) : Nat → Nat → List Nat → Gs → List Nat × Gs
  | 0, _, acc, gs => (acc, gs)
  | n + 1, s, acc, gs =>
    let m := wAnd (wShift k .Lsl a s) (wRep (b.getD s 0)) gs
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
    obtain ⟨s1, m1⟩ := wAnd_spec (wShift_spec hk .Lsl ha (n := t + 1) (by omega))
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

/-! ## Memory cells -/

/-- The first cell at address `a` among cells laid out from the constant address `b`, and
whether there is one. -/
def loadG (k : Consts) (a : List Nat) : List (List Nat) → BitVec 64 → Gs → (List Nat × Nat) × Gs
  | [], _, gs => ((wConst k 0#64, k.ff), gs)
  | m :: ms, b, gs =>
    let rr := loadG k a ms (b + 8) gs
    let hit := wEq k a (wConst k b) rr.2
    let v := wMux hit.1 m rr.1.1 hit.2
    let f := bOr hit.1 rr.1.2 v.2
    ((v.1, f.1), f.2)

theorem loadG_spec {k : Consts} {a : List Nat} {av : BitVec 64} :
    ∀ (cells : List (List Nat)) (mem : List Word) (b : BitVec 64) (gs : Gs), ConstsR pin gs k →
      WordR pin gs a av → ListR (WordR pin gs) cells mem →
      Step gs (loadG k a cells b gs).2 ∧
        WordR pin (loadG k a cells b gs).2 (loadG k a cells b gs).1.1 (selLoad mem b av).1 ∧
        BitR pin (loadG k a cells b gs).2 (loadG k a cells b gs).1.2 (selLoad mem b av).2
  | [], [], _, gs, hk, _, _ => ⟨Step.refl gs, wConst_spec hk _, hk.2⟩
  | [], _ :: _, _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, _, h => h.elim
  | m :: ms, v :: vs, b, gs, hk, ha, hm => by
    obtain ⟨s1, w1, f1⟩ := loadG_spec ms vs (b + 8) gs hk ha hm.2
    obtain ⟨s2, e2⟩ := wEq_spec (hk.mono s1) (ha.mono s1) (wConst_spec (hk.mono s1) b)
    have s12 := s1.trans s2
    obtain ⟨s3, v3⟩ := wMux_spec e2 (hm.1.mono s12) (w1.mono s2)
    obtain ⟨s4, f4⟩ := bOr_spec pin (e2.mono s3) (f1.mono (s2.trans s3))
    refine ⟨s12.trans (s3.trans s4), (v3.mono s4).cast ?_, f4.cast ?_⟩
    · cases h : av == b <;> simp [selLoad, h]
    · cases h : av == b <;> simp [selLoad, h]

/-- Write `v` to the first cell at address `a`, when `en`. -/
def storeG (k : Consts) (a v : List Nat) : Nat → List (List Nat) → BitVec 64 → Gs →
    List (List Nat) × Gs
  | _, [], _, gs => ([], gs)
  | en, m :: ms, b, gs =>
    let hit := wEq k a (wConst k b) gs
    let wr := bAnd en hit.1 hit.2
    let m' := wMux wr.1 v m wr.2
    let nh := bNot hit.1 m'.2
    let en' := bAnd en nh.1 nh.2
    let rest := storeG k a v en'.1 ms (b + 8) en'.2
    (m'.1 :: rest.1, rest.2)

theorem storeG_spec {k : Consts} {a v : List Nat} {av vv : BitVec 64} :
    ∀ (cells : List (List Nat)) (mem : List Word) (en : Nat) (enb : Bool) (b : BitVec 64) (gs : Gs),
      ConstsR pin gs k → BitR pin gs en enb → WordR pin gs a av → WordR pin gs v vv →
      ListR (WordR pin gs) cells mem →
      Step gs (storeG k a v en cells b gs).2 ∧
        ListR (WordR pin (storeG k a v en cells b gs).2) (storeG k a v en cells b gs).1
          (selStore enb mem b av vv)
  | [], [], _, _, _, gs, _, _, _, _, _ => ⟨Step.refl gs, trivial⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, _, _, _, _, _, h => h.elim
  | m :: ms, w :: ws, en, enb, b, gs, hk, hen, ha, hv, hm => by
    obtain ⟨s1, e1⟩ := wEq_spec hk ha (wConst_spec hk b)
    obtain ⟨s2, w2⟩ := bAnd_spec pin (hen.mono s1) e1
    have s12 := s1.trans s2
    obtain ⟨s3, m3⟩ := wMux_spec w2 (hv.mono s12) (hm.1.mono s12)
    have s13 := s12.trans s3
    obtain ⟨s4, n4⟩ := bNot_spec pin (e1.mono (s2.trans s3))
    have s14 := s13.trans s4
    obtain ⟨s5, e5⟩ := bAnd_spec pin (hen.mono s14) n4
    have s15 := s14.trans s5
    obtain ⟨s6, r6⟩ := storeG_spec ms ws _ _ (b + 8) _ (hk.mono s15) e5 (ha.mono s15) (hv.mono s15)
      (ListR.imp (fun _ _ h => h.mono s15) hm.2)
    exact ⟨s15.trans s6, m3.mono (s4.trans (s5.trans s6)), r6⟩

/-! ## Expressions -/

/-- The wires of a state: one word per variable and per cell, the clock word, and `ok`. -/
structure CSt where
  vars : List (List Nat)
  mem : List (List Nat)
  clock : List Nat
  ok : Nat

/-- The wires `cs` carry the state `s`. -/
def StR (pin : Nat → Bool) (gs : Gs) (cs : CSt) (s : MSt) : Prop :=
  ListR (WordR pin gs) cs.vars s.vars ∧ ListR (WordR pin gs) cs.mem s.mem ∧
    WordR pin gs cs.clock s.clock ∧ BitR pin gs cs.ok s.ok

theorem StR.mono {gs gs' : Gs} {cs : CSt} {s : MSt} (h : StR pin gs cs s) (st : Step gs gs') :
    StR pin gs' cs s :=
  ⟨ListR.imp (fun _ _ hw => hw.mono st) h.1, ListR.imp (fun _ _ hw => hw.mono st) h.2.1,
    h.2.2.1.mono st, h.2.2.2.mono st⟩

/-- The word and the defined bit of an expression. -/
def lowerE (L : Layout) (k : Consts) (cs : CSt) : FExp → Gs → (List Nat × Nat) × Gs
  | .const w, gs => ((wConst k w, k.tt), gs)
  | .var i, gs => ((cs.vars.getD i [], k.tt), gs)
  | .load a, gs =>
    let ra := lowerE L k cs a gs
    let rl := loadG k ra.1.1 cs.mem L.base ra.2
    let rd := bAnd ra.1.2 rl.1.2 rl.2
    ((rl.1.1, rd.1), rd.2)
  | .op o a b, gs =>
    let ra := lowerE L k cs a gs
    let rb := lowerE L k cs b ra.2
    let rv := binG k o ra.1.1 rb.1.1 rb.2
    let rd := bAnd ra.1.2 rb.1.2 rv.2
    ((rv.1, rd.1), rd.2)
  | .mul a b, gs =>
    let ra := lowerE L k cs a gs
    let rb := lowerE L k cs b ra.2
    let rv := mulG k ra.1.1 rb.1.1 rb.2
    let rd := bAnd ra.1.2 rb.1.2 rv.2
    ((rv.1, rd.1), rd.2)
  | .cmp c a b, gs =>
    let ra := lowerE L k cs a gs
    let rb := lowerE L k cs b ra.2
    let rc := cmpG k c ra.1.1 rb.1.1 rb.2
    let rd := bAnd ra.1.2 rb.1.2 rc.2
    ((wBool k rc.1, rd.1), rd.2)
  | .shift sh a n, gs =>
    let ra := lowerE L k cs a gs
    ((wShift k sh ra.1.1 n, ra.1.2), ra.2)

attribute [local irreducible] mulG in
theorem lowerE_spec {L : Layout} {k : Consts} {cs : CSt} {s : MSt}
    (hlen : cs.vars.length = L.nvars) :
    ∀ (e : FExp) (gs : Gs), ConstsR pin gs k → StR pin gs cs s → e.WF L →
      Step gs (lowerE L k cs e gs).2 ∧
        WordR pin (lowerE L k cs e gs).2 (lowerE L k cs e gs).1.1 (e.eval L s).1 ∧
        BitR pin (lowerE L k cs e gs).2 (lowerE L k cs e gs).1.2 (e.eval L s).2
  | .const w, gs, hk, _, _ => ⟨Step.refl gs, wConst_spec hk w, hk.1⟩
  | .var i, gs, hk, hst, hwf =>
    ⟨Step.refl gs, ListR.getD [] 0 hst.1 i (by rw [hlen]; exact hwf), hk.1⟩
  | .load a, gs, hk, hst, hwf => by
    obtain ⟨s1, w1, d1⟩ := lowerE_spec hlen a gs hk hst hwf
    obtain ⟨s2, w2, f2⟩ := loadG_spec cs.mem s.mem L.base _ (hk.mono s1) w1 (hst.mono s1).2.1
    obtain ⟨s3, d3⟩ := bAnd_spec pin (d1.mono s2) f2
    exact ⟨s1.trans (s2.trans s3), w2.mono s3, d3⟩
  | .op o a b, gs, hk, hst, hwf => by
    obtain ⟨s1, w1, d1⟩ := lowerE_spec hlen a gs hk hst hwf.1
    obtain ⟨s2, w2, d2⟩ := lowerE_spec hlen b _ (hk.mono s1) (hst.mono s1) hwf.2
    have s12 := s1.trans s2
    obtain ⟨s3, w3⟩ := binG_spec (hk.mono s12) o (w1.mono s2) w2
    obtain ⟨s4, d4⟩ := bAnd_spec pin (d1.mono (s2.trans s3)) (d2.mono s3)
    exact ⟨s12.trans (s3.trans s4), w3.mono s4, d4⟩
  | .mul a b, gs, hk, hst, hwf => by
    obtain ⟨s1, w1, d1⟩ := lowerE_spec hlen a gs hk hst hwf.1
    obtain ⟨s2, w2, d2⟩ := lowerE_spec hlen b _ (hk.mono s1) (hst.mono s1) hwf.2
    have s12 := s1.trans s2
    obtain ⟨s3, w3⟩ := mulG_spec (hk.mono s12) (w1.mono s2) w2
    obtain ⟨s4, d4⟩ := bAnd_spec pin (d1.mono (s2.trans s3)) (d2.mono s3)
    exact ⟨s12.trans (s3.trans s4), w3.mono s4, d4⟩
  | .cmp c a b, gs, hk, hst, hwf => by
    obtain ⟨s1, w1, d1⟩ := lowerE_spec hlen a gs hk hst hwf.1
    obtain ⟨s2, w2, d2⟩ := lowerE_spec hlen b _ (hk.mono s1) (hst.mono s1) hwf.2
    have s12 := s1.trans s2
    obtain ⟨s3, c3⟩ := cmpG_spec (hk.mono s12) c (w1.mono s2) w2
    obtain ⟨s4, d4⟩ := bAnd_spec pin (d1.mono (s2.trans s3)) (d2.mono s3)
    exact ⟨s12.trans (s3.trans s4), wBool_spec (hk.mono (s12.trans (s3.trans s4))) (c3.mono s4), d4⟩
  | .shift sh a n, gs, hk, hst, hwf => by
    obtain ⟨s1, w1, d1⟩ := lowerE_spec hlen a gs hk hst hwf.2
    exact ⟨s1, wShift_spec (hk.mono s1) sh w1 hwf.1, d1⟩

end

end PanZk.Compile
