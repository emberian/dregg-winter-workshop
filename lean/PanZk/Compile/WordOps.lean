import PanZk.Compile.Builder

/-! # Word builders

A 64-bit word is a list of 64 wires, least significant first. `WordR` says the wires carry the
bits of a `BitVec 64`; the builders here are specified against `BitVec` operations. -/

namespace PanZk.Compile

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

end PanZk.Compile
