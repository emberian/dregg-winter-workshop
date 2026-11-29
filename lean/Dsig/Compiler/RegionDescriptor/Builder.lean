import Dsig.Compiler.RegionDescriptor.Circuit

/-! # `Dsig.Compiler.RegionDescriptor.Builder` — building gate circuits

Functions that append gates to a gate list and return the new wires, each with a specification
of the form: the new list extends the old one (`Step`), and the returned wires carry the stated
values (`BitR`, `BitsR`). Wire values are read under a fixed public input `pin`. Each builder
also has a bound on the number of gates it appends. -/

namespace Dsig.Compiler.RegionDescriptor

set_option autoImplicit false

abbrev Gs := List Gate

/-- The value of wire `x`. -/
def bv (pin : Nat → Bool) (gs : Gs) (x : Nat) : Bool := (evalGates pin gs).getD x false

theorem evalGates_prefix (pin : Nat → Bool) (gs e : Gs) :
    ∃ t, evalGates pin (gs ++ e) = evalGates pin gs ++ t := by
  have h : ∀ (e : Gs) (acc : List Bool),
      ∃ t, e.foldl (fun acc g => acc ++ [g.val pin acc]) acc = acc ++ t := by
    intro e
    induction e with
    | nil => intro acc; exact ⟨[], by simp⟩
    | cons g e ih =>
      intro acc
      obtain ⟨t, ht⟩ := ih (acc ++ [g.val pin acc])
      exact ⟨g.val pin acc :: t, by simp [List.foldl_cons, ht]⟩
  simpa [evalGates, List.foldl_append] using h e _

theorem bv_append (pin : Nat → Bool) (gs e : Gs) (x : Nat) (hx : x < gs.length) :
    bv pin (gs ++ e) x = bv pin gs x := by
  obtain ⟨t, ht⟩ := evalGates_prefix pin gs e
  have hl : x < (evalGates pin gs).length := by rw [evalGates_length]; exact hx
  simp [bv, ht, List.getD_eq_getElem?_getD, List.getElem?_append_left hl]

/-- `gs'` is `gs` followed by gates that are not inputs, and is well formed if `gs` is. -/
structure Step (gs gs' : Gs) : Prop where
  ext : ∃ e, gs' = gs ++ e ∧ ∀ g ∈ e, g ≠ Gate.inp
  wf : GatesWF gs → GatesWF gs'

theorem Step.refl (gs : Gs) : Step gs gs :=
  ⟨⟨[], by simp⟩, id⟩

theorem Step.trans {a b c : Gs} (h1 : Step a b) (h2 : Step b c) : Step a c := by
  obtain ⟨e1, rfl, n1⟩ := h1.ext
  obtain ⟨e2, rfl, n2⟩ := h2.ext
  refine ⟨⟨e1 ++ e2, by simp, ?_⟩, fun h => h2.wf (h1.wf h)⟩
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact n1 g h
  · exact n2 g h

theorem Step.length_le {a b : Gs} (h : Step a b) : a.length ≤ b.length := by
  obtain ⟨e, rfl, _⟩ := h.ext
  simp

/-- Wire `x` exists and has value `b`. -/
def BitR (pin : Nat → Bool) (gs : Gs) (x : Nat) (b : Bool) : Prop :=
  x < gs.length ∧ bv pin gs x = b

theorem BitR.mono {pin : Nat → Bool} {gs gs' : Gs} {x : Nat} {b : Bool} (h : BitR pin gs x b)
    (s : Step gs gs') : BitR pin gs' x b := by
  obtain ⟨e, rfl, _⟩ := s.ext
  exact ⟨by simp; have := h.1; omega, by rw [bv_append pin gs e x h.1]; exact h.2⟩

theorem BitR.cast {pin : Nat → Bool} {gs : Gs} {x : Nat} {b b' : Bool} (h : BitR pin gs x b)
    (e : b = b') : BitR pin gs x b' := e ▸ h

/-! ## Single gates -/

def gate (g : Gate) (gs : Gs) : Nat × Gs := (gs.length, gs ++ [g])

theorem gate_step {g : Gate} {gs : Gs} (hg : g.WFAt gs.length) (hn : g ≠ Gate.inp) :
    Step gs (gate g gs).2 := by
  refine ⟨⟨[g], rfl, by simpa using hn⟩, fun hwf r hr => ?_⟩
  simp only [gate, List.length_append, List.length_cons, List.length_nil] at hr
  by_cases h : r < gs.length
  · simp only [gate, List.getElem_append_left h]
    exact hwf r h
  · have : r = gs.length := by omega
    subst this
    simpa [gate] using hg

theorem gate_bitR (pin : Nat → Bool) (g : Gate) (gs : Gs) :
    BitR pin (gate g gs).2 (gate g gs).1 (g.val pin (evalGates pin gs)) := by
  refine ⟨by simp [gate], ?_⟩
  have hl := evalGates_length pin gs
  simp [bv, gate, evalGates_append_singleton, List.getD_eq_getElem?_getD, ← hl]

def bConst (b : Bool) : Gs → Nat × Gs := gate (.const b)
def bAnd (x y : Nat) : Gs → Nat × Gs := gate (.and x y)
def bXor (x y : Nat) : Gs → Nat × Gs := gate (.xor x y)
def bOr (x y : Nat) : Gs → Nat × Gs := gate (.or x y)
def bNot (x : Nat) : Gs → Nat × Gs := gate (.not x)

section
variable (pin : Nat → Bool)

theorem bConst_spec (b : Bool) (gs : Gs) :
    Step gs (bConst b gs).2 ∧ BitR pin (bConst b gs).2 (bConst b gs).1 b :=
  ⟨gate_step trivial (by simp), gate_bitR pin _ gs⟩

theorem bAnd_spec {gs : Gs} {x y : Nat} {a b : Bool} (hx : BitR pin gs x a) (hy : BitR pin gs y b) :
    Step gs (bAnd x y gs).2 ∧ BitR pin (bAnd x y gs).2 (bAnd x y gs).1 (a && b) :=
  ⟨gate_step ⟨hx.1, hy.1⟩ (by simp),
    (gate_bitR pin _ gs).cast (by simp only [Gate.val]; rw [← hx.2, ← hy.2]; rfl)⟩

theorem bXor_spec {gs : Gs} {x y : Nat} {a b : Bool} (hx : BitR pin gs x a) (hy : BitR pin gs y b) :
    Step gs (bXor x y gs).2 ∧ BitR pin (bXor x y gs).2 (bXor x y gs).1 (a ^^ b) :=
  ⟨gate_step ⟨hx.1, hy.1⟩ (by simp),
    (gate_bitR pin _ gs).cast (by simp only [Gate.val]; rw [← hx.2, ← hy.2]; rfl)⟩

theorem bOr_spec {gs : Gs} {x y : Nat} {a b : Bool} (hx : BitR pin gs x a) (hy : BitR pin gs y b) :
    Step gs (bOr x y gs).2 ∧ BitR pin (bOr x y gs).2 (bOr x y gs).1 (a || b) :=
  ⟨gate_step ⟨hx.1, hy.1⟩ (by simp),
    (gate_bitR pin _ gs).cast (by simp only [Gate.val]; rw [← hx.2, ← hy.2]; rfl)⟩

theorem bNot_spec {gs : Gs} {x : Nat} {a : Bool} (hx : BitR pin gs x a) :
    Step gs (bNot x gs).2 ∧ BitR pin (bNot x gs).2 (bNot x gs).1 (!a) :=
  ⟨gate_step hx.1 (by simp),
    (gate_bitR pin _ gs).cast (by simp only [Gate.val]; rw [← hx.2]; rfl)⟩

/-- `if c then x else y`, as `y ^^ (c && (x ^^ y))`. -/
def bMux (c x y : Nat) (gs : Gs) : Nat × Gs :=
  let r1 := bXor x y gs
  let r2 := bAnd c r1.1 r1.2
  bXor y r2.1 r2.2

theorem bMux_spec {gs : Gs} {c x y : Nat} {cb a b : Bool} (hc : BitR pin gs c cb)
    (hx : BitR pin gs x a) (hy : BitR pin gs y b) :
    Step gs (bMux c x y gs).2 ∧ BitR pin (bMux c x y gs).2 (bMux c x y gs).1 (if cb then a else b) := by
  obtain ⟨s1, b1⟩ := bXor_spec pin hx hy
  obtain ⟨s2, b2⟩ := bAnd_spec pin (hc.mono s1) b1
  obtain ⟨s3, b3⟩ := bXor_spec pin (hy.mono (s1.trans s2)) b2
  exact ⟨s1.trans (s2.trans s3), b3.cast (by cases cb <;> cases a <;> cases b <;> rfl)⟩

/-- `!x || y`. -/
def bImp (x y : Nat) (gs : Gs) : Nat × Gs :=
  let r1 := bNot x gs
  bOr r1.1 y r1.2

theorem bImp_spec {gs : Gs} {x y : Nat} {a b : Bool} (hx : BitR pin gs x a) (hy : BitR pin gs y b) :
    Step gs (bImp x y gs).2 ∧ BitR pin (bImp x y gs).2 (bImp x y gs).1 (!a || b) := by
  obtain ⟨s1, b1⟩ := bNot_spec pin hx
  obtain ⟨s2, b2⟩ := bOr_spec pin b1 (hy.mono s1)
  exact ⟨s1.trans s2, b2⟩

end

/-! ## Lists related elementwise -/

def ListR {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ ListR R as bs
  | _, _ => False

theorem ListR.length_eq {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, ListR R as bs → as.length = bs.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by simp [ListR.length_eq (as := as) (bs := bs) h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem ListR.imp {α β : Type} {R R' : α → β → Prop} (hR : ∀ a b, R a b → R' a b) :
    ∀ {as : List α} {bs : List β}, ListR R as bs → ListR R' as bs
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨hR _ _ h.1, ListR.imp hR h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem ListR.getD {α β : Type} {R : α → β → Prop} (da : α) (db : β) :
    ∀ {as : List α} {bs : List β}, ListR R as bs → ∀ i, i < as.length →
      R (as.getD i da) (bs.getD i db)
  | [], [], _, _, hi => by simp at hi
  | _ :: _, _ :: _, h, 0, _ => by simpa using h.1
  | _ :: as, _ :: bs, h, i + 1, hi => by
    simpa using ListR.getD da db (as := as) (bs := bs) h.2 i (by simpa using hi)
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

theorem ListR.of_getD {α β : Type} {R : α → β → Prop} (da : α) (db : β) :
    ∀ {as : List α} {bs : List β}, as.length = bs.length →
      (∀ i, i < as.length → R (as.getD i da) (bs.getD i db)) → ListR R as bs
  | [], [], _, _ => trivial
  | a :: as, b :: bs, hl, h =>
    ⟨by simpa using h 0 (by simp),
      ListR.of_getD da db (by simpa using hl) (fun i hi => by simpa using h (i + 1) (by simpa using hi))⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem ListR.set {α β : Type} {R : α → β → Prop} {a : α} {b : β} (hab : R a b) :
    ∀ {as : List α} {bs : List β}, ListR R as bs → ∀ i, ListR R (as.set i a) (bs.set i b)
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, h, 0 => ⟨hab, h.2⟩
  | _ :: _, _ :: _, h, i + 1 => ⟨h.1, ListR.set hab h.2 i⟩
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

theorem ListR.append {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β} {as' : List α} {bs' : List β},
      ListR R as bs → ListR R as' bs' → ListR R (as ++ as') (bs ++ bs')
  | [], [], _, _, _, h' => h'
  | _ :: _, _ :: _, _, _, h, h' => ⟨h.1, ListR.append h.2 h'⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

/-- Wires `xs` carry the bits `bs`. -/
abbrev BitsR (pin : Nat → Bool) (gs : Gs) : List Nat → List Bool → Prop := ListR (BitR pin gs)

theorem BitsR.mono {pin : Nat → Bool} {gs gs' : Gs} {xs : List Nat} {bs : List Bool}
    (h : BitsR pin gs xs bs) (s : Step gs gs') : BitsR pin gs' xs bs :=
  ListR.imp (fun _ _ hb => hb.mono s) h

theorem ListR.map {α β γ : Type} {R : α → β → Prop} (f : γ → α) (g : γ → β) :
    ∀ (l : List γ), (∀ i ∈ l, R (f i) (g i)) → ListR R (l.map f) (l.map g)
  | [], _ => trivial
  | i :: l, h =>
    ⟨h i (by simp), ListR.map f g l (fun j hj => h j (List.mem_cons_of_mem _ hj))⟩

/-! ## Bit lists of a function -/

/-- `[f k, f (k + 1), …, f (k + n - 1)]`. -/
def bitsFrom (k n : Nat) (f : Nat → Bool) : List Bool := (List.range' k n).map f

/-- `[f 0, …, f (n - 1)]`. -/
def bitsN (n : Nat) (f : Nat → Bool) : List Bool := bitsFrom 0 n f

theorem bitsFrom_zero (k : Nat) (f : Nat → Bool) : bitsFrom k 0 f = [] := rfl

theorem bitsFrom_succ (k n : Nat) (f : Nat → Bool) :
    bitsFrom k (n + 1) f = f k :: bitsFrom (k + 1) n f := by
  simp [bitsFrom, List.range'_succ]

theorem bitsN_eq_map (n : Nat) (f : Nat → Bool) : bitsN n f = (List.range n).map f := by
  simp [bitsN, bitsFrom, List.range_eq_range']

theorem bitsFrom_congr {f g : Nat → Bool} : ∀ (n k : Nat),
    (∀ i, k ≤ i → i < k + n → f i = g i) → bitsFrom k n f = bitsFrom k n g
  | 0, _, _ => rfl
  | n + 1, k, h => by
    rw [bitsFrom_succ, bitsFrom_succ, h k (Nat.le_refl _) (by omega),
      bitsFrom_congr n (k + 1) (fun i h1 h2 => h i (by omega) (by omega))]

theorem bitsN_congr {n : Nat} {f g : Nat → Bool} (h : ∀ i, i < n → f i = g i) :
    bitsN n f = bitsN n g :=
  bitsFrom_congr n 0 (fun i _ hi => h i (by omega))

theorem bitsN_length (n : Nat) (f : Nat → Bool) : (bitsN n f).length = n := by
  simp [bitsN, bitsFrom]

theorem getD_bitsN {n i : Nat} (f : Nat → Bool) (hi : i < n) : (bitsN n f).getD i false = f i := by
  simp [bitsN_eq_map, List.getD_eq_getElem?_getD, hi]

theorem zipWith_bitsFrom (op : Bool → Bool → Bool) (f g : Nat → Bool) : ∀ (n k : Nat),
    List.zipWith op (bitsFrom k n f) (bitsFrom k n g) = bitsFrom k n (fun i => op (f i) (g i))
  | 0, _ => rfl
  | n + 1, k => by simp [bitsFrom_succ, zipWith_bitsFrom op f g n (k + 1)]

theorem zipWith_bitsN (op : Bool → Bool → Bool) (f g : Nat → Bool) (n : Nat) :
    List.zipWith op (bitsN n f) (bitsN n g) = bitsN n (fun i => op (f i) (g i)) :=
  zipWith_bitsFrom op f g n 0

theorem any_bitsFrom (f : Nat → Bool) : ∀ (n k : Nat),
    (bitsFrom k n f).any id = true ↔ ∃ i, k ≤ i ∧ i < k + n ∧ f i = true
  | 0, k => by simp [bitsFrom_zero]; intro i h1 h2; omega
  | n + 1, k => by
    rw [bitsFrom_succ, List.any_cons, Bool.or_eq_true, any_bitsFrom f n (k + 1)]
    constructor
    · rintro (h | ⟨i, h1, h2, h3⟩)
      · exact ⟨k, Nat.le_refl _, by omega, h⟩
      · exact ⟨i, by omega, by omega, h3⟩
    · rintro ⟨i, h1, h2, h3⟩
      by_cases hik : i = k
      · subst hik; exact .inl h3
      · exact .inr ⟨i, by omega, by omega, h3⟩

/-- Ripple carries of `f + g` with carry-in `c`. -/
def carryF (f g : Nat → Bool) (c : Bool) : Nat → Bool
  | 0 => c
  | i + 1 => Bool.atLeastTwo (f i) (g i) (carryF f g c i)

/-- Ripple-carry addition of two bit lists. -/
def addB (c : Bool) : List Bool → List Bool → List Bool × Bool
  | a :: as, b :: bs =>
    let rs := addB (Bool.atLeastTwo a b c) as bs
    ((a ^^ (b ^^ c)) :: rs.1, rs.2)
  | _, _ => ([], c)

theorem addB_bitsFrom (f g : Nat → Bool) (c : Bool) : ∀ (n k : Nat),
    addB (carryF f g c k) (bitsFrom k n f) (bitsFrom k n g) =
      (bitsFrom k n (fun i => f i ^^ (g i ^^ carryF f g c i)), carryF f g c (k + n))
  | 0, _ => rfl
  | n + 1, k => by
    have ih := addB_bitsFrom f g c n (k + 1)
    simp only [carryF] at ih
    simp only [bitsFrom_succ, addB, ih]
    rw [show k + 1 + n = k + (n + 1) by omega]

/-! ## Builders along wire lists -/

/-- Apply a two-input bit builder along two wire lists. -/
def zipG (f : Nat → Nat → Gs → Nat × Gs) : List Nat → List Nat → Gs → List Nat × Gs
  | x :: xs, y :: ys, gs =>
    let r := f x y gs
    let rs := zipG f xs ys r.2
    (r.1 :: rs.1, rs.2)
  | [], _, gs => ([], gs)
  | _ :: _, [], gs => ([], gs)

theorem zipG_spec (pin : Nat → Bool) {f : Nat → Nat → Gs → Nat × Gs} {op : Bool → Bool → Bool}
    {gs0 : Gs}
    (hf : ∀ gs, Step gs0 gs → ∀ x y a b, BitR pin gs x a → BitR pin gs y b →
      Step gs (f x y gs).2 ∧ BitR pin (f x y gs).2 (f x y gs).1 (op a b)) :
    ∀ (xs ys : List Nat) (as bs : List Bool) (gs : Gs), Step gs0 gs →
      BitsR pin gs xs as → BitsR pin gs ys bs →
      Step gs (zipG f xs ys gs).2 ∧
        BitsR pin (zipG f xs ys gs).2 (zipG f xs ys gs).1 (List.zipWith op as bs)
  | [], _, [], _, gs, _, _, _ => ⟨Step.refl gs, trivial⟩
  | [], _, _ :: _, _, _, _, hx, _ => hx.elim
  | _ :: _, _, [], _, _, _, hx, _ => hx.elim
  | _ :: _, [], _ :: _, [], gs, _, _, _ => ⟨Step.refl gs, trivial⟩
  | _ :: _, [], _, _ :: _, _, _, _, hy => hy.elim
  | _ :: _, _ :: _, _, [], _, _, _, hy => hy.elim
  | x :: xs, y :: ys, a :: as, b :: bs, gs, s0, hx, hy => by
    obtain ⟨s1, b1⟩ := hf gs s0 x y a b hx.1 hy.1
    obtain ⟨s2, b2⟩ := zipG_spec pin hf xs ys as bs (f x y gs).2 (s0.trans s1)
      (BitsR.mono hx.2 s1) (BitsR.mono hy.2 s1)
    exact ⟨s1.trans s2, b1.mono s2, b2⟩

/-- Sum and carry-out of three bits. -/
def fullAdd (x y c : Nat) (gs : Gs) : (Nat × Nat) × Gs :=
  let r1 := bXor x y gs
  let r2 := bXor r1.1 c r1.2
  let r3 := bAnd x y r2.2
  let r4 := bAnd r1.1 c r3.2
  let r5 := bOr r3.1 r4.1 r4.2
  ((r2.1, r5.1), r5.2)

theorem fullAdd_spec (pin : Nat → Bool) {gs : Gs} {x y c : Nat} {a b cb : Bool}
    (hx : BitR pin gs x a) (hy : BitR pin gs y b) (hc : BitR pin gs c cb) :
    Step gs (fullAdd x y c gs).2 ∧
      BitR pin (fullAdd x y c gs).2 (fullAdd x y c gs).1.1 (a ^^ (b ^^ cb)) ∧
      BitR pin (fullAdd x y c gs).2 (fullAdd x y c gs).1.2 (Bool.atLeastTwo a b cb) := by
  obtain ⟨s1, b1⟩ := bXor_spec pin hx hy
  obtain ⟨s2, b2⟩ := bXor_spec pin b1 (hc.mono s1)
  have s12 := s1.trans s2
  obtain ⟨s3, b3⟩ := bAnd_spec pin (hx.mono s12) (hy.mono s12)
  obtain ⟨s4, b4⟩ := bAnd_spec pin (b1.mono (s2.trans s3)) (hc.mono (s12.trans s3))
  obtain ⟨s5, b5⟩ := bOr_spec pin (b3.mono s4) b4
  exact ⟨s12.trans (s3.trans (s4.trans s5)),
    (b2.mono (s3.trans (s4.trans s5))).cast (by cases a <;> cases b <;> cases cb <;> rfl),
    b5.cast (by cases a <;> cases b <;> cases cb <;> rfl)⟩

/-- Ripple-carry adder: sum wires and carry-out. -/
def addG (c : Nat) : List Nat → List Nat → Gs → (List Nat × Nat) × Gs
  | x :: xs, y :: ys, gs =>
    let r := fullAdd x y c gs
    let rs := addG r.1.2 xs ys r.2
    ((r.1.1 :: rs.1.1, rs.1.2), rs.2)
  | [], _, gs => (([], c), gs)
  | _ :: _, [], gs => (([], c), gs)

theorem addG_spec (pin : Nat → Bool) :
    ∀ (xs ys : List Nat) (as bs : List Bool) (c : Nat) (cb : Bool) (gs : Gs),
      BitsR pin gs xs as → BitsR pin gs ys bs → BitR pin gs c cb →
      Step gs (addG c xs ys gs).2 ∧
        BitsR pin (addG c xs ys gs).2 (addG c xs ys gs).1.1 (addB cb as bs).1 ∧
        BitR pin (addG c xs ys gs).2 (addG c xs ys gs).1.2 (addB cb as bs).2
  | [], _, [], _, _, _, gs, _, _, hc => ⟨Step.refl gs, trivial, hc⟩
  | [], _, _ :: _, _, _, _, _, hx, _, _ => hx.elim
  | _ :: _, _, [], _, _, _, _, hx, _, _ => hx.elim
  | _ :: _, [], _ :: _, [], _, _, gs, _, _, hc => ⟨Step.refl gs, trivial, hc⟩
  | _ :: _, [], _, _ :: _, _, _, _, _, hy, _ => hy.elim
  | _ :: _, _ :: _, _, [], _, _, _, _, hy, _ => hy.elim
  | x :: xs, y :: ys, a :: as, b :: bs, c, cb, gs, hx, hy, hc => by
    obtain ⟨s1, b1, c1⟩ := fullAdd_spec pin hx.1 hy.1 hc
    obtain ⟨s2, b2, c2⟩ := addG_spec pin xs ys as bs (fullAdd x y c gs).1.2 _ (fullAdd x y c gs).2
      (BitsR.mono hx.2 s1) (BitsR.mono hy.2 s1) c1
    exact ⟨s1.trans s2, ⟨b1.mono s2, b2⟩, c2⟩

/-- Or of an accumulator wire with every wire of a list. -/
def orG (acc : Nat) : List Nat → Gs → Nat × Gs
  | [], gs => (acc, gs)
  | x :: xs, gs =>
    let r := bOr acc x gs
    orG r.1 xs r.2

theorem orG_spec (pin : Nat → Bool) :
    ∀ (xs : List Nat) (bs : List Bool) (acc : Nat) (ab : Bool) (gs : Gs),
      BitR pin gs acc ab → BitsR pin gs xs bs →
      Step gs (orG acc xs gs).2 ∧ BitR pin (orG acc xs gs).2 (orG acc xs gs).1 (ab || bs.any id)
  | [], [], _, _, gs, ha, _ => ⟨Step.refl gs, ha.cast (by simp)⟩
  | [], _ :: _, _, _, _, _, hx => hx.elim
  | _ :: _, [], _, _, _, _, hx => hx.elim
  | x :: xs, b :: bs, acc, ab, gs, ha, hx => by
    obtain ⟨s1, b1⟩ := bOr_spec pin ha hx.1
    obtain ⟨s2, b2⟩ := orG_spec pin xs bs _ _ _ b1 (BitsR.mono hx.2 s1)
    exact ⟨s1.trans s2, b2.cast (by simp [Bool.or_assoc])⟩


/-! ## Gate counts -/

theorem gate_length (g : Gate) (gs : Gs) : (gate g gs).2.length = gs.length + 1 := by
  simp [gate]

theorem bConst_length (b : Bool) (gs : Gs) : (bConst b gs).2.length = gs.length + 1 := gate_length _ gs
theorem bAnd_length (x y : Nat) (gs : Gs) : (bAnd x y gs).2.length = gs.length + 1 := gate_length _ gs
theorem bXor_length (x y : Nat) (gs : Gs) : (bXor x y gs).2.length = gs.length + 1 := gate_length _ gs
theorem bOr_length (x y : Nat) (gs : Gs) : (bOr x y gs).2.length = gs.length + 1 := gate_length _ gs
theorem bNot_length (x : Nat) (gs : Gs) : (bNot x gs).2.length = gs.length + 1 := gate_length _ gs

theorem bMux_length (c x y : Nat) (gs : Gs) : (bMux c x y gs).2.length = gs.length + 3 := by
  simp only [bMux, bXor_length, bAnd_length]

theorem fullAdd_length (x y c : Nat) (gs : Gs) : (fullAdd x y c gs).2.length = gs.length + 5 := by
  simp only [fullAdd, bXor_length, bAnd_length, bOr_length]

/-- A bit builder appending at most `n` gates appends at most `n` per wire along a word. -/
theorem zipG_length {f : Nat → Nat → Gs → Nat × Gs} {n : Nat}
    (hf : ∀ x y gs, (f x y gs).2.length ≤ gs.length + n) :
    ∀ (xs ys : List Nat) (gs : Gs), (zipG f xs ys gs).2.length ≤ gs.length + n * xs.length
  | [], _, gs => by simp [zipG]
  | _ :: _, [], gs => by simp [zipG]
  | x :: xs, y :: ys, gs => by
    have h1 := hf x y gs
    have h2 := zipG_length hf xs ys (f x y gs).2
    simp only [zipG, List.length_cons, Nat.mul_succ]
    omega

theorem addG_length : ∀ (c : Nat) (xs ys : List Nat) (gs : Gs),
    (addG c xs ys gs).2.length ≤ gs.length + 5 * xs.length
  | _, [], _, gs => by simp [addG]
  | _, _ :: _, [], gs => by simp [addG]
  | c, x :: xs, y :: ys, gs => by
    have h1 := fullAdd_length x y c gs
    have h2 := addG_length (fullAdd x y c gs).1.2 xs ys (fullAdd x y c gs).2
    simp only [addG, List.length_cons, Nat.mul_succ]
    omega

theorem orG_length : ∀ (acc : Nat) (xs : List Nat) (gs : Gs),
    (orG acc xs gs).2.length = gs.length + xs.length
  | _, [], gs => by simp [orG]
  | acc, x :: xs, gs => by
    have h := orG_length (bOr acc x gs).1 xs (bOr acc x gs).2
    simp only [orG, List.length_cons, h, bOr_length]
    omega

end Dsig.Compiler.RegionDescriptor
