-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.TrjittBatch.Lower

/-!
# What the gates of a deployed key say of any wires

The emitter builds a circuit and, beside it, one assignment (`Builder.ws`). A prover brings its own assignment `w`. `Does m P`
says of a builder step `m`: whatever circuit it extends, every assignment that satisfies the extended circuit satisfies
the one before, and the wires that `m` returns have the property `P` under it. `ws` is used for one thing, the value of a
wire that the circuit fixes to a constant (`Good`), since the emitter reads it to choose a constant shift.

An assignment is of an enabled lane when wire 0 is one, wire 19 is all ones and wire 20 is zero (`On`); `on_of_sat` gets that from
the first three rows and wire 0.
-/

namespace SolanaLift.TrjittBatch.Emit
open Trjitt.Sbpf Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Cfg
set_option autoImplicit false

abbrev Wires := Nat → BitVec 64

/-- An enabled lane. -/
structure On (w : Wires) : Prop where
  one : w 0 = 1#64
  ones : w 19 = BitVec.allOnes 64
  zero : w 20 = 0#64

/-- `w` satisfies the rows built so far. -/
def Holds (s : Builder) (w : Wires) : Prop := (∀ r ∈ s.rows, r.Sat w) ∧ ∀ r ∈ s.muls, r.Sat w

/-- A wire that is listed as a constant has it, in the emitter's assignment and in `w`. -/
def Good (s : Builder) (w : Wires) : Prop :=
  ∀ (x : UInt64) (i : Nat), s.constants[x]? = some i → i < s.ws.size ∧ s.ws[i]! = x ∧ w i = x.toBitVec

/-- What a gate does not touch. -/
def quiet (s : Builder) : Builder := { s with ws := #[], rows := [], muls := [], constants := ∅ }

/-- `s'` is `s` with more wires. -/
structure Grown (s s' : Builder) : Prop where
  size : s.ws.size ≤ s'.ws.size
  keep : ∀ i < s.ws.size, s'.ws[i]! = s.ws[i]!
  quiet : quiet s' = quiet s

theorem Grown.refl (s : Builder) : Grown s s := ⟨Nat.le_refl _, fun _ _ => rfl, rfl⟩

theorem Grown.trans {a b c : Builder} (h : Grown a b) (g : Grown b c) : Grown a c :=
  ⟨Nat.le_trans h.size g.size, fun i hi => (g.keep i (Nat.lt_of_lt_of_le hi h.size)).trans (h.keep i hi), g.quiet.trans h.quiet⟩

/-- `m` adds rows under which its result has the property `P`, told the state before, the result, the state after and the wires. -/
def Does {α : Type} (m : M α) (P : Builder → α → Builder → Wires → Prop) : Prop :=
  ∀ (s : Builder) (a : α) (s' : Builder), m s = .ok (a, s') →
    Grown s s' ∧ ∀ w : Wires, On w → (Holds s' w → Holds s w) ∧ (Holds s' w → Good s w → Good s' w ∧ P s a s' w)

theorem bind_ok {α β : Type} {m : M α} {f : α → M β} {s : Builder} {r : β × Builder} (h : (m >>= f) s = .ok r) :
    ∃ a s₁, m s = .ok (a, s₁) ∧ f a s₁ = .ok r := by
  cases e : m s with
  | error x => simp [bind, StateT.bind, Except.bind, e] at h
  | ok p => exact ⟨p.1, p.2, rfl, by simpa [bind, StateT.bind, Except.bind, e] using h⟩

theorem Does.pure {α : Type} (a : α) : Does (pure a : M α) fun s b s' _ => b = a ∧ s' = s := fun s b s' h => by
  cases h; exact ⟨.refl _, fun _ _ => ⟨id, fun _ g => ⟨g, rfl, rfl⟩⟩⟩

theorem Does.bind {α β : Type} {m : M α} {f : α → M β} {P : Builder → α → Builder → Wires → Prop}
    {Q : α → Builder → β → Builder → Wires → Prop} (hm : Does m P) (hf : ∀ a, Does (f a) (Q a)) :
    Does (m >>= f) fun s b s' w => ∃ a s₁, Grown s s₁ ∧ Grown s₁ s' ∧ P s a s₁ w ∧ Q a s₁ b s' w := fun s b s' h => by
  obtain ⟨a, s₁, h₁, h₂⟩ := bind_ok h
  obtain ⟨g₁, k₁⟩ := hm _ _ _ h₁
  obtain ⟨g₂, k₂⟩ := hf a _ _ _ h₂
  refine ⟨g₁.trans g₂, fun w on => ⟨fun q => (k₁ w on).1 ((k₂ w on).1 q), fun q good => ?_⟩⟩
  obtain ⟨good₁, p⟩ := (k₁ w on).2 ((k₂ w on).1 q) good
  obtain ⟨good₂, q'⟩ := (k₂ w on).2 q good₁
  exact ⟨good₂, a, s₁, g₁, g₂, p, q'⟩

theorem Does.mono {α : Type} {m : M α} {P Q : Builder → α → Builder → Wires → Prop} (h : Does m P)
    (imp : ∀ s a s' w, On w → Grown s s' → P s a s' w → Q s a s' w) : Does m Q := fun s a s' e =>
  let ⟨g, k⟩ := h s a s' e
  ⟨g, fun w on => ⟨(k w on).1, fun q good => let ⟨g', p⟩ := (k w on).2 q good; ⟨g', imp _ _ _ _ on g p⟩⟩⟩

theorem Does.throw {α : Type} {e : String} {P : Builder → α → Builder → Wires → Prop} : Does (throw e : M α) P :=
  fun _ _ _ h => by cases h

theorem Does.ite {α : Type} {c : Prop} [Decidable c] {a b : M α} {P : Builder → α → Builder → Wires → Prop}
    (ha : c → Does a P) (hb : ¬ c → Does b P) : Does (if c then a else b) P := by
  split
  · next h => exact ha h
  · next h => exact hb h

theorem Does.map {α β : Type} {m : M α} {f : α → β} {P : Builder → α → Builder → Wires → Prop} (h : Does m P) :
    Does (f <$> m) fun s b s' w => ∃ a, b = f a ∧ P s a s' w := fun s b s' e => by
  cases e₁ : m s with
  | error x => simp [Functor.map, StateT.map, Except.map, e₁] at e
  | ok q =>
    have e : f q.1 = b ∧ q.2 = s' := by
      simpa [Functor.map, StateT.map, Except.map, e₁] using e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨g, k⟩ := h _ _ _ e₁
    exact ⟨g, fun w on => ⟨(k w on).1, fun q good => let ⟨g', p⟩ := (k w on).2 q good; ⟨g', _, rfl, p⟩⟩⟩

/-! ## Wires and rows -/

theorem does_get : Does (get : M Builder) fun s a s' _ => a = s ∧ s' = s := fun s a s' h => by
  cases h; exact ⟨.refl _, fun _ _ => ⟨id, fun _ g => ⟨g, rfl, rfl⟩⟩⟩

theorem does_val (i : Nat) : Does (val i) fun s a s' _ => a = s.ws[i]! ∧ s' = s := fun s a s' h => by
  cases h; exact ⟨.refl _, fun _ _ => ⟨id, fun _ g => ⟨g, rfl, rfl⟩⟩⟩

theorem get!_push {a : Array UInt64} {x : UInt64} {i : Nat} (h : i < a.size) : (a.push x)[i]! = a[i]! := by
  rw [getElem!_pos (a.push x) i (by simp; omega), getElem!_pos a i h, Array.getElem_push]; simp [h]

theorem get!_push_self (a : Array UInt64) (x : UInt64) : (a.push x)[a.size]! = x := by
  rw [getElem!_pos (a.push x) a.size (by simp), Array.getElem_push]; simp

theorem does_wire (x : UInt64) : Does (wire x) fun s a s' _ => a = s.ws.size ∧ s'.ws[a]! = x ∧ a < s'.ws.size := fun s a s' h => by
  cases h
  refine ⟨⟨by simp, fun i hi => get!_push hi, rfl⟩, fun w _ => ⟨id, fun _ g => ⟨fun y j hj => ?_, rfl, get!_push_self _ _, by simp⟩⟩⟩
  obtain ⟨h1, h2, h3⟩ := g y j hj
  exact ⟨by simp; omega, (get!_push h1).trans h2, h3⟩

theorem does_row (r : SlabAndRow) : Does (row r) fun _ _ _ w => r.Sat w := fun s a s' h => by
  cases h
  exact ⟨⟨Nat.le_refl _, fun _ _ => rfl, rfl⟩, fun w _ => ⟨fun q => ⟨fun x hx => q.1 x (List.mem_cons_of_mem _ hx), q.2⟩,
    fun q g => ⟨g, q.1 r List.mem_cons_self⟩⟩⟩

/-- The value of a wire that the emitter and every assignment agree on. -/
def Known (s : Builder) (w : Wires) (i : Nat) (x : UInt64) : Prop := i < s.ws.size ∧ s.ws[i]! = x ∧ w i = x.toBitVec

theorem Known.grown {s s' : Builder} {w : Wires} {i : Nat} {x : UInt64} (h : Known s w i x) (g : Grown s s') : Known s' w i x :=
  ⟨Nat.lt_of_lt_of_le h.1 g.size, (g.keep i h.1).trans h.2.1, h.2.2⟩

theorem sat_iff (r : SlabAndRow) (w : Wires) : r.Sat w ↔ r.a.eval w &&& r.b.eval w = r.c.eval w := by
  unfold SlabAndRow.Sat
  constructor
  · intro h
    have := congrArg (· ^^^ r.c.eval w) h
    simpa [BitVec.xor_assoc] using this
  · intro h; rw [h, BitVec.xor_self]

theorem does_lit (x : UInt64) : Does (lit x) fun _ a s' w => Known s' w a x := fun s a s' h => by
  unfold lit at h
  obtain ⟨b, s₁, h₁, h⟩ := bind_ok h
  cases h₁
  cases hi : s.constants[x]? with
  | some i =>
    simp only [hi] at h
    cases h
    exact ⟨.refl _, fun w _ => ⟨id, fun _ g => ⟨g, g x _ hi⟩⟩⟩
  | none =>
    simp only [hi] at h
    obtain ⟨i, s₂, h₂, h⟩ := bind_ok h
    obtain ⟨_, s₃, h₃, h⟩ := bind_ok h
    obtain ⟨_, s₄, h₄, h⟩ := bind_ok h
    cases h; cases h₄
    obtain ⟨g₂, k₂⟩ := does_wire x _ _ _ h₂
    obtain ⟨g₃, k₃⟩ := does_row _ _ _ _ h₃
    refine ⟨⟨Nat.le_trans g₂.size g₃.size, fun j hj => (g₂.trans g₃).keep j hj, (g₂.trans g₃).quiet⟩, fun w on => ?_⟩
    refine ⟨fun q => (k₂ w on).1 ((k₃ w on).1 q), fun q g => ?_⟩
    obtain ⟨good₂, e, e1, e2⟩ := (k₂ w on).2 ((k₃ w on).1 q) g
    obtain ⟨good₃, r⟩ := (k₃ w on).2 q good₂
    have wi : w a = x.toBitVec := by
      have r := (sat_iff _ w).1 r
      simp only [eval_word, eval_const, on.ones, BitVec.allOnes_and] at r
      exact r.symm
    have kn : Known s₃ w a x := Known.grown ⟨e2, e1, wi⟩ g₃
    refine ⟨fun y j hj => ?_, kn⟩
    change (s₃.constants.insert x a)[y]? = some j at hj
    rw [Std.HashMap.getElem?_insert] at hj
    split at hj
    · next hxy => cases hj; cases (beq_iff_eq.1 hxy); exact kn
    · exact good₃ y j hj

theorem does_gate (a b : SlabLin) : Does (gate a b) fun s i s' w =>
    w i = a.eval w &&& b.eval w ∧ i < s'.ws.size ∧
      s'.ws[i]! = UInt64.ofBitVec (a.eval (fun j => s.ws[j]!.toBitVec) &&& b.eval fun j => s.ws[j]!.toBitVec) := fun s i s' h => by
  unfold gate at h
  obtain ⟨_, s₁, h₁, h⟩ := bind_ok h
  cases h₁
  obtain ⟨j, s₂, h₂, h⟩ := bind_ok h
  obtain ⟨_, s₃, h₃, h⟩ := bind_ok h
  cases h
  obtain ⟨g₂, k₂⟩ := does_wire _ _ _ _ h₂
  obtain ⟨g₃, k₃⟩ := does_row _ _ _ _ h₃
  refine ⟨g₂.trans g₃, fun w on => ⟨fun q => (k₂ w on).1 ((k₃ w on).1 q), fun q g => ?_⟩⟩
  obtain ⟨good₂, _, e1, e2⟩ := (k₂ w on).2 ((k₃ w on).1 q) g
  obtain ⟨good₃, r⟩ := (k₃ w on).2 q good₂
  have r := (sat_iff _ w).1 r
  simp only [eval_word] at r
  exact ⟨good₃, r.symm, Nat.lt_of_lt_of_le e2 g₃.size, (g₃.keep _ e2).trans e1⟩

theorem does_linear (a : SlabLin) : Does (linear a) fun _ i _ w => w i = a.eval w :=
  (does_gate _ _).mono fun _ _ _ w on _ p => by rw [p.1, eval_word, on.ones, BitVec.and_allOnes]

theorem does_eq (a b : Nat) : Does (eq a b) fun _ _ _ w => w a = w b :=
  (does_row _).mono fun _ _ _ w _ _ p => by simpa only [eqLin_sat_iff, eval_word] using p

/-! ## Arithmetic -/

theorem does_add (a b : Nat) (bounded : Bool) : Does (add a b bounded) fun _ c _ w =>
    w c = w a + w b ∧ (bounded = true → (w a).toNat + (w b).toNat = (w c).toNat) := by
  unfold add
  refine ((does_val a).bind fun x => (does_val b).bind fun y => (does_wire (x + y)).bind fun c =>
    (does_row (addCarryRow a b c)).bind fun _ =>
      (show Does (do
            if bounded then row (addTopRow a b c)
            return c)
          fun _ d _ w => d = c ∧ (bounded = true → (addTopRow a b c).Sat w) from ?_)).mono ?_
  · cases bounded
    · exact (Does.pure c).mono fun _ _ _ _ _ _ p => ⟨p.1, fun h => by cases h⟩
    · exact ((does_row _).bind fun _ => Does.pure c).mono fun _ _ _ _ _ _ ⟨_, _, _, _, p, q⟩ => ⟨q.1, fun _ => p⟩
  · rintro s d s' w _ _ ⟨x, _, _, _, _, y, _, _, _, _, c, _, _, _, _, _, _, _, _, r, rfl, t⟩
    have r := (addCarryRow_sat_iff w a b d).1 r
    exact ⟨carryEq_sum r, fun hb => add_no_overflow_sound r ((addTopRow_sat_iff w a b d).1 (t hb))⟩

theorem does_sub (a b : Nat) (bounded : Bool) : Does (sub a b bounded) fun _ c _ w =>
    w c = w a - w b ∧ (bounded = true → (w c).toNat + (w b).toNat = (w a).toNat) := by
  unfold sub
  refine ((does_val a).bind fun x => (does_val b).bind fun y => (does_wire (x - y)).bind fun c =>
    (does_row (addCarryRow c b a)).bind fun _ =>
      (show Does (do
            if bounded then row (addTopRow c b a)
            return c)
          fun _ d _ w => d = c ∧ (bounded = true → (addTopRow c b a).Sat w) from ?_)).mono ?_
  · cases bounded
    · exact (Does.pure c).mono fun _ _ _ _ _ _ p => ⟨p.1, fun h => by cases h⟩
    · exact ((does_row _).bind fun _ => Does.pure c).mono fun _ _ _ _ _ _ ⟨_, _, _, _, p, q⟩ => ⟨q.1, fun _ => p⟩
  · rintro s d s' w _ _ ⟨x, _, _, _, _, y, _, _, _, _, c, _, _, _, _, _, _, _, _, r, rfl, t⟩
    have r := (addCarryRow_sat_iff w d b a).1 r
    have e := carryEq_sum r
    exact ⟨by rw [e, BitVec.add_sub_cancel], fun hb => add_no_overflow_sound r ((addTopRow_sat_iff w d b a).1 (t hb))⟩

/-- The borrow of a subtraction, from the top bits. -/
theorem borrow_bit (x y : BitVec 64) :
    ((y >>> 63) ^^^ (x >>> 63)) ^^^ ((x - y) >>> 63) ^^^
      (((y >>> 63) ^^^ (x >>> 63)) &&& (((x - y) >>> 63) ^^^ (x >>> 63))) = if x < y then 1#64 else 0#64 := by
  have top : ∀ v : BitVec 64, v >>> 63 = if v.toNat < 2 ^ 63 then 0#64 else 1#64 := fun v => by
    apply BitVec.eq_of_toNat_eq
    have := v.isLt
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    split
    · simp; omega
    · simp; omega
  have hs : (x - y).toNat = (2 ^ 64 - y.toNat + x.toNat) % 2 ^ 64 := BitVec.toNat_sub x y
  have := x.isLt; have := y.isLt
  rw [top x, top y, top (x - y)]
  have lt : x < y ↔ x.toNat < y.toNat := Iff.rfl
  by_cases h1 : x.toNat < 2 ^ 63 <;> by_cases h2 : y.toNat < 2 ^ 63 <;> by_cases h3 : (x - y).toNat < 2 ^ 63 <;>
    by_cases h4 : x < y <;> simp only [h1, h2, h3, h4, ↓reduceIte] <;> first | decide | (exfalso; rw [lt] at h4; omega)

theorem does_ltWire (a b : Nat) : Does (ltWire a b) fun _ c _ w => w c = if w a < w b then 1#64 else 0#64 := by
  unfold ltWire
  refine ((does_sub a b false).bind fun c => (does_gate _ _).bind fun k => does_linear _).mono ?_
  rintro s d s' w _ _ ⟨c, _, _, _, hc, k, _, _, _, hk, hd⟩
  rw [hd]
  simp only [eval_xor, eval_sr63, eval_word, hk.1, hc.1]
  exact borrow_bit (w a) (w b)

theorem does_isZero (a : Nat) : Does (isZero a) fun _ z _ w => w z = if w a = 0#64 then 1#64 else 0#64 := by
  unfold isZero
  refine ((does_val a).bind fun x => (does_wire _).bind fun z => (does_sub 0 z true).bind fun nz => (does_sub 20 z false).bind fun m =>
    (does_row _).bind fun _ => (does_sub a nz true).bind fun _ => Does.pure z).mono ?_
  rintro s d s' w on _ ⟨_, _, _, _, _, z, _, _, _, _, nz, _, _, _, hnz, m, _, _, _, hm, _, _, _, _, r, _, _, _, _, h, rfl, _⟩
  have h1 := hnz.2 rfl
  have h2 := h.2 rfl
  rw [on.one, show (1#64 : BitVec 64).toNat = 1 from rfl] at h1
  have r := (sat_iff _ w).1 r
  simp only [eval_word, eval_zero, hm.1, on.zero] at r
  rcases (show (w d).toNat = 0 ∨ (w d).toNat = 1 by omega) with e | e
  · have ne : w a ≠ 0#64 := fun q => by rw [q] at h2; simp at h2; omega
    rw [ite_eq_right ne]; exact BitVec.eq_of_toNat_eq e
  · have e' : w d = 1#64 := BitVec.eq_of_toNat_eq e
    rw [e', show (0#64 - 1#64 : BitVec 64) = BitVec.allOnes 64 by decide, BitVec.allOnes_and] at r
    rw [ite_eq_left r, e']

theorem does_selectWire (bit t f : Nat) : Does (selectWire bit t f) fun _ r _ w =>
    (w bit = 1#64 → w r = w t) ∧ (w bit = 0#64 → w r = w f) := by
  unfold selectWire
  refine ((does_sub 20 bit false).bind fun m => (does_val bit).bind fun _ => (does_val t).bind fun _ => (does_val f).bind fun _ =>
    (does_wire _).bind fun r => (does_row _).bind fun _ => Does.pure r).mono ?_
  rintro s d s' w on _ ⟨m, _, _, _, hm, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r, _, _, _, _, _, _, _, _, h, rfl, _⟩
  have h := (sat_iff _ w).1 h
  simp only [eval_word, eval_xor, hm.1, on.zero] at h
  have cancel : ∀ {x y z : BitVec 64}, x ^^^ z = y ^^^ z → x = y := fun {x y z} e => by
    have := congrArg (· ^^^ z) e
    simpa [BitVec.xor_assoc] using this
  constructor <;> intro e <;> rw [e] at h
  · rw [show (0#64 - 1#64 : BitVec 64) = BitVec.allOnes 64 by decide, BitVec.allOnes_and, BitVec.xor_comm] at h
    exact (cancel h).symm
  · rw [show (0#64 - 0#64 : BitVec 64) = 0#64 by decide, BitVec.zero_and] at h
    exact (cancel (h.symm.trans (BitVec.xor_self (x := w f)).symm))

theorem does_mask (a bits : Nat) : Does (mask a bits) fun _ r _ w =>
    w r = if bits = 64 then w a else w a &&& BitVec.ofNat 64 (2 ^ bits - 1) := by
  unfold mask
  by_cases h : bits = 64
  · simp only [h, beq_self_eq_true, ↓reduceIte]
    exact (Does.pure a).mono fun _ _ _ _ _ _ p => by rw [p.1]
  · simp only [show (bits == 64) = false from beq_eq_false_iff_ne.2 h, Bool.false_eq_true, ↓reduceIte, h]
    exact (does_gate _ _).mono fun _ _ _ _ _ _ p => by rw [p.1, eval_word, eval_const]

theorem does_mul64 (a b : Nat) : Does (mul64 a b) fun _ p _ w =>
    (w a).toNat * (w b).toNat = (w p.1).toNat + 2 ^ 64 * (w p.2).toNat := by
  unfold mul64
  have last : ∀ (lo hi : Nat), Does (do
      modify fun s => {s with muls := ⟨.word a,.word b,.word lo,.word hi⟩ :: s.muls}
      return (lo, hi) : M Pair) fun _ p _ w => p = (lo, hi) ∧ (w a).toNat * (w b).toNat = (w lo).toNat + 2 ^ 64 * (w hi).toNat :=
    fun lo hi s p s' h => by
      cases h
      refine ⟨⟨Nat.le_refl _, fun _ _ => rfl, rfl⟩, fun w _ => ⟨fun q => ⟨q.1, fun x hx => q.2 x (List.mem_cons_of_mem _ hx)⟩,
        fun q g => ⟨g, rfl, ?_⟩⟩⟩
      have := q.2 _ List.mem_cons_self
      simpa only [SlabMul64Row.Sat, eval_word] using this
  refine ((does_val a).bind fun x => (does_val b).bind fun y => (does_wire _).bind fun lo => (does_wire _).bind fun hi => last lo hi).mono ?_
  rintro s p s' w _ _ ⟨_, _, _, _, _, _, _, _, _, _, lo, _, _, _, _, hi, _, _, _, _, rfl, h⟩
  exact h

/-- **Unsigned division**: the wires are the quotient and the remainder, and the divisor is not zero. -/
theorem does_div64 (n d : Nat) : Does (div64 n d) fun _ p _ w =>
    w d ≠ 0#64 ∧ w p.1 = w n / w d ∧ w p.2 = w n % w d := by
  unfold div64
  refine ((does_val n).bind fun a => (does_val d).bind fun b => does_get.bind fun s₀ =>
    (Does.ite (P := fun _ p _ w => w d ≠ 0#64 ∧ w p.1 = w n / w d ∧ w p.2 = w n % w d) (fun _ => Does.throw) fun _ =>
      ((does_wire (a / b)).bind fun q => (does_wire (a % b)).bind fun r => (does_mul64 q d).bind fun lh =>
        (does_eq lh.2 20).bind fun _ => (does_add lh.1 r true).bind fun t => (does_eq t n).bind fun _ =>
          (does_ltWire r d).bind fun l => (does_eq l 0).bind fun _ => Does.pure (q, r)).mono ?_)).mono ?_
  · rintro s p s' w on _ ⟨q, _, _, _, _, r, _, _, _, _, lh, _, _, _, hm, _, _, _, _, he, t, _, _, _, ht, _, _, _, _, hn, l, _, _, _, hl,
      _, _, _, _, h1, rfl, _⟩
    have sum := ht.2 rfl
    rw [he, on.zero] at hm
    rw [hn] at sum
    rw [hl, on.one] at h1
    have lt : w r < w d := by
      by_cases c : w r < w d
      · exact c
      · rw [ite_eq_right c] at h1; exact absurd h1 (by decide)
    have lt' : (w r).toNat < (w d).toNat := lt
    have u := quotient_unique (n := (w n).toNat) (d := (w d).toNat) (q := (w q).toNat) (r := (w r).toNat)
      (by rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at hm; omega) lt'
    refine ⟨fun z => by rw [z] at lt'; simp at lt', BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
    · rw [BitVec.toNat_udiv]; exact u.1
    · rw [BitVec.toNat_umod]; exact u.2
  · rintro s p s' w _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
    exact h

/-! ## From the circuit -/

/-- Wires that satisfy the circuit of a block satisfy the rows that the emitter's steps added. -/
theorem holds_of_sat {s : Builder} {w : Wires} (h : (circuit s).Sat [] w) : Holds s w := by
  obtain ⟨_, _, rows, muls, _⟩ := h
  exact ⟨fun r hr => rows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_reverse.2 hr))), fun r hr => muls r (List.mem_reverse.2 hr)⟩

/-- With wire 0 set, the circuit's first three rows make the lane an enabled one. -/
theorem on_of_sat {s : Builder} {w : Wires} (h : (circuit s).Sat [] w) (one : w 0 = 1#64) : On w := by
  obtain ⟨_, _, rows, _⟩ := h
  have zero : w 20 = 0#64 := by
    have := (eqLin_sat_iff w _ _).1 (rows (.eqLin (.word 20) .zero) (List.mem_append_right _ (List.mem_append_left _ (by simp))))
    simpa only [eval_word, eval_zero] using this
  have sum := carryEq_sum ((addCarryRow_sat_iff w 0 19 20).1
    (rows (addCarryRow 0 19 20) (List.mem_append_right _ (List.mem_append_left _ (by simp)))))
  refine ⟨one, ?_, zero⟩
  rw [zero, one] at sum
  have : w 19 = 0#64 - 1#64 := by rw [sum, BitVec.add_comm, BitVec.add_sub_cancel]
  rw [this]; decide

#assert_std_axioms holds_of_sat on_of_sat does_lit does_gate does_add does_sub does_ltWire does_isZero does_selectWire does_mask does_mul64 does_div64

end SolanaLift.TrjittBatch.Emit
