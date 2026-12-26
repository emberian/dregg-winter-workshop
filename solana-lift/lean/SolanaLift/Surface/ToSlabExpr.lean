-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.ToSlabMem
import SolanaLift.Path.LowerShift

/-!
# Expressions and conditions of the circuit are the statement's

`Holds read K m s r g`: compiling from the state `s` gives the form `r.1`, whose value read by `read` is what `g` gives
wherever the mask `m` is all ones and the context `K` holds; and a witness of `s` extends to the new rows when `g` gives
something wherever the mask is all ones. The two halves are soundness and completeness of the rows.
-/

namespace SolanaLift.Surface.ToSlab
open Trjitt.Sbpf Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets
open Dsig.Compiler.WRegion Dsig.Compiler.WRegion.Slab
open SolanaLift.Asm (Flat)

set_option autoImplicit false

theorem bind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {b : β} : x.bind f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [Except.bind]

theorem map_ok {α β : Type} {x : Except String α} {f : α → β} {b : β} : x.map f = .ok b ↔ ∃ a, x = .ok a ∧ f a = b := by
  cases x <;> simp [Except.map]

/-- The mask is 0 or all ones. -/
def Mask (m : SlabLin) (w : Wit) : Prop := m.eval w = 0#64 ∨ m.eval w = ones

theorem zero_ne_ones : (0#64 : BitVec 64) ≠ ones := by decide

/-- `K` survives new words. -/
def Stable (n : Nat) (K : Wit → Prop) : Prop := ∀ w w', Slab.Agree n w w' → K w → K w'

theorem Stable.mono {n n' : Nat} {K : Wit → Prop} (h : Stable n K) (hn : n ≤ n') : Stable n' K :=
  fun w w' a k => h w w' (fun i hi => a i (by omega)) k

theorem Stable.and {n : Nat} {K : Wit → Prop} (h : Stable n K) {l : SlabLin} (hl : l.Bounded n) (p : BitVec 64 → Prop) :
    Stable n fun w => K w ∧ p (l.eval w) := fun w w' a k => ⟨h w w' a k.1, by rw [lin_congr hl a]; exact k.2⟩

theorem Mask.congr {n : Nat} {m : SlabLin} (hm : m.Bounded n) {w w' : Wit} (a : Slab.Agree n w w') (h : Mask m w) : Mask m w' := by
  unfold Mask; rw [lin_congr hm a]; exact h

/-- What the rows between two states say (see the module's text). -/
def Runs (K : Wit → Prop) (m : SlabLin) (s s' : St) (P : Prop) (Q : Wit → Prop) : Prop :=
  Ext [] s s' (fun w => Mask m w ∧ (m.eval w = ones → K w ∧ P)) fun w => m.eval w = ones → K w → Q w

structure Holds {α : Type} (read : BitVec 64 → α) (K : Wit → Prop) (m : SlabLin) (s : St) (r : SlabLin × St) (g : Option α) : Prop where
  ext : Runs K m s r.2 (g.isSome = true) fun w => g = some (read (r.1.eval w))
  bounded : r.1.Bounded r.2.next

abbrev rdW : BitVec 64 → UInt64 := UInt64.ofBitVec

variable {α β : Type} {rd1 : BitVec 64 → α} {rd2 : BitVec 64 → β} {K : Wit → Prop} {m : SlabLin} {s : St}

theorem Runs.weaken {s' : St} {P P' : Prop} {Q Q' : Wit → Prop} (h : Runs K m s s' P Q) (hP : P' → P) (hQ : ∀ w, K w → Q w → Q' w) : Runs K m s s' P' Q' :=
  Ext.weaken h (fun _ _ p => ⟨p.1, fun o => ⟨(p.2 o).1, hP (p.2 o).2⟩⟩) fun w _ q o k => hQ w k (q o k)

/-- Rows that ask nothing, afterwards. -/
theorem Runs.post {s1 s2 : St} {P : Prop} {Q Q2 Q' : Wit → Prop} (h : Runs K m s s1 P Q) (h2 : Ext [] s1 s2 (fun _ => True) Q2)
    (hQ : ∀ w, K w → Q w → Q2 w → Q' w) : Runs K m s s2 P Q' :=
  Ext.seq h h2 (fun _ _ p => p) (fun _ _ _ _ _ _ => trivial) fun w _ q q2 o k => hQ w k (q o k) q2

/-- One piece after another. What the first says of a witness gives the context `K2 i` of the second for some `i`. -/
theorem Runs.chain {ι : Type} (i0 : ι) {s1 s2 : St} {P P1 : Prop} {Q Q1 : Wit → Prop} {K2 : ι → Wit → Prop} {P2 : ι → Prop} {Q2 : ι → Wit → Prop}
    (hm : m.Bounded s.next) (hK : Stable s.next K) (h1 : Runs K m s s1 P1 Q1) (h2 : ∀ i, Runs (K2 i) m s1 s2 (P2 i) (Q2 i))
    (hP : P → P1) (link : ∀ w, K w → Q1 w → ∃ i, K2 i w ∧ (P → P2 i)) (hQ : ∀ w i, K w → Q1 w → K2 i w → Q2 i w → Q w) : Runs K m s s2 P Q := by
  have e0 := h2 i0
  exact {
    le := Nat.le_trans h1.le e0.le
    rows := fun r hr => e0.rows r (h1.rows r hr)
    muls := fun r hr => e0.muls r (h1.muls r hr)
    reads := fun r hr => e0.reads r (h1.reads r hr)
    inv := e0.inv
    sound := fun w hw o k => by
      have q := h1.sound w (Ext.back e0 hw) o k
      obtain ⟨i, k2, _⟩ := link w k q
      exact hQ w i k q k2 ((h2 i).sound w hw o k2)
    complete := fun w hw hp => by
      obtain ⟨w1, a1, k1⟩ := h1.complete w hw ⟨hp.1, fun o => ⟨(hp.2 o).1, hP (hp.2 o).2⟩⟩
      have m1 := lin_congr hm a1
      have fin : ∃ i, Mask m w1 ∧ (m.eval w1 = ones → K2 i w1 ∧ P2 i) := by
        by_cases o : m.eval w = ones
        · obtain ⟨i, k2, p⟩ := link w1 (hK _ _ a1 (hp.2 o).1) (h1.sound w1 k1 (m1.trans o) (hK _ _ a1 (hp.2 o).1))
          exact ⟨i, hp.1.congr hm a1, fun _ => ⟨k2, p (hp.2 o).2⟩⟩
        · exact ⟨i0, hp.1.congr hm a1, fun o' => absurd (m1.symm.trans o') o⟩
      obtain ⟨i, p⟩ := fin
      obtain ⟨w2, a2, k2⟩ := (h2 i).complete w1 k1 p
      exact ⟨w2, a1.trans h1.le a2, k2⟩ }

theorem Holds.bind {r1 r2 : SlabLin × St} {g1 : Option α} {F : α → Option β} (hm : m.Bounded s.next) (hK : Stable s.next K)
    (h1 : Holds rd1 K m s r1 g1) (h2 : ∀ a, Holds rd2 (fun w => K w ∧ rd1 (r1.1.eval w) = a) m r1.2 r2 (F a)) : Holds rd2 K m s r2 (g1.bind F) := by
  refine ⟨Runs.chain (rd1 0#64) hm hK h1.ext (fun a => (h2 a).ext) (fun h => ?_) (fun w k q => ⟨_, ⟨k, rfl⟩, fun p => ?_⟩) fun w a _ q k q2 => ?_, (h2 (rd1 0#64)).bounded⟩
  · cases g1 with
    | none => cases h
    | some a => rfl
  · rw [q] at p; exact p
  · rw [q, k.2]; exact q2

/-- In no context at all. -/
theorem Runs.vac {s' : St} {P P' : Prop} {Q Q' : Wit → Prop} (h : Runs K m s s' P Q) (n : ∀ w, ¬ K w) : Runs K m s s' P' Q' :=
  Ext.weaken h (fun w _ p => ⟨p.1, fun o => absurd (p.2 o).1 (n w)⟩) fun w _ _ _ k => absurd k (n w)

theorem Runs.ctx {s' : St} {K' : Wit → Prop} {P : Prop} {Q : Wit → Prop} (h : Runs K m s s' P Q) (hk : ∀ w, K' w → K w) : Runs K' m s s' P Q :=
  Ext.weaken h (fun w _ p => ⟨p.1, fun o => ⟨hk w (p.2 o).1, (p.2 o).2⟩⟩) fun w _ q o k => q o (hk w k)

theorem Runs.both {s1 s2 : St} {P1 P2 : Prop} {Q1 Q2 : Wit → Prop} (hm : m.Bounded s.next) (hK : Stable s.next K) (h1 : Runs K m s s1 P1 Q1)
    (h2 : Runs K m s1 s2 P2 Q2) : Runs K m s s2 (P1 ∧ P2) fun w => Q1 w ∧ Q2 w :=
  Runs.chain () hm hK h1 (fun _ => h2) And.left (fun _ k _ => ⟨(), k, And.right⟩) fun _ _ _ q1 _ q2 => ⟨q1, q2⟩

theorem and_maskOf_ones {x : BitVec 64} {b : Bool} : x &&& maskOf b = ones ↔ x = ones ∧ b = true := by
  cases b
  · show x &&& 0#64 = ones ↔ _
    rw [BitVec.and_zero]
    exact ⟨fun h => absurd h zero_ne_ones, fun h => by cases h.2⟩
  · show x &&& ones = ones ↔ _
    rw [show x &&& ones = x from BitVec.and_allOnes]
    exact ⟨fun h => ⟨h, rfl⟩, And.left⟩

theorem Mask.and {m m' : SlabLin} {w : Wit} {b : Bool} (h : Mask m w) (e : m'.eval w = m.eval w &&& maskOf b) : Mask m' w := by
  unfold Mask
  rw [e]
  rcases h with h | h <;> rw [h]
  · exact .inl BitVec.zero_and
  · cases b
    · exact .inl BitVec.and_zero
    · exact .inr BitVec.and_self

/-- A piece under the part `m'` of the mask where `b` holds, which the context decides (`p`). -/
theorem Runs.narrow {m' : SlabLin} {s1 s2 : St} {K' : Wit → Prop} {b : Wit → Bool} {p : Bool} {P : Prop} {Q R : Wit → Prop} (hm : m.Bounded s.next)
    (hK : Stable s.next K) (hb : ∀ w, K w → b w = p) (h0 : Ext [] s s1 (fun _ => True) fun w => m'.eval w = m.eval w &&& maskOf (b w) ∧ R w)
    (h : Runs K' m' s1 s2 P Q) (hk : ∀ w, K w → p = true → K' w) : Runs K m s s2 (p = true → P) fun w => (p = true → Q w) ∧ R w := by
  refine Ext.seq h0 h (fun _ _ _ => trivial) ?_ ?_
  · intro w w1 a hp _ q
    have m1 := lin_congr hm a
    refine ⟨(hp.1.congr hm a).and q.1, fun o => ?_⟩
    rw [q.1, and_maskOf_ones] at o
    have o' := m1.symm.trans o.1
    have k := hK _ _ a (hp.2 o').1
    have e : p = true := (hb w1 k).symm.trans o.2
    exact ⟨hk w1 k e, (hp.2 o').2 e⟩
  · intro w _ q q2 o k
    refine ⟨fun e => q2 ?_ (hk w k e), q.2⟩
    rw [q.1, and_maskOf_ones]
    exact ⟨o, (hb w k).trans e⟩

theorem Holds.of_yields {r : SlabLin × St} {f : Wit → BitVec 64} {g : Option α} (y : Yields [] s r f)
    (h : ∀ w, K w → g = some (rd1 (f w))) : Holds rd1 K m s r g :=
  ⟨y.1.weaken (fun _ _ _ => trivial) fun w _ q _ k => by dsimp only; rw [h w k, q], y.2⟩

/-- A form whose top bit is a Boolean. -/
theorem Holds.of_top {r : SlabLin × St} {b : Wit → Prop} {g : Option Bool} (y : Ext [] s r.2 (fun _ => True) b) (hr : r.1.Bounded r.2.next)
    (h : ∀ w, K w → b w → g = some (Slab.top (r.1.eval w))) : Holds Slab.top K m s r g :=
  ⟨y.weaken (fun _ _ _ => trivial) fun w _ q _ k => h w k q, hr⟩

theorem disjoint_runs (hi : s.Inv []) (hm : m.Bounded s.next) {b : SlabLin} (hb : b.Bounded s.next) {P : Prop} {Q : Wit → Prop}
    (h1 : ∀ w, K w → P → b.eval w = 0#64) (h2 : ∀ w, K w → b.eval w = 0#64 → Q w) : Runs K m s (disjoint b m s) P Q := by
  refine (disjoint_ext hi hb hm).weaken (fun w _ h => ?_) fun w _ h o k => h2 w k ?_
  · rcases h.1 with z | o
    · rw [z, BitVec.and_zero]
    · rw [h1 w (h.2 o).1 (h.2 o).2, BitVec.zero_and]
  · rw [o] at h
    exact (BitVec.and_allOnes (x := b.eval w)).symm.trans h

theorem Holds.of_tries {r : SlabLin × SlabLin × St} {f : Wit → Option (BitVec 64)} {g : Option UInt64} (hm : m.Bounded s.next)
    (hK : Stable s.next K) (t : Tries [] s r f) (h : ∀ w, K w → f w = g.map UInt64.toBitVec) : Holds rdW K m s (tryF m r) g := by
  have le : r.2.2.next ≤ (disjoint r.2.1 m r.2.2).next := (disjoint_ext t.ext.inv t.bad (lin_bounded_mono hm t.ext.le)).le
  refine ⟨?_, lin_bounded_mono t.value le⟩
  refine t.ext.seq (disjoint_ext t.ext.inv t.bad (lin_bounded_mono hm t.ext.le)) (fun _ _ _ => trivial) ?_ ?_
  · intro w w1 a hp _ q
    rcases hp.1.congr hm a with z | o
    · rw [z, BitVec.and_zero]
    · have o' : m.eval w = ones := (lin_congr hm a).symm.trans o
      have k := hK _ _ a (hp.2 o').1
      rw [q.1.mpr (by rw [h w1 k, Option.isSome_map]; exact (hp.2 o').2), BitVec.zero_and]
  · intro w _ q d o k
    rw [o] at d
    have z : r.2.1.eval w = 0#64 := (BitVec.and_allOnes (x := _)).symm.trans d
    have i := q.1.mp z
    have e := h w k
    cases g with
    | none => rw [e] at i; cases i
    | some v =>
      have := q.2 _ e
      show some v = some (rdW (r.1.eval w))
      rw [this]

/-! ## Operations -/

theorem ite_map {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) {v : BitVec 64} {u : UInt64} (e : v = u.toBitVec) :
    (if p then some v else none) = Option.map UInt64.toBitVec (if q then some u else none) := by
  by_cases c : q
  · rw [ite_eq_left (h.mpr c), ite_eq_left c, e]; rfl
  · rw [ite_eq_right (fun x => c (h.mp x)), ite_eq_right c]; rfl

theorem eq_zero_iff (b : UInt64) : b.toBitVec = 0#64 ↔ b = 0 := ⟨fun h => UInt64.eq_of_toBitVec_eq h, fun h => by rw [h]; rfl⟩

theorem mask63 (b : UInt64) : (b &&& 63).toNat = b.toNat % 64 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod b.toNat 6

theorem bin_word (op : WBinOp) (hi : s.Inv []) {x y : SlabLin} (hx : x.Bounded s.next) (hy : y.Bounded s.next) :
    Yields [] s (valF (Slab.bin op (Val.of x) (Val.of y) s)) fun w => op.eval (x.eval w) (y.eval w) :=
  (bin_gives noTables hi op (Val.of_bounded hx) (Val.of_bounded hy)).yields fun w => ⟨Val.of_ok _ _, Val.of_ok _ _⟩

theorem binF_holds (hi : s.Inv []) (hm : m.Bounded s.next) (hK : Stable s.next K) (op : Bin) {x y : SlabLin} (hx : x.Bounded s.next)
    (hy : y.Bounded s.next) {a b : UInt64} (ha : ∀ w, K w → rdW (x.eval w) = a) (hb : ∀ w, K w → rdW (y.eval w) = b) :
    Holds rdW K m s (binF m op x y s) (op.eval a b) := by
  have ea : ∀ w, K w → x.eval w = a.toBitVec := fun w k => by rw [← ha w k]
  have eb : ∀ w, K w → y.eval w = b.toBitVec := fun w k => by rw [← hb w k]
  cases op
  case add => exact .of_tries hm hK (addC_tries noTables hi hx hy) fun w k => by rw [ea w k, eb w k]; exact ite_map Iff.rfl rfl
  case sub => exact .of_tries hm hK (subC_tries noTables hi hx hy) fun w k => by rw [ea w k, eb w k]; exact ite_map Iff.rfl rfl
  case mul => exact .of_tries hm hK (mulC_tries noTables hi hx hy) fun w k => by rw [ea w k, eb w k]; exact ite_map Iff.rfl rfl
  case wadd => exact .of_yields (bin_word .add hi hx hy) fun w k => by rw [ea w k, eb w k]; rfl
  case wsub => exact .of_yields (bin_word .sub hi hx hy) fun w k => by rw [ea w k, eb w k]; rfl
  case wmul => exact .of_yields (bin_word .mul hi hx hy) fun w k => by rw [ea w k, eb w k]; rfl
  case and => exact .of_yields (bin_word .and hi hx hy) fun w k => by rw [ea w k, eb w k]; rfl
  case or => exact .of_yields (bin_word .or hi hx hy) fun w k => by rw [ea w k, eb w k]; rfl
  case xor => exact .of_yields (bin_word .xor hi hx hy) fun w k => by rw [ea w k, eb w k]; rfl
  case div =>
    refine .of_tries hm hK (quotC_tries noTables hi false hx hy) fun w k => ?_
    rw [ea w k, eb w k, Bin.eval]
    by_cases c : b = 0
    · rw [ite_eq_left ((eq_zero_iff b).mpr c), ite_eq_left c]; rfl
    · rw [ite_eq_right (fun h => c ((eq_zero_iff b).mp h)), ite_eq_right c]; rfl
  case mod =>
    refine .of_tries hm hK (quotC_tries noTables hi true hx hy) fun w k => ?_
    rw [ea w k, eb w k, Bin.eval]
    by_cases c : b = 0
    · rw [ite_eq_left ((eq_zero_iff b).mpr c), ite_eq_left c]; rfl
    · rw [ite_eq_right (fun h => c ((eq_zero_iff b).mp h)), ite_eq_right c]; rfl
  case shl =>
    refine .of_yields (shiftC_yields noTables hi .lsl hx hy) fun w k => ?_
    rw [ea w k, eb w k]
    refine congrArg some (UInt64.eq_of_toBitVec_eq ?_)
    rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.toNat_umod, UInt64.toNat_toBitVec, mask63, show (64 : BitVec 64).toNat = 64 from rfl, Nat.mod_mod]
    rfl
  case shr =>
    refine .of_yields (shiftC_yields noTables hi .lsr hx hy) fun w k => ?_
    rw [ea w k, eb w k]
    refine congrArg some (UInt64.eq_of_toBitVec_eq ?_)
    rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.toNat_umod, UInt64.toNat_toBitVec, mask63, show (64 : BitVec 64).toNat = 64 from rfl, Nat.mod_mod]
    rfl
  case sar =>
    refine .of_yields (shiftC_yields noTables hi .asr hx hy) fun w k => ?_
    rw [ea w k, eb w k]
    exact congrArg some (UInt64.eq_of_toBitVec_eq (Path.arsh64_val a b))

theorem mulDiv_map (r : Round) (a b d : UInt64) :
    mulDivB (decide (r = .up)) a.toBitVec b.toBitVec d.toBitVec = (mulDiv r a b d).map UInt64.toBitVec := by
  unfold mulDivB mulDiv
  simp only [UInt64.toNat_toBitVec]
  by_cases c : d.toNat = 0
  · rw [ite_eq_left c, ite_eq_left c]; rfl
  · rw [ite_eq_right c, ite_eq_right c]
    cases r
    · exact ite_map Iff.rfl (by apply BitVec.eq_of_toNat_eq; simp)
    · exact ite_map Iff.rfl (by apply BitVec.eq_of_toNat_eq; simp)

theorem ult_iff (a b : UInt64) : a.toBitVec.ult b.toBitVec = decide (a < b) := by
  rw [BitVec.ult]; exact decide_eq_decide.mpr UInt64.lt_iff_toNat_lt.symm

theorem ule_iff (a b : UInt64) : a.toBitVec.ule b.toBitVec = decide (a ≤ b) := by
  rw [BitVec.ule]; exact decide_eq_decide.mpr UInt64.le_iff_toNat_le.symm

/-- Which condition of the machine a comparison is. -/
def cmpOf : JmpCond → Option WCmpOp
  | .eq => some .eq | .ne => some .ne | .lt => some .ult | .le => some .ule | .gt => some .ugt | .ge => some .uge
  | .slt => some .slt | .sle => some .sle | .sgt => some .sgt | .sge => some .sge | .set => none

theorem cmpOf_eval {op : JmpCond} {c : WCmpOp} (h : cmpOf op = some c) (a b : UInt64) : c.eval a.toBitVec b.toBitVec = evalJcc64 op a b := by
  cases op <;> cases h <;> simp only [WCmpOp.eval, evalJcc64]
  · rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, UInt64.toBitVec_inj]
  · exact ult_iff b a
  · exact ule_iff b a
  · rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, Ne, Ne, UInt64.toBitVec_inj]
  · rfl
  · rfl
  · exact ult_iff a b
  · exact ule_iff a b
  · rfl
  · rfl

theorem jccF_holds (hi : s.Inv []) (op : JmpCond) {x y : SlabLin} (hx : x.Bounded s.next)
    (hy : y.Bounded s.next) {a b : UInt64} (ha : ∀ w, K w → rdW (x.eval w) = a) (hb : ∀ w, K w → rdW (y.eval w) = b) :
    Holds Slab.top K m s (jccF op x y s) (some (evalJcc64 op a b)) := by
  have ea : ∀ w, K w → x.eval w = a.toBitVec := fun w k => by rw [← ha w k]
  have eb : ∀ w, K w → y.eval w = b.toBitVec := fun w k => by rw [← hb w k]
  have cmp : ∀ {c : WCmpOp}, cmpOf op = some c → Holds Slab.top K m s (cmpF c (Val.of x) (Val.of y) s) (some (evalJcc64 op a b)) := fun {c} h => by
    obtain ⟨h1, h2⟩ := cmpF_ext noTables hi c (Val.of_bounded hx) (Val.of_bounded hy)
    refine .of_top h1 h2 fun w k q => ?_
    rw [q ⟨Val.of_ok _ _, Val.of_ok _ _⟩, ← cmpOf_eval h a b]
    show some (c.eval a.toBitVec b.toBitVec) = some (c.eval (x.eval w) (y.eval w))
    rw [ea w k, eb w k]
  cases op
  case set =>
    obtain ⟨h1, h2⟩ := andF_yields noTables hi hx hy
    obtain ⟨h3, h4⟩ := truthOf_ext noTables h1.inv (Val.of_bounded h2)
    refine .of_top (h1.andThen h3 fun w a b => And.intro a b) h4 fun w k q => ?_
    show some ((a &&& b) != 0) = some (Slab.top ((truthOf (Val.of (andF x y s).1) (andF x y s).2).1.eval w))
    rw [q.2 (Val.of_ok _ _)]
    show some ((a &&& b) != 0) = some ((andF x y s).1.eval w != 0#64)
    rw [q.1]
    dsimp only
    rw [ea w k, eb w k, ← UInt64.toBitVec_and]
    refine congrArg some ?_
    rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, Ne, Ne, eq_zero_iff]
  all_goals exact cmp rfl

/-! ## Contexts -/

variable {B : List SlabLin}

/-- The forms are what the variables and the memory hold. -/
def Sees (G : GuestMem) (σ : Sym B) (w : Wit) (e : Env) (M : GuestMem) : Prop :=
  (∀ x v, σ.env.getD x none = some v → e x = rdW (v.eval w)) ∧ MemIs G σ.list w M

structure Sym.Bounded (n : Nat) (σ : Sym B) : Prop where
  env : ∀ x v, σ.env.getD x none = some v → v.Bounded n
  mem : OverB B n σ.mem

theorem Sym.Bounded.mono {m n : Nat} {σ : Sym B} (h : σ.Bounded m) (hn : m ≤ n) : σ.Bounded n :=
  ⟨fun x v e => lin_bounded_mono (h.env x v e) hn, h.mem.mono hn⟩

theorem Sees.stable {G : GuestMem} {n : Nat} {σ : Sym B} (h : σ.Bounded n) (e : Env) (M : GuestMem) : Stable n fun w => Sees G σ w e M :=
  fun _ _ a k => ⟨fun x v hv => by rw [k.1 x v hv, lin_congr (h.env x v hv) a], k.2.congr h.mem.all a⟩

theorem get_ok {σ : Sym B} {x : Var} {v : SlabLin} (h : σ.get x = .ok v) : σ.env.getD x none = some v := by
  unfold Sym.get at h
  split at h
  · rename_i e; cases h; exact e
  · cases h

/-- The place of an address, in every state that the compiler's knowledge fits. -/
theorem place_ok {σ : Sym B} {w : MemWidth} {b : Var} {o i : Nat} (h : σ.place w b o = .ok i) :
    i + len w ≤ 8 * B.length ∧ ∀ (G : GuestMem) (z : Wit) (e : Env) (M : GuestMem), Sees G σ z e M →
      0x400000000 ≤ (addr e b o).toNat ∧ (addr e b o).toNat - 0x400000000 = i := by
  unfold Sym.place at h
  obtain ⟨v, hv, h⟩ := bind_ok.mp h
  split at h
  · cases h
  · rename_i a ha
    dsimp only at h
    split at h
    · rename_i c
      have h := Except.ok.inj h
      subst h
      refine ⟨c.2, fun G z e M k => ?_⟩
      have e1 : e b = UInt64.ofBitVec a := by rw [k.1 b v (get_ok hv)]; exact congrArg _ (const?_eval ha z)
      rw [addr, e1]
      exact ⟨c.1, rfl⟩
    · cases h

/-! ## Expressions -/

theorem exprF_holds {G : GuestMem} (F : Flat G) {σ : Sym B} (e : Env) (M : GuestMem) : ∀ (a : E) {m : SlabLin} {s : St} {r : SlabLin × St} {K : Wit → Prop},
    exprF σ m a s = .ok r → s.Inv [] → m.Bounded s.next → σ.Bounded s.next → Stable s.next K → (∀ w, K w → Sees G σ w e M) →
    Holds rdW K m s r (a.eval e M)
  | .lit c, m, s, r, K, h, hi, _, _, _, _ => by
    cases h
    exact .of_yields (.same hi (bounded_const _ _) fun w => eval_const w c.toBitVec) fun _ _ => rfl
  | .var x, m, s, r, K, h, hi, _, hσ, _, hk => by
    obtain ⟨v, hv, rfl⟩ := map_ok.mp h
    exact .of_yields (.same hi (hσ.env x v (get_ok hv)) fun _ => rfl) fun w k => congrArg some ((hk w k).1 x v (get_ok hv))
  | .ld w b o, m, s, r, K, h, hi, _, hσ, _, hk => by
    obtain ⟨i, hp, rfl⟩ := map_ok.mp h
    obtain ⟨h1, h2⟩ := place_ok hp
    refine .of_yields (loadF_yields hi hσ.mem w h1) fun z k => ?_
    obtain ⟨a1, a2⟩ := h2 G z e M (hk z k)
    show M.load w (addr e b o) = _
    rw [load_is F (hk z k).2 w a1 (by rw [a2, Sym.list, list_length]; exact h1), a2, Sym.list]
  | .bin op a b, m, s, r, K, h, hi, hm, hσ, hK, hk => by
    obtain ⟨x, hx, h⟩ := bind_ok.mp h
    obtain ⟨y, hy, rfl⟩ := map_ok.mp h
    have h1 := exprF_holds F e M a hx hi hm hσ hK hk
    have l1 := h1.ext.le
    refine h1.bind hm hK fun u => ?_
    have K1 := (hK.mono l1).and h1.bounded fun z => rdW z = u
    have h2 := exprF_holds F e M b hy h1.ext.inv (lin_bounded_mono hm l1) (hσ.mono l1) K1 fun w k => hk w k.1
    have l2 := h2.ext.le
    refine h2.bind (lin_bounded_mono hm l1) K1 fun v => ?_
    exact binF_holds h2.ext.inv (lin_bounded_mono hm (Nat.le_trans l1 l2)) ((K1.mono l2).and h2.bounded fun z => rdW z = v) op
      (lin_bounded_mono h1.bounded l2) h2.bounded (fun w k => k.1.2) fun w k => k.2
  | .md rr a b d, m, s, r, K, h, hi, hm, hσ, hK, hk => by
    obtain ⟨x, hx, h⟩ := bind_ok.mp h
    obtain ⟨y, hy, h⟩ := bind_ok.mp h
    obtain ⟨z, hz, rfl⟩ := map_ok.mp h
    have h1 := exprF_holds F e M a hx hi hm hσ hK hk
    have l1 := h1.ext.le
    refine h1.bind hm hK fun u => ?_
    have K1 := (hK.mono l1).and h1.bounded fun z => rdW z = u
    have h2 := exprF_holds F e M b hy h1.ext.inv (lin_bounded_mono hm l1) (hσ.mono l1) K1 fun w k => hk w k.1
    have l2 := h2.ext.le
    refine h2.bind (lin_bounded_mono hm l1) K1 fun v => ?_
    have K2 := (K1.mono l2).and h2.bounded fun z => rdW z = v
    have h3 := exprF_holds F e M d hz h2.ext.inv (lin_bounded_mono hm (Nat.le_trans l1 l2)) (hσ.mono (Nat.le_trans l1 l2)) K2 fun w k => hk w k.1.1
    have l3 := h3.ext.le
    refine h3.bind (lin_bounded_mono hm (Nat.le_trans l1 l2)) K2 fun t => ?_
    refine .of_tries (lin_bounded_mono hm (Nat.le_trans l1 (Nat.le_trans l2 l3))) ((K2.mono l3).and h3.bounded fun z => rdW z = t)
      (mulDivC_tries noTables h3.ext.inv _ (lin_bounded_mono h1.bounded (Nat.le_trans l2 l3)) (lin_bounded_mono h2.bounded l3) h3.bounded) fun w k => ?_
    rw [← mulDiv_map, ← k.1.1.2, ← k.1.2, ← k.2]
  | .min a b, m, s, r, K, h, hi, hm, hσ, hK, hk => by
    obtain ⟨x, hx, h⟩ := bind_ok.mp h
    obtain ⟨y, hy, rfl⟩ := map_ok.mp h
    have h1 := exprF_holds F e M a hx hi hm hσ hK hk
    have l1 := h1.ext.le
    refine h1.bind hm hK fun u => ?_
    have K1 := (hK.mono l1).and h1.bounded fun z => rdW z = u
    have h2 := exprF_holds F e M b hy h1.ext.inv (lin_bounded_mono hm l1) (hσ.mono l1) K1 fun w k => hk w k.1
    have l2 := h2.ext.le
    refine h2.bind (lin_bounded_mono hm l1) K1 fun v => ?_
    obtain ⟨t1, t2⟩ := lessF_ext noTables h2.ext.inv h2.bounded (lin_bounded_mono h1.bounded l2)
    obtain ⟨t3, t4⟩ := selF_yields noTables t1.inv t2 (lin_bounded_mono h2.bounded t1.le) (lin_bounded_mono h1.bounded (Nat.le_trans l2 t1.le))
    refine .of_yields (f := fun w => if (y.1.eval w).ult (x.1.eval w) then y.1.eval w else x.1.eval w)
      ⟨t1.andThen t3 fun w a b => b.trans (by dsimp only; rw [a]), t4⟩ fun w k => ?_
    obtain ⟨⟨_, rfl⟩, rfl⟩ := k
    have c := ult_iff (rdW (y.1.eval w)) (rdW (x.1.eval w))
    refine congrArg some ?_
    show _ = rdW (if (rdW (y.1.eval w)).toBitVec.ult (rdW (x.1.eval w)).toBitVec then _ else _)
    rw [c]
    by_cases d : rdW (x.1.eval w) ≤ rdW (y.1.eval w)
    · rw [ite_eq_left d, decide_eq_false (UInt64.not_lt.mpr d)]; rfl
    · rw [ite_eq_right d, decide_eq_true (UInt64.not_le.mp d)]; rfl
  | .max a b, m, s, r, K, h, hi, hm, hσ, hK, hk => by
    obtain ⟨x, hx, h⟩ := bind_ok.mp h
    obtain ⟨y, hy, rfl⟩ := map_ok.mp h
    have h1 := exprF_holds F e M a hx hi hm hσ hK hk
    have l1 := h1.ext.le
    refine h1.bind hm hK fun u => ?_
    have K1 := (hK.mono l1).and h1.bounded fun z => rdW z = u
    have h2 := exprF_holds F e M b hy h1.ext.inv (lin_bounded_mono hm l1) (hσ.mono l1) K1 fun w k => hk w k.1
    have l2 := h2.ext.le
    refine h2.bind (lin_bounded_mono hm l1) K1 fun v => ?_
    obtain ⟨t1, t2⟩ := lessF_ext noTables h2.ext.inv (lin_bounded_mono h1.bounded l2) h2.bounded
    obtain ⟨t3, t4⟩ := selF_yields noTables t1.inv t2 (lin_bounded_mono h2.bounded t1.le) (lin_bounded_mono h1.bounded (Nat.le_trans l2 t1.le))
    refine .of_yields (f := fun w => if (x.1.eval w).ult (y.1.eval w) then y.1.eval w else x.1.eval w)
      ⟨t1.andThen t3 fun w a b => b.trans (by dsimp only; rw [a]), t4⟩ fun w k => ?_
    obtain ⟨⟨_, rfl⟩, rfl⟩ := k
    have c := ult_iff (rdW (x.1.eval w)) (rdW (y.1.eval w))
    refine congrArg some ?_
    show _ = rdW (if (rdW (x.1.eval w)).toBitVec.ult (rdW (y.1.eval w)).toBitVec then _ else _)
    rw [c]
    by_cases d : rdW (x.1.eval w) ≥ rdW (y.1.eval w)
    · rw [ite_eq_left d, decide_eq_false (UInt64.not_lt.mpr d)]; rfl
    · rw [ite_eq_right d, decide_eq_true (UInt64.not_le.mp d)]; rfl

/-! ## Conditions -/

/-- A truth form as a mask, and the parts of `m` where it holds and where it does not. -/
theorem armF_ext (hi : s.Inv []) (hm : m.Bounded s.next) {t : SlabLin} (ht : t.Bounded s.next) :
    Ext [] s (armF m t s).2.2 (fun _ => True) (fun w => (armF m t s).1.eval w = maskOf (Slab.top (t.eval w)) ∧
        (armF m t s).2.1.eval w = m.eval w &&& maskOf (Slab.top (t.eval w)) ∧ (xorF m (armF m t s).2.1).eval w = m.eval w &&& maskOf (!Slab.top (t.eval w))) ∧
      (armF m t s).1.Bounded (armF m t s).2.2.next ∧ (armF m t s).2.1.Bounded (armF m t s).2.2.next ∧
      (xorF m (armF m t s).2.1).Bounded (armF m t s).2.2.next := by
  obtain ⟨h1, h2⟩ := mask_yields noTables hi ht
  obtain ⟨h3, h4⟩ := andF_yields noTables h1.inv (lin_bounded_mono hm h1.le) h2
  refine ⟨h1.andThen h3 fun w a b => ?_, lin_bounded_mono h2 h3.le, h4, bounded_xorF (lin_bounded_mono hm (Nat.le_trans h1.le h3.le)) h4⟩
  dsimp only at a b
  have b' : (armF m t s).2.1.eval w = m.eval w &&& maskOf (Slab.top (t.eval w)) := b.trans (by rw [a])
  refine ⟨a, b', ?_⟩
  rw [xorF_eval, b']
  cases Slab.top (t.eval w)
  · show m.eval w ^^^ (m.eval w &&& 0#64) = m.eval w &&& ones
    rw [BitVec.and_zero, BitVec.xor_zero]; exact BitVec.and_allOnes.symm
  · show m.eval w ^^^ (m.eval w &&& ones) = m.eval w &&& 0#64
    rw [show m.eval w &&& ones = m.eval w from BitVec.and_allOnes, BitVec.xor_self, BitVec.and_zero]

theorem condF_holds {G : GuestMem} (F : Flat G) {σ : Sym B} (e : Env) (M : GuestMem) : ∀ (c : C) {m : SlabLin} {s : St} {r : SlabLin × St} {K : Wit → Prop},
    condF σ c m s = .ok r → s.Inv [] → m.Bounded s.next → σ.Bounded s.next → Stable s.next K → (∀ w, K w → Sees G σ w e M) →
    Holds Slab.top K m s r (c.eval e M)
  | .cmp op a b, m, s, r, K, h, hi, hm, hσ, hK, hk => by
    obtain ⟨x, hx, h⟩ := bind_ok.mp h
    obtain ⟨y, hy, rfl⟩ := map_ok.mp h
    have h1 := exprF_holds F e M a hx hi hm hσ hK hk
    have l1 := h1.ext.le
    refine h1.bind hm hK fun u => ?_
    have K1 := (hK.mono l1).and h1.bounded fun z => rdW z = u
    have h2 := exprF_holds F e M b hy h1.ext.inv (lin_bounded_mono hm l1) (hσ.mono l1) K1 fun w k => hk w k.1
    exact h2.bind (lin_bounded_mono hm l1) K1 fun v =>
      jccF_holds h2.ext.inv op (lin_bounded_mono h1.bounded h2.ext.le) h2.bounded (fun w k => k.1.2) fun w k => k.2
  | .and a b, m, s, r, K, h, hi, hm, hσ, hK, hk => by
    obtain ⟨t, ht, h⟩ := bind_ok.mp h
    have h1 := condF_holds F e M a ht hi hm hσ hK hk
    have l1 := h1.ext.le
    have hm1 := lin_bounded_mono hm l1
    refine h1.bind hm hK fun p => ?_
    have K1 := (hK.mono l1).and h1.bounded fun z => Slab.top z = p
    split at h
    · rename_i c hc
      split at h
      · rename_i d
        have h2 := condF_holds F e M b h h1.ext.inv hm1 (hσ.mono l1) K1 fun w k => hk w k.1
        cases p
        · exact ⟨h2.ext.vac fun w k => (by have := k.2; rw [const?_eval hc, d] at this; cases this), h2.bounded⟩
        · exact h2
      · rename_i d
        cases h
        refine .of_yields (.same h1.ext.inv (bounded_const _ _) fun w => eval_const w 0#64) fun w k => ?_
        have := k.2
        rw [const?_eval hc] at this
        cases p
        · rfl
        · exact absurd this d
    · obtain ⟨u, hu, rfl⟩ := map_ok.mp h
      obtain ⟨a1, a2, a3, a4⟩ := armF_ext h1.ext.inv hm1 h1.bounded
      have la := Nat.le_trans l1 a1.le
      have h2 := condF_holds F e M b hu a1.inv a3 (hσ.mono la) (K1.mono a1.le) fun w k => hk w k.1
      obtain ⟨h3, h4⟩ := andF_yields noTables h2.ext.inv (lin_bounded_mono h1.bounded (Nat.le_trans a1.le h2.ext.le)) h2.bounded
      refine ⟨((Runs.narrow hm1 K1 (b := fun w => Slab.top (t.1.eval w)) (p := p) (fun w k => k.2)
        (a1.weaken (fun _ _ h => h) fun w _ q => ⟨q.2.1, trivial⟩ : Ext [] t.2 _ _ fun w => _ ∧ True) h2.ext fun w k _ => k).post h3
          (Q' := fun w => (if p then b.eval e M else some false) = some (Slab.top ((andF t.1 u.1 u.2).1.eval w))) fun w k q q2 => ?_).weaken ?_ fun _ _ h => h, h4⟩
      · dsimp only at q2
        rw [q2, top_and, k.2]
        cases p
        · rfl
        · rw [Bool.true_and]; exact q.1 rfl
      · intro i e; rw [e] at i; exact i
  | .or a b, m, s, r, K, h, hi, hm, hσ, hK, hk => by
    obtain ⟨t, ht, h⟩ := bind_ok.mp h
    have h1 := condF_holds F e M a ht hi hm hσ hK hk
    have l1 := h1.ext.le
    have hm1 := lin_bounded_mono hm l1
    refine h1.bind hm hK fun p => ?_
    have K1 := (hK.mono l1).and h1.bounded fun z => Slab.top z = p
    split at h
    · rename_i c hc
      split at h
      · rename_i d
        cases h
        refine .of_yields (.same h1.ext.inv (bounded_const _ _) fun w => eval_const w ones) fun w k => ?_
        have := k.2
        rw [const?_eval hc, d] at this
        subst this
        rfl
      · rename_i d
        have h2 := condF_holds F e M b h h1.ext.inv hm1 (hσ.mono l1) K1 fun w k => hk w k.1
        cases p
        · exact h2
        · exact ⟨h2.ext.vac fun w k => (by have := k.2; rw [const?_eval hc] at this; exact d this), h2.bounded⟩
    · obtain ⟨u, hu, rfl⟩ := map_ok.mp h
      obtain ⟨a1, a2, a3, a4⟩ := armF_ext h1.ext.inv hm1 h1.bounded
      have la := Nat.le_trans l1 a1.le
      have h2 := condF_holds F e M b hu a1.inv a4 (hσ.mono la) (K1.mono a1.le) fun w k => hk w k.1
      obtain ⟨h3, h4⟩ := orF_yields noTables h2.ext.inv (lin_bounded_mono h1.bounded (Nat.le_trans a1.le h2.ext.le)) h2.bounded
      refine ⟨((Runs.narrow hm1 K1 (b := fun w => !Slab.top (t.1.eval w)) (p := !p) (fun w k => congrArg _ k.2)
        (a1.weaken (fun _ _ h => h) fun w _ q => ⟨q.2.2, trivial⟩ : Ext [] t.2 _ _ fun w => _ ∧ True) h2.ext fun w k _ => k).post h3
          (Q' := fun w => (if p then some true else b.eval e M) = some (Slab.top ((orF t.1 u.1 u.2).1.eval w))) fun w k q q2 => ?_).weaken ?_ fun _ _ h => h, h4⟩
      · dsimp only at q2
        rw [q2, show ∀ x y : BitVec 64, Slab.top (x ||| y) = (Slab.top x || Slab.top y) from fun x y => BitVec.getLsbD_or, k.2]
        cases p
        · rw [Bool.false_or]; exact q.1 rfl
        · rfl
      · intro i e; cases p
        · exact i
        · cases e

#assert_std_axioms exprF_holds condF_holds

end SolanaLift.Surface.ToSlab
