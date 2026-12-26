-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Cfg.Superblock
import RvLift.Arx.PlanSound

/-!
# `RvLift.Cfg.GateSound` — Bit-Level SLBC Gadget & Memory-Port Refinement for `RvLift.Cfg`

The arithmetic, memory and selection gates extend the emitted circuit
(`NetSub` and `PureSub`). A
wire valuation `v : Nat → Word` satisfying the emitted `SlabAndRow` and `SlabMul64Row` constraints
(`g.circuit.Sat [] v`) plus external `rom` / `mem` link obligations evaluates each output wire to
the exact RV64IM architectural value and memory effect.
-/

namespace RvLift.Cfg

open RvLift RvLift.Isa Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! ## 1. Monotonic `Net` Extensions & `SlabCircuit.Sat` Unpacking -/

theorem Net.sat_iff (g : Net) (v : Nat → Word) :
    g.circuit.Sat [] v ↔
      (∀ r ∈ g.rows.toList, r.Sat v) ∧ (∀ r ∈ g.muls.toList, r.Sat v) := by
  rw [sat_iff_pubIo]
  simp [Net.circuit, SlabCircuit.allAndRows, SlabCircuit.allShoutReads]

/-- Monotonic growth of a `Net` across any `Build` computation: AND/MUL constraint rows only grow
and every external link-port array (`text`, `rom`, `mem`, `ins`, `outs`) only grows by suffix. -/
structure NetSub (g₀ g₁ : Net) : Prop where
  rows : ∀ r ∈ g₀.rows.toList, r ∈ g₁.rows.toList
  muls : ∀ r ∈ g₀.muls.toList, r ∈ g₁.muls.toList
  text : g₀.text.toList <+: g₁.text.toList
  rom  : g₀.rom.toList <+: g₁.rom.toList
  mem  : g₀.mem.toList <+: g₁.mem.toList
  ins  : g₀.ins.toList <+: g₁.ins.toList
  outs : g₀.outs.toList <+: g₁.outs.toList

theorem NetSub.refl (g : Net) : NetSub g g :=
  ⟨fun _ h => h, fun _ h => h, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
    List.prefix_refl _, List.prefix_refl _⟩

theorem NetSub.trans {g₀ g₁ g₂ : Net} (h₁ : NetSub g₀ g₁) (h₂ : NetSub g₁ g₂) :
    NetSub g₀ g₂ :=
  ⟨fun r hr => h₂.rows r (h₁.rows r hr),
   fun r hr => h₂.muls r (h₁.muls r hr),
   h₁.text.trans h₂.text,
   h₁.rom.trans h₂.rom,
   h₁.mem.trans h₂.mem,
   h₁.ins.trans h₂.ins,
   h₁.outs.trans h₂.outs⟩

theorem NetSub.sat {g₀ g₁ : Net} {v : Nat → Word}
    (hsub : NetSub g₀ g₁) (hsat : g₁.circuit.Sat [] v) :
    g₀.circuit.Sat [] v := by
  rw [Net.sat_iff] at hsat ⊢
  exact ⟨fun r hr => hsat.1 r (hsub.rows r hr), fun r hr => hsat.2 r (hsub.muls r hr)⟩

/-- Pure constraint growth: adds only internal wires, AND rows, MUL rows, or prover actions,
leaving `clock` and all five external port lists untouched. -/
structure PureSub (g₀ g₁ : Net) : Prop where
  rows     : ∀ r ∈ g₀.rows.toList, r ∈ g₁.rows.toList
  muls     : ∀ r ∈ g₀.muls.toList, r ∈ g₁.muls.toList
  clock_eq : g₁.clock = g₀.clock
  text_eq  : g₁.text = g₀.text
  rom_eq   : g₁.rom = g₀.rom
  mem_eq   : g₁.mem = g₀.mem
  ins_eq   : g₁.ins = g₀.ins
  outs_eq  : g₁.outs = g₀.outs

theorem PureSub.refl (g : Net) : PureSub g g :=
  ⟨fun _ h => h, fun _ h => h, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem PureSub.trans {g₀ g₁ g₂ : Net} (h₁ : PureSub g₀ g₁) (h₂ : PureSub g₁ g₂) :
    PureSub g₀ g₂ :=
  ⟨fun r hr => h₂.rows r (h₁.rows r hr),
   fun r hr => h₂.muls r (h₁.muls r hr),
   h₂.clock_eq.trans h₁.clock_eq,
   h₂.text_eq.trans h₁.text_eq,
   h₂.rom_eq.trans h₁.rom_eq,
   h₂.mem_eq.trans h₁.mem_eq,
   h₂.ins_eq.trans h₁.ins_eq,
   h₂.outs_eq.trans h₁.outs_eq⟩

theorem PureSub.toNetSub {g₀ g₁ : Net} (h : PureSub g₀ g₁) : NetSub g₀ g₁ :=
  ⟨h.rows, h.muls,
   h.text_eq ▸ List.prefix_refl _,
   h.rom_eq ▸ List.prefix_refl _,
   h.mem_eq ▸ List.prefix_refl _,
   h.ins_eq ▸ List.prefix_refl _,
   h.outs_eq ▸ List.prefix_refl _⟩

theorem PureSub.sat {g₀ g₁ : Net} {v : Nat → Word}
    (hsub : PureSub g₀ g₁) (hsat : g₁.circuit.Sat [] v) :
    g₀.circuit.Sat [] v :=
  hsub.toNetSub.sat hsat

/-- Active lane constant-wire environment established by `Gate.start` when `v Gate.en = 1#64`. -/
structure WireEnv (v : Nat → Word) : Prop where
  en_eq   : v Gate.en = 1#64
  zero_eq : v Gate.zero = 0#64
  ones_eq : v Gate.ones = BitVec.allOnes 64

theorem wireEnv_canonical :
    WireEnv (fun i => if i = Gate.en then 1#64 else if i = Gate.ones then BitVec.allOnes 64 else 0#64) := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide

private theorem bit_xor_1 (c : Bool) : bit c ^^^ 1#64 = bit (!c) := by
  cases c <;> rfl

@[simp] private theorem allOnes64_and (w : Word) : 18446744073709551615#64 &&& w = w :=
  BitVec.allOnes_and (x := w)

@[simp] private theorem and_allOnes64 (w : Word) : w &&& 18446744073709551615#64 = w :=
  BitVec.and_allOnes (x := w)

@[simp] private theorem id_pure_fst {α β : Type} (x : α) (y : β) :
    (pure (x, y) : Id (α × β)).1 = x := rfl

@[simp] private theorem id_pure_snd {α β : Type} (x : α) (y : β) :
    (pure (x, y) : Id (α × β)).2 = y := rfl

private theorem array_getElem!_push_lt {α : Type} [Inhabited α] (a : Array α) (x : α) {j : Nat}
    (hj : j < a.size) : (a.push x)[j]! = a[j]! := by
  have hj' : j < (a.push x).size := by rw [Array.size_push]; omega
  rw [getElem!_pos (a.push x) j hj', getElem!_pos a j hj]
  exact Array.getElem_push_lt hj

/-! ## 2. Bit-Level Gadget Soundness (`Gates.lean`) -/

namespace Build

theorem run_pure {α : Type} (x : α) (g : Net) :
    (pure x : Build α).run g = (x, g) := rfl

theorem run_bind {α β : Type} (m : Build α) (f : α → Build β) (g : Net) :
    (m >>= f).run g = (f (m.run g).1).run (m.run g).2 := rfl

theorem run_map {α β : Type} (f : α → β) (m : Build α) (g : Net) :
    (f <$> m).run g = (f (m.run g).1, (m.run g).2) := rfl

theorem run_get (g : Net) :
    (get : Build Net).run g = (g, g) := rfl

theorem run_modify (f : Net → Net) (g : Net) :
    (modify f : Build Unit).run g = ((), f g) := rfl

end Build

open Build
attribute [local simp] run_pure run_modify run_get run_map

theorem act_sub (a : Frame → Frame) (g : Net) :
    PureSub g ((Gate.act a).run g).2 := by
  unfold Gate.act
  exact ⟨fun _ h => h, fun _ h => h, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem fresh_sub (c : Frame → Word) (g : Net) :
    PureSub g ((Gate.fresh c).run g).2 ∧ ((Gate.fresh c).run g).1 = g.size ∧
      ((Gate.fresh c).run g).2.size = g.size + 1 := by
  unfold Gate.fresh Gate.act
  exact ⟨⟨fun _ h => h, fun _ h => h, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem row_spec (r : SlabAndRow) (g : Net) :
    let g₁ := ((Gate.row r).run g).2
    PureSub g g₁ ∧ ∀ v : Nat → Word, g₁.circuit.Sat [] v → r.Sat v := by
  have hrun : ((Gate.row r).run g).2 = {g with rows := g.rows.push r} := rfl
  rw [hrun]
  refine ⟨⟨fun x hx => by rw [Array.toList_push]; exact List.mem_append_left _ hx,
    fun x hx => hx, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  intro v hsat
  rw [Net.sat_iff] at hsat
  exact hsat.1 r (by rw [Array.toList_push]; exact List.mem_append_right _ (List.mem_singleton.2 rfl))

theorem same_spec (a b : Wire) (g : Net) :
    let g₁ := ((Gate.same a b).run g).2
    PureSub g g₁ ∧ ∀ v : Nat → Word, g₁.circuit.Sat [] v → v a = v b := by
  unfold Gate.same
  obtain ⟨hsub, hrow⟩ := row_spec (.eqLin (.word a) (.word b)) g
  refine ⟨hsub, fun v hsat => ?_⟩
  have hr := (eqLin_sat_iff v (.word a) (.word b)).1 (hrow v hsat)
  simpa [eval_word] using hr

theorem pin_spec (dst src : Wire) (g : Net) :
    let g₁ := ((Gate.pin dst src).run g).2
    PureSub g g₁ ∧ ∀ v : Nat → Word, g₁.circuit.Sat [] v → v dst = v src := by
  unfold Gate.pin
  obtain ⟨hs1, hv1⟩ := same_spec dst src g
  rcases hm1 : (Gate.same dst src).run g with ⟨_, g1⟩
  rw [hm1] at hs1 hv1
  simp only [run_bind, hm1]
  have hs2 := act_sub (fun f => {f with words := f.words.set! dst (f.atW src)}) g1
  exact ⟨hs1.trans hs2, fun v hsat => hv1 v (hs2.sat hsat)⟩

theorem lin_spec (l : SlabLin) (g : Net) :
    let p := (Gate.lin l).run g
    PureSub g p.2 ∧ p.1 = g.size ∧ p.2.size = g.size + 1 ∧
      ∀ v : Nat → Word, p.2.circuit.Sat [] v → v p.1 = l.eval v := by
  unfold Gate.lin
  obtain ⟨hs1, hi, hsz⟩ := fresh_sub (fun f => l.eval f.atW) g
  rcases hm1 : (Gate.fresh (fun f => l.eval f.atW)).run g with ⟨i, g1⟩
  rw [hm1] at hs1 hi hsz
  simp only [run_bind, hm1, run_pure]
  obtain ⟨hs2, hrow⟩ := row_spec (.eqLin (.word i) l) g1
  have hsz2 : ((Gate.row (.eqLin (.word i) l)).run g1).2.size = g1.size := rfl
  refine ⟨hs1.trans hs2, hi, hsz2.trans hsz, fun v hsat => ?_⟩
  have hr := (eqLin_sat_iff v (.word i) l).1 (hrow v hsat)
  simpa [eval_word] using hr

theorem sh_spec (x : Wire) (op : SlabShiftOp) (g : Net) :
    let p := (Gate.sh x op).run g
    PureSub g p.2 ∧ p.1 = g.size ∧ p.2.size = g.size + 1 ∧
      ∀ v : Nat → Word, p.2.circuit.Sat [] v → v p.1 = op.eval (v x) := by
  unfold Gate.sh
  obtain ⟨hsub, hi, hsz, hval⟩ := lin_spec (.shift x op) g
  exact ⟨hsub, hi, hsz, fun v hsat => (hval v hsat).trans (eval_shift v x op)⟩

theorem left_spec (x : Wire) (k : Nat) (hk : k < 64) (g : Net) :
    let p := (Gate.left x k).run g
    PureSub g p.2 ∧ p.1 = g.size ∧ p.2.size = g.size + 1 ∧
      ∀ v : Nat → Word, p.2.circuit.Sat [] v → v p.1 = v x <<< k := by
  unfold Gate.left
  obtain ⟨hsub, hi, hsz, hval⟩ := sh_spec x (.sll k.toUInt8) g
  have h8 : k.toUInt8.toNat = k := Nat.mod_eq_of_lt (by omega : k < 256)
  refine ⟨hsub, hi, hsz, fun v hsat => ?_⟩
  rw [hval v hsat, eval_sll _ _ (by omega), h8]

theorem right_spec (x : Wire) (k : Nat) (hk : k < 64) (g : Net) :
    let p := (Gate.right x k).run g
    PureSub g p.2 ∧ p.1 = g.size ∧ p.2.size = g.size + 1 ∧
      ∀ v : Nat → Word, p.2.circuit.Sat [] v → v p.1 = v x >>> k := by
  unfold Gate.right
  obtain ⟨hsub, hi, hsz, hval⟩ := sh_spec x (.srl k.toUInt8) g
  have h8 : k.toUInt8.toNat = k := Nat.mod_eq_of_lt (by omega : k < 256)
  refine ⟨hsub, hi, hsz, fun v hsat => ?_⟩
  rw [hval v hsat, eval_srl _ _ (by omega), h8]

theorem arith_spec (x : Wire) (k : Nat) (hk : k < 64) (g : Net) :
    let p := (Gate.arith x k).run g
    PureSub g p.2 ∧ p.1 = g.size ∧ p.2.size = g.size + 1 ∧
      ∀ v : Nat → Word, p.2.circuit.Sat [] v → v p.1 = (v x).sshiftRight k := by
  unfold Gate.arith
  obtain ⟨hsub, hi, hsz, hval⟩ := sh_spec x (.sar k.toUInt8) g
  have h8 : min k.toUInt8.toNat 63 = k := by
    have : k.toUInt8.toNat = k := Nat.mod_eq_of_lt (by omega : k < 256)
    omega
  refine ⟨hsub, hi, hsz, fun v hsat => ?_⟩
  rw [hval v hsat]
  show (v x).sshiftRight (min k.toUInt8.toNat 63) = _
  rw [h8]

theorem bx_spec (x y : Wire) (g : Net) :
    let p := (Gate.bx x y).run g
    PureSub g p.2 ∧ ∀ v : Nat → Word, p.2.circuit.Sat [] v → v p.1 = v x ^^^ v y := by
  unfold Gate.bx
  obtain ⟨hsub, _, _, hval⟩ := lin_spec ((SlabLin.word x).xor (.word y)) g
  refine ⟨hsub, fun v hsat => ?_⟩
  rw [hval v hsat, eval_xor, eval_word, eval_word]

theorem inv_spec (x : Wire) (g : Net) :
    let p := (Gate.inv x).run g
    PureSub g p.2 ∧ ∀ v : Nat → Word, p.2.circuit.Sat [] v → v Gate.en = 1#64 →
      v p.1 = v x ^^^ 1#64 := by
  unfold Gate.inv
  obtain ⟨hsub, hval⟩ := bx_spec x Gate.en g
  exact ⟨hsub, fun v hsat hen => by rw [hval v hsat, hen]⟩

theorem band_spec (x y : Wire) (g : Net) :
    let p := (Gate.band x y).run g
    PureSub g p.2 ∧ ∀ v : Nat → Word, p.2.circuit.Sat [] v → v p.1 = v x &&& v y := by
  unfold Gate.band
  obtain ⟨hs1, _, _⟩ := fresh_sub (fun f => f.atW x &&& f.atW y) g
  rcases hm1 : (Gate.fresh (fun f => f.atW x &&& f.atW y)).run g with ⟨z, g1⟩
  rw [hm1] at hs1
  simp only [run_bind, hm1, run_pure]
  obtain ⟨hs2, hrow⟩ := row_spec ⟨.word x, .word y, .word z⟩ g1
  refine ⟨hs1.trans hs2, fun v hsat => ?_⟩
  have hr := hrow v hsat
  simp only [SlabAndRow.Sat, eval_word, BitVec.xor_eq_zero_iff] at hr
  exact hr.symm

theorem mask_spec (x : Wire) (c : Word) (g : Net) :
    let p := (Gate.mask x c).run g
    PureSub g p.2 ∧ ∀ v : Nat → Word, p.2.circuit.Sat [] v → v p.1 = v x &&& c := by
  unfold Gate.mask
  obtain ⟨hs1, _, _⟩ := fresh_sub (fun f => f.atW x &&& c) g
  rcases hm1 : (Gate.fresh (fun f => f.atW x &&& c)).run g with ⟨z, g1⟩
  rw [hm1] at hs1
  simp only [run_bind, hm1, run_pure]
  obtain ⟨hs2, hrow⟩ := row_spec ⟨.word x, .const c, .word z⟩ g1
  refine ⟨hs1.trans hs2, fun v hsat => ?_⟩
  have hr := hrow v hsat
  simp only [SlabAndRow.Sat, eval_word, eval_const, BitVec.xor_eq_zero_iff] at hr
  exact hr.symm

theorem lit_spec (c : Word) (g : Net) :
    let p := (Gate.lit c).run g
    PureSub g p.2 ∧ ∀ v : Nat → Word, p.2.circuit.Sat [] v → WireEnv v → v p.1 = c := by
  unfold Gate.lit
  by_cases h0 : c == 0
  · have hc : c = 0#64 := beq_iff_eq.1 h0
    simp only [h0, ↓reduceIte, run_pure]
    exact ⟨PureSub.refl g, fun v _ henv => henv.zero_eq.trans hc.symm⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : c == 1
    · have hc : c = 1#64 := beq_iff_eq.1 h1
      simp only [h1, ↓reduceIte, run_pure]
      exact ⟨PureSub.refl g, fun v _ henv => henv.en_eq.trans hc.symm⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hsub, hval⟩ := mask_spec Gate.ones c g
      refine ⟨hsub, fun v hsat henv => ?_⟩
      rw [hval v hsat, henv.ones_eq, BitVec.allOnes_and]

theorem boolean_spec (x : Wire) (g : Net) :
    let g₁ := ((Gate.boolean x).run g).2
    PureSub g g₁ ∧ ∀ v : Nat → Word, g₁.circuit.Sat [] v → ∃ b : Bool, v x = bit b := by
  unfold Gate.boolean
  obtain ⟨hsub, hrow⟩ := row_spec ⟨.word x, .const 1, .word x⟩ g
  refine ⟨hsub, fun v hsat => ?_⟩
  have hr := hrow v hsat
  simp only [SlabAndRow.Sat, eval_word, eval_const, BitVec.xor_eq_zero_iff] at hr
  have hnat := congrArg BitVec.toNat hr
  rw [BitVec.toNat_and, show (1 : Word).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at hnat
  rcases (by omega : (v x).toNat = 0 ∨ (v x).toNat = 1) with h0 | h1
  · exact ⟨false, BitVec.eq_of_toNat_eq h0⟩
  · exact ⟨true, BitVec.eq_of_toNat_eq h1⟩

theorem start_spec :
    let g₁ := (Gate.start.run {}).2
    PureSub {} g₁ ∧ ∀ v : Nat → Word, g₁.circuit.Sat [] v → v Gate.en = 1#64 → WireEnv v := by
  unfold Gate.start
  obtain ⟨hs1, _⟩ := boolean_spec Gate.en {}
  have hszA : ((Gate.boolean Gate.en).run {}).2.size = 81 := rfl
  rcases hm1 : (Gate.boolean Gate.en).run {} with ⟨_, gA⟩
  rw [hm1] at hs1 hszA
  simp only [run_bind, hm1]
  obtain ⟨hs2, hi2, hsz2, hv2⟩ := lin_spec .zero gA
  rcases hm2 : (Gate.lin .zero).run gA with ⟨w0, gB⟩
  rw [hm2] at hs2 hi2 hsz2 hv2
  dsimp only at hi2 hsz2
  obtain ⟨hs3, hi3, hsz3, hv3⟩ := left_spec Gate.en 63 (by decide) gB
  rcases hm3 : (Gate.left Gate.en 63).run gB with ⟨tW, gC⟩
  rw [hm3] at hs3 hi3 hsz3 hv3
  dsimp only at hi3 hsz3
  obtain ⟨hs4, hi4, _, hv4⟩ := arith_spec tW 63 (by decide) gC
  rcases hm4 : (Gate.arith tW 63).run gC with ⟨w1, gD⟩
  rw [hm4] at hs4 hi4 hv4
  dsimp only at hi4
  simp only [hm2, hm3, hm4]
  have hw81 : w0 = Gate.zero := by rw [hi2, hszA]; rfl
  have hw83 : w1 = Gate.ones := by rw [hi4, hsz3, hsz2, hszA]; rfl
  refine ⟨hs1.trans (hs2.trans (hs3.trans hs4)), fun v hsat hen => ?_⟩
  have hz : v Gate.zero = 0#64 := by
    rw [← hw81, hv2 v (hs3.sat (hs4.sat hsat)), eval_zero]
  have ht : v tW = 1#64 <<< 63 := by
    rw [hv3 v (hs4.sat hsat), hen]
  have ho : v Gate.ones = BitVec.allOnes 64 := by
    rw [← hw83, hv4 v hsat, ht]; decide
  exact ⟨hen, hz, ho⟩

theorem add_spec (x y : Wire) (g : Net) :
    let p := (Gate.add x y false).run g
    PureSub g p.2 ∧ ∀ v : Nat → Word, p.2.circuit.Sat [] v → v p.1 = v x + v y := by
  unfold Gate.add
  obtain ⟨hs1, _, _⟩ := fresh_sub (fun f => f.atW x + f.atW y) g
  rcases hm1 : (Gate.fresh (fun f => f.atW x + f.atW y)).run g with ⟨z, g1⟩
  rw [hm1] at hs1
  simp only [Bool.false_eq_true, ↓reduceIte, run_bind, hm1, run_pure]
  obtain ⟨hs2, hrow⟩ := row_spec (addCarryRow x y z) g1
  refine ⟨hs1.trans hs2, fun v hsat => ?_⟩
  exact carryEq_sum ((addCarryRow_sat_iff v x y z).1 (hrow v hsat))

theorem add_checked_spec (x y : Wire) (g : Net) :
    let p := (Gate.add x y true).run g
    PureSub g p.2 ∧ ∀ v : Nat → Word, p.2.circuit.Sat [] v →
      v p.1 = v x + v y ∧ (v x).toNat + (v y).toNat = (v p.1).toNat := by
  unfold Gate.add
  obtain ⟨hs1, _, _⟩ := fresh_sub (fun f => f.atW x + f.atW y) g
  rcases hm1 : (Gate.fresh (fun f => f.atW x + f.atW y)).run g with ⟨z, g1⟩
  rw [hm1] at hs1
  simp only [↓reduceIte, run_bind, hm1, run_pure]
  obtain ⟨hs2, hrow1⟩ := row_spec (addCarryRow x y z) g1
  rcases hm2 : (Gate.row (addCarryRow x y z)).run g1 with ⟨_, g2⟩
  rw [hm2] at hs2 hrow1
  simp only [hm2]
  obtain ⟨hs3, hrow2⟩ := row_spec (addTopRow x y z) g2
  refine ⟨hs1.trans (hs2.trans hs3), fun v hsat => ?_⟩
  have hc := (addCarryRow_sat_iff v x y z).1 (hrow1 v (hs3.sat hsat))
  have ht := (addTopRow_sat_iff v x y z).1 (hrow2 v hsat)
  exact ⟨carryEq_sum hc, add_no_overflow_sound hc ht⟩

theorem sub_spec (x y : Wire) (g : Net) :
    let p := (Gate.sub x y).run g
    PureSub g p.2 ∧ ∀ v : Nat → Word, p.2.circuit.Sat [] v → v p.1 = v x - v y := by
  unfold Gate.sub
  obtain ⟨hs1, _, _⟩ := fresh_sub (fun f => f.atW x - f.atW y) g
  rcases hm1 : (Gate.fresh (fun f => f.atW x - f.atW y)).run g with ⟨z, g1⟩
  rw [hm1] at hs1
  simp only [run_bind, hm1, run_pure]
  obtain ⟨hs2, hrow⟩ := row_spec (addCarryRow y z x) g1
  refine ⟨hs1.trans hs2, fun v hsat => ?_⟩
  have hsum : v x = v y + v z := carryEq_sum ((addCarryRow_sat_iff v y z x).1 (hrow v hsat))
  rw [hsum, RvLift.Isa.Mem.add_sub_self]

theorem neg_spec (x : Wire) (g : Net) :
    let p := (Gate.neg x).run g
    PureSub g p.2 ∧ ∀ v : Nat → Word, p.2.circuit.Sat [] v → v Gate.zero = 0#64 →
      v p.1 = -(v x) := by
  unfold Gate.neg
  obtain ⟨hsub, hval⟩ := sub_spec Gate.zero x g
  refine ⟨hsub, fun v hsat hz => ?_⟩
  rw [hval v hsat, hz, BitVec.zero_sub]

theorem bor_spec (x y : Wire) (g : Net) :
    let p := (Gate.bor x y).run g
    PureSub g p.2 ∧ ∀ v : Nat → Word, p.2.circuit.Sat [] v → v p.1 = v x ||| v y := by
  unfold Gate.bor
  obtain ⟨hs1, hv1⟩ := bx_spec x y g
  rcases hm1 : (Gate.bx x y).run g with ⟨w1, g1⟩
  rw [hm1] at hs1 hv1
  simp only [run_bind, hm1]
  obtain ⟨hs2, hv2⟩ := band_spec x y g1
  rcases hm2 : (Gate.band x y).run g1 with ⟨w2, g2⟩
  rw [hm2] at hs2 hv2
  simp only [hm2]
  obtain ⟨hs3, hv3⟩ := bx_spec w1 w2 g2
  refine ⟨hs1.trans (hs2.trans hs3), fun v hsat => ?_⟩
  rw [hv3 v hsat, hv1 v (hs2.sat (hs3.sat hsat)), hv2 v (hs3.sat hsat)]
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases (v x).getLsbD i <;> cases (v y).getLsbD i <;> rfl

private theorem or_neg_shr63 (u : Word) : (u ||| (-u)) >>> 63 = bit (u != 0#64) := by
  by_cases h0 : u = 0#64
  · subst h0; decide
  · have hne : (u != 0#64) = true := bne_iff_ne.2 h0
    rw [hne]
    have hpos : 0 < u.toNat := Nat.pos_of_ne_zero fun h => h0 (BitVec.eq_of_toNat_eq h)
    have hlt : u.toNat < 2 ^ 64 := u.isLt
    have hmsb : (u ||| (-u)).getLsbD 63 = true := by
      rw [BitVec.getLsbD_or]
      by_cases h63 : 2 ^ 63 ≤ u.toNat
      · have : u.msb = true := by rw [BitVec.msb_eq_decide]; exact decide_eq_true h63
        rw [← BitVec.msb_eq_getLsbD_last]; simp [this]
      · have hneg : 2 ^ 63 ≤ (-u).toNat := by rw [BitVec.toNat_neg]; omega
        have : (-u).msb = true := by rw [BitVec.msb_eq_decide]; exact decide_eq_true hneg
        rw [show (-u).getLsbD 63 = (-u).msb from (BitVec.msb_eq_getLsbD_last (-u)).symm, this, Bool.or_true]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_ushiftRight]
    by_cases hi0 : i = 0
    · subst hi0; simpa [bit] using hmsb
    · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
      simp [bit, BitVec.getLsbD_ofNat, hi, hi0]

theorem nz_spec (x : Wire) (g : Net) :
    let p := (Gate.nz x).run g
    PureSub g p.2 ∧ ∀ v : Nat → Word, p.2.circuit.Sat [] v → v Gate.zero = 0#64 →
      v p.1 = bit (v x != 0#64) := by
  unfold Gate.nz
  obtain ⟨hs1, hv1⟩ := neg_spec x g
  rcases hm1 : (Gate.neg x).run g with ⟨nx, g1⟩
  rw [hm1] at hs1 hv1
  simp only [run_bind, hm1]
  obtain ⟨hs2, hv2⟩ := bor_spec x nx g1
  rcases hm2 : (Gate.bor x nx).run g1 with ⟨bxw, g2⟩
  rw [hm2] at hs2 hv2
  simp only [hm2]
  obtain ⟨hs3, _, _, hv3⟩ := right_spec bxw 63 (by decide) g2
  refine ⟨hs1.trans (hs2.trans hs3), fun v hsat hz => ?_⟩
  rw [hv3 v hsat, hv2 v (hs3.sat hsat), hv1 v (hs2.sat (hs3.sat hsat)) hz, or_neg_shr63]

theorem eq_spec (x y : Wire) (g : Net) :
    let p := (Gate.eq x y).run g
    PureSub g p.2 ∧ ∀ v : Nat → Word, p.2.circuit.Sat [] v → WireEnv v →
      v p.1 = bit (v x == v y) := by
  unfold Gate.eq
  obtain ⟨hs1, hv1⟩ := bx_spec x y g
  rcases hm1 : (Gate.bx x y).run g with ⟨d, g1⟩
  rw [hm1] at hs1 hv1
  simp only [run_bind, hm1]
  obtain ⟨hs2, hv2⟩ := nz_spec d g1
  rcases hm2 : (Gate.nz d).run g1 with ⟨n, g2⟩
  rw [hm2] at hs2 hv2
  simp only [hm2]
  obtain ⟨hs3, hv3⟩ := inv_spec n g2
  refine ⟨hs1.trans (hs2.trans hs3), fun v hsat henv => ?_⟩
  rw [hv3 v hsat henv.en_eq, hv2 v (hs3.sat hsat) henv.zero_eq,
      hv1 v (hs2.sat (hs3.sat hsat)), bit_xor_1]
  by_cases hxy : v x = v y
  · rw [hxy]; simp [bit]
  · have hne : v x ^^^ v y ≠ 0#64 := fun h => hxy (BitVec.xor_eq_zero_iff.1 h)
    have h1 : (v x ^^^ v y != 0#64) = true := bne_iff_ne.2 hne
    have h2 : (v x == v y) = false := beq_eq_false_iff_ne.2 hxy
    simp [h1, h2]

theorem eqC_spec (x : Wire) (c : Word) (g : Net) :
    let p := (Gate.eqC x c).run g
    PureSub g p.2 ∧ ∀ v : Nat → Word, p.2.circuit.Sat [] v → WireEnv v →
      v p.1 = bit (v x == c) := by
  unfold Gate.eqC
  obtain ⟨hs1, hv1⟩ := lit_spec c g
  rcases hm1 : (Gate.lit c).run g with ⟨cw, g1⟩
  rw [hm1] at hs1 hv1
  simp only [run_bind, hm1]
  obtain ⟨hs2, hv2⟩ := eq_spec x cw g1
  refine ⟨hs1.trans hs2, fun v hsat henv => ?_⟩
  rw [hv2 v hsat henv, hv1 v (hs2.sat hsat) henv]

private theorem shr63_eq_bit_msb (w : Word) : w >>> 63 = bit w.msb := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ushiftRight, BitVec.msb_eq_getLsbD_last]
  by_cases h0 : i = 0
  · subst h0; cases w.getLsbD 63 <;> rfl
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    cases w.getLsbD 63 <;> simp [bit, BitVec.getLsbD_ofNat, hi, h0]

private theorem lt_gadget_eq (a b : Word) (signed : Bool) :
    let d := a - b
    let m := (a ^^^ b) &&& (d ^^^ (if signed then a else b))
    (d ^^^ m) >>> 63 = bit (if signed then a.slt b else a.ult b) := by
  intro d m
  rw [shr63_eq_bit_msb]
  congr 1
  have hmsb : (d ^^^ m).msb = (d.msb ^^ ((a.msb ^^ b.msb) && (d.msb ^^ (if signed then a else b).msb))) := by
    cases signed <;> simp [m, BitVec.msb_xor, BitVec.msb_and]
  rw [hmsb]
  have ha := a.isLt
  have hb := b.isLt
  have hpow : (2 : Nat) ^ (64 - 1) = 2 ^ 63 := rfl
  have h63 : (2 : Nat) ^ 63 = 9223372036854775808 := rfl
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have hma : a.msb = decide (2 ^ 63 ≤ a.toNat) := by rw [BitVec.msb_eq_decide, hpow]
  have hmb : b.msb = decide (2 ^ 63 ≤ b.toNat) := by rw [BitVec.msb_eq_decide, hpow]
  have hmd : d.msb = decide (2 ^ 63 ≤ ((2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64)) := by
    rw [BitVec.msb_eq_decide, hpow, BitVec.toNat_sub]
  by_cases hsame : a.msb = b.msb
  · have hslt : a.slt b = a.ult b := by
      rw [RvLift.Arx.slt_eq_flip, BitVec.ult_eq_decide, BitVec.ult_eq_decide,
          RvLift.Arx.xor_min_toNat, RvLift.Arx.xor_min_toNat, hsame]
      cases hb_msb : b.msb
      · have ha0 : ¬ (2 ^ 63 ≤ a.toNat) := of_decide_eq_false (hma.symm.trans (hsame.trans hb_msb))
        have hb0 : ¬ (2 ^ 63 ≤ b.toNat) := of_decide_eq_false (hmb.symm.trans hb_msb)
        simp only [Bool.false_eq_true, ↓reduceIte]; apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq]; omega
      · have ha1 : 2 ^ 63 ≤ a.toNat := of_decide_eq_true (hma.symm.trans (hsame.trans hb_msb))
        have hb1 : 2 ^ 63 ≤ b.toNat := of_decide_eq_true (hmb.symm.trans hb_msb)
        simp only [↓reduceIte]; apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq]; omega
    have hult : d.msb = a.ult b := by
      rw [hmd, BitVec.ult_eq_decide]
      cases hb_msb : b.msb
      · have ha0 : ¬ (2 ^ 63 ≤ a.toNat) := of_decide_eq_false (hma.symm.trans (hsame.trans hb_msb))
        have hb0 : ¬ (2 ^ 63 ≤ b.toNat) := of_decide_eq_false (hmb.symm.trans hb_msb)
        apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq]; omega
      · have ha1 : 2 ^ 63 ≤ a.toNat := of_decide_eq_true (hma.symm.trans (hsame.trans hb_msb))
        have hb1 : 2 ^ 63 ≤ b.toNat := of_decide_eq_true (hmb.symm.trans hb_msb)
        apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq]; omega
    cases signed <;> simp [hsame, hslt, hult]
  · cases signed
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [BitVec.ult_eq_decide]
      cases ha_msb : a.msb <;> cases hb_msb : b.msb <;> try exact absurd (ha_msb.trans hb_msb.symm) hsame
      · have ha0 : ¬ (2 ^ 63 ≤ a.toNat) := of_decide_eq_false (hma.symm.trans ha_msb)
        have hb1 : 2 ^ 63 ≤ b.toNat := of_decide_eq_true (hmb.symm.trans hb_msb)
        have hlt : a.toNat < b.toNat := by omega
        cases d.msb <;> simp [hlt]
      · have ha1 : 2 ^ 63 ≤ a.toNat := of_decide_eq_true (hma.symm.trans ha_msb)
        have hb0 : ¬ (2 ^ 63 ≤ b.toNat) := of_decide_eq_false (hmb.symm.trans hb_msb)
        have hge : ¬ (a.toNat < b.toNat) := by omega
        cases d.msb <;> simp [hge]
    · simp only [↓reduceIte]
      rw [RvLift.Arx.slt_eq_flip, BitVec.ult_eq_decide, RvLift.Arx.xor_min_toNat, RvLift.Arx.xor_min_toNat]
      cases ha_msb : a.msb <;> cases hb_msb : b.msb <;> try exact absurd (ha_msb.trans hb_msb.symm) hsame
      · have ha0 : ¬ (2 ^ 63 ≤ a.toNat) := of_decide_eq_false (hma.symm.trans ha_msb)
        have hb1 : 2 ^ 63 ≤ b.toNat := of_decide_eq_true (hmb.symm.trans hb_msb)
        have hge : ¬ (a.toNat + 2 ^ 63 < b.toNat - 2 ^ 63) := by omega
        cases d.msb <;> simp [hge]
      · have ha1 : 2 ^ 63 ≤ a.toNat := of_decide_eq_true (ha_msb |> hma.symm.trans)
        have hb0 : ¬ (2 ^ 63 ≤ b.toNat) := of_decide_eq_false (hb_msb |> hmb.symm.trans)
        have hlt : a.toNat - 2 ^ 63 < b.toNat + 2 ^ 63 := by omega
        cases d.msb <;> simp [hlt]

theorem lt_spec (x y : Wire) (signed : Bool) (g : Net) :
    let p := (Gate.lt x y signed).run g
    PureSub g p.2 ∧ ∀ v : Nat → Word, p.2.circuit.Sat [] v →
      v p.1 = bit (if signed then (v x).slt (v y) else (v x).ult (v y)) := by
  unfold Gate.lt
  obtain ⟨hs1, hv1⟩ := sub_spec x y g
  rcases hm1 : (Gate.sub x y).run g with ⟨d, g1⟩
  rw [hm1] at hs1 hv1
  simp only [run_bind, hm1]
  obtain ⟨hs2, hv2⟩ := bx_spec x y g1
  rcases hm2 : (Gate.bx x y).run g1 with ⟨xy, g2⟩
  rw [hm2] at hs2 hv2
  simp only [hm2]
  let z := if signed then x else y
  obtain ⟨hs3, hv3⟩ := bx_spec d z g2
  rcases hm3 : (Gate.bx d z).run g2 with ⟨dz, g3⟩
  rw [hm3] at hs3 hv3
  simp only [hm3]
  obtain ⟨hs4, hv4⟩ := band_spec xy dz g3
  rcases hm4 : (Gate.band xy dz).run g3 with ⟨m, g4⟩
  rw [hm4] at hs4 hv4
  simp only [hm4]
  obtain ⟨hs5, hv5⟩ := bx_spec d m g4
  rcases hm5 : (Gate.bx d m).run g4 with ⟨dm, g5⟩
  rw [hm5] at hs5 hv5
  simp only [hm5]
  obtain ⟨hs6, _, _, hv6⟩ := right_spec dm 63 (by decide) g5
  refine ⟨hs1.trans (hs2.trans (hs3.trans (hs4.trans (hs5.trans hs6)))), fun v hsat => ?_⟩
  have h5 := hs6.sat hsat
  have h4 := hs5.sat h5
  have h3 := hs4.sat h4
  have h2 := hs3.sat h3
  have h1 := hs2.sat h2
  rw [hv6 v hsat, hv5 v h5, hv4 v h4, hv2 v h2, hv3 v h3, hv1 v h1]
  have hz : v z = if signed then v x else v y := by cases signed <;> rfl
  rw [hz]
  exact lt_gadget_eq (v x) (v y) signed

private theorem neg_bit (c : Bool) : -(bit c) = if c then BitVec.allOnes 64 else 0#64 := by
  cases c <;> decide

theorem mux_spec (b x y : Wire) (g : Net) :
    let p := (Gate.mux b x y).run g
    PureSub g p.2 ∧ ∀ (v : Nat → Word) (c : Bool), p.2.circuit.Sat [] v →
      v Gate.zero = 0#64 → v b = bit c → v p.1 = if c then v x else v y := by
  unfold Gate.mux
  by_cases hxy : x == y
  · have heq : x = y := beq_iff_eq.1 hxy
    subst heq
    simp only [beq_self_eq_true, ↓reduceIte, run_pure]
    exact ⟨PureSub.refl g, fun _ c _ _ _ => by cases c <;> rfl⟩
  · simp only [hxy, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hs1, hv1⟩ := neg_spec b g
    rcases hm1 : (Gate.neg b).run g with ⟨nb, g1⟩
    rw [hm1] at hs1 hv1
    simp only [run_bind, hm1]
    obtain ⟨hs2, hv2⟩ := bx_spec x y g1
    rcases hm2 : (Gate.bx x y).run g1 with ⟨xy, g2⟩
    rw [hm2] at hs2 hv2
    simp only [hm2]
    obtain ⟨hs3, hv3⟩ := band_spec nb xy g2
    rcases hm3 : (Gate.band nb xy).run g2 with ⟨a, g3⟩
    rw [hm3] at hs3 hv3
    simp only [hm3]
    obtain ⟨hs4, hv4⟩ := bx_spec y a g3
    refine ⟨hs1.trans (hs2.trans (hs3.trans hs4)), fun v c hsat hz hb => ?_⟩
    have h3 := hs4.sat hsat
    have h2 := hs3.sat h3
    have h1 := hs2.sat h2
    rw [hv4 v hsat, hv3 v h3, hv1 v h1 hz, hv2 v h2, hb, neg_bit]
    cases c
    · simp
    · simp only [↓reduceIte, BitVec.allOnes_and]
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [BitVec.getLsbD_xor]
      cases (v x).getLsbD i <;> cases (v y).getLsbD i <;> rfl

theorem gated_spec (b x : Wire) (g : Net) :
    let p := (Gate.gated b x).run g
    PureSub g p.2 ∧ ∀ (v : Nat → Word) (c : Bool), p.2.circuit.Sat [] v →
      v Gate.zero = 0#64 → v b = bit c → v p.1 = if c then v x else 0#64 := by
  unfold Gate.gated
  obtain ⟨hs1, hv1⟩ := neg_spec b g
  rcases hm1 : (Gate.neg b).run g with ⟨nb, g1⟩
  rw [hm1] at hs1 hv1
  simp only [run_bind, hm1]
  obtain ⟨hs2, hv2⟩ := band_spec nb x g1
  refine ⟨hs1.trans hs2, fun v c hsat hz hb => ?_⟩
  rw [hv2 v hsat, hv1 v (hs2.sat hsat) hz, hb, neg_bit]
  cases c <;> simp [BitVec.allOnes_and]

theorem sext_spec (x : Wire) (n : Nat) (hn0 : 0 < n) (hn64 : n ≤ 64) (g : Net) :
    let p := (Gate.sext x n).run g
    PureSub g p.2 ∧ ∀ v : Nat → Word, p.2.circuit.Sat [] v →
      v p.1 = ((v x).setWidth n).signExtend 64 := by
  unfold Gate.sext
  by_cases h64 : n == 64
  · have hn : n = 64 := beq_iff_eq.1 h64
    subst hn
    simp only [beq_self_eq_true, ↓reduceIte, run_pure]
    exact ⟨PureSub.refl g, fun _ _ => by simp⟩
  · have hlt : n < 64 := by have := beq_eq_false_iff_ne.1 (Bool.eq_false_of_ne_true h64); omega
    simp only [h64, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hs1, _, _, hv1⟩ := left_spec x (64 - n) (by omega) g
    rcases hm1 : (Gate.left x (64 - n)).run g with ⟨lx, g1⟩
    rw [hm1] at hs1 hv1
    simp only [run_bind, hm1]
    obtain ⟨hs2, _, _, hv2⟩ := arith_spec lx (64 - n) (by omega) g1
    refine ⟨hs1.trans hs2, fun v hsat => ?_⟩
    rw [hv2 v hsat, hv1 v (hs2.sat hsat)]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last,
        BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    simp only [hi, decide_true, Bool.true_and, show ¬ 64 ≤ i by omega, decide_false, Bool.not_false,
      show 63 < 64 by decide, show ¬ 63 < 64 - n by omega,
      show 63 - (64 - n) = n - 1 by omega, show n - 1 < n by omega]
    by_cases hin : i < n
    · have h1 : 64 - n + i < 64 := by omega
      have h2 : ¬ (64 - n + i < 64 - n) := by omega
      have h3 : 64 - n + i - (64 - n) = i := by omega
      simp [hin, h1, h2, h3]
    · have h1 : ¬ (64 - n + i < 64) := by omega
      simp [hin, h1]

private theorem mask_zext_eq (w : Word) (k : Nat) (hk : k ≤ 64) (m : Word)
    (hm : m.toNat = 2 ^ k - 1) :
    w &&& m = (w.setWidth k).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth,
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) (Nat.pow_le_pow_right (by decide) hk))]

theorem mask32_eq (w : Word) : w &&& 0xffffffff = (lo32 w).setWidth 64 :=
  mask_zext_eq w 32 (by decide) 0xffffffff rfl

theorem ext_spec (op : LOp) (x : Wire) (g : Net) :
    let p := (Gate.ext op x).run g
    PureSub g p.2 ∧ ∀ v : Nat → Word, p.2.circuit.Sat [] v → v p.1 = op.ext (v x) := by
  cases op with
  | ld => exact ⟨PureSub.refl g, fun _ _ => rfl⟩
  | lbu =>
    unfold Gate.ext
    obtain ⟨hs, hv⟩ := mask_spec x 255 g
    exact ⟨hs, fun v hsat => (hv v hsat).trans (mask_zext_eq (v x) 8 (by decide) 255 rfl)⟩
  | lhu =>
    unfold Gate.ext
    obtain ⟨hs, hv⟩ := mask_spec x 65535 g
    exact ⟨hs, fun v hsat => (hv v hsat).trans (mask_zext_eq (v x) 16 (by decide) 65535 rfl)⟩
  | lwu =>
    unfold Gate.ext
    obtain ⟨hs, hv⟩ := mask_spec x 0xffffffff g
    exact ⟨hs, fun v hsat => (hv v hsat).trans (mask32_eq (v x))⟩
  | lb => exact sext_spec x 8 (by decide) (by decide) g
  | lh => exact sext_spec x 16 (by decide) (by decide) g
  | lw => exact sext_spec x 32 (by decide) (by decide) g

theorem shift_spec (op : SOp) (x : Wire) (n : Nat) (hn : n < 64) (g : Net) :
    let p := (Gate.shift op x n).run g
    PureSub g p.2 ∧ ∀ v : Nat → Word, p.2.circuit.Sat [] v → v p.1 = Arx.shV op (v x) n := by
  cases op with
  | slli => obtain ⟨hs, _, _, hv⟩ := left_spec x n hn g; exact ⟨hs, hv⟩
  | srli => obtain ⟨hs, _, _, hv⟩ := right_spec x n hn g; exact ⟨hs, hv⟩
  | srai => obtain ⟨hs, _, _, hv⟩ := arith_spec x n hn g; exact ⟨hs, hv⟩

private theorem mask1_shr_eq_bit (u : Word) (i : Nat) :
    (u >>> i) &&& 1 = bit (u.getLsbD i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (1 : Word).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_ushiftRight, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  by_cases h : (u.toNat / 2 ^ i) % 2 = 1
  · simp [h, bit]
  · have h0 : (u.toNat / 2 ^ i) % 2 = 0 := by omega
    simp [h0, bit]

private theorem barrel_loop_spec (op : SOp) (amt : Wire) (scale : Nat) :
    ∀ (ks : List Nat) (cur : Wire) (g : Net),
      (∀ i ∈ ks, i < 64 ∧ scale * 2 ^ i < 64) →
      let p := (forIn (m := Build) ks cur (fun i acc => do
        let b ← Gate.mask (← Gate.right amt i) 1
        let v1 ← Gate.mux b (← Gate.shift op acc (scale * 2 ^ i)) acc
        return ForInStep.yield v1)).run g
      PureSub g p.2 ∧ ∀ v : Nat → Word, p.2.circuit.Sat [] v → v Gate.zero = 0#64 →
        v p.1 = Arx.shV op (v cur) (scale * Arx.amtOf (v amt) ks)
  | [], cur, g, _ => ⟨PureSub.refl g, fun v _ _ => by simp [Arx.amtOf, Arx.shV_zero]⟩
  | i :: ks, cur, g, hks => by
    simp only [List.forIn_cons]
    obtain ⟨hi64, hsc64⟩ := hks i List.mem_cons_self
    obtain ⟨hs1, _, _, hv1⟩ := right_spec amt i hi64 g
    rcases hm1 : (Gate.right amt i).run g with ⟨r1, g1⟩
    rw [hm1] at hs1 hv1
    simp only [run_bind, hm1]
    obtain ⟨hs2, hv2⟩ := mask_spec r1 1 g1
    rcases hm2 : (Gate.mask r1 1).run g1 with ⟨b, g2⟩
    rw [hm2] at hs2 hv2
    simp only [hm2]
    obtain ⟨hs3, hv3⟩ := shift_spec op cur (scale * 2 ^ i) hsc64 g2
    rcases hm3 : (Gate.shift op cur (scale * 2 ^ i)).run g2 with ⟨s1, g3⟩
    rw [hm3] at hs3 hv3
    simp only [hm3]
    obtain ⟨hs4, hv4⟩ := mux_spec b s1 cur g3
    rcases hm4 : (Gate.mux b s1 cur).run g3 with ⟨next, g4⟩
    rw [hm4] at hs4 hv4
    simp only [hm4, run_pure]
    obtain ⟨hs5, hv5⟩ := barrel_loop_spec op amt scale ks next g4
      (fun j hj => hks j (List.mem_cons_of_mem _ hj))
    refine ⟨hs1.trans (hs2.trans (hs3.trans (hs4.trans hs5))), fun v hsat hz => ?_⟩
    have h4 := hs5.sat hsat
    have h3 := hs4.sat h4
    have h2 := hs3.sat h3
    have h1 := hs2.sat h2
    have hb : v b = bit ((v amt).getLsbD i) := by
      rw [hv2 v h2, hv1 v h1, mask1_shr_eq_bit]
    rw [hv5 v hsat hz, hv4 v ((v amt).getLsbD i) h4 hz hb, hv3 v h3]
    simp only [Arx.amtOf, Nat.mul_add]
    cases (v amt).getLsbD i
    · simp
    · simp [Arx.shV_add]

theorem barrel6_spec (op : SOp) (x amt : Wire) (g : Net) :
    let p := (Gate.barrel op x amt 6 1).run g
    PureSub g p.2 ∧ ∀ v : Nat → Word, p.2.circuit.Sat [] v → v Gate.zero = 0#64 →
      v p.1 = Arx.shV op (v x) ((v amt).extractLsb' 0 6).toNat := by
  have heq : (Gate.barrel op x amt 6 1).run g =
      (forIn (m := Build) [0, 1, 2, 3, 4, 5] x (fun i acc => do
        let b ← Gate.mask (← Gate.right amt i) 1
        let v1 ← Gate.mux b (← Gate.shift op acc (1 * 2 ^ i)) acc
        return ForInStep.yield v1)).run g := by
    unfold Gate.barrel
    dsimp only
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simp [List.range']
  rw [heq]
  obtain ⟨hs, hv⟩ := barrel_loop_spec op amt 1 [0, 1, 2, 3, 4, 5] x g (by decide)
  exact ⟨hs, fun v hsat hz => by rw [hv v hsat hz, Nat.one_mul, Arx.amtOf6]⟩

theorem barrel5_spec (op : SOp) (x amt : Wire) (g : Net) :
    let p := (Gate.barrel op x amt 5 1).run g
    PureSub g p.2 ∧ ∀ v : Nat → Word, p.2.circuit.Sat [] v → v Gate.zero = 0#64 →
      v p.1 = Arx.shV op (v x) ((v amt).extractLsb' 0 5).toNat := by
  have heq : (Gate.barrel op x amt 5 1).run g =
      (forIn (m := Build) [0, 1, 2, 3, 4] x (fun i acc => do
        let b ← Gate.mask (← Gate.right amt i) 1
        let v1 ← Gate.mux b (← Gate.shift op acc (1 * 2 ^ i)) acc
        return ForInStep.yield v1)).run g := by
    unfold Gate.barrel
    dsimp only
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simp [List.range']
  rw [heq]
  obtain ⟨hs, hv⟩ := barrel_loop_spec op amt 1 [0, 1, 2, 3, 4] x g (by decide)
  exact ⟨hs, fun v hsat hz => by rw [hv v hsat hz, Nat.one_mul, Arx.amtOf5]⟩

private theorem amtOf3 (a : Word) : Arx.amtOf a [0, 1, 2] = (a.extractLsb' 0 3).toNat := by
  have h : ∀ u : BitVec 3,
      ([0, 1, 2].foldr (fun k s => (if u.getLsbD k then 2 ^ k else 0) + s) 0) = u.toNat := by decide
  rw [← h]
  simp [Arx.amtOf, BitVec.getLsbD_extractLsb']

theorem barrel3x8_spec (op : SOp) (x amt : Wire) (g : Net) :
    let p := (Gate.barrel op x amt 3 8).run g
    PureSub g p.2 ∧ ∀ v : Nat → Word, p.2.circuit.Sat [] v → v Gate.zero = 0#64 →
      v p.1 = Arx.shV op (v x) (8 * ((v amt).extractLsb' 0 3).toNat) := by
  have heq : (Gate.barrel op x amt 3 8).run g =
      (forIn (m := Build) [0, 1, 2] x (fun i acc => do
        let b ← Gate.mask (← Gate.right amt i) 1
        let v1 ← Gate.mux b (← Gate.shift op acc (8 * 2 ^ i)) acc
        return ForInStep.yield v1)).run g := by
    unfold Gate.barrel
    dsimp only
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simp [List.range']
  rw [heq]
  obtain ⟨hs, hv⟩ := barrel_loop_spec op amt 8 [0, 1, 2] x g (by decide)
  exact ⟨hs, fun v hsat hz => by rw [hv v hsat hz, amtOf3]⟩

theorem mul_spec (x y : Wire) (g : Net) :
    let p := (Gate.mul x y).run g
    PureSub g p.2 ∧ ∀ v : Nat → Word, p.2.circuit.Sat [] v →
      v p.1.1 = v x * v y ∧
      v p.1.2 = Dsig.Compiler.Arx.mulHigh (v x) (v y) ∧
      (v x).toNat * (v y).toNat = (v p.1.1).toNat + 2 ^ 64 * (v p.1.2).toNat := by
  unfold Gate.mul
  obtain ⟨hs1, _, _⟩ := fresh_sub (fun f => f.atW x * f.atW y) g
  rcases hm1 : (Gate.fresh (fun f => f.atW x * f.atW y)).run g with ⟨lo, g1⟩
  rw [hm1] at hs1
  simp only [run_bind, hm1]
  obtain ⟨hs2, _, _⟩ := fresh_sub (fun f => MOp.mulhu.eval (f.atW x) (f.atW y)) g1
  rcases hm2 : (Gate.fresh (fun f => MOp.mulhu.eval (f.atW x) (f.atW y))).run g1 with ⟨hi, g2⟩
  rw [hm2] at hs2
  simp only [hm2, run_modify, run_pure]
  let r : SlabMul64Row := ⟨.word x, .word y, .word lo, .word hi⟩
  have hs3 : PureSub g2 {g2 with muls := g2.muls.push r} :=
    ⟨fun _ h => h, fun _ h => by rw [Array.toList_push]; exact List.mem_append_left _ h, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hs1.trans (hs2.trans hs3), fun v hsat => ?_⟩
  rw [Net.sat_iff] at hsat
  have hmul := hsat.2 r (by rw [Array.toList_push]; exact List.mem_append_right _ (List.mem_singleton.2 rfl))
  dsimp only [r, SlabMul64Row.Sat] at hmul
  rw [eval_word, eval_word, eval_word, eval_word] at hmul
  have hlo_lt := (v lo).isLt
  have hhi_lt := (v hi).isLt
  have hlo : v lo = v x * v y := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, hmul]
    omega
  have hhi : v hi = Dsig.Compiler.Arx.mulHigh (v x) (v y) := by
    apply BitVec.eq_of_toNat_eq
    simp only [Dsig.Compiler.Arx.mulHigh, BitVec.toNat_ofNat]
    rw [hmul]
    omega
  exact ⟨hlo, hhi, hmul⟩

private def dividePrep (x y signed narrow : Wire) :
    Build (Wire × Wire × Wire × Wire × Wire × Wire) := do
  let a ← Gate.mux narrow (← Gate.mask x 0xffffffff) x
  let b ← Gate.mux narrow (← Gate.mask y 0xffffffff) y
  let sx ← Gate.band signed (← Gate.right (← Gate.mux narrow (← Gate.sext a 32) a) 63)
  let sy ← Gate.band signed (← Gate.right (← Gate.mux narrow (← Gate.sext b 32) b) 63)
  let u ← Gate.mux sx (← Gate.neg (← Gate.mux narrow (← Gate.sext a 32) a)) a
  let v ← Gate.mux sy (← Gate.neg (← Gate.mux narrow (← Gate.sext b 32) b)) b
  return (a, b, sx, sy, u, v)

private def divideCore (sx sy u vw narrow rem : Wire) : Build Wire := do
  let q ← Gate.fresh fun f => BitVec.ofNat 64 ((f.atW u).toNat / (f.atW vw).toNat)
  let r ← Gate.fresh fun f => BitVec.ofNat 64 ((f.atW u).toNat % (f.atW vw).toNat)
  let (lo, hi) ← Gate.mul vw q
  Gate.same hi Gate.zero
  Gate.same (← Gate.add lo r true) u
  let ok ← Gate.nz vw
  Gate.same (← Gate.lt r vw) ok
  Gate.same (← Gate.gated (← Gate.inv ok) q) Gate.zero
  let quot ← Gate.mux ok (← Gate.mux (← Gate.bx sx sy) (← Gate.neg q) q) Gate.ones
  let result ← Gate.mux rem (← Gate.mux sx (← Gate.neg r) r) quot
  Gate.mux narrow (← Gate.sext result 32) result

private theorem dividePrep_spec (x y signed narrow : Wire) (g : Net) :
    let p := (dividePrep x y signed narrow).run g
    PureSub g p.2 ∧ ∀ (v : Nat → Word) (sB nB : Bool),
      p.2.circuit.Sat [] v → WireEnv v →
      v signed = bit sB → v narrow = bit nB →
      let (a, b, sx, sy, u, vw) := p.1
      let effA : Word := if nB then sext32 (lo32 (v x)) else v x
      let effB : Word := if nB then sext32 (lo32 (v y)) else v y
      v a = (if nB then (lo32 (v x)).setWidth 64 else v x) ∧
      v b = (if nB then (lo32 (v y)).setWidth 64 else v y) ∧
      v sx = bit (sB && effA.msb) ∧
      v sy = bit (sB && effB.msb) ∧
      v u = (if sB then Arx.absV effA else v a) ∧
      v vw = (if sB then Arx.absV effB else v b) := by
  unfold dividePrep
  obtain ⟨hs1, hv1⟩ := mask_spec x 0xffffffff g
  rw [run_bind]; rcases h1 : (Gate.mask x 0xffffffff).run g with ⟨mx, g1⟩; rw [h1] at hs1 hv1; dsimp only
  obtain ⟨hs2, hv2⟩ := mux_spec narrow mx x g1
  rw [run_bind]; rcases h2 : (Gate.mux narrow mx x).run g1 with ⟨a, g2⟩; rw [h2] at hs2 hv2; dsimp only
  obtain ⟨hs3, hv3⟩ := mask_spec y 0xffffffff g2
  rw [run_bind]; rcases h3 : (Gate.mask y 0xffffffff).run g2 with ⟨my, g3⟩; rw [h3] at hs3 hv3; dsimp only
  obtain ⟨hs4, hv4⟩ := mux_spec narrow my y g3
  rw [run_bind]; rcases h4 : (Gate.mux narrow my y).run g3 with ⟨b, g4⟩; rw [h4] at hs4 hv4; dsimp only
  obtain ⟨hs5, hv5⟩ := sext_spec a 32 (by decide) (by decide) g4
  rw [run_bind]; rcases h5 : (Gate.sext a 32).run g4 with ⟨sa1, g5⟩; rw [h5] at hs5 hv5; dsimp only
  obtain ⟨hs6, hv6⟩ := mux_spec narrow sa1 a g5
  rw [run_bind]; rcases h6 : (Gate.mux narrow sa1 a).run g5 with ⟨ma1, g6⟩; rw [h6] at hs6 hv6; dsimp only
  obtain ⟨hs7, _, _, hv7⟩ := right_spec ma1 63 (by decide) g6
  rw [run_bind]; rcases h7 : (Gate.right ma1 63).run g6 with ⟨ra, g7⟩; rw [h7] at hs7 hv7; dsimp only
  obtain ⟨hs8, hv8⟩ := band_spec signed ra g7
  rw [run_bind]; rcases h8 : (Gate.band signed ra).run g7 with ⟨sx, g8⟩; rw [h8] at hs8 hv8; dsimp only
  obtain ⟨hs9, hv9⟩ := sext_spec b 32 (by decide) (by decide) g8
  rw [run_bind]; rcases h9 : (Gate.sext b 32).run g8 with ⟨sb1, g9⟩; rw [h9] at hs9 hv9; dsimp only
  obtain ⟨hs10, hv10⟩ := mux_spec narrow sb1 b g9
  rw [run_bind]; rcases h10 : (Gate.mux narrow sb1 b).run g9 with ⟨mb1, g10⟩; rw [h10] at hs10 hv10; dsimp only
  obtain ⟨hs11, _, _, hv11⟩ := right_spec mb1 63 (by decide) g10
  rw [run_bind]; rcases h11 : (Gate.right mb1 63).run g10 with ⟨rb, g11⟩; rw [h11] at hs11 hv11; dsimp only
  obtain ⟨hs12, hv12⟩ := band_spec signed rb g11
  rw [run_bind]; rcases h12 : (Gate.band signed rb).run g11 with ⟨sy, g12⟩; rw [h12] at hs12 hv12; dsimp only
  obtain ⟨hs13, hv13⟩ := sext_spec a 32 (by decide) (by decide) g12
  rw [run_bind]; rcases h13 : (Gate.sext a 32).run g12 with ⟨sa2, g13⟩; rw [h13] at hs13 hv13; dsimp only
  obtain ⟨hs14, hv14⟩ := mux_spec narrow sa2 a g13
  rw [run_bind]; rcases h14 : (Gate.mux narrow sa2 a).run g13 with ⟨ma2, g14⟩; rw [h14] at hs14 hv14; dsimp only
  obtain ⟨hs15, hv15⟩ := neg_spec ma2 g14
  rw [run_bind]; rcases h15 : (Gate.neg ma2).run g14 with ⟨na, g15⟩; rw [h15] at hs15 hv15; dsimp only
  obtain ⟨hs16, hv16⟩ := mux_spec sx na a g15
  rw [run_bind]; rcases h16 : (Gate.mux sx na a).run g15 with ⟨u, g16⟩; rw [h16] at hs16 hv16; dsimp only
  obtain ⟨hs17, hv17⟩ := sext_spec b 32 (by decide) (by decide) g16
  rw [run_bind]; rcases h17 : (Gate.sext b 32).run g16 with ⟨sb2, g17⟩; rw [h17] at hs17 hv17; dsimp only
  obtain ⟨hs18, hv18⟩ := mux_spec narrow sb2 b g17
  rw [run_bind]; rcases h18 : (Gate.mux narrow sb2 b).run g17 with ⟨mb2, g18⟩; rw [h18] at hs18 hv18; dsimp only
  obtain ⟨hs19, hv19⟩ := neg_spec mb2 g18
  rw [run_bind]; rcases h19 : (Gate.neg mb2).run g18 with ⟨nb, g19⟩; rw [h19] at hs19 hv19; dsimp only
  obtain ⟨hs20, hv20⟩ := mux_spec sy nb b g19
  rw [run_bind]; rcases h20 : (Gate.mux sy nb b).run g19 with ⟨vw, g20⟩; rw [h20] at hs20 hv20; simp only [run_pure]
  have hsubAll : PureSub g g20 :=
    hs1.trans <| hs2.trans <| hs3.trans <| hs4.trans <| hs5.trans <| hs6.trans <| hs7.trans <|
    hs8.trans <| hs9.trans <| hs10.trans <| hs11.trans <| hs12.trans <| hs13.trans <| hs14.trans <|
    hs15.trans <| hs16.trans <| hs17.trans <| hs18.trans <| hs19.trans hs20
  refine ⟨hsubAll, fun v sB nB hsat henv hsigned hnarrow => ?_⟩
  have s19 := hs20.sat hsat; have s18 := hs19.sat s19; have s17 := hs18.sat s18; have s16 := hs17.sat s17
  have s15 := hs16.sat s16;  have s14 := hs15.sat s15; have s13 := hs14.sat s14; have s12 := hs13.sat s13
  have s11 := hs12.sat s12;  have s10 := hs11.sat s11; have s9  := hs10.sat s10; have s8  := hs9.sat s9
  have s7  := hs8.sat s8;    have s6  := hs7.sat s7;   have s5  := hs6.sat s6;   have s4  := hs5.sat s5
  have s3  := hs4.sat s4;    have s2  := hs3.sat s3;   have s1  := hs2.sat s2
  have hva : v a = if nB then (lo32 (v x)).setWidth 64 else v x := by
    rw [hv2 v nB s2 henv.zero_eq hnarrow, hv1 v s1, mask32_eq]
  have hvb : v b = if nB then (lo32 (v y)).setWidth 64 else v y := by
    rw [hv4 v nB s4 henv.zero_eq hnarrow, hv3 v s3, mask32_eq]
  let effA : Word := if nB then sext32 (lo32 (v x)) else v x
  let effB : Word := if nB then sext32 (lo32 (v y)) else v y
  have hsext_zext : ∀ w : BitVec 32, ((w.setWidth 64).setWidth 32).signExtend 64 = sext32 w := by
    intro w; congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_setWidth, hi]
  have hv_ma1_eq : v ma1 = effA := by
    rw [hv6 v nB s6 henv.zero_eq hnarrow, hv5 v s5, hva]; cases nB <;> simp [effA, hsext_zext]
  have hv_ma2_eq : v ma2 = effA := by
    rw [hv14 v nB s14 henv.zero_eq hnarrow, hv13 v s13, hva]; cases nB <;> simp [effA, hsext_zext]
  have hv_mb1_eq : v mb1 = effB := by
    rw [hv10 v nB s10 henv.zero_eq hnarrow, hv9 v s9, hvb]; cases nB <;> simp [effB, hsext_zext]
  have hv_mb2_eq : v mb2 = effB := by
    rw [hv18 v nB s18 henv.zero_eq hnarrow, hv17 v s17, hvb]; cases nB <;> simp [effB, hsext_zext]
  have bit_and_bit : ∀ b1 b2 : Bool, bit b1 &&& bit b2 = bit (b1 && b2) := by
    intro b1 b2; cases b1 <;> cases b2 <;> rfl
  have hvsx : v sx = bit (sB && effA.msb) := by
    rw [hv8 v s8, hsigned, hv7 v s7, hv_ma1_eq, shr63_eq_bit_msb, bit_and_bit]
  have hvsy : v sy = bit (sB && effB.msb) := by
    rw [hv12 v s12, hsigned, hv11 v s11, hv_mb1_eq, shr63_eq_bit_msb, bit_and_bit]
  have hzext_sext : ∀ w : BitVec 32, (sext32 w).msb = false → w.setWidth 64 = sext32 w := by
    intro w hmsb
    have hw : w.msb = false := by simpa [sext32, BitVec.msb_signExtend] using hmsb
    ext i hi
    by_cases h : i < 32 <;> simp [sext32, BitVec.getElem_signExtend, BitVec.getElem_setWidth, hw, h]
    exact BitVec.getLsbD_of_ge _ _ (by omega)
  have hvu : v u = if sB then Arx.absV effA else v a := by
    rw [hv16 v (sB && effA.msb) s16 henv.zero_eq hvsx, hv15 v s15 henv.zero_eq, hv_ma2_eq, Arx.absV_eq]
    cases sB
    · simp
    · cases hmsb : effA.msb
      · simp only [Bool.true_and, ↓reduceIte]
        cases nB <;> simp [effA, hva] at hmsb ⊢
        exact hzext_sext _ hmsb
      · simp
  have hvvw : v vw = if sB then Arx.absV effB else v b := by
    rw [hv20 v (sB && effB.msb) hsat henv.zero_eq hvsy, hv19 v s19 henv.zero_eq, hv_mb2_eq, Arx.absV_eq]
    cases sB
    · simp
    · cases hmsb : effB.msb
      · simp only [Bool.true_and, ↓reduceIte]
        cases nB <;> simp [effB, hvb] at hmsb ⊢
        exact hzext_sext _ hmsb
      · simp
  exact ⟨hva, hvb, hvsx, hvsy, hvu, hvvw⟩

private theorem divideCore_spec (sx sy u vw narrow rem : Wire) (g20 : Net) :
    let p := (divideCore sx sy u vw narrow rem).run g20
    PureSub g20 p.2 ∧ ∀ (v : Nat → Word) (sxB syB nB rB : Bool),
      p.2.circuit.Sat [] v → WireEnv v →
      v sx = bit sxB → v sy = bit syB → v narrow = bit nB → v rem = bit rB →
      let quotVal := if (v vw != 0#64) then (if (sxB ^^ syB) then -(divU (v u) (v vw)) else divU (v u) (v vw)) else BitVec.allOnes 64
      let remVal  := if sxB then -(remU (v u) (v vw)) else remU (v u) (v vw)
      let rawRes  := if rB then remVal else quotVal
      v p.1 = (if nB then sext32 (lo32 rawRes) else rawRes) := by
  unfold divideCore
  obtain ⟨hs_q, _, _⟩ := fresh_sub (fun f => BitVec.ofNat 64 ((f.atW u).toNat / (f.atW vw).toNat)) g20
  rw [run_bind]; rcases h21 : (Gate.fresh (fun f => BitVec.ofNat 64 ((f.atW u).toNat / (f.atW vw).toNat))).run g20 with ⟨q, g21⟩; rw [h21] at hs_q; dsimp only
  obtain ⟨hs_r, _, _⟩ := fresh_sub (fun f => BitVec.ofNat 64 ((f.atW u).toNat % (f.atW vw).toNat)) g21
  rw [run_bind]; rcases h22 : (Gate.fresh (fun f => BitVec.ofNat 64 ((f.atW u).toNat % (f.atW vw).toNat))).run g21 with ⟨rw_w, g22⟩; rw [h22] at hs_r; dsimp only
  obtain ⟨hs_mul, hv_mul⟩ := mul_spec vw q g22
  rw [run_bind]; rcases h23 : (Gate.mul vw q).run g22 with ⟨⟨lo, hi⟩, g23⟩; rw [h23] at hs_mul hv_mul; dsimp only
  obtain ⟨hs_hi0, hv_hi0⟩ := same_spec hi Gate.zero g23
  rw [run_bind]; rcases h24 : (Gate.same hi Gate.zero).run g23 with ⟨_, g24⟩; rw [h24] at hs_hi0 hv_hi0; dsimp only
  obtain ⟨hs_add, hv_add⟩ := add_checked_spec lo rw_w g24
  rw [run_bind]; rcases h25 : (Gate.add lo rw_w true).run g24 with ⟨sumW, g25⟩; rw [h25] at hs_add hv_add; dsimp only
  obtain ⟨hs_su, hv_su⟩ := same_spec sumW u g25
  rw [run_bind]; rcases h26 : (Gate.same sumW u).run g25 with ⟨_, g26⟩; rw [h26] at hs_su hv_su; dsimp only
  obtain ⟨hs_ok, hv_ok⟩ := nz_spec vw g26
  rw [run_bind]; rcases h27 : (Gate.nz vw).run g26 with ⟨ok, g27⟩; rw [h27] at hs_ok hv_ok; dsimp only
  obtain ⟨hs_lt, hv_lt⟩ := lt_spec rw_w vw false g27
  rw [run_bind]; rcases h28 : (Gate.lt rw_w vw false).run g27 with ⟨ltw, g28⟩; rw [h28] at hs_lt hv_lt; dsimp only
  obtain ⟨hs_ltok, hv_ltok⟩ := same_spec ltw ok g28
  rw [run_bind]; rcases h29 : (Gate.same ltw ok).run g28 with ⟨_, g29⟩; rw [h29] at hs_ltok hv_ltok; dsimp only
  obtain ⟨hs_iok, hv_iok⟩ := inv_spec ok g29
  rw [run_bind]; rcases h30 : (Gate.inv ok).run g29 with ⟨iok, g30⟩; rw [h30] at hs_iok hv_iok; dsimp only
  obtain ⟨hs_gq, hv_gq⟩ := gated_spec iok q g30
  rw [run_bind]; rcases h31 : (Gate.gated iok q).run g30 with ⟨gqw, g31⟩; rw [h31] at hs_gq hv_gq; dsimp only
  obtain ⟨hs_qz, hv_qz⟩ := same_spec gqw Gate.zero g31
  rw [run_bind]; rcases h32 : (Gate.same gqw Gate.zero).run g31 with ⟨_, g32⟩; rw [h32] at hs_qz hv_qz; dsimp only
  obtain ⟨hs_sxy, hv_sxy⟩ := bx_spec sx sy g32
  rw [run_bind]; rcases h33 : (Gate.bx sx sy).run g32 with ⟨sxy, g33⟩; rw [h33] at hs_sxy hv_sxy; dsimp only
  obtain ⟨hs_nq, hv_nq⟩ := neg_spec q g33
  rw [run_bind]; rcases h34 : (Gate.neg q).run g33 with ⟨nq, g34⟩; rw [h34] at hs_nq hv_nq; dsimp only
  obtain ⟨hs_sq, hv_sq⟩ := mux_spec sxy nq q g34
  rw [run_bind]; rcases h35 : (Gate.mux sxy nq q).run g34 with ⟨sq, g35⟩; rw [h35] at hs_sq hv_sq; dsimp only
  obtain ⟨hs_quot, hv_quot⟩ := mux_spec ok sq Gate.ones g35
  rw [run_bind]; rcases h36 : (Gate.mux ok sq Gate.ones).run g35 with ⟨quot, g36⟩; rw [h36] at hs_quot hv_quot; dsimp only
  obtain ⟨hs_nr, hv_nr⟩ := neg_spec rw_w g36
  rw [run_bind]; rcases h37 : (Gate.neg rw_w).run g36 with ⟨nr, g37⟩; rw [h37] at hs_nr hv_nr; dsimp only
  obtain ⟨hs_sr, hv_sr⟩ := mux_spec sx nr rw_w g37
  rw [run_bind]; rcases h38 : (Gate.mux sx nr rw_w).run g37 with ⟨sr, g38⟩; rw [h38] at hs_sr hv_sr; dsimp only
  obtain ⟨hs_res, hv_res⟩ := mux_spec rem sr quot g38
  rw [run_bind]; rcases h39 : (Gate.mux rem sr quot).run g38 with ⟨res, g39⟩; rw [h39] at hs_res hv_res; dsimp only
  obtain ⟨hs_sres, hv_sres⟩ := sext_spec res 32 (by decide) (by decide) g39
  rw [run_bind]; rcases h40 : (Gate.sext res 32).run g39 with ⟨sres, g40⟩; rw [h40] at hs_sres hv_sres; dsimp only
  obtain ⟨hs_fin, hv_fin⟩ := mux_spec narrow sres res g40
  have hsubAll : PureSub g20 ((Gate.mux narrow sres res).run g40).2 :=
    hs_q.trans <| hs_r.trans <| hs_mul.trans <| hs_hi0.trans <| hs_add.trans <| hs_su.trans <|
    hs_ok.trans <| hs_lt.trans <| hs_ltok.trans <| hs_iok.trans <| hs_gq.trans <| hs_qz.trans <|
    hs_sxy.trans <| hs_nq.trans <| hs_sq.trans <| hs_quot.trans <| hs_nr.trans <| hs_sr.trans <|
    hs_res.trans <| hs_sres.trans hs_fin
  refine ⟨hsubAll, fun v sxB syB nB rB hsat henv hvsx hvsy hnarrow hrem => ?_⟩
  have s40 := hs_fin.sat hsat; have s39 := hs_sres.sat s40; have s38 := hs_res.sat s39
  have s37 := hs_sr.sat s38;   have s36 := hs_nr.sat s37;   have s35 := hs_quot.sat s36
  have s34 := hs_sq.sat s35;   have s33 := hs_nq.sat s34;   have s32 := hs_sxy.sat s33
  have s31 := hs_qz.sat s32;   have s30 := hs_gq.sat s31;   have s29 := hs_iok.sat s30
  have s28 := hs_ltok.sat s29; have s27 := hs_lt.sat s28;   have s26 := hs_ok.sat s27
  have s25 := hs_su.sat s26;   have s24 := hs_add.sat s25;  have s23 := hs_hi0.sat s24
  obtain ⟨hlo, hhi, _⟩ := hv_mul v s23
  have hhi_zero : Dsig.Compiler.Arx.mulHigh (v q) (v vw) = 0#64 := by
    rw [Arx.mulHigh_comm, ← hhi, hv_hi0 v s24, henv.zero_eq]
  obtain ⟨hsum_bv, hsum_nat⟩ := hv_add v s25
  rw [hv_su v s26] at hsum_bv hsum_nat
  have hlo_comm : v lo = v q * v vw := hlo.trans (BitVec.mul_comm _ _)
  have hult_false : (v u).ult (v q * v vw) = false := by
    rw [← hlo_comm, BitVec.ult_eq_decide]; exact decide_eq_false (by omega)
  have hrw_eq : v rw_w = v u - v q * v vw := by
    rw [← hlo_comm, hsum_bv, RvLift.Isa.Mem.add_sub_self]
  let okB : Bool := v vw != 0#64
  have hvok : v ok = bit okB := hv_ok v s27 henv.zero_eq
  have bit_inj : ∀ {b1 b2 : Bool}, bit b1 = bit b2 → b1 = b2 := by
    intro b1 b2 h; cases b1 <;> cases b2 <;> first | rfl | exact absurd h (by decide)
  have hlt_eq : (v u - v q * v vw).ult (v vw) = (0#64 : Word).ult (v vw) := by
    rw [← hrw_eq]
    have hlt_val := hv_lt v s28
    simp only [Bool.false_eq_true, ↓reduceIte] at hlt_val
    have h2 : bit ((v rw_w).ult (v vw)) = bit okB := hlt_val.symm.trans ((hv_ltok v s29).trans hvok)
    exact (bit_inj h2).trans (Arx.zero_ult (v vw)).symm
  obtain ⟨hq_div, hr_rem⟩ := Arx.udiv_unique hhi_zero hult_false hlt_eq
  have hvsxy : v sxy = bit (sxB ^^ syB) := by
    rw [hv_sxy v s33, hvsx, hvsy]; cases sxB <;> cases syB <;> rfl
  have hvquot : v quot = if okB then (if (sxB ^^ syB) then -(divU (v u) (v vw)) else divU (v u) (v vw)) else BitVec.allOnes 64 := by
    rw [hv_quot v okB s36 henv.zero_eq hvok, hv_sq v (sxB ^^ syB) s35 henv.zero_eq hvsxy,
        hv_nq v s34 henv.zero_eq, henv.ones_eq]
    by_cases hokT : okB = true
    · have hnz : v vw ≠ 0#64 := bne_iff_ne.1 hokT
      have hq_eq : v q = divU (v u) (v vw) := by simpa [Arx.zeroV, hnz] using hq_div
      simp [hokT, hq_eq]
    · simp [hokT]
  have hvsr : v sr = if sxB then -(remU (v u) (v vw)) else remU (v u) (v vw) := by
    rw [hv_sr v sxB s38 henv.zero_eq hvsx, hv_nr v s37 henv.zero_eq, hrw_eq, hr_rem]
  have hvres : v res = if rB then v sr else v quot := hv_res v rB s39 henv.zero_eq hrem
  rw [hv_fin v nB hsat henv.zero_eq hnarrow, hv_sres v s40, hvres, hvquot, hvsr]

theorem divide_spec (x y signed narrow rem : Wire) (g : Net) :
    let p := (Gate.divide x y signed narrow rem).run g
    PureSub g p.2 ∧ ∀ (v : Nat → Word) (sB nB rB : Bool),
      p.2.circuit.Sat [] v → WireEnv v →
      v signed = bit sB → v narrow = bit nB → v rem = bit rB →
      v p.1 = (match nB, sB, rB with
        | false, true,  false => MOp.div.eval (v x) (v y)
        | false, false, false => MOp.divu.eval (v x) (v y)
        | false, true,  true  => MOp.rem.eval (v x) (v y)
        | false, false, true  => MOp.remu.eval (v x) (v y)
        | true,  true,  false => MWOp.divw.eval (v x) (v y)
        | true,  false, false => MWOp.divuw.eval (v x) (v y)
        | true,  true,  true  => MWOp.remw.eval (v x) (v y)
        | true,  false, true  => MWOp.remuw.eval (v x) (v y)) := by
  have hsplit : Gate.divide x y signed narrow rem =
      ((dividePrep x y signed narrow) >>= fun (a, b, sx, sy, u, vw) =>
        divideCore sx sy u vw narrow rem) := by
    simp only [Gate.divide, dividePrep, divideCore, bind_assoc, pure_bind]
  rw [hsplit, run_bind]
  obtain ⟨hs1, hv1⟩ := dividePrep_spec x y signed narrow g
  rcases hp : (dividePrep x y signed narrow).run g with ⟨⟨a, b, sx, sy, u, vw⟩, g20⟩
  rw [hp] at hs1 hv1
  dsimp only at hs1 hv1 ⊢
  obtain ⟨hs2, hv2⟩ := divideCore_spec sx sy u vw narrow rem g20
  refine ⟨hs1.trans hs2, fun v sB nB rB hsat henv hsigned hnarrow hrem => ?_⟩
  obtain ⟨hva, hvb, hvsx, hvsy, hvu, hvvw⟩ := hv1 v sB nB (hs2.sat hsat) henv hsigned hnarrow
  let effA : Word := if nB then sext32 (lo32 (v x)) else v x
  let effB : Word := if nB then sext32 (lo32 (v y)) else v y
  rw [hv2 v (sB && effA.msb) (sB && effB.msb) nB rB hsat henv hvsx hvsy hnarrow hrem]
  have z : ∀ t : Word, Arx.negIf 0#64 t = t := Arx.negIf_zero
  have o : ∀ t : Word, Arx.negIf 18446744073709551615#64 t = -t := Arx.negIf_ones
  have hquot_signed : sB = true →
      (if (v vw != 0#64) then (if ((true && effA.msb) ^^ (true && effB.msb)) then -(divU (v u) (v vw)) else divU (v u) (v vw)) else BitVec.allOnes 64) =
        divS effA effB := by
    intro hsT; subst hsT; rw [Arx.divS_eq]
    by_cases hbz : effB = 0#64
    · have hvw0 : v vw = 0#64 := by rw [hvvw, ite_eq_left rfl]; exact Arx.absV_zero.2 hbz
      rw [hvw0, Arx.zeroV, ite_eq_left (show effB = 0 from hbz), Arx.orOnes]; rfl
    · have hvw_nz : v vw ≠ 0#64 := by rw [hvvw]; simp only [↓reduceIte]; exact fun h => hbz (Arx.absV_zero.1 h)
      have hokT : (v vw != 0#64) = true := bne_iff_ne.2 hvw_nz
      rw [ite_eq_left hokT, hvu, hvvw]
      rw [Arx.zeroV, ite_eq_right (show effB ≠ 0 from hbz), Arx.or0, Arx.signV_eq, Arx.signV_eq]
      cases effA.msb <;> cases effB.msb <;> simp [z, o] <;> rfl
  have hquot_unsigned : sB = false →
      (if (v vw != 0#64) then (if ((false && effA.msb) ^^ (false && effB.msb)) then -(divU (v u) (v vw)) else divU (v u) (v vw)) else BitVec.allOnes 64) =
        divU (v a) (v b) := by
    intro hsF; subst hsF
    by_cases hbz : v b = 0#64
    · have hvw0 : v vw = 0#64 := by simp [hvvw, hbz]
      simp [hvw0, divU, hbz]
    · have hvw_nz : v vw ≠ 0#64 := by simpa [hvvw] using hbz
      have hokT : (v vw != 0#64) = true := bne_iff_ne.2 hvw_nz
      rw [ite_eq_left hokT, hvu, hvvw]; simp
  have hsr_signed : sB = true →
      (if (true && effA.msb) then -(remU (v u) (v vw)) else remU (v u) (v vw)) = remS effA effB := by
    intro hsT; subst hsT; rw [Arx.remS_eq, hvu, hvvw, Arx.signV_eq]
    simp only [↓reduceIte, Bool.true_and]
    cases effA.msb <;> simp [z, o] <;> rfl
  have hsr_unsigned : sB = false →
      (if (false && effA.msb) then -(remU (v u) (v vw)) else remU (v u) (v vw)) = remU (v a) (v b) := by
    intro hsF; subst hsF; rw [hvu, hvvw]; simp
  cases nB <;> cases sB <;> cases rB
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hquot_unsigned rfl, hva, hvb]; rfl
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hsr_unsigned rfl, hva, hvb]; rfl
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hquot_signed rfl]; rfl
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hsr_signed rfl]; rfl
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hquot_unsigned rfl, hva, hvb]
    simp only [↓reduceIte, MWOp.eval]; rw [Arx.divuw_eq]
  · simp only [↓reduceIte]; rw [hsr_unsigned rfl, hva, hvb]
    simp only [↓reduceIte, MWOp.eval]; rw [Arx.remuw_eq]
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hquot_signed rfl]
    simp only [effA, effB, ↓reduceIte, MWOp.eval]; rw [Arx.divw_eq]
  · simp only [↓reduceIte]; rw [hsr_signed rfl]
    simp only [effA, effB, ↓reduceIte, MWOp.eval]; rw [Arx.remw_eq]

private theorem pinRegs_loop_spec (xs : Array Wire) :
    ∀ (rs : List Nat) (g : Net),
      let g₁ := (forIn (m := Build) rs PUnit.unit (fun r _ => do
        Gate.pin (40 + r) xs[r]!
        return ForInStep.yield PUnit.unit)).run g |>.2
      PureSub g g₁ ∧ ∀ v : Nat → Word, g₁.circuit.Sat [] v → ∀ r ∈ rs, v (40 + r) = v xs[r]!
  | [], g => ⟨PureSub.refl g, fun _ _ _ h => nomatch h⟩
  | r :: rs, g => by
    simp only [List.forIn_cons]
    obtain ⟨hs1, hv1⟩ := pin_spec (40 + r) xs[r]! g
    rcases hm1 : (Gate.pin (40 + r) xs[r]!).run g with ⟨_, g1⟩
    rw [hm1] at hs1 hv1
    simp only [run_bind, hm1, run_pure]
    obtain ⟨hs2, hv2⟩ := pinRegs_loop_spec xs rs g1
    refine ⟨hs1.trans hs2, fun v hsat k hk => ?_⟩
    rcases List.mem_cons.1 hk with rfl | hk
    · exact hv1 v (hs2.sat hsat)
    · exact hv2 v hsat k hk

theorem finish_spec (pc : Wire) (xs : Array Wire) (halt code io read write : Wire) (g : Net) :
    let g₁ := ((Gate.finish pc xs halt code io read write).run g).2
    PureSub g g₁ ∧ ∀ (v : Nat → Word) (hB rB wB : Bool),
      g₁.circuit.Sat [] v → WireEnv v →
      v halt = bit hB → v read = bit rB → v write = bit wB →
      v 39 = bit (!hB) ∧
      v 40 = v pc ∧
      (∀ r : Nat, 1 ≤ r → r < 32 → v (40 + r) = v xs[r]!) ∧
      (v 72).toNat = (v 33).toNat + 1 ∧
      v 73 = v g.clock ∧
      (v 74).toNat = (v 35).toNat + (if rB then 1 else 0) ∧
      (v 75).toNat = (v 36).toNat + (if wB then 1 else 0) ∧
      v 76 = v io ∧
      v 77 = v 38 ∧
      v 78 = bit hB ∧
      v 79 = v code ∧
      v 80 = bit hB := by
  unfold Gate.finish
  have hr31 : ([1:32] : Std.Legacy.Range).size = 31 := rfl
  rw [Std.Legacy.Range.forIn_eq_forIn_range', hr31]
  obtain ⟨hs1, _⟩ := boolean_spec halt g
  rcases h1 : (Gate.boolean halt).run g with ⟨_, g1⟩; rw [h1] at hs1; simp only [run_bind, h1]
  obtain ⟨hs2, _⟩ := band_spec Gate.en halt g1
  rcases h2 : (Gate.band Gate.en halt).run g1 with ⟨eh, g2⟩; rw [h2] at hs2; simp only [h2]
  obtain ⟨hs3, _⟩ := same_spec eh halt g2
  rcases h3 : (Gate.same eh halt).run g2 with ⟨_, g3⟩; rw [h3] at hs3; simp only [h3]
  obtain ⟨hs4, hv4⟩ := inv_spec halt g3
  rcases h4 : (Gate.inv halt).run g3 with ⟨ih, g4⟩; rw [h4] at hs4 hv4; simp only [h4]
  obtain ⟨hs5, hv5⟩ := pin_spec 39 ih g4
  rcases h5 : (Gate.pin 39 ih).run g4 with ⟨_, g5⟩; rw [h5] at hs5 hv5; simp only [h5]
  obtain ⟨hs6, hv6⟩ := pin_spec 40 pc g5
  rcases h6 : (Gate.pin 40 pc).run g5 with ⟨_, g6⟩; rw [h6] at hs6 hv6; simp only [h6]
  obtain ⟨hs7, hv7⟩ := pinRegs_loop_spec xs (List.range' 1 31) g6
  rcases h7 : (forIn (m := Build) (List.range' 1 31) PUnit.unit (fun r _ => do
    Gate.pin (40 + r) xs[r]!; return ForInStep.yield PUnit.unit)).run g6 with ⟨_, g7⟩
  rw [h7] at hs7 hv7
  change ((do
    let a33 ← Gate.add 33 Gate.en true
    Gate.pin 72 a33
    Gate.pin 73 (← get).clock
    let a35 ← Gate.add 35 read true
    Gate.pin 74 a35
    let a36 ← Gate.add 36 write true
    Gate.pin 75 a36
    Gate.pin 76 io; Gate.pin 77 38; Gate.pin 78 halt; Gate.pin 79 code; Gate.pin 80 halt).run g7).2 |> fun gFin => _
  obtain ⟨hs8, hv8⟩ := add_checked_spec 33 Gate.en g7
  rcases h8 : (Gate.add 33 Gate.en true).run g7 with ⟨a33, g8⟩; rw [h8] at hs8 hv8; simp only [run_bind, h8]
  obtain ⟨hs9, hv9⟩ := pin_spec 72 a33 g8
  rcases h9 : (Gate.pin 72 a33).run g8 with ⟨_, g9⟩; rw [h9] at hs9 hv9; simp only [h9, run_get]
  obtain ⟨hs10, hv10⟩ := pin_spec 73 g9.clock g9
  rcases h10 : (Gate.pin 73 g9.clock).run g9 with ⟨_, g10⟩; rw [h10] at hs10 hv10; simp only [h10]
  obtain ⟨hs11, hv11⟩ := add_checked_spec 35 read g10
  rcases h11 : (Gate.add 35 read true).run g10 with ⟨a35, g11⟩; rw [h11] at hs11 hv11; simp only [h11]
  obtain ⟨hs12, hv12⟩ := pin_spec 74 a35 g11
  rcases h12 : (Gate.pin 74 a35).run g11 with ⟨_, g12⟩; rw [h12] at hs12 hv12; simp only [h12]
  obtain ⟨hs13, hv13⟩ := add_checked_spec 36 write g12
  rcases h13 : (Gate.add 36 write true).run g12 with ⟨a36, g13⟩; rw [h13] at hs13 hv13; simp only [h13]
  obtain ⟨hs14, hv14⟩ := pin_spec 75 a36 g13
  rcases h14 : (Gate.pin 75 a36).run g13 with ⟨_, g14⟩; rw [h14] at hs14 hv14; simp only [h14]
  obtain ⟨hs15, hv15⟩ := pin_spec 76 io g14
  rcases h15 : (Gate.pin 76 io).run g14 with ⟨_, g15⟩; rw [h15] at hs15 hv15; simp only [h15]
  obtain ⟨hs16, hv16⟩ := pin_spec 77 38 g15
  rcases h16 : (Gate.pin 77 38).run g15 with ⟨_, g16⟩; rw [h16] at hs16 hv16; simp only [h16]
  obtain ⟨hs17, hv17⟩ := pin_spec 78 halt g16
  rcases h17 : (Gate.pin 78 halt).run g16 with ⟨_, g17⟩; rw [h17] at hs17 hv17; simp only [h17]
  obtain ⟨hs18, hv18⟩ := pin_spec 79 code g17
  rcases h18 : (Gate.pin 79 code).run g17 with ⟨_, g18⟩; rw [h18] at hs18 hv18; simp only [h18]
  obtain ⟨hs19, hv19⟩ := pin_spec 80 halt g18
  have hsub9 : PureSub g g9 :=
    hs1.trans <| hs2.trans <| hs3.trans <| hs4.trans <| hs5.trans <| hs6.trans <|
    hs7.trans <| hs8.trans hs9
  have hsubAll : PureSub g ((Gate.pin 80 halt).run g18).2 :=
    hsub9.trans <| hs10.trans <| hs11.trans <| hs12.trans <| hs13.trans <| hs14.trans <|
    hs15.trans <| hs16.trans <| hs17.trans <| hs18.trans hs19
  refine ⟨hsubAll, fun v hB rB wB hsat henv hh hr hw => ?_⟩
  have s18 := hs19.sat hsat
  have s17 := hs18.sat s18
  have s16 := hs17.sat s17
  have s15 := hs16.sat s16
  have s14 := hs15.sat s15
  have s13 := hs14.sat s14
  have s12 := hs13.sat s13
  have s11 := hs12.sat s12
  have s10 := hs11.sat s11
  have s9  := hs10.sat s10
  have s8  := hs9.sat s9
  have s7  := hs8.sat s8
  have s6  := hs7.sat s7
  have s5  := hs6.sat s6
  have s4  := hs5.sat s5
  have hbit_nat : ∀ b : Bool, (bit b).toNat = if b then 1 else 0 := by intro b; cases b <;> rfl
  refine ⟨?_, hv6 v s6, ?_, ?_, ?_, ?_, ?_, hv15 v s15, hv16 v s16,
    (hv17 v s17).trans hh, hv18 v s18, (hv19 v hsat).trans hh⟩
  · rw [hv5 v s5, hv4 v s4 henv.en_eq, hh, bit_xor_1]
  · intro r hr1 hr32
    exact hv7 v s7 r (List.mem_range'.2 ⟨r - 1, by omega, by omega⟩)
  · rw [hv9 v s9, ← (hv8 v s8).2, henv.en_eq]; rfl
  · rw [hv10 v s10, hsub9.clock_eq]
  · rw [hv12 v s12, ← (hv11 v s11).2, hr, hbit_nat]
  · rw [hv14 v s14, ← (hv13 v s13).2, hw, hbit_nat]

/-! ## 3. ALU, Branch & Dispatch-Mask Soundness (`Fallback.lean`) -/

theorem branch_spec (o : BOp) (x y : Wire) (g : Net) :
    let p := (Gate.branch o x y).run g
    PureSub g p.2 ∧ ∀ v : Nat → Word, p.2.circuit.Sat [] v → WireEnv v →
      v p.1 = bit (o.cond (v x) (v y)) := by
  cases o with
  | beq => exact eq_spec x y g
  | bne =>
    unfold Gate.branch
    obtain ⟨hs1, hv1⟩ := eq_spec x y g
    rcases h1 : (Gate.eq x y).run g with ⟨ew, g1⟩; rw [h1] at hs1 hv1; simp only [run_bind, h1]
    obtain ⟨hs2, hv2⟩ := inv_spec ew g1
    refine ⟨hs1.trans hs2, fun v hsat henv => ?_⟩
    rw [hv2 v hsat henv.en_eq, hv1 v (hs2.sat hsat) henv, bit_xor_1]; rfl
  | blt =>
    obtain ⟨hs, hv⟩ := lt_spec x y true g
    exact ⟨hs, fun v hsat _ => hv v hsat⟩
  | bge =>
    unfold Gate.branch
    obtain ⟨hs1, hv1⟩ := lt_spec x y true g
    rcases h1 : (Gate.lt x y true).run g with ⟨lw, g1⟩; rw [h1] at hs1 hv1; simp only [run_bind, h1]
    obtain ⟨hs2, hv2⟩ := inv_spec lw g1
    refine ⟨hs1.trans hs2, fun v hsat henv => ?_⟩
    rw [hv2 v hsat henv.en_eq, hv1 v (hs2.sat hsat), bit_xor_1]; rfl
  | bltu =>
    obtain ⟨hs, hv⟩ := lt_spec x y false g
    exact ⟨hs, fun v hsat _ => hv v hsat⟩
  | bgeu =>
    unfold Gate.branch
    obtain ⟨hs1, hv1⟩ := lt_spec x y false g
    rcases h1 : (Gate.lt x y false).run g with ⟨lw, g1⟩; rw [h1] at hs1 hv1; simp only [run_bind, h1]
    obtain ⟨hs2, hv2⟩ := inv_spec lw g1
    refine ⟨hs1.trans hs2, fun v hsat henv => ?_⟩
    rw [hv2 v hsat henv.en_eq, hv1 v (hs2.sat hsat), bit_xor_1]; rfl

private theorem sraw_sext32_eq (w : BitVec 32) (k : Nat) (hk : k < 32) :
    (sext32 w).sshiftRight k = sext32 (w.sshiftRight k) := by
  ext i hi
  simp only [sext32, BitVec.getElem_sshiftRight, BitVec.getElem_signExtend]
  by_cases hi32 : i < 32
  · have hk64 : k + i < 64 := by omega
    simp only [hi32, hk64, ↓reduceDIte]
  · simp only [hi32, ↓reduceDIte, BitVec.msb_sshiftRight, BitVec.msb_signExtend]
    split <;> simp [show ¬ (k + i < 32) by omega]

theorem alu_spec (o : Op) (x y : Wire) (g : Net) :
    let p := (Gate.alu o x y).run g
    PureSub g p.2 ∧ ∀ v : Nat → Word, p.2.circuit.Sat [] v → WireEnv v →
      (∀ ro, o = .r ro → v p.1 = ro.eval (v x) (v y)) ∧
      (∀ rwo, o = .rw rwo → v p.1 = rwo.eval (v x) (v y)) ∧
      (o = .m .mul → v p.1 = MOp.mul.eval (v x) (v y)) ∧
      (o = .m .mulh → v p.1 = MOp.mulh.eval (v x) (v y)) ∧
      (o = .m .mulhsu → v p.1 = MOp.mulhsu.eval (v x) (v y)) ∧
      (o = .m .mulhu → v p.1 = MOp.mulhu.eval (v x) (v y)) ∧
      (o = .mw .mulw → v p.1 = MWOp.mulw.eval (v x) (v y)) := by
  have sext32_eq : ∀ w : Word, ((w.setWidth 32).signExtend 64) = sext32 (lo32 w) := fun _ => rfl
  cases o with
  | r ro =>
    cases ro with
    | add => obtain ⟨hs, hv⟩ := add_spec x y g; exact ⟨hs, fun v hsat _ => ⟨fun _ h => by cases h; exact hv v hsat, by simp, by simp, by simp, by simp, by simp, by simp⟩⟩
    | sub => obtain ⟨hs, hv⟩ := sub_spec x y g; exact ⟨hs, fun v hsat _ => ⟨fun _ h => by cases h; exact hv v hsat, by simp, by simp, by simp, by simp, by simp, by simp⟩⟩
    | and => obtain ⟨hs, hv⟩ := band_spec x y g; exact ⟨hs, fun v hsat _ => ⟨fun _ h => by cases h; exact hv v hsat, by simp, by simp, by simp, by simp, by simp, by simp⟩⟩
    | or  => obtain ⟨hs, hv⟩ := bor_spec x y g; exact ⟨hs, fun v hsat _ => ⟨fun _ h => by cases h; exact hv v hsat, by simp, by simp, by simp, by simp, by simp, by simp⟩⟩
    | xor => obtain ⟨hs, hv⟩ := bx_spec x y g; exact ⟨hs, fun v hsat _ => ⟨fun _ h => by cases h; exact hv v hsat, by simp, by simp, by simp, by simp, by simp, by simp⟩⟩
    | slt => obtain ⟨hs, hv⟩ := lt_spec x y true g; exact ⟨hs, fun v hsat _ => ⟨fun _ h => by cases h; exact hv v hsat, by simp, by simp, by simp, by simp, by simp, by simp⟩⟩
    | sltu => obtain ⟨hs, hv⟩ := lt_spec x y false g; exact ⟨hs, fun v hsat _ => ⟨fun _ h => by cases h; exact hv v hsat, by simp, by simp, by simp, by simp, by simp, by simp⟩⟩
    | sll =>
      obtain ⟨hs, hv⟩ := barrel6_spec .slli x y g
      exact ⟨hs, fun v hsat henv => ⟨fun _ h => by cases h; exact (hv v hsat henv.zero_eq).trans (@BitVec.shiftLeft_eq' 64 6 (v x) ((v y).extractLsb' 0 6)).symm, by simp, by simp, by simp, by simp, by simp, by simp⟩⟩
    | srl =>
      obtain ⟨hs, hv⟩ := barrel6_spec .srli x y g
      exact ⟨hs, fun v hsat henv => ⟨fun _ h => by cases h; exact (hv v hsat henv.zero_eq).trans (@BitVec.ushiftRight_eq' 64 6 (v x) ((v y).extractLsb' 0 6)).symm, by simp, by simp, by simp, by simp, by simp, by simp⟩⟩
    | sra =>
      obtain ⟨hs, hv⟩ := barrel6_spec .srai x y g
      exact ⟨hs, fun v hsat henv => ⟨fun _ h => by cases h; exact hv v hsat henv.zero_eq, by simp, by simp, by simp, by simp, by simp, by simp⟩⟩
  | rw rwo =>
    cases rwo with
    | addw =>
      unfold Gate.alu
      obtain ⟨hs1, hv1⟩ := add_spec x y g
      rcases h1 : (Gate.add x y false).run g with ⟨aw, g1⟩; rw [h1] at hs1 hv1; simp only [run_bind, h1]
      obtain ⟨hs2, hv2⟩ := sext_spec aw 32 (by decide) (by decide) g1
      refine ⟨hs1.trans hs2, fun v hsat _ => ⟨by simp, fun _ h => ?_, by simp, by simp, by simp, by simp, by simp⟩⟩
      cases h; rw [hv2 v hsat, hv1 v (hs2.sat hsat), sext32_eq, RWOp.eval]
      congr 1; apply BitVec.eq_of_toNat_eq; simp [lo32, BitVec.toNat_add]
    | subw =>
      unfold Gate.alu
      obtain ⟨hs1, hv1⟩ := sub_spec x y g
      rcases h1 : (Gate.sub x y).run g with ⟨sw, g1⟩; rw [h1] at hs1 hv1; simp only [run_bind, h1]
      obtain ⟨hs2, hv2⟩ := sext_spec sw 32 (by decide) (by decide) g1
      refine ⟨hs1.trans hs2, fun v hsat _ => ⟨by simp, fun _ h => ?_, by simp, by simp, by simp, by simp, by simp⟩⟩
      cases h; rw [hv2 v hsat, hv1 v (hs2.sat hsat), sext32_eq, RWOp.eval, Arx.lo32_sub]
    | sllw =>
      unfold Gate.alu
      obtain ⟨hs1, hv1⟩ := barrel5_spec .slli x y g
      rcases h1 : (Gate.barrel .slli x y 5 1).run g with ⟨shw, g1⟩; rw [h1] at hs1 hv1; simp only [run_bind, h1]
      obtain ⟨hs2, hv2⟩ := sext_spec shw 32 (by decide) (by decide) g1
      refine ⟨hs1.trans hs2, fun v hsat henv => ⟨by simp, fun _ h => ?_, by simp, by simp, by simp, by simp, by simp⟩⟩
      cases h
      rw [hv2 v hsat, hv1 v (hs2.sat hsat) henv.zero_eq, sext32_eq, RWOp.eval]
      congr 1
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [lo32, Arx.shV, BitVec.shiftLeft_eq', BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hi, show i < 64 by omega]
    | srlw =>
      unfold Gate.alu
      obtain ⟨hs1, hv1⟩ := mask_spec x 0xffffffff g
      rcases h1 : (Gate.mask x 0xffffffff).run g with ⟨mx, g1⟩; rw [h1] at hs1 hv1; simp only [run_bind, h1]
      obtain ⟨hs2, hv2⟩ := barrel5_spec .srli mx y g1
      rcases h2 : (Gate.barrel .srli mx y 5 1).run g1 with ⟨shw, g2⟩; rw [h2] at hs2 hv2; simp only [h2]
      obtain ⟨hs3, hv3⟩ := sext_spec shw 32 (by decide) (by decide) g2
      refine ⟨hs1.trans (hs2.trans hs3), fun v hsat henv => ⟨by simp, fun _ h => ?_, by simp, by simp, by simp, by simp, by simp⟩⟩
      cases h
      rw [hv3 v hsat, hv2 v (hs3.sat hsat) henv.zero_eq, hv1 v (hs2.sat (hs3.sat hsat)), mask32_eq, sext32_eq, RWOp.eval]
      congr 1
      apply BitVec.eq_of_toNat_eq
      have hmod64 : ((v x).toNat % 2 ^ 32) % 2 ^ 64 = (v x).toNat % 2 ^ 32 :=
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
      have hdiv32 : ((v x).toNat % 2 ^ 32) / 2 ^ ((v y).extractLsb' 0 5).toNat < 2 ^ 32 :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))
      simp only [lo32, Arx.shV, BitVec.ushiftRight_eq', BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, hmod64, Nat.mod_eq_of_lt hdiv32]
    | sraw =>
      unfold Gate.alu
      obtain ⟨hs1, hv1⟩ := sext_spec x 32 (by decide) (by decide) g
      rcases h1 : (Gate.sext x 32).run g with ⟨sxw, g1⟩; rw [h1] at hs1 hv1; simp only [run_bind, h1]
      obtain ⟨hs2, hv2⟩ := barrel5_spec .srai sxw y g1
      refine ⟨hs1.trans hs2, fun v hsat henv => ⟨by simp, fun _ h => ?_, by simp, by simp, by simp, by simp, by simp⟩⟩
      cases h
      rw [hv2 v hsat henv.zero_eq, hv1 v (hs2.sat hsat), sext32_eq, RWOp.eval]
      exact sraw_sext32_eq (lo32 (v x)) _ ((v y).extractLsb' 0 5).isLt
  | m mo =>
    cases mo with
    | mul =>
      unfold Gate.alu
      obtain ⟨hs, hv⟩ := mul_spec x y g
      rcases h1 : (Gate.mul x y).run g with ⟨⟨lo, hi⟩, g1⟩; rw [h1] at hs hv; simp only [run_bind, h1, run_pure]
      exact ⟨hs, fun v hsat _ => ⟨by simp, by simp, fun _ => (hv v hsat).1, by simp, by simp, by simp, by simp⟩⟩
    | mulhu =>
      unfold Gate.alu
      obtain ⟨hs, hv⟩ := mul_spec x y g
      rcases h1 : (Gate.mul x y).run g with ⟨⟨lo, hi⟩, g1⟩; rw [h1] at hs hv; simp only [run_bind, h1, run_pure]
      exact ⟨hs, fun v hsat _ => ⟨by simp, by simp, by simp, by simp, by simp, fun _ => (hv v hsat).2.1.trans (Arx.mulHigh_eq _ _), by simp⟩⟩
    | mulh =>
      unfold Gate.alu
      obtain ⟨hs1, hv1⟩ := mul_spec x y g
      rw [run_bind]; rcases h1 : (Gate.mul x y).run g with ⟨⟨lo0, hi0⟩, g1⟩; rw [h1] at hs1 hv1; dsimp only
      obtain ⟨hs2, _, _, hv2⟩ := arith_spec x 63 (by decide) g1
      rw [run_bind]; rcases h2 : (Gate.arith x 63).run g1 with ⟨ax, g2⟩; rw [h2] at hs2 hv2; dsimp only
      obtain ⟨hs3, hv3⟩ := band_spec ax y g2
      rw [run_bind]; rcases h3 : (Gate.band ax y).run g2 with ⟨bxy, g3⟩; rw [h3] at hs3 hv3; dsimp only
      obtain ⟨hs4, hv4⟩ := sub_spec hi0 bxy g3
      rw [run_bind]; rcases h4 : (Gate.sub hi0 bxy).run g3 with ⟨hi1, g4⟩; rw [h4] at hs4 hv4; dsimp only
      have hmh : (Op.m MOp.mulh == Op.m MOp.mulh) = true := rfl
      rw [ite_eq_left hmh]
      obtain ⟨hs5, _, _, hv5⟩ := arith_spec y 63 (by decide) g4
      rw [run_bind]; rcases h5 : (Gate.arith y 63).run g4 with ⟨ay, g5⟩; rw [h5] at hs5 hv5; dsimp only
      obtain ⟨hs6, hv6⟩ := band_spec ay x g5
      rw [run_bind]; rcases h6 : (Gate.band ay x).run g5 with ⟨byx, g6⟩; rw [h6] at hs6 hv6; dsimp only
      obtain ⟨hs7, hv7⟩ := sub_spec hi1 byx g6
      refine ⟨hs1.trans (hs2.trans (hs3.trans (hs4.trans (hs5.trans (hs6.trans hs7))))),
        fun v hsat _ => ⟨by simp, by simp, by simp, fun _ => ?_, by simp, by simp, by simp⟩⟩
      have s6 := hs7.sat hsat; have s5 := hs6.sat s6; have s4 := hs5.sat s5
      have s3 := hs4.sat s4; have s2 := hs3.sat s3; have s1 := hs2.sat s2
      rw [hv7 v hsat, hv4 v s4, (hv1 v s1).2.1, hv3 v s3, hv2 v s2, hv6 v s6, hv5 v s5, Arx.mulh_eq]
      rfl
    | mulhsu =>
      unfold Gate.alu
      obtain ⟨hs1, hv1⟩ := mul_spec x y g
      rw [run_bind]; rcases h1 : (Gate.mul x y).run g with ⟨⟨lo0, hi0⟩, g1⟩; rw [h1] at hs1 hv1; dsimp only
      obtain ⟨hs2, _, _, hv2⟩ := arith_spec x 63 (by decide) g1
      rw [run_bind]; rcases h2 : (Gate.arith x 63).run g1 with ⟨ax, g2⟩; rw [h2] at hs2 hv2; dsimp only
      obtain ⟨hs3, hv3⟩ := band_spec ax y g2
      rw [run_bind]; rcases h3 : (Gate.band ax y).run g2 with ⟨bxy, g3⟩; rw [h3] at hs3 hv3; dsimp only
      obtain ⟨hs4, hv4⟩ := sub_spec hi0 bxy g3
      rw [run_bind]; rcases h4 : (Gate.sub hi0 bxy).run g3 with ⟨hi1, g4⟩; rw [h4] at hs4 hv4; dsimp only
      have hmnh : ¬ ((Op.m MOp.mulhsu == Op.m MOp.mulh) = true) := by decide
      rw [ite_eq_right hmnh]; simp only [run_pure]
      refine ⟨hs1.trans (hs2.trans (hs3.trans hs4)),
        fun v hsat _ => ⟨by simp, by simp, by simp, by simp, fun _ => ?_, by simp, by simp⟩⟩
      have s3 := hs4.sat hsat; have s2 := hs3.sat s3; have s1 := hs2.sat s2
      rw [hv4 v hsat, (hv1 v s1).2.1, hv3 v s3, hv2 v s2, Arx.mulhsu_eq]
      rfl
    | div | divu | rem | remu => exact ⟨PureSub.refl g, fun _ _ _ => by simp⟩
  | mw mwo =>
    cases mwo with
    | mulw =>
      unfold Gate.alu
      obtain ⟨hs1, hv1⟩ := mul_spec x y g
      rcases h1 : (Gate.mul x y).run g with ⟨⟨lo0, hi0⟩, g1⟩; rw [h1] at hs1 hv1; simp only [run_bind, h1]
      obtain ⟨hs2, hv2⟩ := sext_spec lo0 32 (by decide) (by decide) g1
      refine ⟨hs1.trans hs2, fun v hsat _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp, fun _ => ?_⟩⟩
      rw [hv2 v hsat, (hv1 v (hs2.sat hsat)).1, sext32_eq, MWOp.eval, Arx.lo32_mul]
    | divw | divuw | remw | remuw => exact ⟨PureSub.refl g, fun _ _ _ => by simp⟩
  | branch _ | load _ | store _ | lui | auipc | jal | jalr | fence | ecall | ebreak =>
    exact ⟨PureSub.refl g, fun _ _ _ => by simp⟩

private theorem masks_inner_spec (m : Wire) :
    ∀ (ps : List Wire) (low high : Array Wire) (g : Net),
      let res := (forIn (m := Build) ps (low, high) (fun p (lArr, hArr) => do
        let h ← Gate.band p m
        let hArr' := hArr.push h
        let l ← Gate.bx p h
        return ForInStep.yield (lArr.push l, hArr'))).run g
      PureSub g res.2 ∧
      res.1.1.size = low.size + ps.length ∧
      res.1.2.size = high.size + ps.length ∧
      (∀ v : Nat → Word, res.2.circuit.Sat [] v →
        (∀ j < low.size, res.1.1[j]! = low[j]!) ∧
        (∀ j < high.size, res.1.2[j]! = high[j]!) ∧
        (∀ j (hj : j < ps.length),
          v res.1.1[low.size + j]! = v ps[j] ^^^ (v ps[j] &&& v m) ∧
          v res.1.2[high.size + j]! = v ps[j] &&& v m))
  | [], low, high, g => by
    exact ⟨PureSub.refl g, by simp, by simp, fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ h => nomatch h⟩⟩
  | p :: ps, low, high, g => by
    simp only [List.forIn_cons]
    obtain ⟨hs1, hv1⟩ := band_spec p m g
    rcases hm1 : (Gate.band p m).run g with ⟨hw, g1⟩; rw [hm1] at hs1 hv1
    obtain ⟨hs2, hv2⟩ := bx_spec p hw g1
    rcases hm2 : (Gate.bx p hw).run g1 with ⟨lw, g2⟩; rw [hm2] at hs2 hv2; simp only [run_bind, hm1, hm2, run_pure]
    obtain ⟨hs3, hszL, hszH, hvals⟩ := masks_inner_spec m ps (low.push lw) (high.push hw) g2
    rcases hm3 : (forIn (m := Build) ps (low.push lw, high.push hw) _).run g2 with ⟨⟨outL, outH⟩, g3⟩
    rw [hm3] at hs3 hszL hszH hvals
    dsimp only at hs3 hszL hszH hvals
    refine ⟨hs1.trans (hs2.trans hs3), ?_, ?_, fun v hsat => ?_⟩
    · simp only [Array.size_push, List.length_cons] at hszL ⊢; omega
    · simp only [Array.size_push, List.length_cons] at hszH ⊢; omega
    · obtain ⟨hpreL, hpreH, hrest⟩ := hvals v hsat
      have vh : v hw = v p &&& v m := hv1 v (hs2.sat (hs3.sat hsat))
      have vl : v lw = v p ^^^ (v p &&& v m) := (hv2 v (hs3.sat hsat)).trans (by rw [vh])
      refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · rw [hpreL j (by simp; omega), array_getElem!_push_lt low lw hj]
      · rw [hpreH j (by simp; omega), array_getElem!_push_lt high hw hj]
      · cases j with
        | zero =>
          simp only [Nat.add_zero]
          rw [hpreL low.size (by simp), hpreH high.size (by simp)]
          simp [vh, vl]
        | succ k =>
          have hk : k < ps.length := by simp at hj; omega
          have heqL : low.size + (k + 1) = (low.push lw).size + k := by simp; omega
          have heqH : high.size + (k + 1) = (high.push hw).size + k := by simp; omega
          rw [heqL, heqH]
          exact hrest k hk

private theorem masks_outer_spec (idx : Wire) :
    ∀ (steps : Nat) (start : Nat) (ms : Array Wire) (g : Net),
      start + steps < 64 →
      let res := (forIn (m := Build) (List.range' start steps) ms (fun i cur => do
        let m ← Gate.neg (← Gate.mask (← Gate.right idx i) 1)
        let (low, high) ← forIn (m := Build) cur.toList (#[], #[]) (fun p (lArr, hArr) => do
          let h ← Gate.band p m
          let hArr' := hArr.push h
          let l ← Gate.bx p h
          return ForInStep.yield (lArr.push l, hArr'))
        return ForInStep.yield (low ++ high))).run g
      PureSub g res.2 ∧
      (ms.size = 2 ^ start → res.1.size = 2 ^ (start + steps)) ∧
      (∀ v : Nat → Word, res.2.circuit.Sat [] v → v Gate.zero = 0#64 →
        ms.size = 2 ^ start →
        (∀ j < 2 ^ start, v ms[j]! = if (v idx).toNat % 2 ^ start = j then BitVec.allOnes 64 else 0#64) →
        ∀ j < 2 ^ (start + steps),
          v res.1[j]! = if (v idx).toNat % 2 ^ (start + steps) = j then BitVec.allOnes 64 else 0#64)
  | 0, start, ms, g, _ =>
    ⟨PureSub.refl g, fun h => by simpa [List.range', List.forIn_nil] using h,
      fun _ _ _ _ h => by simpa [List.range', List.forIn_nil] using h⟩
  | steps + 1, start, ms, g, hbound => by
    rw [List.range'_succ, List.forIn_cons]
    obtain ⟨hs1, _, _, hv1⟩ := right_spec idx start (by omega) g
    rcases hm1 : (Gate.right idx start).run g with ⟨rw_i, g1⟩; rw [hm1] at hs1 hv1
    obtain ⟨hs2, hv2⟩ := mask_spec rw_i 1 g1
    rcases hm2 : (Gate.mask rw_i 1).run g1 with ⟨mw_i, g2⟩; rw [hm2] at hs2 hv2
    obtain ⟨hs3, hv3⟩ := neg_spec mw_i g2
    rcases hm3 : (Gate.neg mw_i).run g2 with ⟨m, g3⟩; rw [hm3] at hs3 hv3
    obtain ⟨hs4, hszL, hszH, hinner⟩ := masks_inner_spec m ms.toList #[] #[] g3

    simp only [run_bind, hm1, hm2, hm3]
    rcases hm4 : (forIn (m := Build) ms.toList (#[], #[]) _).run g3 with ⟨⟨low, high⟩, g4⟩
    rw [hm4] at hs4 hszL hszH hinner
    dsimp only at hs4 hszL hszH hinner
    simp only [run_bind, hm1, hm2, hm3, hm4, run_pure]
    let ms1 := low ++ high
    obtain ⟨hs5, hsz5, hv5⟩ := masks_outer_spec idx steps (start + 1) ms1 g4 (by omega)
    have hms1_sz : ms.size = 2 ^ start → ms1.size = 2 ^ (start + 1) := by
      intro hms
      simp only [ms1, Array.size_append]
      rw [hszL, hszH]
      simp [hms, Nat.pow_succ, Nat.mul_two]
    refine ⟨hs1.trans (hs2.trans (hs3.trans (hs4.trans hs5))),
      fun hms => by simpa [Nat.add_right_comm, Nat.add_assoc] using hsz5 (hms1_sz hms),
      fun v hsat hz hms hinv => ?_⟩
    have s4 := hs5.sat hsat
    have s3 := hs4.sat s4
    have s2 := hs3.sat s3
    have s1 := hs2.sat s2
    have hvm : v m = if (v idx).getLsbD start then BitVec.allOnes 64 else 0#64 := by
      rw [hv3 v s3 hz, hv2 v s2, hv1 v s1, mask1_shr_eq_bit, neg_bit]
    have hbit_div : (v idx).getLsbD start = decide (((v idx).toNat / 2 ^ start) % 2 = 1) := by
      simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    obtain ⟨_, _, hpair⟩ := hinner v s4
    have hsz0 : (#[] : Array Wire).size = 0 := rfl
    simp only [hsz0, Nat.zero_add] at hpair
    have hinv1 : ∀ j < 2 ^ (start + 1),
        v ms1[j]! = if (v idx).toNat % 2 ^ (start + 1) = j then BitVec.allOnes 64 else 0#64 := by
      intro j hj
      have hlow_sz : low.size = 2 ^ start := by simpa [hms] using hszL
      have hhigh_sz : high.size = 2 ^ start := by simpa [hms] using hszH
      have hmod_split : (v idx).toNat % 2 ^ (start + 1) =
          (v idx).toNat % 2 ^ start + 2 ^ start * (((v idx).toNat / 2 ^ start) % 2) := by
        rw [Nat.pow_succ, Nat.mod_mul]
      by_cases hj_lo : j < 2 ^ start
      · have hlen_j : j < ms.toList.length := by simp [hms, hj_lo]
        have hget : ms1[j]! = low[j]! := by
          simp only [ms1]
          rw [getElem!_pos _ _ (by simp [hlow_sz, hhigh_sz]; omega),
              Array.getElem_append_left (by omega), getElem!_pos _ _ (by omega)]
        rw [hget, (hpair j hlen_j).1]
        have hp_eq : v ms.toList[j] = v ms[j]! := by
          rw [Array.getElem_toList, getElem!_pos _ _ (by omega)]
        rw [hp_eq, hinv j hj_lo, hvm, hbit_div, hmod_split]
        by_cases hrem : (v idx).toNat % 2 ^ start = j <;>
          by_cases hq : ((v idx).toNat / 2 ^ start) % 2 = 1
        · have : ¬ (j + 2 ^ start * 1 = j) := by have := Nat.two_pow_pos start; omega
          simp [hrem, hq, this, BitVec.and_allOnes, BitVec.xor_self]
        · have hq0 : ((v idx).toNat / 2 ^ start) % 2 = 0 := by omega
          simp [hrem, hq, hq0, BitVec.and_zero, BitVec.xor_zero]
        · have : ¬ ((v idx).toNat % 2 ^ start + 2 ^ start = j) := by omega
          simp [hrem, hq, this, BitVec.zero_and, BitVec.xor_zero]
        · have hq0 : ((v idx).toNat / 2 ^ start) % 2 = 0 := by omega
          simp [hrem, hq, hq0, BitVec.zero_and, BitVec.xor_zero]
      · let k := j - 2 ^ start
        have hk_lt : k < 2 ^ start := by rw [Nat.pow_succ] at hj; omega
        have hlen_k : k < ms.toList.length := by simp [hms, hk_lt]
        have hget : ms1[j]! = high[k]! := by
          simp only [ms1]
          rw [getElem!_pos _ _ (by simp [hlow_sz, hhigh_sz]; omega),
              Array.getElem_append_right (by omega), getElem!_pos _ _ (by omega)]
          simp [hlow_sz, k]
        rw [hget, (hpair k hlen_k).2]
        have hp_eq : v ms.toList[k] = v ms[k]! := by
          rw [Array.getElem_toList, getElem!_pos _ _ (by omega)]
        rw [hp_eq, hinv k hk_lt, hvm, hbit_div, hmod_split]
        have hmod_lt : (v idx).toNat % 2 ^ start < 2 ^ start := Nat.mod_lt _ (Nat.two_pow_pos start)
        by_cases hrem : (v idx).toNat % 2 ^ start = k <;>
          by_cases hq : ((v idx).toNat / 2 ^ start) % 2 = 1
        · have : k + 2 ^ start = j := by omega
          simp [hrem, hq, this, BitVec.and_allOnes]
        · have hq0 : ((v idx).toNat / 2 ^ start) % 2 = 0 := by omega
          have : ¬ (k = j) := by omega
          simp [hrem, hq, hq0, this, BitVec.and_zero]
        · have : ¬ ((v idx).toNat % 2 ^ start + 2 ^ start = j) := by omega
          simp [hrem, hq, this, BitVec.zero_and]
        · have hq0 : ((v idx).toNat / 2 ^ start) % 2 = 0 := by omega
          have : ¬ ((v idx).toNat % 2 ^ start = j) := by omega
          simp [hrem, hq, hq0, this, BitVec.zero_and]
    have hEqPow : start + (steps + 1) = (start + 1) + steps := by omega
    rw [hEqPow]
    exact hv5 v hsat hz (hms1_sz hms) hinv1

theorem masks_spec (idx : Wire) (n : Nat) (hn : n < 64) (g : Net) :
    let p := (Gate.masks idx n).run g
    PureSub g p.2 ∧ p.1.size = 2 ^ n ∧
      ∀ v : Nat → Word, p.2.circuit.Sat [] v → WireEnv v →
        ∀ j < 2 ^ n, v p.1[j]! = if (v idx).toNat % 2 ^ n = j then BitVec.allOnes 64 else 0#64 := by
  have hr_sz : ([:n] : Std.Legacy.Range).size = n := by simp [Std.Legacy.Range.size]
  have heq : (Gate.masks idx n).run g =
      (forIn (m := Build) (List.range' 0 n) #[Gate.ones] (fun i cur => do
        let m ← Gate.neg (← Gate.mask (← Gate.right idx i) 1)
        let (low, high) ← forIn (m := Build) cur.toList (#[], #[]) (fun p (lArr, hArr) => do
          let h ← Gate.band p m
          let hArr' := hArr.push h
          let l ← Gate.bx p h
          return ForInStep.yield (lArr.push l, hArr'))
        return ForInStep.yield (low ++ high))).run g := by
    unfold Gate.masks
    dsimp only
    rw [Std.Legacy.Range.forIn_eq_forIn_range', hr_sz]
    simp only [bind_pure, Array.forIn_toList]
  rw [heq]
  obtain ⟨hs, hsz, hv⟩ := masks_outer_spec idx n 0 #[Gate.ones] g (by omega)
  refine ⟨hs, by simpa using hsz rfl, fun v hsat henv => ?_⟩
  simpa using hv v hsat henv.zero_eq rfl (fun j hj => by
    obtain rfl : j = 0 := by omega
    simp [Nat.mod_one, henv.ones_eq])

private theorem pickReg_loop_spec (ms : Array Wire) :
    ∀ (rs : List Nat) (acc : Wire) (g : Net),
      let p := (forIn (m := Build) rs acc (fun i cur => do
        let b ← Gate.band ms[i]! (Gate.reg i)
        let v1 ← Gate.bx cur b
        return ForInStep.yield v1)).run g
      PureSub g p.2 ∧ ∀ (v : Nat → Word) (sel : Nat),
        p.2.circuit.Sat [] v →
        (∀ i ∈ rs, v ms[i]! = if sel = i then BitVec.allOnes 64 else 0#64) →
        rs.Nodup →
        v p.1 = v acc ^^^ (if sel ∈ rs then v (Gate.reg sel) else 0#64)
  | [], acc, g => ⟨PureSub.refl g, fun _ _ _ _ _ => by simp⟩
  | i :: rs, acc, g => by
    simp only [List.forIn_cons]
    obtain ⟨hs1, hv1⟩ := band_spec ms[i]! (Gate.reg i) g
    rcases hm1 : (Gate.band ms[i]! (Gate.reg i)).run g with ⟨b, g1⟩; rw [hm1] at hs1 hv1
    obtain ⟨hs2, hv2⟩ := bx_spec acc b g1
    rcases hm2 : (Gate.bx acc b).run g1 with ⟨acc1, g2⟩; rw [hm2] at hs2 hv2; simp only [run_bind, hm1, hm2, run_pure]
    obtain ⟨hs3, hv3⟩ := pickReg_loop_spec ms rs acc1 g2
    refine ⟨hs1.trans (hs2.trans hs3), fun v sel hsat hms hnd => ?_⟩
    obtain ⟨hnot_in, hnd_tail⟩ := List.nodup_cons.1 hnd
    have s2 := hs3.sat hsat
    have s1 := hs2.sat s2
    rw [hv3 v sel hsat (fun k hk => hms k (List.mem_cons_of_mem _ hk)) hnd_tail,
        hv2 v s2, hv1 v s1, hms i List.mem_cons_self]
    by_cases hsel : sel = i
    · subst hsel
      simp [hnot_in, BitVec.allOnes_and]
    · simp [hsel, List.mem_cons]

theorem pickReg_spec (idx : Wire) (g : Net) :
    let p := (Gate.pickReg idx).run g
    PureSub g p.2 ∧ ∀ (v : Nat → Word) (r : Reg),
      p.2.circuit.Sat [] v → WireEnv v →
      v idx = BitVec.ofNat 64 r.val →
      v p.1 = if r = 0 then 0#64 else v (Gate.reg r.val) := by
  unfold Gate.pickReg
  dsimp only
  obtain ⟨hs1, _, hv1⟩ := masks_spec idx 5 (by decide) g
  rw [run_bind]; rcases hm1 : (Gate.masks idx 5).run g with ⟨ms, g1⟩; rw [hm1] at hs1 hv1
  dsimp only
  have hr31 : ([1:32] : Std.Legacy.Range).size = 31 := rfl
  rw [bind_pure, Std.Legacy.Range.forIn_eq_forIn_range', hr31]
  obtain ⟨hs2, hv2⟩ := pickReg_loop_spec ms (List.range' 1 31) Gate.zero g1
  refine ⟨hs1.trans hs2, fun v r hsat henv hidx => ?_⟩
  have hmod : (v idx).toNat % 32 = r.val := by
    rw [hidx, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ ⟨2 ^ 59, by decide⟩, Nat.mod_eq_of_lt r.isLt]
  rw [hv2 v r.val hsat (fun i hi => by
        have hi32 : i < 32 := by obtain ⟨k, hk, rfl⟩ := List.mem_range'.1 hi; omega
        simpa [hmod] using hv1 v (hs2.sat hsat) henv i hi32) List.nodup_range',
      henv.zero_eq, BitVec.zero_xor]
  by_cases hr0 : r = 0
  · subst hr0
    have : ¬ ((0 : Nat) ∈ List.range' 1 31) := by simp [List.mem_range']; omega
    simp [this]
  · have hr_pos : 1 ≤ r.val := Nat.pos_of_ne_zero fun h => hr0 (Fin.ext h)
    have : r.val ∈ List.range' 1 31 := List.mem_range'.2 ⟨r.val - 1, by omega, by omega⟩
    simp [hr0, this]

theorem ops_nodup : ops.Nodup := by decide

theorem unpack_op_mem (ins : Instr) : (unpack ins).op ∈ ops := by
  cases ins with
  | rtype o => cases o <;> simp [unpack, ops]
  | rtypew o => cases o <;> simp [unpack, ops]
  | itype o => cases o <;> simp [unpack, ops]
  | shiftiop o => cases o <;> simp [unpack, ops]
  | shiftiwop o => cases o <;> simp [unpack, ops]
  | addiw => simp [unpack, ops]
  | utype o => cases o <;> simp [unpack, ops]
  | jal | jalr | fence | ecall | ebreak => simp [unpack, ops]
  | branch o => cases o <;> simp [unpack, ops]
  | load o => cases o <;> simp [unpack, ops]
  | store o => cases o <;> simp [unpack, ops]
  | mul o => cases o <;> simp [unpack, ops]
  | mulw o => cases o <;> simp [unpack, ops]

theorem tag_lt_64 {o : Op} (h : o ∈ ops) : o.tag < 64 := by
  have hlen : ops.length = 52 := by decide
  have hidx : ops.idxOf o < ops.length := List.idxOf_lt_length_of_mem h
  unfold Op.tag; omega

private theorem tag_inj_dec : ∀ o₁ ∈ ops, ∀ o₂ ∈ ops, o₁.tag = o₂.tag → o₁ = o₂ := by decide

theorem tag_inj {o₁ o₂ : Op} (h₁ : o₁ ∈ ops) (h₂ : o₂ ∈ ops) :
    o₁.tag = o₂.tag ↔ o₁ = o₂ :=
  ⟨tag_inj_dec o₁ h₁ o₂ h₂, fun h => h ▸ rfl⟩

private theorem oneOf_loop_spec (ms : Array Wire) :
    ∀ (os : List Op) (acc : Wire) (g : Net),
      let p := (forIn (m := Build) os acc (fun o cur => do
        let v1 ← Gate.bx cur ms[o.tag]!
        return ForInStep.yield v1)).run g
      PureSub g p.2 ∧ ∀ (v : Nat → Word) (curOp : Op),
        p.2.circuit.Sat [] v →
        curOp ∈ ops →
        (∀ o ∈ os, o ∈ ops) →
        os.Nodup →
        (∀ j < 64, v ms[j]! = if curOp.tag = j then BitVec.allOnes 64 else 0#64) →
        v p.1 = v acc ^^^ (if curOp ∈ os then BitVec.allOnes 64 else 0#64)
  | [], acc, g => ⟨PureSub.refl g, fun _ _ _ _ _ _ _ => by simp⟩
  | o :: os, acc, g => by
    simp only [List.forIn_cons]
    obtain ⟨hs1, hv1⟩ := bx_spec acc ms[o.tag]! g
    rcases hm1 : (Gate.bx acc ms[o.tag]!).run g with ⟨acc1, g1⟩; rw [hm1] at hs1 hv1; simp only [run_bind, hm1, run_pure]
    obtain ⟨hs2, hv2⟩ := oneOf_loop_spec ms os acc1 g1
    refine ⟨hs1.trans hs2, fun v curOp hsat hcur hos hnd hms => ?_⟩
    obtain ⟨hnot_in, hnd_tail⟩ := List.nodup_cons.1 hnd
    have ho_mem : o ∈ ops := hos o List.mem_cons_self
    rw [hv2 v curOp hsat hcur (fun x hx => hos x (List.mem_cons_of_mem _ hx)) hnd_tail hms,
        hv1 v (hs2.sat hsat), hms o.tag (tag_lt_64 ho_mem)]
    by_cases heq : curOp = o
    · subst heq
      simp [hnot_in]
    · have hneq : ¬ (curOp.tag = o.tag) := fun h => heq ((tag_inj hcur ho_mem).1 h)
      simp [heq, hneq, List.mem_cons]

theorem oneOf_spec (ms : Array Wire) (os : List Op)
    (hos : ∀ o ∈ os, o ∈ ops) (hnd : os.Nodup) (g : Net) :
    let p := (Gate.oneOf ms os).run g
    PureSub g p.2 ∧ ∀ (v : Nat → Word) (curOp : Op),
      p.2.circuit.Sat [] v → WireEnv v →
      curOp ∈ ops →
      (∀ j < 64, v ms[j]! = if curOp.tag = j then BitVec.allOnes 64 else 0#64) →
      v p.1 = bit (decide (curOp ∈ os)) := by
  unfold Gate.oneOf
  dsimp only
  obtain ⟨hs1, hv1⟩ := oneOf_loop_spec ms os Gate.zero g
  rcases hm1 : (forIn (m := Build) os Gate.zero (fun o cur => do
    let v1 ← Gate.bx cur ms[o.tag]!; return ForInStep.yield v1)).run g with ⟨m, g1⟩
  rw [hm1] at hs1 hv1
  simp only [run_bind, hm1]
  obtain ⟨hs2, hv2⟩ := mask_spec m 1 g1
  refine ⟨hs1.trans hs2, fun v curOp hsat henv hcur hms => ?_⟩
  rw [hv2 v hsat, hv1 v curOp (hs2.sat hsat) hcur hos hnd hms, henv.zero_eq, BitVec.zero_xor]
  by_cases hm : curOp ∈ os <;> simp [hm, bit]

/-! ## 4. Memory & ROM Port Soundness (`Ports.lean`) -/

/-- Port link obligations for a `Net`'s `rom` lines against `elfRomTable e`. The lookup is asked
only of an enable word that is one: a link whose ports fire on bit 0 of the enable word says
nothing of a word that is two. -/
def RomPortsOk (e : Elf) (v : Nat → Word) (lines : List (List Wire)) : Prop :=
  ∀ p ∈ lines, match p with
    | [enW, tagW, baseW, rdW] =>
      v enW = 1#64 → ∃ entry ∈ elfRomTable e,
        v tagW = 1#64 ∧ v baseW = entry.base ∧ v rdW = entry.word
    | _ => False

/-- Port link obligations for a `Net`'s `mem` lines against a Twist RAM trace `memOps`. -/
def MemPortsOk (memOps : List Arx.PW) (v : Nat → Word) (lines : List (List Wire)) : Prop :=
  ∀ p ∈ lines, match p with
    | [enW, clkW, baseW, rdW, wrW] =>
      v enW = 1#64 → memOps[(v clkW).toNat]? = some ⟨v baseW, v rdW, v wrW⟩
    | _ => False

theorem romPortsOk_disabled (e : Elf) :
    RomPortsOk e (fun _ => 0#64) [[0, 1, 2, 3]] := by
  intro p hp
  rcases List.mem_singleton.1 hp with rfl
  intro h; exact absurd h (by decide)

theorem memPortsOk_disabled (op : Arx.PW) :
    MemPortsOk [op] (fun _ => 0#64) [[0, 1, 2, 3, 4]] := by
  intro p hp
  rcases List.mem_singleton.1 hp with rfl
  intro h; exact absurd h (by decide)

theorem RomPortsOk.mono {e : Elf} {v : Nat → Word} {l₀ l₁ : List (List Wire)}
    (hpre : l₀ <+: l₁) (hok : RomPortsOk e v l₁) : RomPortsOk e v l₀ := by
  obtain ⟨t, rfl⟩ := hpre
  exact fun p hp => hok p (List.mem_append_left _ hp)

theorem MemPortsOk.mono {memOps : List Arx.PW} {v : Nat → Word} {l₀ l₁ : List (List Wire)}
    (hpre : l₀ <+: l₁) (hok : MemPortsOk memOps v l₁) : MemPortsOk memOps v l₀ := by
  obtain ⟨t, rfl⟩ := hpre
  exact fun p hp => hok p (List.mem_append_left _ hp)

theorem portRun_take {e : Elf} {memOps : List Arx.PW} (c : Nat)
    (hrun : Arx.PortRun e.portKey e.imageByte memOps) :
    Arx.PortRun e.portKey e.imageByte (memOps.take c) := by
  rw [← List.take_append_drop c memOps] at hrun
  exact (Arx.PortRun.append.1 hrun).1

theorem portRun_at_index {e : Elf} {memOps : List Arx.PW} {c : Nat} {op : Arx.PW}
    (hrun : Arx.PortRun e.portKey e.imageByte memOps)
    (hget : memOps[c]? = some op) :
    c + 1 ≤ memOps.length ∧
    e.portKey op.key = true ∧
    op.key &&& 7#64 = 0#64 ∧
    op.rd = (Arx.portMem e.imageByte (memOps.take c)).read64 op.key ∧
    Arx.portMem e.imageByte (memOps.take (c + 1)) =
      (Arx.portMem e.imageByte (memOps.take c)).write64 op.key op.wr := by
  obtain ⟨hc_lt, hop_eq⟩ := List.getElem?_eq_some_iff.1 hget
  have hsplit : memOps = memOps.take c ++ (op :: memOps.drop (c + 1)) := by
    rw [← hop_eq, ← List.drop_eq_getElem_cons hc_lt, List.take_append_drop]
  have hrun' := hrun
  rw [hsplit] at hrun'
  obtain ⟨_, htail⟩ := Arx.PortRun.append.1 hrun'
  obtain ⟨hok, hal, hrd, _⟩ := htail
  have htake_succ : memOps.take (c + 1) = memOps.take c ++ [op] := by
    rw [List.take_succ_eq_append_getElem hc_lt, hop_eq]
  refine ⟨by omega, hok, hal, hrd, ?_⟩
  rw [htake_succ, Arx.portMem_append]
  rfl

private theorem xor_and_xor_eq_merge (rd m p : Word) :
    rd ^^^ (m &&& (rd ^^^ p)) = (rd &&& ~~~m) ||| (p &&& m) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases rd.getLsbD i <;> cases m.getLsbD i <;> cases p.getLsbD i <;> rfl

set_option maxHeartbeats 800000 in
theorem cell_spec (active store base bits payload : Wire) (g : Net) :
    let p := (Gate.cell active store base bits payload).run g
    NetSub g p.2 ∧
    p.2.text = g.text ∧ p.2.ins = g.ins ∧ p.2.outs = g.outs ∧
    ∀ (e : Elf) (memOps : List Arx.PW) (v : Nat → Word) (actB stB : Bool),
      p.2.circuit.Sat [] v → WireEnv v →
      RomPortsOk e v p.2.rom.toList →
      MemPortsOk memOps v p.2.mem.toList →
      Arx.PortRun e.portKey e.imageByte memOps →
      v active = bit actB → v store = bit stB →
      (v g.clock).toNat ≤ memOps.length →
      let c := (v g.clock).toNat
      let c' := (v p.2.clock).toNat
      let M := Arx.portMem e.imageByte (memOps.take c)
      let M' := Arx.portMem e.imageByte (memOps.take c')
      c' ≤ memOps.length ∧
      (actB = false → c' = c ∧ M' = M) ∧
      (actB = true →
        v p.1 = M.read64 (v base) ∧
        (stB = false → v bits = 0#64 → M' = M) ∧
        (stB = true →
          e.portKey (v base) = true ∧
          v base &&& 7#64 = 0#64 ∧
          c' = c + 1 ∧
          M' = M.write64 (v base) ((M.read64 (v base) &&& ~~~(v bits)) ||| (v payload &&& v bits)))) := by
  unfold Gate.cell
  obtain ⟨hs1, _, _⟩ := fresh_sub (fun f => f.cells[f.atW base]?.getD (f.elf.cell (f.atW base))) g
  rw [run_bind]; rcases h1 : (Gate.fresh _).run g with ⟨rd, g1⟩; rw [h1] at hs1; dsimp only
  obtain ⟨hs2, _, _⟩ := fresh_sub (fun f => bit (f.atW active == 1 && f.atW store == 0 && !f.elf.portKey (f.atW base))) g1
  rw [run_bind]; rcases h2 : (Gate.fresh _).run g1 with ⟨rom, g2⟩; rw [h2] at hs2; dsimp only
  obtain ⟨hs3, hv3⟩ := boolean_spec rom g2
  rw [run_bind]; rcases h3 : (Gate.boolean rom).run g2 with ⟨_, g3⟩; rw [h3] at hs3 hv3; dsimp only
  obtain ⟨hs4, hv4⟩ := band_spec active rom g3
  rw [run_bind]; rcases h4 : (Gate.band active rom).run g3 with ⟨ar, g4⟩; rw [h4] at hs4 hv4; dsimp only
  obtain ⟨hs5, hv5⟩ := same_spec ar rom g4
  rw [run_bind]; rcases h5 : (Gate.same ar rom).run g4 with ⟨_, g5⟩; rw [h5] at hs5 hv5; dsimp only
  obtain ⟨hs6, hv6⟩ := band_spec store rom g5
  rw [run_bind]; rcases h6 : (Gate.band store rom).run g5 with ⟨sr, g6⟩; rw [h6] at hs6 hv6; dsimp only
  obtain ⟨hs7, hv7⟩ := same_spec sr Gate.zero g6
  rw [run_bind]; rcases h7 : (Gate.same sr Gate.zero).run g6 with ⟨_, g7⟩; rw [h7] at hs7 hv7; dsimp only
  obtain ⟨hs8, hv8⟩ := bx_spec active rom g7
  rw [run_bind]; rcases h8 : (Gate.bx active rom).run g7 with ⟨ram, g8⟩; rw [h8] at hs8 hv8; dsimp only
  obtain ⟨hs9, hv9⟩ := bx_spec rd payload g8
  rw [run_bind]; rcases h9 : (Gate.bx rd payload).run g8 with ⟨rdp, g9⟩; rw [h9] at hs9 hv9; dsimp only
  obtain ⟨hs10, hv10⟩ := band_spec bits rdp g9
  rw [run_bind]; rcases h10 : (Gate.band bits rdp).run g9 with ⟨brdp, g10⟩; rw [h10] at hs10 hv10; dsimp only
  obtain ⟨hs11, hv11⟩ := bx_spec rd brdp g10
  rw [run_bind]; rcases h11 : (Gate.bx rd brdp).run g10 with ⟨wr, g11⟩; rw [h11] at hs11 hv11; dsimp only
  rw [run_bind, run_get]; dsimp only
  obtain ⟨hs12, hv12⟩ := add_checked_spec g11.clock ram g11
  rw [run_bind]; rcases h12 : (Gate.add g11.clock ram true).run g11 with ⟨next, g12⟩; rw [h12] at hs12 hv12
  dsimp only
  rw [run_bind, run_modify]; dsimp only
  rw [run_bind]
  let g13 : Net := {g12 with
    clock := next
    rom := g12.rom.push [rom, Gate.en, base, rd]
    mem := g12.mem.push [ram, g11.clock, base, rd, wr]}
  have hs13 : NetSub g12 g13 :=
    ⟨fun _ h => h, fun _ h => h, List.prefix_refl _,
     ⟨[[rom, Gate.en, base, rd]], by simp [g13, Array.toList_push]⟩,
     ⟨[[ram, g11.clock, base, rd, wr]], by simp [g13, Array.toList_push]⟩,
     List.prefix_refl _, List.prefix_refl _⟩
  let cellAct : Frame → Frame := fun f =>
    if f.atW ram == 0 then f else
    let k := f.atW base
    let v := f.atW wr
    {f with
      bad := f.bad || !f.elf.portKey k
      cells := f.cells.insert k v
      trace := f.trace.push ⟨k, f.atW rd, v⟩}
  have hs14 := act_sub cellAct g13
  rcases h14 : (Gate.act cellAct).run g13 with ⟨_, g14⟩; rw [h14] at hs14; simp only [run_pure]
  have hPure11 : PureSub g g11 :=
    hs1.trans <| hs2.trans <| hs3.trans <| hs4.trans <| hs5.trans <| hs6.trans <|
    hs7.trans <| hs8.trans <| hs9.trans <| hs10.trans hs11
  have hPure12 : PureSub g g12 := hPure11.trans hs12
  have hSubAll : NetSub g g14 := hPure12.toNetSub.trans (hs13.trans hs14.toNetSub)
  refine ⟨hSubAll,
    hs14.text_eq.trans hPure12.text_eq,
    hs14.ins_eq.trans hPure12.ins_eq,
    hs14.outs_eq.trans hPure12.outs_eq,
    fun e memOps v actB stB hsat henv hRomOk hMemOk hrun hact hst hc_le => ?_⟩
  have hsat12 : g12.circuit.Sat [] v := hs13.sat (hs14.sat hsat)
  have s11 := hs12.sat hsat12
  have s10 := hs11.sat s11
  have s9  := hs10.sat s10
  have s8  := hs9.sat s9
  have s7  := hs8.sat s8
  have s6  := hs7.sat s7
  have s5  := hs6.sat s6
  have s4  := hs5.sat s5
  have s3  := hs4.sat s4
  obtain ⟨romB, hrom⟩ := hv3 v s3
  have har : bit actB &&& bit romB = bit romB := by
    rw [← hact, ← hrom, ← hv4 v s4, hv5 v s5]
  have hsr : bit stB &&& bit romB = 0#64 := by
    rw [← hst, ← hrom, ← hv6 v s6, hv7 v s7, henv.zero_eq]
  have hvram : v ram = bit actB ^^^ bit romB := by
    rw [hv8 v s8, hact, hrom]
  have hvwr : v wr = (v rd &&& ~~~(v bits)) ||| (v payload &&& v bits) := by
    rw [hv11 v s11, hv10 v s10, hv9 v s9, xor_and_xor_eq_merge]
  have hclk11 : g11.clock = g.clock := hPure11.clock_eq
  have hclk14 : g14.clock = next := hs14.clock_eq
  have hnext_nat : (v next).toNat = (v g.clock).toNat + (v ram).toNat := by
    rw [← hclk11, ← (hv12 v hsat12).2]
  rw [hclk14]
  cases actB with
  | false =>
    have hromF : romB = false := by cases romB <;> first | rfl | exact absurd har (by decide)
    subst hromF
    have hram0 : v ram = 0#64 := hvram
    have hc' : (v next).toNat = (v g.clock).toNat := by rw [hnext_nat, hram0]; rfl
    exact ⟨by omega, fun _ => ⟨hc', by rw [hc']⟩, fun h => nomatch h⟩
  | true =>
    cases romB with
    | true =>
      have hstF : stB = false := by cases stB <;> first | rfl | exact absurd hsr (by decide)
      have hram0 : v ram = 0#64 := hvram
      have hc' : (v next).toNat = (v g.clock).toNat := by rw [hnext_nat, hram0]; rfl
      have hrom_mem : [rom, Gate.en, base, rd] ∈ g14.rom.toList := by
        rw [hs14.rom_eq]; simp [g13, Array.toList_push]
      have hrom_nz : v rom = 1#64 := hrom
      obtain ⟨entry, hentry, _, hbase_eq, hrd_eq⟩ := hRomOk [rom, Gate.en, base, rd] hrom_mem hrom_nz
      obtain ⟨hal, hpkF, hword⟩ := elfRomTable_mem_spec hentry
      have hrun_pre := portRun_take (v g.clock).toNat hrun
      have hinv := romCell_invariant_of_portRun hal hpkF (memOps.take (v g.clock).toNat) e.imageByte hrun_pre
      have hrd_val : v rd = (Arx.portMem e.imageByte (memOps.take (v g.clock).toNat)).read64 (v base) := by
        rw [hrd_eq, hword, hbase_eq]
        exact hinv.symm
      exact ⟨(by omega : (v next).toNat ≤ memOps.length), (fun h => Bool.noConfusion h),
        fun _ => ⟨hrd_val, fun _ _ => by rw [hc'], fun h => absurd h (by simp [hstF])⟩⟩
    | false =>
      have hram1 : v ram = 1#64 := hvram
      have hc' : (v next).toNat = (v g.clock).toNat + 1 := by rw [hnext_nat, hram1]; rfl
      have hmem_in : [ram, g11.clock, base, rd, wr] ∈ g14.mem.toList := by
        rw [hs14.mem_eq]; simp [g13, Array.toList_push]
      have hram_nz : v ram = 1#64 := hram1
      have hget : memOps[(v g.clock).toNat]? = some ⟨v base, v rd, v wr⟩ := by
        rw [← hclk11]
        exact hMemOk [ram, g11.clock, base, rd, wr] hmem_in hram_nz
      obtain ⟨hc1_le, hpk, hal, hrd_val, hmem_step⟩ := portRun_at_index hrun hget
      dsimp only at hrd_val hmem_step
      refine ⟨(by omega : (v next).toNat ≤ memOps.length), (fun h => Bool.noConfusion h), fun _ => ⟨hrd_val, ?_, ?_⟩⟩
      · intro _ hbits0
        rw [hc', hmem_step, hvwr, hbits0]
        rw [BitVec.not_zero, BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero, hrd_val]
        exact write64_read64_self (Arx.portMem e.imageByte (memOps.take (v g.clock).toNat)) (v base)
      · intro _
        rw [hc', hmem_step, hvwr, hrd_val]
        exact ⟨hpk, hal, rfl, rfl⟩

private theorem invOff_mod8 {d : Nat} (hd1 : 1 ≤ d) (hd8 : d < 8) :
    ((-(BitVec.ofNat 64 d)).extractLsb' 0 3).toNat = 8 - d := by
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem crosses_eq_straddles {d bytes : Nat} (hd8 : d < 8) (hb1 : 1 ≤ bytes) (hb8 : bytes ≤ 8) :
    (bit (BitVec.ofNat 64 d != 0#64) &&&
      bit ((widthMask bytes >>> (8 * ((-(BitVec.ofNat 64 d)).extractLsb' 0 3).toNat)) != 0#64)) =
    bit (straddles d bytes) := by
  by_cases hd0 : d = 0
  · subst hd0
    have hns : straddles 0 bytes = false := by simp [straddles]; omega
    simp [hns, bit]
  · have hd1 : 1 ≤ d := by omega
    rw [invOff_mod8 hd1 hd8]
    have hnz_d : (BitVec.ofNat 64 d != 0#64) = true := by
      apply bne_iff_ne.2; intro h
      have := congrArg BitVec.toNat h
      simp [Nat.mod_eq_of_lt (show d < 2 ^ 64 by omega)] at this; omega
    rw [hnz_d]
    have hsh : ((widthMask bytes >>> (8 * (8 - d))) != 0#64) = straddles d bytes := by
      by_cases hstr : d + bytes > 8
      · have hsT : straddles d bytes = true := decide_eq_true hstr
        rw [hsT]
        apply bne_iff_ne.2; intro h0
        have hb := congrArg (fun w => w.getLsbD 0) h0
        simp only [BitVec.getLsbD_ushiftRight, Nat.add_zero, BitVec.getLsbD_zero] at hb
        rw [widthMask_getLsbD hb1 hb8 (8 * (8 - d)) (by omega)] at hb
        simp [show 8 * (8 - d) < 8 * bytes by omega] at hb
      · have hsF : straddles d bytes = false := decide_eq_false hstr
        rw [hsF]
        apply bne_eq_false_iff_eq.2
        apply BitVec.eq_of_getLsbD_eq; intro i _
        rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
        by_cases hsum : 8 * (8 - d) + i < 64
        · rw [widthMask_getLsbD hb1 hb8 _ hsum]
          exact decide_eq_false (by omega)
        · exact BitVec.getLsbD_of_ge _ _ (by omega)
    rw [hsh]
    cases straddles d bytes <;> rfl

private theorem rawLoad_xor_eq {rd₀ rd₁ : Word} {d : Nat} (hd1 : 1 ≤ d) (hd8 : d < 8)
    (strad : Bool) :
    (rd₀ >>> (8 * d)) ^^^ (if strad then rd₁ <<< (8 * (8 - d)) else 0#64) =
      rawLoad rd₀ rd₁ d strad := by
  unfold rawLoad
  cases strad with
  | false => simp
  | true =>
    simp only [↓reduceIte, show 8 * (8 - d) = 64 - 8 * d by omega]
    have hdisj : (rd₀ >>> (8 * d)) &&& (rd₁ <<< (64 - 8 * d)) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
      by_cases hlt : i < 64 - 8 * d
      · simp [hi, hlt]
      · rw [BitVec.getLsbD_of_ge rd₀ _ (by omega), Bool.false_and]
    exact (Arx.or_of_and_zero hdisj).symm

private theorem store_rom_disjoint_of_portKeys {e : Elf} {addr : Word} {w : SWidth}
    (hk₀ : e.portKey (alignBase addr) = true)
    (hk₁ : e.portKey (highBase (alignBase addr) (byteOff addr) w.bytes) = true) :
    ∀ j < w.bytes, (e.romByte (addr + BitVec.ofNat 64 j)).isSome = false := by
  intro j hj
  have hoff := byteOff_lt addr
  have hb8 := Arx.bytes_le8 w
  by_cases hlo : byteOff addr + j < 8
  · have hEq : addr + BitVec.ofNat 64 j = alignBase addr + BitVec.ofNat 64 (byteOff addr + j) := by
      calc addr + BitVec.ofNat 64 j
          = (alignBase addr + BitVec.ofNat 64 (byteOff addr)) + BitVec.ofNat 64 j := by rw [alignBase_add_off]
        _ = alignBase addr + BitVec.ofNat 64 (byteOff addr + j) := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
    rw [hEq]
    cases hrom : (e.romByte (alignBase addr + BitVec.ofNat 64 (byteOff addr + j))).isSome
    · rfl
    · exfalso
      exact Arx.portKey_far hk₀ hrom (by rw [Arx.add_ofNat_sub _ _ (by omega)]; exact hlo)
  · have hstr : straddles (byteOff addr) w.bytes = true := by
      simp only [straddles, decide_eq_true_eq]; omega
    rw [highBase, ite_eq_left hstr] at hk₁
    have hhi : byteOff addr + j - 8 < 8 := by omega
    have hEq : addr + BitVec.ofNat 64 j =
        (alignBase addr + 8#64) + BitVec.ofNat 64 (byteOff addr + j - 8) := by
      calc addr + BitVec.ofNat 64 j
          = (alignBase addr + BitVec.ofNat 64 (byteOff addr)) + BitVec.ofNat 64 j := by rw [alignBase_add_off]
        _ = alignBase addr + (8#64 + BitVec.ofNat 64 (byteOff addr + j - 8)) := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
            have h8 : (8#64 : Word).toNat = 8 := rfl
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h8]; omega
        _ = (alignBase addr + 8#64) + BitVec.ofNat 64 (byteOff addr + j - 8) := by rw [← BitVec.add_assoc]
    rw [hEq]
    cases hrom : (e.romByte ((alignBase addr + 8#64) + BitVec.ofNat 64 (byteOff addr + j - 8))).isSome
    · rfl
    · exfalso
      exact Arx.portKey_far hk₁ hrom (by rw [Arx.add_ofNat_sub _ _ (by omega)]; exact hhi)

set_option maxHeartbeats 800000 in
theorem access_spec (active store addr width value : Wire) (known : Option Nat) (g : Net) :
    let p := (Gate.access active store addr width value known).run g
    NetSub g p.2 ∧
    p.2.text = g.text ∧ p.2.ins = g.ins ∧ p.2.outs = g.outs ∧
    ∀ (e : Elf) (memOps : List Arx.PW) (v : Nat → Word) (actB stB : Bool),
      p.2.circuit.Sat [] v → WireEnv v →
      RomPortsOk e v p.2.rom.toList →
      MemPortsOk memOps v p.2.mem.toList →
      Arx.PortRun e.portKey e.imageByte memOps →
      v active = bit actB → v store = bit stB →
      (v g.clock).toNat ≤ memOps.length →
      let c := (v g.clock).toNat
      let c' := (v p.2.clock).toNat
      let M := Arx.portMem e.imageByte (memOps.take c)
      let M' := Arx.portMem e.imageByte (memOps.take c')
      c' ≤ memOps.length ∧
      (actB = false → c' = c ∧ M' = M) ∧
      (actB = true → stB = false →
        ∀ (op : LOp), v width = widthMask op.width.bytes →
          (∀ d, known = some d → d + op.width.bytes ≤ 8) →
          op.ext (v p.1) = op.load M (v addr) ∧ M' = M) ∧
      (actB = true → stB = true →
        ∀ (w : SWidth), v width = widthMask w.bytes →
          (∀ d, known = some d → d + w.bytes ≤ 8) →
          M' = w.store M (v addr) (v value) ∧
          (∀ j < w.bytes, (e.romByte (v addr + BitVec.ofNat 64 j)).isSome = false)) := by
  cases known with
  | some d =>
    by_cases hd8 : d < 8
    · have hd56 : 8 * d < 64 := by omega
      unfold Gate.access
      obtain ⟨hs1, hv1⟩ := mask_spec addr (~~~7) g
      rw [run_bind]; rcases h1 : (Gate.mask addr (~~~7)).run g with ⟨base, g1⟩; rw [h1] at hs1 hv1; dsimp only
      obtain ⟨hs2, hv2⟩ := mask_spec addr 7 g1
      rw [run_bind]; rcases h2 : (Gate.mask addr 7).run g1 with ⟨off, g2⟩; rw [h2] at hs2 hv2; dsimp only
      obtain ⟨hs3, hv3⟩ := gated_spec store width g2
      rw [run_bind]; rcases h3 : (Gate.gated store width).run g2 with ⟨wrMask, g3⟩; rw [h3] at hs3 hv3; dsimp only
      obtain ⟨hs4, hv4⟩ := shift_spec .slli wrMask (8 * d) hd56 g3
      rw [run_bind]; rcases h4 : (Gate.shift .slli wrMask (8 * d)).run g3 with ⟨bitsW, g4⟩; rw [h4] at hs4 hv4; dsimp only
      obtain ⟨hs5, hv5⟩ := shift_spec .slli value (8 * d) hd56 g4
      rw [run_bind]; rcases h5 : (Gate.shift .slli value (8 * d)).run g4 with ⟨payW, g5⟩; rw [h5] at hs5 hv5; dsimp only
      obtain ⟨hs6, htx6, hin6, hou6, hcell⟩ := cell_spec active store base bitsW payW g5
      rw [run_bind]; rcases h6 : (Gate.cell active store base bitsW payW).run g5 with ⟨lo, g6⟩; rw [h6] at hs6 htx6 hin6 hou6 hcell; dsimp only
      obtain ⟨hs7, hv7⟩ := shift_spec .srli lo (8 * d) hd56 g6
      rw [run_bind]; rcases h7 : (Gate.shift .srli lo (8 * d)).run g6 with ⟨aW, g7⟩; rw [h7] at hs7 hv7; dsimp only
      obtain ⟨hs8, hv8⟩ := lit_spec (BitVec.ofNat 64 d) g7
      rw [run_bind]; rcases h8 : (Gate.lit (BitVec.ofNat 64 d)).run g7 with ⟨dW, g8⟩; rw [h8] at hs8 hv8; dsimp only
      obtain ⟨hs9, hv9⟩ := same_spec off dW g8
      rw [run_bind]; rcases h9 : (Gate.same off dW).run g8 with ⟨_, g9⟩; rw [h9] at hs9 hv9; simp only [run_pure]
      have hPre5 : PureSub g g5 := hs1.trans (hs2.trans (hs3.trans (hs4.trans hs5)))
      have hPost6 : PureSub g6 g9 := hs7.trans (hs8.trans hs9)
      refine ⟨hPre5.toNetSub.trans (hs6.trans hPost6.toNetSub),
        hPost6.text_eq.trans (htx6.trans hPre5.text_eq),
        hPost6.ins_eq.trans (hin6.trans hPre5.ins_eq),
        hPost6.outs_eq.trans (hou6.trans hPre5.outs_eq),
        fun e memOps v actB stB hsat henv hRom hMem hrun hact hst hc_le => ?_⟩
      have s8 := hs9.sat hsat
      have s7 := hs8.sat s8
      have s6 := hs7.sat s7
      have s5 := hs6.sat s6
      have s4 := hs5.sat s5
      have s3 := hs4.sat s4
      have s2 := hs3.sat s3
      have s1 := hs2.sat s2
      have hRom6 : RomPortsOk e v g6.rom.toList := hPost6.rom_eq ▸ hRom
      have hMem6 : MemPortsOk memOps v g6.mem.toList := hPost6.mem_eq ▸ hMem
      obtain ⟨hc'_le, hdis, hon⟩ := hcell e memOps v actB stB s6 henv hRom6 hMem6 hrun hact hst
        (by rw [hPre5.clock_eq]; exact hc_le)
      dsimp only at hc'_le hdis hon ⊢
      rw [hPre5.clock_eq] at hdis hon
      rw [hPost6.clock_eq]
      have hvbase : v base = alignBase (v addr) := hv1 v s1
      have hd_eq : d = byteOff (v addr) := by
        have hoff_eq : v off = BitVec.ofNat 64 d := (hv9 v hsat).trans (hv8 v s8 henv)
        rw [hv2 v s2, show (7 : Word) = 7#64 from rfl, ← ofNat_byteOff] at hoff_eq
        have hnat := congrArg BitVec.toNat hoff_eq
        have hb_lt := byteOff_lt (v addr)
        simpa [Nat.mod_eq_of_lt (show byteOff (v addr) < 2 ^ 64 by omega),
               Nat.mod_eq_of_lt (show d < 2 ^ 64 by omega)] using hnat.symm
      refine ⟨hc'_le, hdis, ?_, ?_⟩
      · intro hactT hstF op hwidth hfit_fn
        have hfit : byteOff (v addr) + op.width.bytes ≤ 8 := hd_eq ▸ hfit_fn d rfl
        obtain ⟨hlo_rd, hload_m, _⟩ := hon hactT
        have hbits0 : v bitsW = 0#64 := by
          rw [hv4 v s4, hv3 v stB s3 henv.zero_eq hst, hstF]; simp [Arx.shV]
        have hm_eq := hload_m hstF hbits0
        have ha_val : v aW = ((Arx.portMem e.imageByte (memOps.take (v g.clock).toNat)).read64 (alignBase (v addr))) >>> (8 * byteOff (v addr)) := by
          rw [hv7 v s7, hlo_rd, hvbase, hd_eq]; rfl
        rw [ha_val]
        refine ⟨?_, hm_eq⟩
        symm
        apply Arx.load_of_bytes op _ (v addr) _ (byteOff (v addr))
        intro i hi
        rw [Arx.byte_read64 _ _ _ (by omega)]
        have hAddrEq : v addr + BitVec.ofNat 64 i = alignBase (v addr) + BitVec.ofNat 64 (byteOff (v addr) + i) := by
          calc v addr + BitVec.ofNat 64 i
              = (alignBase (v addr) + BitVec.ofNat 64 (byteOff (v addr))) + BitVec.ofNat 64 i := by rw [alignBase_add_off]
            _ = alignBase (v addr) + BitVec.ofNat 64 (byteOff (v addr) + i) := by
                rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
        rw [hAddrEq]
      · intro hactT hstT w hwidth hfit_fn
        have hfit : byteOff (v addr) + w.bytes ≤ 8 := hd_eq ▸ hfit_fn d rfl
        have hstrF : straddles (byteOff (v addr)) w.bytes = false := by
          simp only [straddles, decide_eq_false_iff_not]; omega
        obtain ⟨_, _, hst_m⟩ := hon hactT
        obtain ⟨hpk, _, _, hm'⟩ := hst_m hstT
        have hbits_eq : v bitsW = maskLo (byteOff (v addr)) w.bytes := by
          rw [hv4 v s4, hv3 v stB s3 henv.zero_eq hst, ite_eq_left hstT, hwidth, hd_eq]; rfl
        have hpay_eq : v payW = (v value) <<< (8 * byteOff (v addr)) := by
          rw [hv5 v s5, hd_eq]; rfl
        rw [hvbase, hbits_eq, hpay_eq] at hm'
        rw [hvbase] at hpk
        have hmem_eq := byteStore_mem_eq (Arx.portMem e.imageByte (memOps.take (v g.clock).toNat)) (v addr) w (v value)
        dsimp only at hmem_eq
        have hb1 : highBase (alignBase (v addr)) (byteOff (v addr)) w.bytes = alignBase (v addr) := by
          simp [highBase, hstrF]
        rw [hb1, RvLift.Isa.Mem.read64_write64, mergeHi_not_straddles _ _ hstrF, write64_idem] at hmem_eq
        refine ⟨hm'.trans hmem_eq, ?_⟩
        exact store_rom_disjoint_of_portKeys hpk (by rwa [hb1])
    · unfold Gate.access
      obtain ⟨hs1, _⟩ := mask_spec addr (~~~7) g
      rw [run_bind]; rcases h1 : (Gate.mask addr (~~~7)).run g with ⟨base, g1⟩; rw [h1] at hs1; dsimp only
      obtain ⟨hs2, _⟩ := mask_spec addr 7 g1
      rw [run_bind]; rcases h2 : (Gate.mask addr 7).run g1 with ⟨off, g2⟩; rw [h2] at hs2; dsimp only
      obtain ⟨hs3, _⟩ := gated_spec store width g2
      rw [run_bind]; rcases h3 : (Gate.gated store width).run g2 with ⟨wrMask, g3⟩; rw [h3] at hs3; dsimp only
      have hsh4 : Gate.shift .slli wrMask (8 * d) = Gate.sh wrMask (.sll (8 * d).toUInt8) := rfl
      rw [run_bind, hsh4]
      obtain ⟨hs4, _, _, _⟩ := sh_spec wrMask (.sll (8 * d).toUInt8) g3
      rcases h4 : (Gate.sh wrMask (.sll (8 * d).toUInt8)).run g3 with ⟨bitsW, g4⟩; rw [h4] at hs4; dsimp only
      have hsh5 : Gate.shift .slli value (8 * d) = Gate.sh value (.sll (8 * d).toUInt8) := rfl
      rw [run_bind, hsh5]
      obtain ⟨hs5, _, _, _⟩ := sh_spec value (.sll (8 * d).toUInt8) g4
      rcases h5 : (Gate.sh value (.sll (8 * d).toUInt8)).run g4 with ⟨payW, g5⟩; rw [h5] at hs5; dsimp only
      obtain ⟨hs6, htx6, hin6, hou6, hcell⟩ := cell_spec active store base bitsW payW g5
      rw [run_bind]; rcases h6 : (Gate.cell active store base bitsW payW).run g5 with ⟨lo, g6⟩; rw [h6] at hs6 htx6 hin6 hou6 hcell; dsimp only
      have hsh7 : Gate.shift .srli lo (8 * d) = Gate.sh lo (.srl (8 * d).toUInt8) := rfl
      rw [run_bind, hsh7]
      obtain ⟨hs7, _, _, _⟩ := sh_spec lo (.srl (8 * d).toUInt8) g6
      rcases h7 : (Gate.sh lo (.srl (8 * d).toUInt8)).run g6 with ⟨aW, g7⟩; rw [h7] at hs7; dsimp only
      obtain ⟨hs8, _⟩ := lit_spec (BitVec.ofNat 64 d) g7
      rw [run_bind]; rcases h8 : (Gate.lit (BitVec.ofNat 64 d)).run g7 with ⟨dW, g8⟩; rw [h8] at hs8; dsimp only
      obtain ⟨hs9, _⟩ := same_spec off dW g8
      rw [run_bind]; rcases h9 : (Gate.same off dW).run g8 with ⟨_, g9⟩; rw [h9] at hs9; simp only [run_pure]
      have hPre5 : PureSub g g5 := hs1.trans (hs2.trans (hs3.trans (hs4.trans hs5)))
      have hPost6 : PureSub g6 g9 := hs7.trans (hs8.trans hs9)
      refine ⟨hPre5.toNetSub.trans (hs6.trans hPost6.toNetSub),
        hPost6.text_eq.trans (htx6.trans hPre5.text_eq),
        hPost6.ins_eq.trans (hin6.trans hPre5.ins_eq),
        hPost6.outs_eq.trans (hou6.trans hPre5.outs_eq),
        fun e memOps v actB stB hsat henv hRom hMem hrun hact hst hc_le => ?_⟩
      obtain ⟨hc'_le, hdis, _⟩ := hcell e memOps v actB stB (hPost6.sat hsat) henv
        (hPost6.rom_eq ▸ hRom) (hPost6.mem_eq ▸ hMem) hrun hact hst (by rw [hPre5.clock_eq]; exact hc_le)
      dsimp only at hc'_le hdis ⊢
      rw [hPre5.clock_eq] at hdis
      rw [hPost6.clock_eq]
      refine ⟨hc'_le, hdis, fun _ _ op _ hfit => ?_, fun _ _ w _ hfit => ?_⟩
      · have := hfit d rfl; have := Arx.bytes_pos op.width; omega
      · have := hfit d rfl; have := Arx.bytes_pos w; omega
  | none =>
    unfold Gate.access
    obtain ⟨hs1, hv1⟩ := mask_spec addr (~~~7) g
    rw [run_bind]; rcases h1 : (Gate.mask addr (~~~7)).run g with ⟨base, g1⟩; rw [h1] at hs1 hv1; dsimp only
    obtain ⟨hs2, hv2⟩ := mask_spec addr 7 g1
    rw [run_bind]; rcases h2 : (Gate.mask addr 7).run g1 with ⟨off, g2⟩; rw [h2] at hs2 hv2; dsimp only
    obtain ⟨hs3, hv3⟩ := gated_spec store width g2
    rw [run_bind]; rcases h3 : (Gate.gated store width).run g2 with ⟨wrMask, g3⟩; rw [h3] at hs3 hv3; dsimp only
    obtain ⟨hs4, hv4⟩ := barrel3x8_spec .slli wrMask off g3
    rw [run_bind]; rcases h4 : (Gate.barrel .slli wrMask off 3 8).run g3 with ⟨bitsLo, g4⟩; rw [h4] at hs4 hv4; dsimp only
    obtain ⟨hs5, hv5⟩ := barrel3x8_spec .slli value off g4
    rw [run_bind]; rcases h5 : (Gate.barrel .slli value off 3 8).run g4 with ⟨payLo, g5⟩; rw [h5] at hs5 hv5; dsimp only
    obtain ⟨hs6, htx6, hin6, hou6, hcellLo⟩ := cell_spec active store base bitsLo payLo g5
    rw [run_bind]; rcases h6 : (Gate.cell active store base bitsLo payLo).run g5 with ⟨lo, g6⟩; rw [h6] at hs6 htx6 hin6 hou6 hcellLo; dsimp only
    obtain ⟨hs7, hv7⟩ := barrel3x8_spec .srli lo off g6
    rw [run_bind]; rcases h7 : (Gate.barrel .srli lo off 3 8).run g6 with ⟨aW, g7⟩; rw [h7] at hs7 hv7; dsimp only
    obtain ⟨hs8, hv8⟩ := neg_spec off g7
    rw [run_bind]; rcases h8 : (Gate.neg off).run g7 with ⟨invOff, g8⟩; rw [h8] at hs8 hv8; dsimp only
    obtain ⟨hs9, hv9⟩ := barrel3x8_spec .srli width invOff g8
    rw [run_bind]; rcases h9 : (Gate.barrel .srli width invOff 3 8).run g8 with ⟨shifted, g9⟩; rw [h9] at hs9 hv9; dsimp only
    obtain ⟨hs10, hv10⟩ := nz_spec off g9
    rw [run_bind]; rcases h10 : (Gate.nz off).run g9 with ⟨nzOff, g10⟩; rw [h10] at hs10 hv10; dsimp only
    obtain ⟨hs11, hv11⟩ := nz_spec shifted g10
    rw [run_bind]; rcases h11 : (Gate.nz shifted).run g10 with ⟨nzSh, g11⟩; rw [h11] at hs11 hv11; dsimp only
    obtain ⟨hs12, hv12⟩ := band_spec nzOff nzSh g11
    rw [run_bind]; rcases h12 : (Gate.band nzOff nzSh).run g11 with ⟨crosses, g12⟩; rw [h12] at hs12 hv12; dsimp only
    obtain ⟨hs13, _, _, hv13⟩ := left_spec crosses 3 (by decide) g12
    rw [run_bind]; rcases h13 : (Gate.left crosses 3).run g12 with ⟨shCross, g13⟩; rw [h13] at hs13 hv13; dsimp only
    obtain ⟨hs14, hv14⟩ := add_spec base shCross g13
    rw [run_bind]; rcases h14 : (Gate.add base shCross false).run g13 with ⟨base1, g14⟩; rw [h14] at hs14 hv14; dsimp only
    obtain ⟨hs15, hv15⟩ := band_spec crosses store g14
    rw [run_bind]; rcases h15 : (Gate.band crosses store).run g14 with ⟨cs, g15⟩; rw [h15] at hs15 hv15; dsimp only
    obtain ⟨hs16, hv16⟩ := gated_spec cs shifted g15
    rw [run_bind]; rcases h16 : (Gate.gated cs shifted).run g15 with ⟨hiMask, g16⟩; rw [h16] at hs16 hv16; dsimp only
    obtain ⟨hs17, hv17⟩ := barrel3x8_spec .srli value invOff g16
    rw [run_bind]; rcases h17 : (Gate.barrel .srli value invOff 3 8).run g16 with ⟨payHi, g17⟩; rw [h17] at hs17 hv17; dsimp only
    obtain ⟨hs18, htx18, hin18, hou18, hcellHi⟩ := cell_spec active store base1 hiMask payHi g17
    rw [run_bind]; rcases h18 : (Gate.cell active store base1 hiMask payHi).run g17 with ⟨hi, g18⟩; rw [h18] at hs18 htx18 hin18 hou18 hcellHi; dsimp only
    obtain ⟨hs19, hv19⟩ := barrel3x8_spec .slli hi invOff g18
    rw [run_bind]; rcases h19 : (Gate.barrel .slli hi invOff 3 8).run g18 with ⟨shHi, g19⟩; rw [h19] at hs19 hv19; dsimp only
    obtain ⟨hs20, hv20⟩ := gated_spec crosses shHi g19
    rw [run_bind]; rcases h20 : (Gate.gated crosses shHi).run g19 with ⟨gHi, g20⟩; rw [h20] at hs20 hv20; dsimp only
    obtain ⟨hs21, hv21⟩ := bx_spec aW gHi g20
    rcases h21 : (Gate.bx aW gHi).run g20 with ⟨rawOut, g21⟩; rw [h21] at hs21 hv21; dsimp only
    have hPre5 : PureSub g g5 := hs1.trans (hs2.trans (hs3.trans (hs4.trans hs5)))
    have hMid : PureSub g6 g17 :=
      hs7.trans <| hs8.trans <| hs9.trans <| hs10.trans <| hs11.trans <| hs12.trans <|
      hs13.trans <| hs14.trans <| hs15.trans <| hs16.trans hs17
    have hPost18 : PureSub g18 g21 := hs19.trans (hs20.trans hs21)
    have hSubAll : NetSub g g21 :=
      hPre5.toNetSub.trans (hs6.trans (hMid.toNetSub.trans (hs18.trans hPost18.toNetSub)))
    refine ⟨hSubAll,
      hPost18.text_eq.trans (htx18.trans (hMid.text_eq.trans (htx6.trans hPre5.text_eq))),
      hPost18.ins_eq.trans (hin18.trans (hMid.ins_eq.trans (hin6.trans hPre5.ins_eq))),
      hPost18.outs_eq.trans (hou18.trans (hMid.outs_eq.trans (hou6.trans hPre5.outs_eq))),
      fun e memOps v actB stB hsat henv hRom hMem hrun hact hst hc_le => ?_⟩
    have s20 := hs21.sat hsat
    have s19 := hs20.sat s20
    have s18 := hs19.sat s19
    have s17 := hs18.sat s18
    have s16 := hs17.sat s17
    have s15 := hs16.sat s16
    have s14 := hs15.sat s15
    have s13 := hs14.sat s14
    have s12 := hs13.sat s13
    have s11 := hs12.sat s12
    have s10 := hs11.sat s11
    have s9  := hs10.sat s10
    have s8  := hs9.sat s9
    have s7  := hs8.sat s8
    have s6  := hs7.sat s7
    have s5  := hs6.sat s6
    have s4  := hs5.sat s5
    have s3  := hs4.sat s4
    have s2  := hs3.sat s3
    have s1  := hs2.sat s2
    have hRom18 : RomPortsOk e v g18.rom.toList := hPost18.rom_eq ▸ hRom
    have hMem18 : MemPortsOk memOps v g18.mem.toList := hPost18.mem_eq ▸ hMem
    have hRom6 : RomPortsOk e v g6.rom.toList := RomPortsOk.mono (hMid.rom_eq ▸ hs18.rom) hRom18
    have hMem6 : MemPortsOk memOps v g6.mem.toList := MemPortsOk.mono (hMid.mem_eq ▸ hs18.mem) hMem18
    obtain ⟨hc6_le, hdisLo, honLo⟩ := hcellLo e memOps v actB stB s6 henv hRom6 hMem6 hrun hact hst
      (by rw [hPre5.clock_eq]; exact hc_le)
    obtain ⟨hc18_le, hdisHi, honHi⟩ := hcellHi e memOps v actB stB s18 henv hRom18 hMem18 hrun hact hst
      (by rw [hMid.clock_eq]; exact hc6_le)
    dsimp only at hc6_le hdisLo honLo hc18_le hdisHi honHi ⊢
    rw [hPre5.clock_eq] at hdisLo honLo
    rw [hMid.clock_eq] at hdisHi honHi
    rw [hPost18.clock_eq]
    have hvbase : v base = alignBase (v addr) := hv1 v s1
    have hvoff : v off = BitVec.ofNat 64 (byteOff (v addr)) := by
      rw [hv2 v s2, show (7 : Word) = 7#64 from rfl, ← ofNat_byteOff]
    have hoff_lt : byteOff (v addr) < 8 := byteOff_lt (v addr)
    have hoff3 : ((v off).extractLsb' 0 3).toNat = byteOff (v addr) := by
      rw [hvoff]
      simp [BitVec.extractLsb'_toNat, Nat.mod_eq_of_lt (show byteOff (v addr) < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt hoff_lt]
    refine ⟨hc18_le, ?_, ?_, ?_⟩
    · intro hactF
      obtain ⟨hc1, hm1⟩ := hdisLo hactF
      obtain ⟨hc2, hm2⟩ := hdisHi hactF
      exact ⟨hc2.trans hc1, hm2.trans hm1⟩
    · intro hactT hstF op hwidth _
      have hb1 := Arx.bytes_pos op.width
      have hb8 := Arx.bytes_le8 op.width
      have hcross : v crosses = bit (straddles (byteOff (v addr)) op.width.bytes) := by
        rw [hv12 v s12, hv10 v s10 henv.zero_eq, hv11 v s11 henv.zero_eq,
            hv9 v s9 henv.zero_eq, hv8 v s8 henv.zero_eq, hvoff, hwidth]
        exact crosses_eq_straddles hoff_lt hb1 hb8
      have hvbase1 : v base1 = highBase (alignBase (v addr)) (byteOff (v addr)) op.width.bytes := by
        rw [hv14 v s14, hvbase, hv13 v s13, hcross]
        unfold highBase
        cases straddles (byteOff (v addr)) op.width.bytes <;> simp [bit]
      have hbitsLo0 : v bitsLo = 0#64 := by
        rw [hv4 v s4 henv.zero_eq, hv3 v stB s3 henv.zero_eq hst, hstF]; simp [Arx.shV]
      have hcs0 : v cs = bit false := by
        rw [hv15 v s15, hcross, hst, hstF]; cases straddles (byteOff (v addr)) op.width.bytes <;> rfl
      have hhiMask0 : v hiMask = 0#64 := by
        rw [hv16 v false s16 henv.zero_eq hcs0]; rfl
      obtain ⟨hlo_rd, hlo_m, _⟩ := honLo hactT
      obtain ⟨hhi_rd, hhi_m, _⟩ := honHi hactT
      have hm1 := hlo_m hstF hbitsLo0
      have hm2 := hhi_m hstF hhiMask0
      have hraw_eq : v rawOut =
          rawLoad (v lo) (v hi) (byteOff (v addr)) (straddles (byteOff (v addr)) op.width.bytes) := by
        rw [hv21 v hsat, hv20 v (straddles (byteOff (v addr)) op.width.bytes) s20 henv.zero_eq hcross,
            hv19 v s19 henv.zero_eq, hv8 v s8 henv.zero_eq, hvoff, hv7 v s7 henv.zero_eq, hoff3]
        by_cases hd0 : byteOff (v addr) = 0
        · have hns0 : straddles 0 op.width.bytes = false := by
            simp [straddles]; omega
          simp [hd0, hns0, rawLoad, Arx.shV]
        · rw [invOff_mod8 (by omega) hoff_lt]
          exact rawLoad_xor_eq (by omega) hoff_lt _
      refine ⟨?_, hm2.trans hm1⟩
      rw [hraw_eq, hlo_rd, hhi_rd, hm1, hvbase, hvbase1]
      symm
      have hload := Arx.load_of_bytes op (Arx.portMem e.imageByte (memOps.take (v g.clock).toNat)) (v addr)
        (rawLoad ((Arx.portMem e.imageByte (memOps.take (v g.clock).toNat)).read64 (alignBase (v addr)))
                 ((Arx.portMem e.imageByte (memOps.take (v g.clock).toNat)).read64 (highBase (alignBase (v addr)) (byteOff (v addr)) op.width.bytes))
                 (byteOff (v addr)) (straddles (byteOff (v addr)) op.width.bytes)) 0
        (fun i hi => by
          rw [Nat.zero_add, byteOf_rawLoad _ _ hoff_lt hb8 hi]
          by_cases hlo : byteOff (v addr) + i < 8
          · rw [ite_eq_left hlo, Arx.byte_read64 _ _ _ hlo]
            congr 1
            calc v addr + BitVec.ofNat 64 i
                = (alignBase (v addr) + BitVec.ofNat 64 (byteOff (v addr))) + BitVec.ofNat 64 i := by rw [alignBase_add_off]
              _ = alignBase (v addr) + BitVec.ofNat 64 (byteOff (v addr) + i) := by
                  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
          · have hstr : straddles (byteOff (v addr)) op.width.bytes = true := by
              simp only [straddles, decide_eq_true_eq]; omega
            rw [ite_eq_right hlo, highBase, ite_eq_left hstr, Arx.byte_read64 _ _ _ (by omega)]
            congr 1
            calc v addr + BitVec.ofNat 64 i
                = (alignBase (v addr) + BitVec.ofNat 64 (byteOff (v addr))) + BitVec.ofNat 64 i := by rw [alignBase_add_off]
              _ = alignBase (v addr) + (8#64 + BitVec.ofNat 64 (byteOff (v addr) + i - 8)) := by
                  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
                  have h8 : (8#64 : Word).toNat = 8 := rfl
                  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h8]; omega
              _ = alignBase (v addr) + 8#64 + BitVec.ofNat 64 (byteOff (v addr) + i - 8) := by rw [← BitVec.add_assoc])
      simpa using hload
    · intro hactT hstT w hwidth _
      have hb1 := Arx.bytes_pos w
      have hb8 := Arx.bytes_le8 w
      have hcross : v crosses = bit (straddles (byteOff (v addr)) w.bytes) := by
        rw [hv12 v s12, hv10 v s10 henv.zero_eq, hv11 v s11 henv.zero_eq,
            hv9 v s9 henv.zero_eq, hv8 v s8 henv.zero_eq, hvoff, hwidth]
        exact crosses_eq_straddles hoff_lt hb1 hb8
      have hvbase1 : v base1 = highBase (alignBase (v addr)) (byteOff (v addr)) w.bytes := by
        rw [hv14 v s14, hvbase, hv13 v s13, hcross]
        unfold highBase
        cases straddles (byteOff (v addr)) w.bytes <;> simp [bit]
      have hbitsLo_eq : v bitsLo = maskLo (byteOff (v addr)) w.bytes := by
        rw [hv4 v s4 henv.zero_eq, hoff3, hv3 v stB s3 henv.zero_eq hst, ite_eq_left hstT, hwidth]; rfl
      have hpayLo_eq : v payLo = (v value) <<< (8 * byteOff (v addr)) := by
        rw [hv5 v s5 henv.zero_eq, hoff3]; rfl
      have hcs_eq : v cs = bit (straddles (byteOff (v addr)) w.bytes) := by
        rw [hv15 v s15, hcross, hst, hstT]
        cases straddles (byteOff (v addr)) w.bytes <;> rfl
      have hhiMask_eq : v hiMask = maskHi (byteOff (v addr)) w.bytes := by
        rw [hv16 v (straddles (byteOff (v addr)) w.bytes) s16 henv.zero_eq hcs_eq,
            hv9 v s9 henv.zero_eq, hv8 v s8 henv.zero_eq, hvoff, hwidth]
        unfold maskHi
        cases hstr : straddles (byteOff (v addr)) w.bytes with
        | false => rfl
        | true =>
          have hgt : byteOff (v addr) + w.bytes > 8 := by simpa [straddles] using hstr
          rw [invOff_mod8 (by omega) hoff_lt]
          show (widthMask w.bytes) >>> (8 * (8 - byteOff (v addr))) = _
          congr 1; omega
      obtain ⟨_, _, hstLo⟩ := honLo hactT
      obtain ⟨hpk0, _, _, hmLo⟩ := hstLo hstT
      obtain ⟨_, _, hstHi⟩ := honHi hactT
      obtain ⟨hpk1, _, _, hmHi⟩ := hstHi hstT
      rw [hvbase, hbitsLo_eq, hpayLo_eq] at hmLo
      rw [hvbase] at hpk0
      rw [hvbase1] at hpk1
      have hmergeHi_eq : ((Arx.portMem e.imageByte (memOps.take (v g6.clock).toNat)).read64 (v base1) &&& ~~~(v hiMask)) |||
          (v payHi &&& v hiMask) =
          mergeHi ((Arx.portMem e.imageByte (memOps.take (v g6.clock).toNat)).read64 (v base1)) (v value) (byteOff (v addr)) w.bytes := by
        rw [hhiMask_eq]
        unfold mergeHi maskHi
        cases hstr : straddles (byteOff (v addr)) w.bytes with
        | false => simp
        | true =>
          have hgt : byteOff (v addr) + w.bytes > 8 := by simpa [straddles] using hstr
          rw [hv17 v s17 henv.zero_eq, hv8 v s8 henv.zero_eq, hvoff, invOff_mod8 (by omega) hoff_lt]
          show _ = (_ &&& _) ||| ((v value >>> (64 - 8 * byteOff (v addr))) &&& _)
          congr 3
          show v value >>> (8 * (8 - byteOff (v addr))) = _
          congr 1; omega
      rw [hmergeHi_eq, hvbase1, hmLo] at hmHi
      exact ⟨hmHi.trans (byteStore_mem_eq _ (v addr) w (v value)),
             store_rom_disjoint_of_portKeys hpk0 hpk1⟩

theorem address_spec (a : SymAddr) (g : Net) :
    let p := (Gate.address a).run g
    PureSub g p.2 ∧ ∀ v : Nat → Word, p.2.circuit.Sat [] v → WireEnv v → v p.1 = a.eval v := by
  cases a with
  | const c => exact lit_spec c g
  | dyn i => exact ⟨PureSub.refl g, fun _ _ _ => rfl⟩
  | based i d =>
    unfold Gate.address
    obtain ⟨hs1, hv1⟩ := lit_spec d g
    rcases h1 : (Gate.lit d).run g with ⟨dw, g1⟩; rw [h1] at hs1 hv1; simp only [run_bind, h1]
    obtain ⟨hs2, hv2⟩ := add_spec i dw g1
    refine ⟨hs1.trans hs2, fun v hsat henv => ?_⟩
    rw [hv2 v hsat, hv1 v (hs2.sat hsat) henv]; rfl

theorem single_fit (a : SymAddr) (n d : Nat) (h : Gate.single a n = some d) (v : Nat → Word) :
    d = byteOff (a.eval v) ∧ d + n ≤ 8 := by
  cases a with
  | const c =>
    by_cases hle : byteOff c + n ≤ 8
    · simp only [Gate.single, hle, ↓reduceIte, Option.some.injEq] at h
      exact ⟨h.symm, h ▸ hle⟩
    · simp [Gate.single, hle] at h
  | based _ _ | dyn _ => simp [Gate.single] at h

theorem flush_spec (log : Gate.Buffer) (active : Wire) (g : Net) :
    let g₁ := ((Gate.flush log active).run g).2
    NetSub g g₁ ∧
    g₁.text = g.text ∧ g₁.ins = g.ins ∧ g₁.outs = g.outs ∧
    ∀ (e : Elf) (memOps : List Arx.PW) (v : Nat → Word) (actB : Bool),
      g₁.circuit.Sat [] v → WireEnv v →
      RomPortsOk e v g₁.rom.toList →
      MemPortsOk memOps v g₁.mem.toList →
      Arx.PortRun e.portKey e.imageByte memOps →
      v active = bit actB →
      (v g.clock).toNat ≤ memOps.length →
      let c := (v g.clock).toNat
      let c' := (v g₁.clock).toNat
      let M := Arx.portMem e.imageByte (memOps.take c)
      let M' := Arx.portMem e.imageByte (memOps.take c')
      c' ≤ memOps.length ∧
      (actB = false → c' = c ∧ M' = M) ∧
      (actB = true →
        M' = symStoreMem M v v log ∧
        (∀ r ∈ log, ∀ j < r.width.bytes,
          (e.romByte (r.addr.eval v + BitVec.ofNat 64 j)).isSome = false)) := by
  unfold Gate.flush
  induction log generalizing g with
  | nil =>
    exact ⟨NetSub.refl g, rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hc_le =>
      ⟨hc_le, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, fun _ h => nomatch h⟩⟩⟩
  | cons r rs ih =>
    simp only [List.forIn_cons]
    obtain ⟨hs1, hv1⟩ := address_spec r.addr g
    rcases h1 : (Gate.address r.addr).run g with ⟨addrW, g1⟩; rw [h1] at hs1 hv1
    obtain ⟨hs2, hv2⟩ := lit_spec (widthMask r.width.bytes) g1
    rcases h2 : (Gate.lit (widthMask r.width.bytes)).run g1 with ⟨wW, g2⟩; rw [h2] at hs2 hv2
    obtain ⟨hs3, htx3, hin3, hou3, hacc⟩ :=
      access_spec active active addrW wW r.val (Gate.single r.addr r.width.bytes) g2

    rcases h3 : (Gate.access active active addrW wW r.val (Gate.single r.addr r.width.bytes)).run g2 with ⟨_, g3⟩
    rw [h3] at hs3 htx3 hin3 hou3 hacc
    simp only [run_bind, h1, h2, h3, run_pure]
    obtain ⟨hs4, htx4, hin4, hou4, htail⟩ := ih g3
    have hPre2 : PureSub g g2 := hs1.trans hs2
    refine ⟨hPre2.toNetSub.trans (hs3.trans hs4),
      htx4.trans (htx3.trans hPre2.text_eq),
      hin4.trans (hin3.trans hPre2.ins_eq),
      hou4.trans (hou3.trans hPre2.outs_eq),
      fun e memOps v actB hsat henv hRom hMem hrun hact hc_le => ?_⟩
    have s3 := hs4.sat hsat
    have s2 := hs3.sat s3
    have s1 := hs2.sat s2
    have hRom3 : RomPortsOk e v g3.rom.toList := RomPortsOk.mono hs4.rom hRom
    have hMem3 : MemPortsOk memOps v g3.mem.toList := MemPortsOk.mono hs4.mem hMem
    obtain ⟨hc3_le, hdis1, _, hst1⟩ := hacc e memOps v actB actB s3 henv hRom3 hMem3 hrun hact hact
      (by rw [hPre2.clock_eq]; exact hc_le)
    obtain ⟨hc4_le, hdis2, hon2⟩ := htail e memOps v actB hsat henv hRom hMem hrun hact hc3_le
    dsimp only at hc3_le hdis1 hst1 hc4_le hdis2 hon2 ⊢
    rw [hPre2.clock_eq] at hdis1 hst1
    refine ⟨hc4_le, ?_, ?_⟩
    · intro hactF
      obtain ⟨hc_a, hm_a⟩ := hdis1 hactF
      obtain ⟨hc_b, hm_b⟩ := hdis2 hactF
      exact ⟨hc_b.trans hc_a, hm_b.trans hm_a⟩
    · intro hactT
      have haddr_eq : v addrW = r.addr.eval v := hv1 v s1 henv
      have hw_eq : v wW = widthMask r.width.bytes := hv2 v s2 henv
      obtain ⟨hm3, hrom_r⟩ := hst1 hactT hactT r.width hw_eq
        (fun d hd => (single_fit r.addr r.width.bytes d hd v).2)
      rw [haddr_eq] at hm3 hrom_r
      obtain ⟨hm4, hrom_rs⟩ := hon2 hactT
      rw [hm3] at hm4
      refine ⟨hm4, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hrom_r
      · exact hrom_rs x hx

theorem spill_spec (log : Gate.Buffer) (r : SRec Wire) (active : Wire) (g : Net) :
    let p := (Gate.spill log r active).run g
    NetSub g p.2 ∧
    p.2.text = g.text ∧ p.2.ins = g.ins ∧ p.2.outs = g.outs ∧
    ∀ (e : Elf) (memOps : List Arx.PW) (v : Nat → Word) (actB : Bool),
      p.2.circuit.Sat [] v → WireEnv v →
      RomPortsOk e v p.2.rom.toList →
      MemPortsOk memOps v p.2.mem.toList →
      Arx.PortRun e.portKey e.imageByte memOps →
      v active = bit actB →
      (v g.clock).toNat ≤ memOps.length →
      let c := (v g.clock).toNat
      let c' := (v p.2.clock).toNat
      let M := Arx.portMem e.imageByte (memOps.take c)
      let M' := Arx.portMem e.imageByte (memOps.take c')
      c' ≤ memOps.length ∧
      (actB = false → c' = c ∧ M' = M) ∧
      (actB = true →
        symStoreMem M' v v p.1 = r.width.store (symStoreMem M v v log) (r.addr.eval v) (v r.val) ∧
        ((∀ q ∈ p.1, ∀ j < q.width.bytes, (e.romByte (q.addr.eval v + BitVec.ofNat 64 j)).isSome = false) →
         (∀ q ∈ log, ∀ j < q.width.bytes, (e.romByte (q.addr.eval v + BitVec.ofNat 64 j)).isSome = false))) := by
  unfold Gate.spill
  by_cases hkn : !allKnownOffsets log r.addr
  · simp only [hkn, ↓reduceIte]
    obtain ⟨hs, htx, hin, hou, hfl⟩ := flush_spec log active g
    rcases h1 : (Gate.flush log active).run g with ⟨_, g1⟩
    rw [h1] at hs htx hin hou hfl
    simp only [run_bind, h1, run_pure]
    refine ⟨hs, htx, hin, hou, fun e memOps v actB hsat henv hRom hMem hrun hact hc_le => ?_⟩
    obtain ⟨hc'_le, hdis, hon⟩ := hfl e memOps v actB hsat henv hRom hMem hrun hact hc_le
    refine ⟨hc'_le, hdis, fun hactT => ?_⟩
    obtain ⟨hm', hrom_log⟩ := hon hactT
    exact ⟨by simp [symStoreMem, hm'], fun _ => hrom_log⟩
  · simp only [hkn, Bool.false_eq_true, ↓reduceIte]
    simp only [run_pure]
    refine ⟨NetSub.refl g, trivial, trivial, trivial, fun e _ v _ _ _ _ _ _ _ hc_le =>
      ⟨hc_le, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨?_, ?_⟩⟩⟩
    · rw [symMem_drop_overwritten_eq, symStoreMem_append]; rfl
    · intro hrom_new q hq j hj
      have hj64 : j < 2 ^ 64 := Nat.lt_trans hj (Nat.lt_of_le_of_lt (Arx.bytes_le8 q.width) (by decide))
      by_cases hwin : q.within r = true
      · have hcov_q : (q.toRec v).covers (q.addr.eval v + BitVec.ofNat 64 j) = true := by
          simp [Arx.Rec.covers, SRec.toRec, Arx.add_ofNat_sub _ _ hj64, hj]
        have hcov_r : (r.toRec v).covers (q.addr.eval v + BitVec.ofNat 64 j) = true :=
          Arx.covers_within (SRec.within_toRec hwin v) hcov_q
        let k := ((q.addr.eval v + BitVec.ofNat 64 j) - r.addr.eval v).toNat
        have hk : k < r.width.bytes := of_decide_eq_true hcov_r
        have hEq : q.addr.eval v + BitVec.ofNat 64 j = r.addr.eval v + BitVec.ofNat 64 k := by
          obtain ⟨d, _, hdEq, hdSub⟩ := RvLift.Isa.Mem.exists_offset (r.addr.eval v) (q.addr.eval v + BitVec.ofNat 64 j)
          rw [hdEq]; congr 2; exact hdSub.symm
        rw [hEq]
        exact hrom_new r (by simp [symPushOverwrite]) k hk
      · have hmem : q ∈ symPushOverwrite log r := by
          simp [symPushOverwrite, List.mem_filter, hq, hwin]
        exact hrom_new q hmem j hj

theorem reload_spec (log : Gate.Buffer) (op : LOp) (addr : SymAddr) (active : Wire) (g : Net) :
    let p := (Gate.reload log op addr active).run g
    NetSub g p.2 ∧
    p.2.text = g.text ∧ p.2.ins = g.ins ∧ p.2.outs = g.outs ∧
    ∀ (e : Elf) (memOps : List Arx.PW) (v : Nat → Word) (actB : Bool),
      p.2.circuit.Sat [] v → WireEnv v →
      RomPortsOk e v p.2.rom.toList →
      MemPortsOk memOps v p.2.mem.toList →
      Arx.PortRun e.portKey e.imageByte memOps →
      v active = bit actB →
      (v g.clock).toNat ≤ memOps.length →
      let c := (v g.clock).toNat
      let c' := (v p.2.clock).toNat
      let M := Arx.portMem e.imageByte (memOps.take c)
      let M' := Arx.portMem e.imageByte (memOps.take c')
      c' ≤ memOps.length ∧
      (actB = false → c' = c ∧ M' = M) ∧
      (actB = true →
        v p.1.1 = op.load (symStoreMem M v v log) (addr.eval v) ∧
        symStoreMem M' v v p.1.2 = symStoreMem M v v log ∧
        ((∀ q ∈ p.1.2, ∀ j < q.width.bytes, (e.romByte (q.addr.eval v + BitVec.ofNat 64 j)).isSome = false) →
         (∀ q ∈ log, ∀ j < q.width.bytes, (e.romByte (q.addr.eval v + BitVec.ofNat 64 j)).isSome = false))) := by
  unfold Gate.reload
  cases hfw : symForwardLoad log op addr with
  | hit r off =>
    have hoff_le : off + op.width.bytes ≤ r.width.bytes := by
      unfold symForwardLoad at hfw
      dsimp only at hfw
      cases hf : log.reverse.find? (·.mayOverlap addr op.width.bytes) with
      | none => rw [hf] at hfw; cases hfw
      | some r₀ =>
        simp only [hf] at hfw
        cases hc : r₀.containsOffset? addr op.width.bytes with
        | none => rw [hc] at hfw; cases hfw
        | some off₀ =>
          simp only [hc] at hfw
          injection hfw with hrEq hoffEq; subst hrEq hoffEq
          exact (r₀.containsOffset?_spec hc (Arx.bytes_pos op.width) (fun _ => 0#64)).2.1
    have hoff56 : 8 * off < 64 := by
      have := Arx.bytes_pos op.width; have := Arx.bytes_le8 r.width; omega
    obtain ⟨hs1, _, _, hv1⟩ := right_spec r.val (8 * off) hoff56 g
    rw [run_bind]; rcases h1 : (Gate.right r.val (8 * off)).run g with ⟨rw_v, g1⟩; rw [h1] at hs1 hv1; dsimp only
    obtain ⟨hs2, hv2⟩ := ext_spec op rw_v g1
    rw [run_bind]; rcases h2 : (Gate.ext op rw_v).run g1 with ⟨exW, g2⟩; rw [h2] at hs2 hv2; simp only [run_pure]
    have hPure : PureSub g g2 := hs1.trans hs2
    refine ⟨hPure.toNetSub, hPure.text_eq, hPure.ins_eq, hPure.outs_eq,
      fun _ _ v _ hsat _ _ _ _ _ hc_le => ?_⟩
    rw [hPure.clock_eq]
    refine ⟨hc_le, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨?_, rfl, id⟩⟩
    rw [hv2 v hsat, hv1 v (hs2.sat hsat), (symMem_forward_eq _ v v log op addr).1 r off hfw]
  | mustFlush =>
    obtain ⟨hs1, htx1, hin1, hou1, hfl⟩ := flush_spec log active g
    rw [run_bind]; rcases h1 : (Gate.flush log active).run g with ⟨_, g1⟩; rw [h1] at hs1 htx1 hin1 hou1 hfl; dsimp only
    obtain ⟨hs2, hv2⟩ := address_spec addr g1
    rw [run_bind]; rcases h2 : (Gate.address addr).run g1 with ⟨addrW, g2⟩; rw [h2] at hs2 hv2; dsimp only
    obtain ⟨hs3, hv3⟩ := lit_spec (widthMask op.width.bytes) g2
    rw [run_bind]; rcases h3 : (Gate.lit (widthMask op.width.bytes)).run g2 with ⟨wW, g3⟩; rw [h3] at hs3 hv3; dsimp only
    obtain ⟨hs4, htx4, hin4, hou4, hacc⟩ :=
      access_spec active Gate.zero addrW wW Gate.zero (Gate.single addr op.width.bytes) g3
    rw [run_bind]; rcases h4 : (Gate.access active Gate.zero addrW wW Gate.zero (Gate.single addr op.width.bytes)).run g3 with ⟨rawW, g4⟩
    rw [h4] at hs4 htx4 hin4 hou4 hacc; dsimp only
    obtain ⟨hs5, hv5⟩ := ext_spec op rawW g4
    rw [run_bind]; rcases h5 : (Gate.ext op rawW).run g4 with ⟨exW, g5⟩; rw [h5] at hs5 hv5; simp only [run_pure]
    have hMid : PureSub g1 g3 := hs2.trans hs3
    refine ⟨hs1.trans (hMid.toNetSub.trans (hs4.trans hs5.toNetSub)),
      hs5.text_eq.trans (htx4.trans (hMid.text_eq.trans htx1)),
      hs5.ins_eq.trans (hin4.trans (hMid.ins_eq.trans hin1)),
      hs5.outs_eq.trans (hou4.trans (hMid.outs_eq.trans hou1)),
      fun e memOps v actB hsat henv hRom hMem hrun hact hc_le => ?_⟩
    have s4 := hs5.sat hsat
    have s3 := hs4.sat s4
    have s2 := hs3.sat s3
    have s1 := hs2.sat s2
    have hRom4 : RomPortsOk e v g4.rom.toList := hs5.rom_eq ▸ hRom
    have hMem4 : MemPortsOk memOps v g4.mem.toList := hs5.mem_eq ▸ hMem
    have hRom1 : RomPortsOk e v g1.rom.toList := RomPortsOk.mono (hMid.rom_eq ▸ hs4.rom) hRom4
    have hMem1 : MemPortsOk memOps v g1.mem.toList := MemPortsOk.mono (hMid.mem_eq ▸ hs4.mem) hMem4
    obtain ⟨hc1_le, hdis1, hon1⟩ := hfl e memOps v actB s1 henv hRom1 hMem1 hrun hact hc_le
    obtain ⟨hc4_le, hdis4, hld4, _⟩ := hacc e memOps v actB false s4 henv hRom4 hMem4 hrun hact henv.zero_eq
      (by rw [hMid.clock_eq]; exact hc1_le)
    dsimp only at hc1_le hdis1 hon1 hc4_le hdis4 hld4 ⊢
    rw [hMid.clock_eq] at hdis4 hld4
    rw [hs5.clock_eq]
    refine ⟨hc4_le, ?_, ?_⟩
    · intro hactF
      obtain ⟨hc_a, hm_a⟩ := hdis1 hactF
      obtain ⟨hc_b, hm_b⟩ := hdis4 hactF
      exact ⟨hc_b.trans hc_a, hm_b.trans hm_a⟩
    · intro hactT
      obtain ⟨hm1, hrom_log⟩ := hon1 hactT
      obtain ⟨hl_val, hm4⟩ := hld4 hactT rfl op (hv3 v s3 henv)
        (fun d hd => (single_fit addr op.width.bytes d hd v).2)
      rw [hv2 v s2 henv, hm1] at hl_val
      exact ⟨(hv5 v hsat).trans hl_val, hm4.trans hm1, fun _ => hrom_log⟩
  | bypass =>
    obtain ⟨hs1, hv1⟩ := address_spec addr g
    rw [run_bind]; rcases h1 : (Gate.address addr).run g with ⟨addrW, g1⟩; rw [h1] at hs1 hv1; dsimp only
    obtain ⟨hs2, hv2⟩ := lit_spec (widthMask op.width.bytes) g1
    rw [run_bind]; rcases h2 : (Gate.lit (widthMask op.width.bytes)).run g1 with ⟨wW, g2⟩; rw [h2] at hs2 hv2; dsimp only
    obtain ⟨hs3, htx3, hin3, hou3, hacc⟩ :=
      access_spec active Gate.zero addrW wW Gate.zero (Gate.single addr op.width.bytes) g2
    rw [run_bind]; rcases h3 : (Gate.access active Gate.zero addrW wW Gate.zero (Gate.single addr op.width.bytes)).run g2 with ⟨rawW, g3⟩
    rw [h3] at hs3 htx3 hin3 hou3 hacc; dsimp only
    obtain ⟨hs4, hv4⟩ := ext_spec op rawW g3
    rw [run_bind]; rcases h4 : (Gate.ext op rawW).run g3 with ⟨exW, g4⟩; rw [h4] at hs4 hv4; simp only [run_pure]
    have hPre2 : PureSub g g2 := hs1.trans hs2
    refine ⟨hPre2.toNetSub.trans (hs3.trans hs4.toNetSub),
      hs4.text_eq.trans (htx3.trans hPre2.text_eq),
      hs4.ins_eq.trans (hin3.trans hPre2.ins_eq),
      hs4.outs_eq.trans (hou3.trans hPre2.outs_eq),
      fun e memOps v actB hsat henv hRom hMem hrun hact hc_le => ?_⟩
    have s3 := hs4.sat hsat
    have s2 := hs3.sat s3
    have s1 := hs2.sat s2
    obtain ⟨hc3_le, hdis3, hld3, _⟩ := hacc e memOps v actB false s3 henv
      (hs4.rom_eq ▸ hRom) (hs4.mem_eq ▸ hMem) hrun hact henv.zero_eq
      (by rw [hPre2.clock_eq]; exact hc_le)
    dsimp only at hc3_le hdis3 hld3 ⊢
    rw [hPre2.clock_eq] at hdis3 hld3
    rw [hs4.clock_eq]
    refine ⟨hc3_le, hdis3, fun hactT => ?_⟩
    obtain ⟨hl_val, hm3⟩ := hld3 hactT rfl op (hv2 v s2 henv)
      (fun d hd => (single_fit addr op.width.bytes d hd v).2)
    rw [hv1 v s1 henv] at hl_val
    have hbyp := (symMem_forward_eq (Arx.portMem e.imageByte (memOps.take (v g.clock).toNat)) v v log op addr).2 hfw
    exact ⟨(hv4 v hsat).trans (hl_val.trans hbyp.symm), by rw [hm3], id⟩

#assert_std_axioms
  Net.sat_iff
  NetSub.refl
  NetSub.trans
  NetSub.sat
  PureSub.refl
  PureSub.trans
  PureSub.toNetSub
  PureSub.sat
  wireEnv_canonical
  start_spec
  add_spec
  add_checked_spec
  sub_spec
  nz_spec
  eq_spec
  lt_spec
  mux_spec
  sext_spec
  ext_spec
  barrel6_spec
  barrel5_spec
  barrel3x8_spec
  mul_spec
  divide_spec
  finish_spec
  branch_spec
  alu_spec
  masks_spec
  pickReg_spec
  oneOf_spec
  romPortsOk_disabled
  memPortsOk_disabled
  portRun_take
  portRun_at_index
  cell_spec
  access_spec
  address_spec
  flush_spec
  spill_spec
  reload_spec

end RvLift.Cfg
