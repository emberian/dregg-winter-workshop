import RvLift.Arx.Ops
import Dsig.Tactics.StdAxioms

/-!
# A lifted region runs as its program says

`lift_sound`: for every configuration, region and entry state, if `lift` produces a program and
the entry state holds the region's code and read-only bytes and the known register values, and
gives the program its inputs, and every condition register of the program's run is `1`, then
running the machine for the region's length leaves it running at the region's exit pc with every
register, the memory (the region's stores over the entry memory) and the output (the bytes its
`write` calls appended) as the lifter's final state says, read off the program's registers.
`lift_out` restates it for the words an `ArxCo` instance commits. One instruction is one proof for
every instruction (`liftCore_ok`): `Term.sym_ok` by induction on the meaning's terms from the
operators' laws (`Op1.sym_res`, `Op2.sym_res`) and the memory's (`bytesAt_ok`), `effects_ok` and
`commit_ok` for the write and the store, and `liftSem_ok` for the continuation; the machine's step
is the meaning's run by definition (`RvLift.Isa.exec`). Loads read stores through
`RvLift.Arx.Mem` (`bytesAt_ok`); `write` calls append bytes (`outByte_ok`, `writeOut_ok`).

Sums the lifter keeps lazily (`Sym.off`) are written into registers where an operation reads them
(`force_ok`: the machine values do not change); a branch on a lazy sum being nonzero is a pending
condition (`lazy_ok`, `PendHolds`), and `finish_ok` shows that the condition registers the
region's end adds (`B.chk`, one per run of excluded values) imply every pending condition.
-/

namespace RvLift.Arx

open RvLift.Isa
open Dsig.Compiler.Arx

/-! ## The operators' laws -/

theorem lo32_sub (a b : Word) : lo32 (a - b) = lo32 a - lo32 b := by
  simp only [lo32]; bv_omega

theorem lo32_sext (i : BitVec 12) : lo32 (i.signExtend 64) = i.signExtend 32 := by
  ext k hk
  simp [lo32, BitVec.getElem_signExtend, show k < 64 by omega]

theorem addw_eq (a b : Word) : sext32 (lo32 a + lo32 b) = ((a + b) <<< (32 + 0)).sshiftRight (32 + 0) := by
  rw [← BitVec.setWidth_add _ _ (by decide), ← sext_lo]

theorem subw_eq (a b : Word) : sext32 (lo32 a - lo32 b) = ((a - b) <<< (32 + 0)).sshiftRight (32 + 0) := by
  rw [← lo32_sub, ← sext_lo]

/-! ## The multiplier's laws -/

theorem mulHigh_eq (x y : Word) : mulHigh x y = MOp.eval .mulhu x y := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hy := y.isLt
  have hxy : x.toNat * y.toNat < 2 ^ 128 := by
    calc x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hx hy
      _ = 2 ^ 128 := by rw [← Nat.pow_add]
  have h1 : x.toNat < 2 ^ 128 := Nat.lt_trans hx (by decide)
  have h2 : y.toNat < 2 ^ 128 := Nat.lt_trans hy (by decide)
  simp only [mulHigh, MOp.eval, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, BitVec.toNat_mul,
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt hxy,
    Nat.shiftRight_eq_div_pow]

section mul
variable {s0 : State} {inp : List Word} {b : B} (hl : inp.length = b.nin)
include hl

theorem whole_res {i : Nat} (hi : i < (b.vals inp).length) :
    b.Ext (b.whole i).1 ∧ (b.whole i).2 < ((b.whole i).1.vals inp).length ∧
      ((b.whole i).1.vals inp).getD (b.whole i).2 0 = (b.vals inp).getD i 0 := by
  have hcopy : b.Ext (b.push (.copy i)).1 ∧ (b.push (.copy i)).2 < ((b.push (.copy i)).1.vals inp).length ∧
      ((b.push (.copy i)).1.vals inp).getD (b.push (.copy i)).2 0 = (b.vals inp).getD i 0 :=
    ⟨B.push_ext _ _, by rw [push_len hl, B.push_idx hl]; omega, by rw [push_get hl]; rfl⟩
  unfold B.whole
  split
  · exact ⟨B.Ext.refl _, hi, rfl⟩
  · split <;> first | exact ⟨B.Ext.refl _, hi, rfl⟩ | exact hcopy

/-- The multiplier pair holds the low and the high word of the product of the operands' values. -/
theorem mulPair_res {x y : Sym} {b' : B} {lo hi : Nat} (h : b.mulPair x y = some (b', lo, hi))
    (hx : x.Ok (b.vals inp)) (hy : y.Ok (b.vals inp)) :
    b.Ext b' ∧ lo < (b'.vals inp).length ∧ hi < (b'.vals inp).length ∧
      (b'.vals inp).getD lo 0 = x.val s0 (b.vals inp) * y.val s0 (b.vals inp) ∧
      (b'.vals inp).getD hi 0 = mulHigh (x.val s0 (b.vals inp)) (y.val s0 (b.vals inp)) := by
  unfold B.mulPair at h
  obtain ⟨⟨b1, i⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨b2, j⟩, h2, h⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨e1, li, vi⟩ := asReg_res (s0 := s0) hl h1 hx
  have hl1 : inp.length = b1.nin := by rw [e1.1]; exact hl
  have hy1 := Sym.ok_ext (s0 := s0) e1 hy
  obtain ⟨e2, lj, vj⟩ := asReg_res (s0 := s0) hl1 h2 hy1.1
  have hl2 : inp.length = b2.nin := by rw [e2.1]; exact hl1
  obtain ⟨t2, ht2⟩ := e2.vals (inp := inp)
  have li2 : i < (b2.vals inp).length := by rw [ht2, List.length_append]; omega
  obtain ⟨u1, u2, u3⟩ := whole_res hl2 li2
  have hlu : inp.length = (b2.whole i).1.nin := by rw [u1.1]; exact hl2
  obtain ⟨tu, htu⟩ := u1.vals (inp := inp)
  have lj2 : j < ((b2.whole i).1.vals inp).length := by rw [htu, List.length_append]; omega
  obtain ⟨v1, v2, v3⟩ := whole_res hlu lj2
  have hlv : inp.length = ((b2.whole i).1.whole j).1.nin := by rw [v1.1]; exact hlu
  obtain ⟨tv, htv⟩ := v1.vals (inp := inp)
  -- the operands' values in the state before the products
  have xi : (((b2.whole i).1.whole j).1.vals inp).getD (b2.whole i).2 0 = x.val s0 (b.vals inp) := by
    rw [htv, getD_append_lt u2, u3, ht2, getD_append_lt li, vi]
  have yj : (((b2.whole i).1.whole j).1.vals inp).getD ((b2.whole i).1.whole j).2 0 =
      y.val s0 (b.vals inp) := by
    rw [v3, htu, getD_append_lt lj, vj, hy1.2]
  let B3 := ((b2.whole i).1.whole j).1
  have hl3 : inp.length = (B3.push (.mul (b2.whole i).2 ((b2.whole i).1.whole j).2)).1.nin := by
    rw [B.push_nin]; exact hlv
  refine ⟨e1.trans (e2.trans (u1.trans (v1.trans ((B.push_ext _ _).trans (B.push_ext _ _))))), ?_, ?_, ?_, ?_⟩
  · rw [push_len hl3, push_len hlv, B.push_idx hlv]; omega
  · rw [push_len hl3, B.push_idx hl3]; omega
  · rw [push_get_lt hl3 _ (by rw [push_len hlv, B.push_idx hlv]; omega), push_get hlv]
    simp only [evalOp, xi, yj]
  · have lu3 : (b2.whole i).2 < (B3.vals inp).length := by
      show _ < (((b2.whole i).1.whole j).1.vals inp).length
      rw [htv, List.length_append]; omega
    rw [push_get hl3]
    simp only [evalOp]
    rw [push_get_lt hlv _ lu3, push_get_lt hlv _ v2, xi, yj]

theorem mul_res {x y : Sym} {p : B × Sym} (h : b.mul x y = some p) (hx : x.Ok (b.vals inp))
    (hy : y.Ok (b.vals inp)) : Res (s0 := s0) inp b p (x.val s0 (b.vals inp) * y.val s0 (b.vals inp)) := by
  have gen : ∀ q, b.mulPair x y = some q → (q.1, Sym.reg q.2.1 ones) = p →
      Res (s0 := s0) inp b p (x.val s0 (b.vals inp) * y.val s0 (b.vals inp)) := by
    rintro ⟨b', lo, hi⟩ hq rfl
    obtain ⟨e, l1, -, v1, -⟩ := mulPair_res (s0 := s0) hl hq hx hy
    exact ⟨e, ⟨l1, mask_ones _⟩, by simp only [Sym.val]; exact v1⟩
  cases x <;> cases y <;> simp only [B.mul, Option.some.injEq] at h <;>
    first
    | (subst h; exact Res.self trivial rfl)
    | (obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.1 h; exact gen q hq he)

theorem mulhu_res {x y : Sym} {p : B × Sym} (h : b.mulhu x y = some p) (hx : x.Ok (b.vals inp))
    (hy : y.Ok (b.vals inp)) :
    Res (s0 := s0) inp b p (MOp.eval .mulhu (x.val s0 (b.vals inp)) (y.val s0 (b.vals inp))) := by
  have gen : ∀ q, b.mulPair x y = some q → (q.1, Sym.reg q.2.2 ones) = p →
      Res (s0 := s0) inp b p (MOp.eval .mulhu (x.val s0 (b.vals inp)) (y.val s0 (b.vals inp))) := by
    rintro ⟨b', lo, hi⟩ hq rfl
    obtain ⟨e, -, l2, -, v2⟩ := mulPair_res (s0 := s0) hl hq hx hy
    exact ⟨e, ⟨l2, mask_ones _⟩, by simp only [Sym.val]; exact v2.trans (mulHigh_eq _ _)⟩
  cases x <;> cases y <;> simp only [B.mulhu, Option.some.injEq] at h <;>
    first
    | (subst h; exact Res.self trivial rfl)
    | (obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.1 h; exact gen q hq he)

end mul

theorem lo32_mul (a b : Word) : lo32 (a * b) = lo32 a * lo32 b := BitVec.setWidth_mul _ _ (by decide)

theorem mulw_eq (a b : Word) : sext32 (lo32 a * lo32 b) = ((a * b) <<< (32 + 0)).sshiftRight (32 + 0) := by
  rw [← lo32_mul, ← sext_lo]

section laws
variable {s0 : State} {inp : List Word} {b : B}

/-- **A one-operand operator's law**: the lifter's value of `f` on `x` is `f.eval` of `x`'s. -/
theorem Op1.sym_res {f : Op1} {x : Sym} {p : B × Sym} (hl : inp.length = b.nin) (h : f.sym b x = some p)
    (hx : x.Ok (b.vals inp)) : Res (s0 := s0) inp b p (f.eval (x.val s0 (b.vals inp))) := by
  cases f with
  | i op imm =>
    cases op <;> simp only [Op1.sym, reduceCtorEq] at h
    · exact add_res hl h hx trivial
    · exact ltu_res hl h hx trivial
    · exact xor_res hl h hx trivial
    · exact or_res hl h hx trivial
    · exact and_res hl h hx trivial
  | s op sh =>
    cases op <;> simp only [Op1.sym] at h
    · exact shl_res hl h hx
    · exact shr_res hl h hx
    · exact sar_res hl h hx
  | sw op sh =>
    have hk : sh.toNat < 32 := sh.isLt
    cases op <;> simp only [Op1.sym] at h
    · have := shlSar_res (s0 := s0) hl h hx
      rw [Nat.add_zero, ← slliw_eq _ _ hk] at this; exact this
    · split at h
      · rename_i h0
        have := shlSar_res (s0 := s0) hl h hx
        rw [Nat.add_zero, ← sext_lo] at this
        simp only [Op1.eval, SOp.evalW, BitVec.ushiftRight_eq', h0, BitVec.ushiftRight_zero]; exact this
      · rename_i h0
        have := shlShr_res (s0 := s0) hl h hx
        rw [← srliw_eq _ _ (by omega) hk] at this; exact this
    · have := shlSar_res (s0 := s0) hl h hx
      rw [Nat.add_zero, ← sraiw_eq _ _ hk] at this; exact this
  | addiw imm =>
    simp only [Op1.sym] at h
    obtain ⟨p1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have r1 := add_res (s0 := s0) hl h1 hx trivial
    have r2 := shlSar_res (s0 := s0) (r1.nin hl) h2 r1.2.1
    rw [r1.2.2, Nat.add_zero, ← sext_lo] at r2
    change Res _ _ _ (sext32 (lo32 (x.val s0 (b.vals inp) + imm.signExtend 64))) at r2
    rw [show lo32 (x.val s0 (b.vals inp) + imm.signExtend 64) = lo32 (x.val s0 (b.vals inp)) + imm.signExtend 32 by
      rw [← lo32_sext]; exact BitVec.setWidth_add _ _ (by decide)] at r2
    exact Res.seq r1 r2

/-- **A two-operand operator's law**: the lifter's value of `f` on `x` and `y` is `f.eval` of
theirs. -/
theorem Op2.sym_res {f : Op2} {x y : Sym} {p : B × Sym} (hl : inp.length = b.nin)
    (h : f.sym b x y = some p) (hx : x.Ok (b.vals inp)) (hy : y.Ok (b.vals inp)) :
    Res (s0 := s0) inp b p (f.eval (x.val s0 (b.vals inp)) (y.val s0 (b.vals inp))) := by
  cases f with
  | r op =>
    cases op <;> simp only [Op2.sym, reduceCtorEq] at h
    · exact add_res hl h hx hy
    · exact sub_res hl h hx hy
    · exact ltu_res hl h hx hy
    · exact xor_res hl h hx hy
    · exact or_res hl h hx hy
    · exact and_res hl h hx hy
  | rw op =>
    cases op <;> simp only [Op2.sym, reduceCtorEq] at h
    all_goals obtain ⟨p1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    · have r1 := add_res (s0 := s0) hl h1 hx hy
      have r2 := shlSar_res (s0 := s0) (r1.nin hl) h2 r1.2.1
      rw [r1.2.2, ← addw_eq] at r2
      exact Res.seq r1 r2
    · have r1 := sub_res (s0 := s0) hl h1 hx hy
      have r2 := shlSar_res (s0 := s0) (r1.nin hl) h2 r1.2.1
      rw [r1.2.2, ← subw_eq] at r2
      exact Res.seq r1 r2
  | m op =>
    cases op <;> simp only [Op2.sym, reduceCtorEq] at h
    · exact mul_res hl h hx hy
    · exact mulhu_res hl h hx hy
  | mw op =>
    cases op <;> simp only [Op2.sym, reduceCtorEq] at h
    obtain ⟨p1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have r1 := mul_res (s0 := s0) hl h1 hx hy
    have r2 := shlSar_res (s0 := s0) (r1.nin hl) h2 r1.2.1
    rw [r1.2.2, ← mulw_eq] at r2
    exact Res.seq r1 r2

end laws

/-- The lifter's registers read the machine's. -/
def RegsAgree (s0 : State) (inp : List Word) (σ : St) (s : State) : Prop :=
  ∀ r, s.reg r = (σ.rd r).val s0 (σ.b.vals inp)

/-- Every register symbol of the lifter is `Ok`. -/
def RegsOk (inp : List Word) (σ : St) : Prop := ∀ r, (σ.rd r).Ok (σ.b.vals inp)

/-! ## The invariants -/

/-- An input word at entry: a register, or the eight bytes at address `a`. -/
def srcVal (s0 : State) : Src → Word
  | .reg r => s0.reg r
  | .mem a => s0.mem.read64 a

/-- The lifter's own invariant: every symbol names a register of the program so far. -/
structure OkInv (cfg : Cfg) (inp : List Word) (σ : St) : Prop where
  nin : inp.length = σ.b.nin
  regs : RegsOk inp σ
  log : ∀ e ∈ σ.log, e.y.Ok (σ.b.vals inp)
  out : ∀ y ∈ σ.out.toList, y.Ok (σ.b.vals inp)
  conds : ∀ q ∈ σ.conds.toList, q < (σ.b.vals inp).length
  pend : ∀ e ∈ σ.pend, (Sym.reg e.1 e.2.1).Ok (σ.b.vals inp)

/-- Every store of `l` lies within a store of `l'`. -/
def LogLe {α : Type} (l l' : List (Rec α)) : Prop := ∀ r ∈ l, ∃ r' ∈ l', r.within r' = true

theorem LogLe.of_eq {α : Type} {l l' : List (Rec α)} (h : l' = l) : LogLe l l' :=
  fun r hr => ⟨r, h ▸ hr, within_refl r⟩

theorem LogLe.trans {α : Type} {l1 l2 l3 : List (Rec α)} (h1 : LogLe l1 l2) (h2 : LogLe l2 l3) : LogLe l1 l3 := by
  intro r hr
  obtain ⟨r2, hr2, w1⟩ := h1 r hr
  obtain ⟨r3, hr3, w2⟩ := h2 r2 hr2
  exact ⟨r3, hr3, within_trans w1 w2⟩

/-- `σ'` continues `σ`: its ops, condition registers, pcs, pending conditions and read-only reads
extend `σ`'s, and each of its stores lies within one of `σ'`. -/
def St.Le (σ σ' : St) : Prop :=
  σ.b.Ext σ'.b ∧ (∃ t, σ'.conds.toList = σ.conds.toList ++ t) ∧ (∃ t, σ'.pcs.toList = σ.pcs.toList ++ t) ∧
    (∃ t, σ'.pend = σ.pend ++ t) ∧ LogLe σ.log σ'.log ∧
    (∃ t, σ'.roms.toList = σ.roms.toList ++ t)

theorem St.Le.refl (σ : St) : σ.Le σ :=
  ⟨B.Ext.refl _, ⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, LogLe.of_eq rfl, ⟨[], by simp⟩⟩

theorem St.Le.trans {a b c : St} (h1 : a.Le b) (h2 : b.Le c) : a.Le c := by
  obtain ⟨e1, ⟨t1, c1⟩, ⟨u1, p1⟩, ⟨w1, q1⟩, l1, ⟨y1, r1⟩⟩ := h1
  obtain ⟨e2, ⟨t2, c2⟩, ⟨u2, p2⟩, ⟨w2, q2⟩, l2, ⟨y2, r2⟩⟩ := h2
  exact ⟨e1.trans e2, ⟨t1 ++ t2, by rw [c2, c1, List.append_assoc]⟩, ⟨u1 ++ u2, by rw [p2, p1, List.append_assoc]⟩,
    ⟨w1 ++ w2, by rw [q2, q1, List.append_assoc]⟩, l1.trans l2,
    ⟨y1 ++ y2, by rw [r2, r1, List.append_assoc]⟩⟩

/-- The machine state agrees with the lifter's state at the program registers `σ.b.vals inp`. -/
structure Agrees (s0 : State) (inp : List Word) (σ : St) (s : State) : Prop where
  running : s.status = .running
  pc : s.pc = σ.pc
  regs : RegsAgree s0 inp σ s
  mem : s.mem = storeMem s0.mem (Sym.val s0 (σ.b.vals inp)) σ.log
  input : s.input = s0.input
  output : s.output = s0.output ++ σ.out.toList.map fun y => (y.val s0 (σ.b.vals inp)).setWidth 8

theorem St.set_rd (σ : St) (rd : Reg) (y : Sym) (r : Reg) :
    (σ.set rd y).rd r = if r = rd ∧ r ≠ 0 then y else σ.rd r := by
  unfold St.set St.rd
  by_cases h0 : rd = 0
  · subst h0; by_cases hr : r = 0 <;> simp [hr]
  · by_cases hr : r = rd
    · subst hr; simp [h0]
    · simp [h0, hr]

theorem Sym.ok_append_ok {vs : List Word} (t : List Word) {y : Sym} (h : y.Ok vs) : y.Ok (vs ++ t) := by
  cases y with
  | reg r nz =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨by simp only [List.length_append]; omega, by rw [getD_append_lt h1]; exact h2⟩
  | off r nz c w =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨by simp only [List.length_append]; omega, by rw [getD_append_lt h1]; exact h2⟩
  | _ => trivial

section fields
variable (σ : St) (rd : Reg) (b : B) (y : Sym) (pc' : Word)
@[simp] theorem wrTo_b : (σ.wrTo rd b y pc').b = b := by simp only [St.wrTo, St.set]; split <;> rfl
@[simp] theorem wrTo_log : (σ.wrTo rd b y pc').log = σ.log := by simp only [St.wrTo, St.set]; split <;> rfl
@[simp] theorem wrTo_conds : (σ.wrTo rd b y pc').conds = σ.conds := by simp only [St.wrTo, St.set]; split <;> rfl
@[simp] theorem wrTo_pcs : (σ.wrTo rd b y pc').pcs = σ.pcs := by simp only [St.wrTo, St.set]; split <;> rfl
@[simp] theorem wrTo_pend : (σ.wrTo rd b y pc').pend = σ.pend := by simp only [St.wrTo, St.set]; split <;> rfl
@[simp] theorem wrTo_roms : (σ.wrTo rd b y pc').roms = σ.roms := by simp only [St.wrTo, St.set]; split <;> rfl
@[simp] theorem wrTo_out : (σ.wrTo rd b y pc').out = σ.out := by simp only [St.wrTo, St.set]; split <;> rfl
@[simp] theorem wrTo_pc : (σ.wrTo rd b y pc').pc = pc' := rfl
theorem wrTo_rd (r : Reg) : (σ.wrTo rd b y pc').rd r = if r = rd ∧ r ≠ 0 then y else σ.rd r := by
  have := St.set_rd { σ with b := b } rd y r
  simp only [St.wrTo, St.rd] at this ⊢
  exact this
end fields

section inv
variable {cfg : Cfg} {s0 : State} {inp : List Word}

theorem OkInv.ext {σ : St} {b' : B} (h : OkInv cfg inp σ) (he : σ.b.Ext b') : OkInv cfg inp { σ with b := b' } := by
  obtain ⟨t, ht⟩ := he.vals (inp := inp)
  refine ⟨by rw [he.1]; exact h.nin, fun r => ?_, fun e hm => ?_, fun y hm => ?_, fun q hq => ?_, fun e hm => ?_⟩
  · have := Sym.ok_append_ok t (h.regs r); rw [← ht] at this; exact this
  · have := Sym.ok_append_ok t (h.log e hm); rw [← ht] at this; exact this
  · have := Sym.ok_append_ok t (h.out y hm); rw [← ht] at this; exact this
  · have := h.conds q hq; show q < (b'.vals inp).length; rw [ht, List.length_append]; omega
  · have := Sym.ok_append_ok t (h.pend e hm); rw [← ht] at this; exact this

theorem Agrees.ext {σ : St} {s : State} {b' : B} (ha : Agrees s0 inp σ s) (h : OkInv cfg inp σ)
    (he : σ.b.Ext b') : Agrees s0 inp { σ with b := b' } s := by
  obtain ⟨t, ht⟩ := he.vals (inp := inp)
  refine ⟨ha.running, ha.pc, fun r => ?_, ?_, ha.input, ?_⟩
  · rw [ha.regs r]; show _ = (σ.rd r).val s0 (b'.vals inp); rw [ht, (Sym.ok_append t (h.regs r)).2]
  · rw [ha.mem]; show _ = storeMem s0.mem (Sym.val s0 (b'.vals inp)) σ.log
    rw [ht]; exact storeMem_congr _ _ _ _ (fun e he => (Sym.ok_append t (h.log e he)).2.symm)
  · rw [ha.output]; show _ = s0.output ++ σ.out.toList.map fun y => (y.val s0 (b'.vals inp)).setWidth 8
    rw [ht]; congr 1; apply List.map_congr_left; intro y hy; rw [(Sym.ok_append t (h.out y hy)).2]

theorem wrTo_ok {σ : St} {rd : Reg} {b' : B} {y : Sym} {v pc' : Word} (h : OkInv cfg inp σ)
    (hr : Res (s0 := s0) inp σ.b (b', y) v) : OkInv cfg inp (σ.wrTo rd b' y pc') ∧ σ.Le (σ.wrTo rd b' y pc') := by
  have h1 := h.ext hr.1
  refine ⟨⟨by rw [wrTo_b]; exact h1.nin, fun r => ?_, by rw [wrTo_log, wrTo_b]; exact h1.log,
    by rw [wrTo_out, wrTo_b]; exact h1.out, by rw [wrTo_conds, wrTo_b]; exact h1.conds,
    by rw [wrTo_pend, wrTo_b]; exact h1.pend⟩,
    by rw [St.Le, wrTo_b, wrTo_conds, wrTo_pcs, wrTo_pend, wrTo_log, wrTo_roms]
       exact ⟨hr.1, ⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, LogLe.of_eq (by simp), ⟨[], by simp⟩⟩⟩
  · show ((σ.wrTo rd b' y pc').rd r).Ok ((σ.wrTo rd b' y pc').b.vals inp)
    rw [wrTo_rd, wrTo_b]
    split
    · exact hr.2.1
    · exact h1.regs r

theorem wrTo_agrees {σ : St} {s s' : State} {rd : Reg} {b' : B} {y : Sym} {v pc' : Word} (ha : Agrees s0 inp σ s)
    (h : OkInv cfg inp σ) (hr : Res (s0 := s0) inp σ.b (b', y) v) (he : Effect s s' rd v pc') :
    Agrees s0 inp (σ.wrTo rd b' y pc') s' := by
  have a1 := ha.ext h hr.1
  obtain ⟨hpc, hreg, hmem, hin, hout, hst⟩ := he
  refine ⟨by rw [hst]; exact ha.running, hpc, fun r => ?_, ?_, by rw [hin]; exact ha.input, ?_⟩
  · rw [hreg r]
    show _ = ((σ.wrTo rd b' y pc').rd r).val s0 ((σ.wrTo rd b' y pc').b.vals inp)
    rw [wrTo_rd, wrTo_b]
    split
    · exact hr.2.2.symm
    · exact a1.regs r
  · rw [hmem, wrTo_log, wrTo_b]; exact a1.mem
  · rw [hout, wrTo_out, wrTo_b]; exact a1.output

theorem if_r0 {α : Type} {r : Reg} {a c : α} : (if r = 0 ∧ r ≠ 0 then a else c) = c := by simp

theorem agrees_move {σ : St} {s s' : State} {b' : B} {pc' : Word} {cs : Array Nat} (ha : Agrees s0 inp σ s)
    (h : OkInv cfg inp σ) (he : σ.b.Ext b') (hef : Effect s s' 0 0 pc') :
    Agrees s0 inp { σ with b := b', pc := pc', conds := cs } s' := by
  have a1 := ha.ext h he
  obtain ⟨hpc, hreg, hmem, hin, hout, hst⟩ := hef
  refine ⟨by rw [hst]; exact ha.running, hpc, fun r => ?_, by rw [hmem]; exact a1.mem,
    by rw [hin]; exact ha.input, by rw [hout]; exact a1.output⟩
  rw [hreg r, if_r0]
  exact a1.regs r

theorem bit_eq_one {c : Bool} (h : bit c = 1) : c = true := by cases c <;> simp_all [bit]

theorem dirCond_res {b : B} {op : BOp} {x y : Sym} {d : Bool} {p : B × Sym} (hl : inp.length = b.nin)
    (h : b.dirCond op x y d = some p) (hx : x.Ok (b.vals inp)) (hy : y.Ok (b.vals inp)) :
    Res (s0 := s0) inp b p (bit (if d then op.cond (x.val s0 (b.vals inp)) (y.val s0 (b.vals inp))
      else !op.cond (x.val s0 (b.vals inp)) (y.val s0 (b.vals inp)))) := by
  unfold B.dirCond at h
  obtain ⟨p1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  have r1 := cond_res (s0 := s0) hl h1 hx hy
  cases d
  · have r2 := not1_res (s0 := s0) (r1.nin hl) h2 r1.2.1
    rw [r1.2.2, bit_xor_one] at r2
    exact Res.seq r1 r2
  · simp only [ite_true, Option.some.injEq] at h2 ⊢; subst h2; exact r1

theorem branchTo_ok {σ σ' : St} {p : B × Sym} {pc' : Word} {v : Word} (h : OkInv cfg inp σ)
    (r : Res (s0 := s0) inp σ.b p v) (hb : σ.branchTo p pc' = some σ') :
    OkInv cfg inp σ' ∧ σ.Le σ' ∧ σ'.pcs = σ.pcs ∧ σ' = { σ with b := p.1, pc := pc', conds := σ'.conds } ∧
      ((∀ q ∈ σ'.conds.toList, (σ'.b.vals inp).getD q 0 = 1) → v = 1) := by
  have hok := h.ext r.1
  unfold St.branchTo at hb
  split at hb
  · rename_i c hc2
    split at hb
    · rename_i hc1
      simp only [Option.some.injEq] at hb; subst hb
      refine ⟨⟨hok.nin, hok.regs, hok.log, hok.out, hok.conds, hok.pend⟩, ⟨r.1, ⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, LogLe.of_eq (by simp), ⟨[], by simp⟩⟩, rfl, rfl,
        fun _ => ?_⟩
      rw [← r.2.2, hc2, hc1]; rfl
    · simp at hb
  · rename_i q nz hc2
    simp only [Option.some.injEq] at hb; subst hb
    have hq := r.2.1; rw [hc2] at hq
    refine ⟨⟨hok.nin, hok.regs, hok.log, hok.out, fun x hx => ?_, hok.pend⟩,
      ⟨r.1, ⟨[q], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, LogLe.of_eq (by simp), ⟨[], by simp⟩⟩, rfl, rfl,
      fun hc => ?_⟩
    · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hok.conds x hx
      · exact hq.1
    · rw [← r.2.2, hc2]; exact hc q (by simp)
  · simp at hb

/-! ## Memory reads, stores and output -/

/-- The read-only bytes the lifter read are the entry memory's. -/
def RomOk (cfg : Cfg) (s0 : State) (σ : St) : Prop := ∀ x ∈ σ.roms.toList, s0.mem x = (cfg.rom x).getD 0

theorem agrees_roms {σ : St} {s : State} {R : Array Word} (ha : Agrees s0 inp σ s) :
    Agrees s0 inp { σ with roms := R } s := ⟨ha.running, ha.pc, ha.regs, ha.mem, ha.input, ha.output⟩

theorem ok_roms {σ : St} {R : Array Word} (h : OkInv cfg inp σ) : OkInv cfg inp { σ with roms := R } :=
  ⟨h.nin, h.regs, h.log, h.out, h.conds, h.pend⟩

theorem input_val (hinp : inp = cfg.srcs.map (srcVal s0)) {σ : St} (h : OkInv cfg inp σ) {x : Src}
    (hx : x ∈ cfg.srcs) :
    (Sym.reg (cfg.srcs.idxOf x) ones).Ok (σ.b.vals inp) ∧
      (Sym.reg (cfg.srcs.idxOf x) ones).val s0 (σ.b.vals inp) = srcVal s0 x := by
  have hidx : cfg.srcs.idxOf x < cfg.srcs.length := List.idxOf_lt_length_of_mem hx
  have hlen : cfg.srcs.length ≤ (σ.b.vals inp).length := by
    rw [B.vals_length h.nin, ← h.nin, hinp, List.length_map]; omega
  refine ⟨⟨by omega, mask_ones _⟩, ?_⟩
  simp only [Sym.val]
  obtain ⟨t, ht, _⟩ := evalOps_prefix σ.b.ops.toList inp
  rw [B.vals, ht, getD_append_lt (by rw [hinp, List.length_map]; exact hidx), hinp]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
  simp only [Option.map_some, Option.getD_some, List.getElem_idxOf]

/-- What `St.bytesAt` reads: the `n` bytes at `a` are bytes `d, d+1, …` of `y`'s value. -/
theorem bytesAt_ok (hinp : inp = cfg.srcs.map (srcVal s0)) {σ σ1 : St} {a : Word} {n d : Nat} {y : Sym}
    (h : OkInv cfg inp σ) (hn : n ≤ 8) (hb : σ.bytesAt cfg a n = some (σ1, y, d)) :
    σ1 = { σ with roms := σ1.roms } ∧ (∃ t, σ1.roms.toList = σ.roms.toList ++ t) ∧ y.Ok (σ.b.vals inp) ∧
      ∀ s, Agrees s0 inp σ s → RomOk cfg s0 σ1 → ∀ op : LOp, op.width.bytes = n →
        op.load s.mem a = op.ext (y.val s0 (σ.b.vals inp) >>> (8 * d)) := by
  unfold St.bytesAt at hb
  split at hb
  · rename_i r hf
    split at hb
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl, rfl⟩ := hb
      have hr : r ∈ σ.log := List.mem_reverse.1 (List.mem_of_find?_eq_some hf)
      refine ⟨rfl, ⟨[], by simp⟩, h.log r hr, fun s ha _ op hop => ?_⟩
      subst hop
      rw [ha.mem]
      exact load_storeMem_some op _ _ _ a r hf hc
    · simp at hb
  · rename_i hf
    split at hb
    · rename_i hall
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl, rfl⟩ := hb
      refine ⟨rfl, ⟨(List.range n).map fun i => a + BitVec.ofNat 64 i, by simp⟩, trivial,
        fun s ha hrom op hop => ?_⟩
      subst hop
      rw [ha.mem, load_storeMem_none op _ _ _ a hf]
      refine load_of_bytes op s0.mem a _ 0 fun i hi => ?_
      have hi8 : i < 8 := by cases op <;> simp [LOp.width, SWidth.bytes] at hi <;> omega
      rw [Nat.zero_add]
      show s0.mem _ = byteOf (cfg.romWord a) i
      rw [Cfg.romWord, byte_read64 _ _ i hi8]
      exact hrom _ (by simp; exact Or.inr ⟨i, hi, rfl⟩)
    · split at hb
      · rename_i hsrc
        simp only [Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl, rfl⟩ := hb
        obtain ⟨o1, o2⟩ := input_val hinp h hsrc
        refine ⟨rfl, ⟨[], by simp⟩, o1, fun s ha _ op hop => ?_⟩
        subst hop
        rw [ha.mem, load_storeMem_none op _ _ _ a hf, o2]
        refine load_of_bytes op s0.mem a _ 0 fun i hi => ?_
        have hi8 : i < 8 := by cases op <;> simp [LOp.width, SWidth.bytes] at hi <;> omega
        rw [Nat.zero_add, srcVal, byte_read64 _ _ i hi8]
      · simp at hb

theorem and_ff_setWidth (x : Word) : (x &&& 0xff).setWidth 8 = x.setWidth 8 := by
  rw [show (255 : Word) = BitVec.ofNat 64 (2 ^ 8 - 1) from rfl, ← zext_and x 8]
  ext i hi
  simp [BitVec.getElem_setWidth, show i < 64 by omega]

/-- Appending one output byte. -/
theorem outByte_ok (hinp : inp = cfg.srcs.map (srcVal s0)) {σ σ1 : St} {a : Word} (h : OkInv cfg inp σ)
    (hb : σ.outByte cfg a = some σ1) :
    OkInv cfg inp σ1 ∧ σ.Le σ1 ∧ σ1.pcs = σ.pcs ∧ σ1.pc = σ.pc ∧ σ1.regs = σ.regs ∧ σ1.log = σ.log ∧
      σ1.conds = σ.conds ∧ σ1.pend = σ.pend ∧
      ∀ s, Agrees s0 inp σ s → RomOk cfg s0 σ1 → Agrees s0 inp σ1 { s with output := s.output ++ [s.mem a] } := by
  unfold St.outByte at hb
  obtain ⟨⟨σa, y, d⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 hb
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h2
  obtain ⟨e1, ⟨tr, htr⟩, hy, hload⟩ := bytesAt_ok hinp h (by decide) h1
  obtain ⟨p1, hp1, hp2⟩ := Option.bind_eq_some_iff.1 hp
  have hb' : σa.b = σ.b := by rw [e1]
  rw [hb'] at hp1
  have r1 := shr_res (s0 := s0) h.nin hp1 hy
  have r2 := and_res (s0 := s0) (r1.nin h.nin) hp2 r1.2.1 trivial
  rw [r1.2.2] at r2
  rw [show ∀ vs, Sym.val s0 vs (Sym.const 255) = (255 : Word) from fun _ => rfl] at r2
  have r := Res.seq r1 r2
  have hok := h.ext r.1
  obtain ⟨t, ht⟩ := r.1.vals (inp := inp)
  rw [e1]
  refine ⟨⟨hok.nin, hok.regs, hok.log, fun z hz => ?_, hok.conds, hok.pend⟩,
    ⟨r.1, ⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, LogLe.of_eq (by simp), ⟨tr, by simpa using htr⟩⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, fun s ha hrom => ?_⟩
  · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact hok.out z hz
    · exact r.2.1
  · have hrom' : RomOk cfg s0 σa := by rw [e1]; exact hrom
    have hl := hload s ha hrom' .lbu rfl
    have a1 := ha.ext h r.1
    refine ⟨a1.running, a1.pc, a1.regs, a1.mem, a1.input, ?_⟩
    show s.output ++ [s.mem a] = s0.output ++ (σ.out.push p.2).toList.map fun z => (z.val s0 (p.1.vals inp)).setWidth 8
    rw [ha.output, Array.toList_push, List.map_append, ← List.append_assoc]
    simp only [List.map_cons, List.map_nil]
    rw [r.2.2, and_ff_setWidth]
    congr 1
    · congr 1; apply List.map_congr_left; intro z hz; rw [ht, (Sym.ok_append t (h.out z hz)).2]
    · simp only [LOp.load, LOp.ext, Mem.read8] at hl
      have := congrArg (BitVec.setWidth 8) hl
      simp only [List.cons.injEq, and_true]
      simpa using this

/-- Appending `n` output bytes. -/
theorem writeOut_ok (hinp : inp = cfg.srcs.map (srcVal s0)) :
    ∀ (n : Nat) {σ σ2 : St} {a : Word}, OkInv cfg inp σ → σ.writeOut cfg a n = some σ2 →
      OkInv cfg inp σ2 ∧ σ.Le σ2 ∧ σ2.pcs = σ.pcs ∧ σ2.pc = σ.pc ∧ σ2.regs = σ.regs ∧ σ2.log = σ.log ∧
      σ2.conds = σ.conds ∧ σ2.pend = σ.pend ∧
      ∀ s, Agrees s0 inp σ s → RomOk cfg s0 σ2 →
        Agrees s0 inp σ2 { s with output := s.output ++ s.mem.readBytes a n }
  | 0, σ, σ2, a, h, hw => by
    simp only [St.writeOut, Option.some.injEq] at hw; subst hw
    exact ⟨h, St.Le.refl _, rfl, rfl, rfl, rfl, rfl, rfl, fun s ha _ => by simpa [Mem.readBytes] using ha⟩
  | n + 1, σ, σ2, a, h, hw => by
    simp only [St.writeOut] at hw
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.1 hw
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := outByte_ok hinp h h1
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := writeOut_ok hinp n k1 h2
    refine ⟨m1, k2.trans m2, m3.trans k3, m4.trans k4, m5.trans k5, m6.trans k6, m7.trans k7, m8.trans k8,
      fun s ha hrom => ?_⟩
    obtain ⟨-, -, -, -, -, ⟨tr, htr⟩⟩ := m2
    have hrom1 : RomOk cfg s0 σ1 := fun x hx => hrom x (by rw [htr]; exact List.mem_append_left _ hx)
    have := m9 _ (k9 s ha hrom1) hrom
    simpa [Mem.readBytes, List.append_assoc] using this

end inv

/-! ## One instruction, from its meaning -/

/-- `σ'` is `σ` with ops appended and read-only reads added, and nothing else changed. -/
structure St.Grow (σ σ' : St) : Prop where
  pc : σ'.pc = σ.pc
  regs : σ'.regs = σ.regs
  log : σ'.log = σ.log
  conds : σ'.conds = σ.conds
  pend : σ'.pend = σ.pend
  pcs : σ'.pcs = σ.pcs
  out : σ'.out = σ.out
  ext : σ.b.Ext σ'.b
  roms : ∃ tr, σ'.roms.toList = σ.roms.toList ++ tr

theorem St.Grow.eq {σ σ' : St} (g : σ.Grow σ') : σ' = { σ with b := σ'.b, roms := σ'.roms } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, -⟩ := g
  cases σ; cases σ'
  simp_all

theorem St.Grow.refl (σ : St) : σ.Grow σ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, B.Ext.refl _, [], by simp⟩

theorem St.Grow.trans {a b c : St} (h1 : a.Grow b) (h2 : b.Grow c) : a.Grow c := by
  obtain ⟨t1, e1⟩ := h1.roms
  obtain ⟨t2, e2⟩ := h2.roms
  exact ⟨h2.pc.trans h1.pc, h2.regs.trans h1.regs, h2.log.trans h1.log, h2.conds.trans h1.conds,
    h2.pend.trans h1.pend, h2.pcs.trans h1.pcs, h2.out.trans h1.out, h1.ext.trans h2.ext,
    t1 ++ t2, by rw [e2, e1, List.append_assoc]⟩

theorem St.Grow.withB {σ : St} {b' : B} (h : σ.b.Ext b') : σ.Grow { σ with b := b' } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h, [], by simp⟩

theorem St.Grow.ok {cfg : Cfg} {inp : List Word} {σ σ' : St} (h : OkInv cfg inp σ) (g : σ.Grow σ') :
    OkInv cfg inp σ' := by
  rw [g.eq]; exact ok_roms (h.ext g.ext)

theorem St.Grow.agrees {cfg : Cfg} {s0 : State} {inp : List Word} {σ σ' : St} {s : State}
    (ha : Agrees s0 inp σ s) (h : OkInv cfg inp σ) (g : σ.Grow σ') : Agrees s0 inp σ' s := by
  rw [g.eq]; exact agrees_roms (ha.ext h g.ext)

theorem St.Grow.le {σ σ' : St} (g : σ.Grow σ') : σ.Le σ' :=
  ⟨g.ext, ⟨[], by rw [g.conds]; simp⟩, ⟨[], by rw [g.pcs]; simp⟩, ⟨[], by rw [g.pend]; simp⟩,
    LogLe.of_eq g.log, g.roms⟩

theorem St.Grow.romOk {cfg : Cfg} {s0 : State} {σ σ' : St} (g : σ.Grow σ') (hr : RomOk cfg s0 σ') :
    RomOk cfg s0 σ := fun x hx => hr x (by obtain ⟨t, e⟩ := g.roms; rw [e]; exact List.mem_append_left _ hx)

section sem
variable {cfg : Cfg} {s0 : State} {inp : List Word}

/-- **A term's value in the lifter is the machine's.** For every term, from a lifter state with
its invariant: if `Term.sym` gives a state and a value, the state only grew, the value names a
register of the program, and at every machine state the lifter's state describes (with the
read-only bytes it read), the value is the term's at that state. By induction on the term, from
the operators' laws (`Op1.sym_res`, `Op2.sym_res`) and the memory's (`bytesAt_ok`). -/
theorem Term.sym_ok (hinp : inp = cfg.srcs.map (srcVal s0)) : ∀ (t : Term) {σ σ' : St} {y : Sym},
    OkInv cfg inp σ → t.sym cfg σ = some (σ', y) → σ.Grow σ' ∧ y.Ok (σ'.b.vals inp) ∧
      ∀ s, Agrees s0 inp σ s → RomOk cfg s0 σ' → y.val s0 (σ'.b.vals inp) = t.eval s
  | .reg r, σ, σ', y, h, ht => by
    simp only [Term.sym, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    exact ⟨St.Grow.refl _, h.regs r, fun s ha _ => (ha.regs r).symm⟩
  | .pc, σ, σ', y, h, ht => by
    simp only [Term.sym, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    exact ⟨St.Grow.refl _, trivial, fun s ha _ => ha.pc.symm⟩
  | .imm c, σ, σ', y, h, ht => by
    simp only [Term.sym, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    exact ⟨St.Grow.refl _, trivial, fun _ _ _ => rfl⟩
  | .un f a, σ, σ', y, h, ht => by
    simp only [Term.sym] at ht
    obtain ⟨⟨σ1, x⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 ht
    obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.1 h2
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨g1, ox, vx⟩ := Term.sym_ok hinp a h h1
    have ok1 := g1.ok h
    have r := Op1.sym_res (s0 := s0) ok1.nin hq ox
    have g2 : σ1.Grow { σ1 with b := q.1 } := St.Grow.withB r.1
    refine ⟨g1.trans g2, r.2.1, fun s ha hrom => ?_⟩
    rw [r.2.2, vx s ha (g2.romOk hrom)]
    rfl
  | .bin f a c, σ, σ', y, h, ht => by
    simp only [Term.sym] at ht
    obtain ⟨⟨σ1, x⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 ht
    obtain ⟨⟨σ2, z⟩, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
    obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.1 h4
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨g1, ox, vx⟩ := Term.sym_ok hinp a h h1
    have ok1 := g1.ok h
    obtain ⟨g2, oz, vz⟩ := Term.sym_ok hinp c ok1 h3
    have ok2 := g2.ok ok1
    obtain ⟨ox2, ex2⟩ := Sym.ok_ext (s0 := s0) g2.ext ox
    have r := Op2.sym_res (s0 := s0) ok2.nin hq ox2 oz
    have g3 : σ2.Grow { σ2 with b := q.1 } := St.Grow.withB r.1
    refine ⟨g1.trans (g2.trans g3), r.2.1, fun s ha hrom => ?_⟩
    have hrom2 := g3.romOk hrom
    rw [r.2.2, ex2, vx s ha (g2.romOk hrom2), vz s (g1.agrees ha h) hrom2]
    rfl
  | .load op a, σ, σ', y, h, ht => by
    simp only [Term.sym] at ht
    obtain ⟨⟨σ1, x⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 ht
    obtain ⟨g1, ox, vx⟩ := Term.sym_ok hinp a h h1
    have ok1 := g1.ok h
    cases x with
    | const addr =>
      obtain ⟨⟨σ2, yy, d⟩, hb, h3⟩ := Option.bind_eq_some_iff.1 h2
      obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.1 h3
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨e1, ⟨tr, htr⟩, hy, hload⟩ := bytesAt_ok hinp ok1 (by cases op <;> decide) hb
      have hb1 : σ2.b = σ1.b := by rw [e1]
      obtain ⟨p1, hp1, hp2⟩ := Option.bind_eq_some_iff.1 hq
      rw [hb1] at hp1
      have r1 := shr_res (s0 := s0) ok1.nin hp1 hy
      have r2 := ext_res (s0 := s0) (r1.nin ok1.nin) hp2 r1.2.1
      rw [r1.2.2] at r2
      have r := Res.seq r1 r2
      have g2 : σ1.Grow σ2 :=
        ⟨by rw [e1], by rw [e1], by rw [e1], by rw [e1], by rw [e1], by rw [e1], by rw [e1],
          by rw [hb1]; exact B.Ext.refl _, tr, htr⟩
      have g3 : σ2.Grow { σ2 with b := q.1 } := St.Grow.withB (by rw [hb1]; exact r.1)
      refine ⟨g1.trans (g2.trans g3), r.2.1, fun s ha hrom => ?_⟩
      have hrom2 := g3.romOk hrom
      have hl := hload s (g1.agrees ha h) hrom2 op rfl
      have ha1 := vx s ha (g2.romOk hrom2)
      simp only [Sym.val] at ha1
      show _ = op.load s.mem (a.eval s)
      rw [← ha1, hl]
      exact r.2.2
    | _ => simp at h2

/-- What a meaning's written value is worth at a machine state: the same register, the term's
value. -/
def WriteOk (s0 : State) (vs : List Word) (s : State) : Option (Reg × Term) → Option (Reg × Sym) → Prop
  | some (rd, t), some (rd', y) => rd' = rd ∧ y.val s0 vs = t.eval s
  | none, none => True
  | _, _ => False

/-- What a meaning's store record is worth at a machine state: the store's address, width and
value. -/
def StoreOk (s0 : State) (vs : List Word) (s : State) :
    Option (SWidth × Term × Term) → Option (Rec Sym) → Prop
  | some (wd, a, v), some r => r.a = a.eval s ∧ r.w = wd ∧ r.y.val s0 vs = v.eval s
  | none, none => True
  | _, _ => False

theorem WriteOk.ext {vs vs' : List Word} {s : State} {mw : Option (Reg × Term)} {w : Option (Reg × Sym)}
    (hv : ∀ rd y, w = some (rd, y) → y.val s0 vs' = y.val s0 vs) (h : WriteOk s0 vs s mw w) :
    WriteOk s0 vs' s mw w := by
  rcases mw with _ | ⟨rd, t⟩ <;> rcases w with _ | ⟨rd', y⟩ <;> simp only [WriteOk] at h ⊢
  · exact ⟨h.1, by rw [hv rd' y rfl]; exact h.2⟩

theorem StoreOk.ext {vs vs' : List Word} {s : State} {ms : Option (SWidth × Term × Term)}
    {r : Option (Rec Sym)} (hv : ∀ r', r = some r' → r'.y.val s0 vs' = r'.y.val s0 vs)
    (h : StoreOk s0 vs s ms r) : StoreOk s0 vs' s ms r := by
  rcases ms with _ | ⟨wd, a, v⟩ <;> rcases r with _ | r' <;> simp only [StoreOk] at h ⊢
  · exact ⟨h.1, h.2.1, by rw [hv r' rfl]; exact h.2.2⟩

/-- The written value and the store record name registers of the program. -/
def EffOk (vs : List Word) (w : Option (Reg × Sym)) (r : Option (Rec Sym)) : Prop :=
  (∀ rd y, w = some (rd, y) → y.Ok vs) ∧ ∀ r', r = some r' → r'.y.Ok vs

theorem EffOk.ext {inp : List Word} {b b' : B} {w : Option (Reg × Sym)} {r : Option (Rec Sym)}
    (h : EffOk (b.vals inp) w r) (he : b.Ext b') {s : State} {m : Sem}
    (hw : WriteOk s0 (b.vals inp) s m.write w) (hs : StoreOk s0 (b.vals inp) s m.store r) :
    EffOk (b'.vals inp) w r ∧ WriteOk s0 (b'.vals inp) s m.write w ∧ StoreOk s0 (b'.vals inp) s m.store r := by
  refine ⟨⟨fun rd y hy => (Sym.ok_ext (s0 := s0) he (h.1 rd y hy)).1,
    fun r' hr => (Sym.ok_ext (s0 := s0) he (h.2 r' hr)).1⟩, ?_, ?_⟩
  · exact WriteOk.ext (fun rd y hy => (Sym.ok_ext (s0 := s0) he (h.1 rd y hy)).2) hw
  · exact StoreOk.ext (fun r' hr => (Sym.ok_ext (s0 := s0) he (h.2 r' hr)).2) hs

/-- **A meaning's written value and store, in the lifter.** -/
theorem effects_ok (hinp : inp = cfg.srcs.map (srcVal s0)) {m : Sem} {σ σ1 : St}
    {w : Option (Reg × Sym)} {r : Option (Rec Sym)} (h : OkInv cfg inp σ)
    (he : σ.effects cfg m = some (σ1, w, r)) :
    σ.Grow σ1 ∧ EffOk (σ1.b.vals inp) w r ∧ ∀ s, Agrees s0 inp σ s → RomOk cfg s0 σ1 →
      WriteOk s0 (σ1.b.vals inp) s m.write w ∧ StoreOk s0 (σ1.b.vals inp) s m.store r := by
  unfold St.effects at he
  obtain ⟨⟨σa, wa⟩, hwa, he2⟩ := Option.bind_eq_some_iff.1 he
  obtain ⟨⟨σb, rb⟩, hsb, hp⟩ := Option.map_eq_some_iff.1 he2
  simp only [Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl, rfl⟩ := hp
  -- the written value
  have hw : σ.Grow σa ∧ (∀ rd y, wa = some (rd, y) → y.Ok (σa.b.vals inp)) ∧
      ∀ s, Agrees s0 inp σ s → RomOk cfg s0 σa → WriteOk s0 (σa.b.vals inp) s m.write wa := by
    unfold St.writeSym at hwa
    rcases hmw : m.write with _ | ⟨rd, t⟩ <;> simp only [hmw] at hwa
    · simp only [Option.some.injEq, Prod.mk.injEq] at hwa
      obtain ⟨rfl, rfl⟩ := hwa
      exact ⟨St.Grow.refl _, fun _ _ h => absurd h (by simp), fun _ _ _ => trivial⟩
    · obtain ⟨⟨σt, y⟩, ht, hp⟩ := Option.map_eq_some_iff.1 hwa
      simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨g, oy, vy⟩ := Term.sym_ok hinp t h ht
      refine ⟨g, fun rd' y' hy => ?_, fun s ha hrom => ⟨rfl, vy s ha hrom⟩⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hy
      obtain ⟨-, rfl⟩ := hy
      exact oy
  obtain ⟨ga, oa, va⟩ := hw
  have oka := ga.ok h
  unfold St.storeSym at hsb
  rcases hms : m.store with _ | ⟨wd, a, v⟩ <;> simp only [hms] at hsb
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsb
    obtain ⟨rfl, rfl⟩ := hsb
    exact ⟨ga, ⟨oa, fun _ h => absurd h (by simp)⟩, fun s ha hrom => ⟨va s ha hrom, trivial⟩⟩
  · obtain ⟨⟨σc, x⟩, hx, he3⟩ := Option.bind_eq_some_iff.1 hsb
    obtain ⟨gb, ox, vx⟩ := Term.sym_ok hinp a oka hx
    have okb := gb.ok oka
    cases x with
    | const addr =>
      obtain ⟨⟨σd, z⟩, hz, hp⟩ := Option.map_eq_some_iff.1 he3
      simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨gc, oz, vz⟩ := Term.sym_ok hinp v okb hz
      have gbc := gb.trans gc
      refine ⟨ga.trans gbc, ⟨fun rd y hy => (Sym.ok_ext (s0 := s0) gbc.ext (oa rd y hy)).1,
        fun r' hr => ?_⟩, fun s ha hrom => ?_⟩
      · simp only [Option.some.injEq] at hr; subst hr; exact oz
      · have hromb := gc.romOk hrom
        have aa := ga.agrees ha h
        have ab := gb.agrees aa oka
        refine ⟨WriteOk.ext (fun rd y hy => (Sym.ok_ext (s0 := s0) gbc.ext (oa rd y hy)).2)
          (va s ha (gb.romOk hromb)), ?_, rfl, vz s ab hrom⟩
        have := vx s aa hromb
        simp only [Sym.val] at this
        exact this
    | _ => simp at he3

theorem Sem.apply_pc (m : Sem) (s : State) : (m.apply s).pc = s.pc := by
  unfold Sem.apply
  split <;> split <;> simp only [State.setReg] <;> (try split) <;> rfl

theorem Sem.apply_status (m : Sem) (s : State) : (m.apply s).status = s.status := by
  unfold Sem.apply
  split <;> split <;> simp only [State.setReg] <;> (try split) <;> rfl

theorem Sem.apply_mem (m : Sem) (s : State) : (m.apply s).mem = match m.store with
    | some (w, a, v) => w.store s.mem (a.eval s) (v.eval s)
    | none => s.mem := by
  unfold Sem.apply
  dsimp only
  rcases hs : m.store with _ | ⟨w, a, v⟩ <;> rcases hw : m.write with _ | ⟨rd, t⟩ <;>
    simp only [setReg_mem]

theorem storeMem_snoc {α : Type} (m : Mem) (val : α → Word) (l : List (Rec α)) (r : Rec α) :
    storeMem m val (l.filter (fun r' => !r'.within r) ++ [r]) = r.w.store (storeMem m val l) r.a (val r.y) := by
  rw [storeMem_drop, storeMem_append]
  rfl

/-- **Committing a meaning's effects** keeps the invariant, and the committed state describes the
machine state the meaning's store and write give, at the new pc. -/
theorem commit_ok {σ : St} {w : Option (Reg × Sym)} {r : Option (Rec Sym)} {pc' : Word}
    (h : OkInv cfg inp σ) (he : EffOk (σ.b.vals inp) w r) :
    OkInv cfg inp (σ.commit w r pc') ∧ σ.Le (σ.commit w r pc') ∧ (σ.commit w r pc').pcs = σ.pcs ∧
      (σ.commit w r pc').b = σ.b ∧ (σ.commit w r pc').conds = σ.conds ∧ (σ.commit w r pc').pc = pc' ∧
      (σ.commit w r pc').roms = σ.roms ∧
      ∀ (m : Sem) (s : State), Agrees s0 inp σ s → WriteOk s0 (σ.b.vals inp) s m.write w →
        StoreOk s0 (σ.b.vals inp) s m.store r → Agrees s0 inp (σ.commit w r pc') ((m.apply s).setPc pc') := by
  -- the state after the store
  have hS : (σ.storeRec r).b = σ.b ∧ (σ.storeRec r).regs = σ.regs ∧ (σ.storeRec r).out = σ.out ∧
      (σ.storeRec r).conds = σ.conds ∧ (σ.storeRec r).pend = σ.pend ∧ (σ.storeRec r).pcs = σ.pcs ∧
      (σ.storeRec r).roms = σ.roms := by
    cases r <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hb1, hregs1, ho1, hc1, hp1, hpcs1, hr1⟩ := hS
  have hrd1 : ∀ r', (σ.storeRec r).rd r' = σ.rd r' := fun r' => by simp only [St.rd, hregs1]
  have hlog1 : (∀ e ∈ (σ.storeRec r).log, e.y.Ok (σ.b.vals inp)) ∧ LogLe σ.log (σ.storeRec r).log := by
    cases r with
    | none => exact ⟨h.log, LogLe.of_eq rfl⟩
    | some r0 =>
      refine ⟨fun e he' => ?_, fun r' hr' => ?_⟩
      · rcases List.mem_append.1 he' with he' | he'
        · exact h.log e (List.mem_filter.1 he').1
        · rw [List.mem_singleton.1 he']; exact he.2 r0 rfl
      · by_cases hw : r'.within r0 = true
        · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hw⟩
        · exact ⟨r', List.mem_append_left _ (List.mem_filter.2 ⟨hr', by simpa using hw⟩), within_refl r'⟩
  -- the registers after the write
  have hrd : ∀ r', (σ.commit w r pc').rd r' = match w with
      | some (rd, y) => if r' = rd ∧ r' ≠ 0 then y else σ.rd r'
      | none => σ.rd r' := by
    intro r'
    cases w with
    | none => exact hrd1 r'
    | some p =>
      obtain ⟨rd, y⟩ := p
      have := St.set_rd (σ.storeRec r) rd y r'
      simp only [St.commit, St.rd] at this ⊢
      rw [this]
      split
      · rfl
      · exact hrd1 r'
  have hfields : (σ.commit w r pc').b = σ.b ∧ (σ.commit w r pc').log = (σ.storeRec r).log ∧
      (σ.commit w r pc').out = σ.out ∧ (σ.commit w r pc').conds = σ.conds ∧
      (σ.commit w r pc').pend = σ.pend ∧ (σ.commit w r pc').pcs = σ.pcs ∧
      (σ.commit w r pc').roms = σ.roms ∧ (σ.commit w r pc').pc = pc' := by
    cases w with
    | none => exact ⟨hb1, rfl, ho1, hc1, hp1, hpcs1, hr1, rfl⟩
    | some p =>
      obtain ⟨rd, y⟩ := p
      simp only [St.commit, St.set]
      split <;> refine ⟨hb1, rfl, ho1, hc1, hp1, hpcs1, hr1, ?_⟩ <;> trivial
  obtain ⟨fb, flog, fout, fconds, fpend, fpcs, froms, fpc⟩ := hfields
  refine ⟨⟨by rw [fb]; exact h.nin, fun r' => ?_, by rw [flog, fb]; exact hlog1.1, by rw [fout, fb]; exact h.out,
    by rw [fconds, fb]; exact h.conds, by rw [fpend, fb]; exact h.pend⟩,
    ⟨by rw [fb]; exact B.Ext.refl _, ⟨[], by rw [fconds]; simp⟩, ⟨[], by rw [fpcs]; simp⟩,
      ⟨[], by rw [fpend]; simp⟩, by rw [flog]; exact hlog1.2, ⟨[], by rw [froms]; simp⟩⟩,
    fpcs, fb, fconds, fpc, froms, fun m s ha hw hs => ?_⟩
  · rw [hrd r', fb]
    cases w with
    | none => exact h.regs r'
    | some p =>
      obtain ⟨rd, y⟩ := p
      dsimp only
      split
      · exact he.1 rd y rfl
      · exact h.regs r'
  · have hst := Sem.apply_status m s
    have hfr := m.apply_frame s
    refine ⟨by simp only [State.setPc]; rw [hst]; exact ha.running, fpc.symm ▸ rfl,
      fun r' => ?_, ?_, ?_, ?_⟩
    · -- registers
      show (m.apply s).reg r' = _
      rw [hrd r', fb]
      unfold Sem.apply
      rcases hmw : m.write with _ | ⟨rd, t⟩ <;> rcases w with _ | ⟨rd', y⟩ <;>
        simp only [WriteOk, hmw] at hw ⊢
      · split <;> exact ha.regs r'
      · obtain ⟨rfl, hv⟩ := hw
        rw [reg_setReg]
        split
        · exact hv.symm
        · split <;> exact ha.regs r'
    · -- memory
      show (m.apply s).mem = _
      rw [flog, fb]
      rw [Sem.apply_mem]
      rcases hms : m.store with _ | ⟨wd, a, v⟩ <;> rcases r with _ | r0 <;>
        simp only [StoreOk, hms] at hs ⊢
      · exact ha.mem
      · obtain ⟨ha1, hw1, hv1⟩ := hs
        show wd.store s.mem (a.eval s) (v.eval s) = storeMem _ _ (σ.log.filter _ ++ [r0])
        rw [storeMem_snoc, ← ha.mem, ha1, hw1, hv1]
    · show (m.apply s).input = _
      rw [hfr.2.2.1]; exact ha.input
    · show (m.apply s).output = _
      rw [hfr.2.2.2, ha.output, fout, fb]

/-- The environment call, in the lifter (`St.liftEcall`): a marker or a `write` of constant
arguments. -/
theorem liftEcall_ok (hinp : inp = cfg.srcs.map (srcVal s0)) {σ σ' : St} {dirs dirs' : List Bool}
    (h : OkInv cfg inp σ) (hl : σ.liftEcall cfg dirs = some (σ', dirs')) :
    OkInv cfg inp σ' ∧ σ.Le σ' ∧ σ'.pcs = σ.pcs ∧
      ∀ s, Agrees s0 inp σ s → Fetched s .ecall → RomOk cfg s0 σ' → Agrees s0 inp σ' (step s) := by
  unfold St.liftEcall at hl
  split at hl
  · rename_i k hk
    have h7 : ∀ s, Agrees s0 inp σ s → s.reg ABI.regA7 = k := fun s ha => by rw [ha.regs, hk]; rfl
    split at hl
    · rename_i hm; subst hm
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      refine ⟨⟨h.nin, h.regs, h.log, h.out, h.conds, h.pend⟩,
        ⟨B.Ext.refl _, ⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, LogLe.of_eq (by simp), ⟨[], by simp⟩⟩, rfl,
        fun s ha hf _ => ?_⟩
      have hef := step_marker hf (h7 s ha)
      rw [ha.pc] at hef
      exact agrees_move (cs := σ.conds) ha h (B.Ext.refl _) hef
    · split at hl
      · rename_i hw; subst hw
        split at hl
        · rename_i f a n hf ha1 hn
          split at hl
          · rename_i hfn
            obtain ⟨σ2, hw2, he⟩ := Option.map_eq_some_iff.1 hl
            simp only [Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := writeOut_ok hinp n.toNat h hw2
            obtain ⟨b1, c1, p1, q1, l1, r1⟩ := m2
            refine ⟨⟨m1.nin, m1.regs, m1.log, m1.out, m1.conds, m1.pend⟩,
              ⟨b1, by simpa using c1, by simpa using p1, by simpa using q1, by simpa using l1, by simpa using r1⟩,
              m3, fun s ha hfe hrom => ?_⟩
            have hs := step_write hfe (h7 s ha) (by rw [ha.regs, hf, hfn.1]; rfl)
            have ha' := m9 s ha hrom
            have ea : s.reg ABI.regA1 = a := by rw [ha.regs, ha1]; rfl
            have en : s.reg ABI.regA2 = n := by rw [ha.regs, hn]; rfl
            rw [hs, ea, en]
            exact ⟨ha'.running, by simp [ha.pc], ha'.regs, ha'.mem, ha'.input, ha'.output⟩
          · simp at hl
        · simp at hl
      · simp at hl
  · simp at hl

/-- **A meaning that falls through, jumps or branches, in the lifter.** For every meaning whose
continuation is not the environment call, from a state with the invariant: if `St.liftSem` gives
a state, it keeps the invariant and continues the old one, and at every machine state the old
one describes, if the new state's condition registers are `1` and its read-only bytes are the
entry memory's, the new state describes the meaning's run (`Sem.run`). One proof for every
instruction: `Term.sym_ok` for each term, `effects_ok`, `commit_ok`, and the branch's condition
(`dirCond_res`, `branchTo_ok`). -/
theorem liftSem_ok (hinp : inp = cfg.srcs.map (srcVal s0)) {σ σ' : St} {m : Sem} {dirs dirs' : List Bool}
    (hm : m.next ≠ .ecall) (h : OkInv cfg inp σ) (hl : σ.liftSem cfg m dirs = some (σ', dirs')) :
    OkInv cfg inp σ' ∧ σ.Le σ' ∧ σ'.pcs = σ.pcs ∧
      ∀ s, Agrees s0 inp σ s → (∀ q ∈ σ'.conds.toList, (σ'.b.vals inp).getD q 0 = 1) →
        RomOk cfg s0 σ' → Agrees s0 inp σ' (m.run s) := by
  unfold St.liftSem at hl
  unfold Sem.run
  -- the effects' values carried to a later builder
  have carry : ∀ {σ1 σ2 : St} {w : Option (Reg × Sym)} {r : Option (Rec Sym)}, σ1.Grow σ2 →
      EffOk (σ1.b.vals inp) w r → EffOk (σ2.b.vals inp) w r ∧ ∀ s, WriteOk s0 (σ1.b.vals inp) s m.write w →
        StoreOk s0 (σ1.b.vals inp) s m.store r →
        WriteOk s0 (σ2.b.vals inp) s m.write w ∧ StoreOk s0 (σ2.b.vals inp) s m.store r :=
    fun g e => ⟨⟨fun rd y hy => (Sym.ok_ext (s0 := s0) g.ext (e.1 rd y hy)).1,
        fun r' hr => (Sym.ok_ext (s0 := s0) g.ext (e.2 r' hr)).1⟩,
      fun _ hw hs => ⟨WriteOk.ext (fun rd y hy => (Sym.ok_ext (s0 := s0) g.ext (e.1 rd y hy)).2) hw,
        StoreOk.ext (fun r' hr => (Sym.ok_ext (s0 := s0) g.ext (e.2 r' hr)).2) hs⟩⟩
  rcases hn : m.next with _ | t | ⟨op, a, b, t⟩ | _ | _ <;> simp only [hn] at hl ⊢
  · -- fall through
    obtain ⟨⟨σ1, w, r⟩, he, hp⟩ := Option.map_eq_some_iff.1 hl
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨g, eok, ev⟩ := effects_ok hinp h he
    obtain ⟨c1, c2, c3, -, -, -, c7, c8⟩ := commit_ok (pc' := σ.pc + 4) (g.ok h) eok
    refine ⟨c1, g.le.trans c2, c3.trans g.pcs, fun s ha _ hrom => ?_⟩
    obtain ⟨hw, hs⟩ := ev s ha fun x hx => hrom x (by rw [c7]; exact hx)
    rw [show (m.apply s).nextPc = (m.apply s).setPc (σ.pc + 4) by
      simp only [State.nextPc, State.setPc, Sem.apply_pc, ha.pc]]
    exact c8 m s (g.agrees ha h) hw hs
  · -- jump
    obtain ⟨⟨σ1, w, r⟩, he, h2⟩ := Option.bind_eq_some_iff.1 hl
    obtain ⟨⟨σ2, y⟩, ht, h3⟩ := Option.bind_eq_some_iff.1 h2
    obtain ⟨g1, eok1, ev⟩ := effects_ok hinp h he
    have ok1 := g1.ok h
    obtain ⟨g2, -, vy⟩ := Term.sym_ok hinp t ok1 ht
    obtain ⟨eok2, cw⟩ := carry g2 eok1
    cases y with
    | const v =>
      dsimp only at h3
      split at h3
      · rename_i hal
        simp only [Option.some.injEq, Prod.mk.injEq] at h3
        obtain ⟨rfl, rfl⟩ := h3
        obtain ⟨c1, c2, c3, -, -, -, c7, c8⟩ := commit_ok (pc' := v) (g2.ok ok1) eok2
        refine ⟨c1, g1.le.trans (g2.le.trans c2), c3.trans (g2.pcs.trans g1.pcs), fun s ha _ hrom => ?_⟩
        have hrom2 : RomOk cfg s0 σ2 := fun x hx => hrom x (by rw [c7]; exact hx)
        obtain ⟨hw, hs⟩ := ev s ha (g2.romOk hrom2)
        obtain ⟨hw2, hs2⟩ := cw s hw hs
        have hv : v = t.eval s := vy s (g1.agrees ha h) hrom2
        rw [← hv]
        unfold Sem.jumpTo
        simp only [hal, ↓reduceIte]
        exact c8 m s ((g1.trans g2).agrees ha h) hw2 hs2
      · cases h3
    | _ => simp at h3
  · -- branch
    rcases dirs with _ | ⟨d, dirs''⟩
    · simp at hl
    obtain ⟨⟨σ1, w, r⟩, he, h2⟩ := Option.bind_eq_some_iff.1 hl
    obtain ⟨⟨σa, xa⟩, hxa, h3⟩ := Option.bind_eq_some_iff.1 h2
    obtain ⟨⟨σb, xb⟩, hxb, h4⟩ := Option.bind_eq_some_iff.1 h3
    obtain ⟨⟨σt, y⟩, ht, h5⟩ := Option.bind_eq_some_iff.1 h4
    obtain ⟨g1, eok1, ev⟩ := effects_ok hinp h he
    have ok1 := g1.ok h
    obtain ⟨ga, oxa, vxa⟩ := Term.sym_ok hinp a ok1 hxa
    have oka := ga.ok ok1
    obtain ⟨gb, oxb, vxb⟩ := Term.sym_ok hinp b oka hxb
    have okb := gb.ok oka
    obtain ⟨gt, -, vt⟩ := Term.sym_ok hinp t okb ht
    have okt := gt.ok okb
    have g1t := ga.trans (gb.trans gt)
    obtain ⟨eokt, cw⟩ := carry g1t eok1
    cases y with
    | const v =>
      dsimp only at h5
      split at h5
      · cases h5
      · rename_i hal
        obtain ⟨q, hq, h6⟩ := Option.bind_eq_some_iff.1 h5
        obtain ⟨σ'', hbr, h7⟩ := Option.map_eq_some_iff.1 h6
        simp only [Prod.mk.injEq] at h7
        obtain ⟨rfl, rfl⟩ := h7
        obtain ⟨c1, c2, c3, c4, -, c6, c7, c8⟩ := commit_ok (pc' := σ.pc) okt eokt
        -- the condition's value
        obtain ⟨oxa', exa⟩ := Sym.ok_ext (s0 := s0) (gb.trans gt).ext oxa
        obtain ⟨oxb', exb⟩ := Sym.ok_ext (s0 := s0) gt.ext oxb
        have rq := dirCond_res (s0 := s0) okt.nin hq oxa' oxb'
        rw [← c4] at rq
        obtain ⟨k1, k2, k3, k4, k5⟩ := branchTo_ok c1 rq hbr
        refine ⟨k1, g1.le.trans (g1t.le.trans (c2.trans k2)), by rw [k3, c3, g1t.pcs, g1.pcs],
          fun s ha hc hrom => ?_⟩
        have hromc : RomOk cfg s0 (σt.commit w r σ.pc) := fun x hx => hrom x (by
          obtain ⟨-, -, -, -, -, ⟨tr, htr⟩⟩ := k2; rw [htr]; exact List.mem_append_left _ hx)
        have hromt : RomOk cfg s0 σt := fun x hx => hromc x (by rw [c7]; exact hx)
        obtain ⟨hw, hs⟩ := ev s ha (g1t.romOk hromt)
        obtain ⟨hw2, hs2⟩ := cw s hw hs
        have aa := g1.agrees ha h
        have ac := c8 m s (g1t.agrees aa ok1) hw2 hs2
        have hb1 := bit_eq_one (k5 hc)
        rw [c4, exa, exb, vxa s aa (gb.romOk (gt.romOk hromt)),
          vxb s (ga.agrees aa ok1) (gt.romOk hromt)] at hb1
        have hcd : op.cond (a.eval s) (b.eval s) = d := by
          cases d
          · simpa using hb1
          · simpa using hb1
        have hv : v = t.eval s := vt s ((ga.trans gb).agrees aa ok1) hromt
        -- the machine's next state, from the state after the effects at the old pc
        have hnext : (if op.cond (a.eval s) (b.eval s) then m.jumpTo s (t.eval s) else (m.apply s).nextPc) =
            ((m.apply s).setPc σ.pc).setPc (if d then v else σ.pc + 4) := by
          rw [hcd, ← hv]
          cases d
          · simp only [Bool.false_eq_true, ↓reduceIte, State.nextPc, State.setPc, Sem.apply_pc, ha.pc]
          · simp only [Bool.true_and, Bool.not_eq_true'] at hal
            simp only [↓reduceIte, Sem.jumpTo, show aligned4 v = true by
              cases hv4 : aligned4 v
              · exact absurd hv4 hal
              · rfl, State.setPc]
        rw [hnext, k4]
        exact agrees_move ac c1 rq.1 ⟨rfl, fun r' => by simp; rfl, rfl, rfl, rfl, rfl⟩
    | _ => simp at h5
  · exact absurd hn hm
  · simp at hl

/-- **One instruction in the lifter** (`liftCore`, its meaning's `St.liftSem`): the invariant is
kept, and at every machine state the old lifter state describes that fetches the instruction,
with the new state's condition registers `1` and its read-only bytes the entry memory's, the
new state describes the machine's next step. `liftSem_ok` for the meaning's run, which is the
step (`exec`), and `liftEcall_ok` for the environment call. -/
theorem liftCore_ok (hinp : inp = cfg.srcs.map (srcVal s0)) {σ σ' : St} {i : Instr} {dirs dirs' : List Bool}
    (h : OkInv cfg inp σ) (hl : liftCore cfg σ i dirs = some (σ', dirs')) :
    OkInv cfg inp σ' ∧ σ.Le σ' ∧ σ'.pcs = σ.pcs ∧
      ∀ s, Agrees s0 inp σ s → Fetched s i → (∀ q ∈ σ'.conds.toList, (σ'.b.vals inp).getD q 0 = 1) →
        RomOk cfg s0 σ' → Agrees s0 inp σ' (step s) := by
  unfold liftCore at hl
  by_cases hi : i = .ecall
  · subst hi
    obtain ⟨k1, k2, k3, k4⟩ := liftEcall_ok hinp h hl
    exact ⟨k1, k2, k3, fun s ha hf _ hr => k4 s ha hf hr⟩
  · have hm : (sem i).next ≠ .ecall := by
      cases i with
      | utype op => cases op <;> simp [sem]
      | _ => simp_all [sem]
    obtain ⟨k1, k2, k3, k4⟩ := liftSem_ok hinp hm h hl
    refine ⟨k1, k2, k3, fun s ha hf hc hr => ?_⟩
    rw [step_of_fetched hf, exec]
    exact k4 s ha hc hr

#assert_std_axioms Op1.sym_res Op2.sym_res Term.sym_ok effects_ok commit_ok liftEcall_ok liftSem_ok liftCore_ok
#assert_std_axioms Term.eval_congr Sem.run_frame

end sem

section inv
variable {cfg : Cfg} {s0 : State} {inp : List Word}

/-! ## Sums written lazily, branches on them pending -/

/-- A pending condition holds on the program registers `vs`. -/
def PendHolds (vs : List Word) (e : Nat × Word × Word × Bool) : Prop :=
  offVal (vs.getD e.1 0) e.2.2.1 e.2.2.2 ≠ 0

/-- `σ'` is `σ` with symbols written into registers: the same machine values, more ops. -/
structure Forced (cfg : Cfg) (s0 : State) (inp : List Word) (σ σ' : St) : Prop where
  ok : OkInv cfg inp σ'
  le : σ.Le σ'
  pcs : σ'.pcs = σ.pcs
  pc : σ'.pc = σ.pc
  conds : σ'.conds = σ.conds
  pend : σ'.pend = σ.pend
  roms : σ'.roms = σ.roms
  agrees : ∀ s, Agrees s0 inp σ s → Agrees s0 inp σ' s

theorem Forced.refl {σ : St} (h : OkInv cfg inp σ) : Forced cfg s0 inp σ σ :=
  ⟨h, St.Le.refl _, rfl, rfl, rfl, rfl, rfl, fun _ ha => ha⟩

theorem Forced.trans {a b c : St} (h1 : Forced cfg s0 inp a b) (h2 : Forced cfg s0 inp b c) :
    Forced cfg s0 inp a c :=
  ⟨h2.ok, h1.le.trans h2.le, h2.pcs.trans h1.pcs, h2.pc.trans h1.pc, h2.conds.trans h1.conds,
    h2.pend.trans h1.pend, h2.roms.trans h1.roms, fun s ha => h2.agrees s (h1.agrees s ha)⟩

theorem subst_rd {σ : St} {y y' : Sym} (hy : y.isOff = true) (r : Reg) :
    (σ.subst y y').rd r = if σ.rd r = y then y' else σ.rd r := by
  unfold St.rd St.subst
  by_cases h0 : r = 0
  · simp only [h0, ite_true]
    split
    · rename_i h; subst h; simp [Sym.isOff] at hy
    · rfl
  · simp [h0]

theorem force_ok {σ σ' : St} {y : Sym} (h : OkInv cfg inp σ) (hy : y.Ok (σ.b.vals inp))
    (hf : σ.force y = some σ') : Forced cfg s0 inp σ σ' := by
  unfold St.force at hf
  split at hf
  · rename_i hoff
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hf
    have r := force_res (s0 := s0) h.nin hp hy
    obtain ⟨t, ht⟩ := r.1.vals (inp := inp)
    have h1 := h.ext r.1
    have hsym : ∀ z : Sym, z.Ok (σ.b.vals inp) →
        (if z = y then p.2 else z).Ok (p.1.vals inp) ∧
          (if z = y then p.2 else z).val s0 (p.1.vals inp) = z.val s0 (σ.b.vals inp) := by
      intro z hz
      split
      · rename_i hzy; subst hzy; exact ⟨r.2.1, r.2.2⟩
      · rw [ht]; exact Sym.ok_append t hz
    let φ : Rec Sym → Rec Sym := fun e => if e.y = y then { e with y := p.2 } else e
    have hlog : ∀ e : Rec Sym, (φ e).a = e.a ∧ (φ e).w = e.w ∧ (φ e).y = if e.y = y then p.2 else e.y := by
      intro e; simp only [φ]; split <;> simp
    refine ⟨⟨h1.nin, fun r' => ?_, fun e he => ?_, fun z hz => ?_, h1.conds, h1.pend⟩,
      ⟨r.1, ⟨[], by simp [St.subst]⟩, ⟨[], by simp [St.subst]⟩, ⟨[], by simp [St.subst]⟩,
        fun e he => ⟨φ e, List.mem_map_of_mem he, ?_⟩, ⟨[], by simp [St.subst]⟩⟩, rfl, rfl, rfl, rfl, rfl,
        fun s ha => ?_⟩
    · show ((σ.subst y p.2).rd r').Ok (p.1.vals inp)
      rw [subst_rd hoff]; exact (hsym _ (h.regs r')).1
    · simp only [St.subst, List.mem_map] at he
      obtain ⟨e0, he0, rfl⟩ := he
      have := (hlog e0).2.2; simp only [φ] at this; rw [this]; exact (hsym _ (h.log e0 he0)).1
    · simp only [St.subst, Array.toList_map, List.mem_map] at hz
      obtain ⟨z0, hz0, rfl⟩ := hz
      exact (hsym _ (h.out z0 hz0)).1
    · have := hlog e; simp only [Rec.within, this.1, this.2.1, BitVec.sub_self]; simp
    · refine ⟨ha.running, ha.pc, fun r' => ?_, ?_, ha.input, ?_⟩
      · rw [ha.regs r']
        show _ = ((σ.subst y p.2).rd r').val s0 (p.1.vals inp)
        rw [subst_rd hoff]; exact (hsym _ (h.regs r')).2.symm
      · rw [ha.mem]
        show _ = storeMem s0.mem (Sym.val s0 (p.1.vals inp)) (σ.log.map φ)
        refine (storeMem_map _ _ _ φ σ.log (fun e he => ⟨(hlog e).1, (hlog e).2.1, ?_⟩)).symm
        rw [(hlog e).2.2]; exact (hsym _ (h.log e he)).2
      · rw [ha.output]
        show _ = s0.output ++ (σ.out.map fun z => if z = y then p.2 else z).toList.map
          fun z => (z.val s0 (p.1.vals inp)).setWidth 8
        rw [Array.toList_map, List.map_map]
        congr 1; apply List.map_congr_left; intro z hz
        simp only [Function.comp]; rw [(hsym _ (h.out z hz)).2]
  · simp only [Option.some.injEq] at hf; subst hf; exact Forced.refl h

theorem forceRegs_ok : ∀ (rs : List Reg) {σ σ' : St}, OkInv cfg inp σ → σ.forceRegs rs = some σ' →
    Forced cfg s0 inp σ σ'
  | [], σ, σ', h, hf => by
    simp only [St.forceRegs, Option.some.injEq] at hf; subst hf; exact Forced.refl h
  | r :: rs, σ, σ', h, hf => by
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.1 hf
    have f1 := force_ok (s0 := s0) h (h.regs r) h1
    exact f1.trans (forceRegs_ok rs f1.ok h2)

theorem forceLog_ok : ∀ (n k : Nat) {σ σ' : St}, OkInv cfg inp σ → σ.forceLog n k = some σ' →
    Forced cfg s0 inp σ σ'
  | 0, k, σ, σ', h, hf => by
    simp only [St.forceLog, Option.some.injEq] at hf; subst hf; exact Forced.refl h
  | n + 1, k, σ, σ', h, hf => by
    simp only [St.forceLog] at hf
    split at hf
    · rename_i e he
      obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.1 hf
      have f1 := force_ok (s0 := s0) h (h.log e (List.mem_of_getElem? he)) h1
      exact f1.trans (forceLog_ok n (k + 1) f1.ok h2)
    · simp only [Option.some.injEq] at hf; subst hf; exact Forced.refl h

theorem mkOff_ok {vs : List Word} {r : Nat} {m c : Word} {w : Bool} (h : (Sym.reg r m).Ok vs) :
    (mkOff r m c w).Ok vs ∧ (mkOff r m c w).val s0 vs = offVal (vs.getD r 0) c w := by
  unfold mkOff
  split
  · rename_i hc; obtain ⟨rfl, rfl⟩ := hc; exact ⟨h, by simp [Sym.val, offVal]⟩
  · exact ⟨h, rfl⟩

theorem agrees_jump {σ : St} {s s' : State} {pc' : Word} {P : List (Nat × Word × Word × Bool)}
    (ha : Agrees s0 inp σ s) (hef : Effect s s' 0 0 pc') : Agrees s0 inp { σ with pc := pc', pend := P } s' := by
  obtain ⟨hpc, hreg, hmem, hin, hout, hst⟩ := hef
  refine ⟨by rw [hst]; exact ha.running, hpc, fun r => ?_, by rw [hmem]; exact ha.mem,
    by rw [hin]; exact ha.input, by rw [hout]; exact ha.output⟩
  rw [hreg r, if_r0]
  exact ha.regs r

/-- An instruction the lifter reads lazily (`St.lazy`): adding a constant to a register or a lazy
sum, or a branch on a lazy sum being nonzero. -/
theorem and1_cases (x : Word) : (x &&& 1) = 0 ∨ (x &&& 1) = 1 := by
  rcases Bool.eq_false_or_eq_true (x.getLsbD 0) with h | h
  · right; ext i hi; by_cases hi0 : i = 0 <;> simp_all [BitVec.getElem_and, BitVec.getLsbD_eq_getElem]
  · left; ext i hi; by_cases hi0 : i = 0 <;> simp_all [BitVec.getElem_and, BitVec.getLsbD_eq_getElem]

theorem bits_len (b : B) (r : Nat) : ∀ ps : List Nat, (b.bits r ps).2.length = ps.length
  | [] => rfl
  | p :: ps => by simp only [B.bits, List.length_cons, bits_len _ r ps]

/-- **A table lookup** (`St.lookup`): the program's register holds the load's value at
`base + x` for the value `x` of register `r`. -/
theorem lookup_ok {σ σ1 : St} {r : Nat} {m base : Word} {op : LOp} {y : Sym} (h : OkInv cfg inp σ)
    (hr : (Sym.reg r m).Ok (σ.b.vals inp)) (hl : σ.lookup cfg r m base op = some (σ1, y)) :
    σ1 = { σ with b := σ1.b, roms := σ1.roms } ∧ σ.b.Ext σ1.b ∧ (∃ t, σ1.roms.toList = σ.roms.toList ++ t) ∧
      y.Ok (σ1.b.vals inp) ∧
      ∀ s, Agrees s0 inp σ s → RomOk cfg s0 σ1 →
        op.load s.mem (base + (σ.b.vals inp).getD r 0) = y.val s0 (σ1.b.vals inp) := by
  unfold St.lookup at hl
  dsimp only at hl
  split at hl
  · rename_i hc1
    split at hl
    · rename_i hc2
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq, Bool.not_eq_true',
        List.isEmpty_eq_false_iff, ne_eq] at hc1 hc2
      obtain ⟨⟨hwf, hne⟩, hchk⟩ := hc2
      obtain ⟨-, hmem⟩ := hc1
      generalize hv : (σ.b.vals inp).getD r 0 = v
      obtain ⟨b1, b2, b3, b4⟩ := bits_res h.nin hr.1 (posOf m)
      have hlenb := bits_len σ.b r (posOf m)
      obtain ⟨k1, k2, k3⟩ := block_res (b := (σ.b.bits r (posOf m)).1) (by rw [b1.1]; exact h.nin) b2
        (by rw [hlenb]; exact hwf) hne
      rw [b3, hv, hlenb] at k3
      have hbits : bitsOf v (posOf m) ∈ bitList (posOf m).length := by
        have := mem_bitList (bitsOf v (posOf m)) (fun x hx => by
          simp only [bitsOf, List.mem_map] at hx; obtain ⟨p, -, rfl⟩ := hx; exact and1_cases _)
        simpa [bitsOf] using this
      have hT := hchk _ hbits
      have hasm := assemble_bits v m (by rw [← hv]; exact hr.2)
      refine ⟨rfl, b1.trans k1, ⟨_, by rw [Array.toList_append, List.toList_toArray]⟩, ⟨k2, mask_ones _⟩,
        fun s ha hrom => ?_⟩
      simp only [Sym.val]
      rw [k3, hT, hasm]
      obtain ⟨hall, hnone⟩ := hmem _ hbits
      rw [hasm] at hall hnone
      rw [ha.mem, load_storeMem_none op _ _ _ _ (Option.isNone_iff_eq_none.1 hnone)]
      have := load_of_bytes op s0.mem (base + v) (cfg.romWord (base + v)) 0 (fun i hi => by
        have hi8 : i < 8 := Nat.lt_of_lt_of_le hi (bytes_le8 _)
        rw [Nat.zero_add, Cfg.romWord, byte_read64 _ _ i hi8]
        refine hrom _ ?_
        simp only [Array.toList_append, List.toList_toArray, List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_range]
        right
        exact ⟨bitsOf v (posOf m), hbits, i, hi, by rw [hasm]⟩)
      simpa using this
    · simp at hl
  · simp at hl

theorem lazy_ok {σ σ' : St} {i : Instr} {dirs dirs' : List Bool} (h : OkInv cfg inp σ)
    (hl : σ.lazy cfg i dirs = some (σ', dirs')) :
    OkInv cfg inp σ' ∧ σ.Le σ' ∧ σ'.pcs = σ.pcs ∧
      ∀ s, Agrees s0 inp σ s → Fetched s i → (∀ e ∈ σ'.pend, PendHolds (σ'.b.vals inp) e) →
        RomOk cfg s0 σ' → Agrees s0 inp σ' (step s) := by
  unfold St.lazy at hl
  split at hl
  · -- add with a constant
    rename_i rd rs1 rs2
    have key : ∀ (y : Sym), y.Ok (σ.b.vals inp) →
        (∀ s, Agrees s0 inp σ s → y.val s0 (σ.b.vals inp) = s.reg rs1 + s.reg rs2) →
        some (σ.wr rd σ.b y, dirs) = some (σ', dirs') →
        OkInv cfg inp σ' ∧ σ.Le σ' ∧ σ'.pcs = σ.pcs ∧
          ∀ s, Agrees s0 inp σ s → Fetched s (.rtype .add rd rs1 rs2) →
            (∀ e ∈ σ'.pend, PendHolds (σ'.b.vals inp) e) → RomOk cfg s0 σ' → Agrees s0 inp σ' (step s) := by
      intro y hy hv he
      simp only [Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      have hres : Res (s0 := s0) inp σ.b (σ.b, y) (y.val s0 (σ.b.vals inp)) := Res.self hy rfl
      obtain ⟨k1, k2⟩ := wrTo_ok (rd := rd) (pc' := σ.pc + 4) h hres
      refine ⟨k1, k2, wrTo_pcs .., fun s ha hf _ _ => ?_⟩
      have he := step_rtype hf
      rw [ha.pc] at he
      refine wrTo_agrees ha h hres ?_
      rw [hv s ha]; exact he
    split at hl
    · rename_i c r m h1 h2
      have hrk : (Sym.reg r m).Ok (σ.b.vals inp) := by have := h.regs rs2; rw [h2] at this; exact this
      obtain ⟨o1, o2⟩ := mkOff_ok (s0 := s0) (c := c) (w := false) hrk
      refine key _ o1 (fun s ha => ?_) hl
      rw [o2, ha.regs rs1, ha.regs rs2, h1, h2]; simp [Sym.val, offVal, BitVec.add_comm]
    · rename_i r m c h1 h2
      have hrk : (Sym.reg r m).Ok (σ.b.vals inp) := by have := h.regs rs1; rw [h1] at this; exact this
      obtain ⟨o1, o2⟩ := mkOff_ok (s0 := s0) (c := c) (w := false) hrk
      refine key _ o1 (fun s ha => ?_) hl
      rw [o2, ha.regs rs1, ha.regs rs2, h1, h2]; simp [Sym.val, offVal]
    · rename_i c r m c' h1 h2
      have hrk : (Sym.reg r m).Ok (σ.b.vals inp) := by have := h.regs rs2; rw [h2] at this; exact this
      obtain ⟨o1, o2⟩ := mkOff_ok (s0 := s0) (c := c' + c) (w := false) hrk
      refine key _ o1 (fun s ha => ?_) hl
      rw [o2, ha.regs rs1, ha.regs rs2, h1, h2]; simp only [Sym.val, offVal, Bool.false_eq_true, ite_false]; bv_omega
    · rename_i r m c' c h1 h2
      have hrk : (Sym.reg r m).Ok (σ.b.vals inp) := by have := h.regs rs1; rw [h1] at this; exact this
      obtain ⟨o1, o2⟩ := mkOff_ok (s0 := s0) (c := c' + c) (w := false) hrk
      refine key _ o1 (fun s ha => ?_) hl
      rw [o2, ha.regs rs1, ha.regs rs2, h1, h2]; simp only [Sym.val, offVal, Bool.false_eq_true, ite_false]; bv_omega
    · simp at hl
  · -- a load from a read-only table
    rename_i op rd rs1 imm
    split at hl
    · rename_i r m c hc
      obtain ⟨⟨σ1, y⟩, hlk, he⟩ := Option.map_eq_some_iff.1 hl
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hrk : (Sym.reg r m).Ok (σ.b.vals inp) := by have := h.regs rs1; rw [hc] at this; exact this
      obtain ⟨e1, ext1, ⟨tr, htr⟩, hy, hval⟩ := lookup_ok (s0 := s0) h hrk hlk
      have h1 : OkInv cfg inp σ1 := by
        have := h.ext ext1; rw [e1]; exact ok_roms this
      have hres : Res (s0 := s0) inp σ1.b (σ1.b, y) (y.val s0 (σ1.b.vals inp)) := Res.self hy rfl
      obtain ⟨k1, k2⟩ := wrTo_ok (rd := rd) (pc' := σ1.pc + 4) h1 hres
      have le1 : σ.Le σ1 := by
        rw [e1]; exact ⟨ext1, ⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, LogLe.of_eq rfl, ⟨tr, by rw [← htr, e1]⟩⟩
      have hpcs : σ1.pcs = σ.pcs := by rw [e1]
      have hpc1 : σ1.pc = σ.pc := by rw [e1]
      refine ⟨k1, le1.trans k2, by simp only [St.wr, wrTo_pcs, hpcs], fun s ha hf _ hrom => ?_⟩
      have a1 : Agrees s0 inp σ1 s := by
        have := ha.ext h ext1; rw [e1]; exact agrees_roms this
      have hrom1 : RomOk cfg s0 σ1 := fun x hx => hrom x (by simpa [St.wr] using hx)
      have he := step_load hf
      have hx : s.reg rs1 + imm.signExtend 64 = (c + imm.signExtend 64) + (σ.b.vals inp).getD r 0 := by
        rw [ha.regs rs1, hc]; simp only [Sym.val, offVal, Bool.false_eq_true, ite_false]; bv_omega
      rw [hx, hval s ha hrom1, ha.pc, ← hpc1] at he
      exact wrTo_agrees a1 h1 hres he
    · simp at hl
  · -- addi
    rename_i rd rs1 imm
    have key : ∀ (y : Sym) (g : Word → Word), y.Ok (σ.b.vals inp) →
        (∀ s, Agrees s0 inp σ s → y.val s0 (σ.b.vals inp) = g (s.reg rs1) + imm.signExtend 64) →
        (∀ x, g x = x) →
        some (σ.wr rd σ.b y, dirs) = some (σ', dirs') →
        OkInv cfg inp σ' ∧ σ.Le σ' ∧ σ'.pcs = σ.pcs ∧
          ∀ s, Agrees s0 inp σ s → Fetched s (.itype .addi rd rs1 imm) →
            (∀ e ∈ σ'.pend, PendHolds (σ'.b.vals inp) e) → RomOk cfg s0 σ' → Agrees s0 inp σ' (step s) := by
      intro y g hy hv hg he
      simp only [Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      have hres : Res (s0 := s0) inp σ.b (σ.b, y) (y.val s0 (σ.b.vals inp)) := Res.self hy rfl
      obtain ⟨k1, k2⟩ := wrTo_ok (rd := rd) (pc' := σ.pc + 4) h hres
      refine ⟨k1, k2, wrTo_pcs .., fun s ha hf _ _ => ?_⟩
      have he := step_itype hf
      rw [ha.pc] at he
      refine wrTo_agrees ha h hres ?_
      rw [hv s ha, hg]; exact he
    split at hl
    · rename_i r m hr
      have hrk : (Sym.reg r m).Ok (σ.b.vals inp) := by have := h.regs rs1; rw [hr] at this; exact this
      obtain ⟨o1, o2⟩ := mkOff_ok (s0 := s0) (c := imm.signExtend 64) (w := false) hrk
      refine key _ id o1 (fun s ha => ?_) (fun _ => rfl) hl
      rw [o2, ha.regs rs1, hr]; rfl
    · rename_i r m c hr
      have hrk : (Sym.reg r m).Ok (σ.b.vals inp) := by have := h.regs rs1; rw [hr] at this; exact this
      obtain ⟨o1, o2⟩ := mkOff_ok (s0 := s0) (c := c + imm.signExtend 64) (w := false) hrk
      refine key _ id o1 (fun s ha => ?_) (fun _ => rfl) hl
      rw [o2, ha.regs rs1, hr]; simp [Sym.val, offVal, BitVec.add_assoc]
    · simp at hl
  · -- addiw
    rename_i rd rs1 imm
    have key : ∀ (y : Sym), y.Ok (σ.b.vals inp) →
        (∀ s, Agrees s0 inp σ s → y.val s0 (σ.b.vals inp) = addiwEval (s.reg rs1) imm) →
        some (σ.wr rd σ.b y, dirs) = some (σ', dirs') →
        OkInv cfg inp σ' ∧ σ.Le σ' ∧ σ'.pcs = σ.pcs ∧
          ∀ s, Agrees s0 inp σ s → Fetched s (.addiw rd rs1 imm) →
            (∀ e ∈ σ'.pend, PendHolds (σ'.b.vals inp) e) → RomOk cfg s0 σ' → Agrees s0 inp σ' (step s) := by
      intro y hy hv he
      simp only [Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      have hres : Res (s0 := s0) inp σ.b (σ.b, y) (y.val s0 (σ.b.vals inp)) := Res.self hy rfl
      obtain ⟨k1, k2⟩ := wrTo_ok (rd := rd) (pc' := σ.pc + 4) h hres
      refine ⟨k1, k2, wrTo_pcs .., fun s ha hf _ _ => ?_⟩
      have he := step_addiw hf
      rw [ha.pc] at he
      refine wrTo_agrees ha h hres ?_
      rw [hv s ha]; exact he
    split at hl
    · rename_i r m hr
      have hrk : (Sym.reg r m).Ok (σ.b.vals inp) := by have := h.regs rs1; rw [hr] at this; exact this
      refine key _ (show (Sym.off r m (imm.signExtend 64) true).Ok _ from hrk) (fun s ha => ?_) hl
      rw [ha.regs rs1, hr]
      simp only [Sym.val]
      rw [show addiwEval ((σ.b.vals inp).getD r 0) imm =
        addiwEval (offVal ((σ.b.vals inp).getD r 0) 0 false) imm by simp [offVal], addiw_offVal]
      simp
    · rename_i r m c w hr
      have hrk : (Sym.reg r m).Ok (σ.b.vals inp) := by have := h.regs rs1; rw [hr] at this; exact this
      refine key _ (show (Sym.off r m (c + imm.signExtend 64) true).Ok _ from hrk) (fun s ha => ?_) hl
      rw [ha.regs rs1, hr]
      simp only [Sym.val]
      rw [addiw_offVal]
    · simp at hl
  · -- a branch on a lazy sum
    rename_i op rs1 rs2 imm
    split at hl
    · rename_i d dirs''
      split at hl
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨⟨hne, hr2⟩, hal⟩ := hc
        split at hl
        · rename_i r m c w hr
          simp only [Option.some.injEq, Prod.mk.injEq] at hl; obtain ⟨rfl, rfl⟩ := hl
          have hrk : (Sym.reg r m).Ok (σ.b.vals inp) := by have := h.regs rs1; rw [hr] at this; exact this
          refine ⟨⟨h.nin, h.regs, h.log, h.out, h.conds, fun e he => ?_⟩,
            ⟨B.Ext.refl _, ⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[(r, m, c, w)], rfl⟩, LogLe.of_eq (by simp), ⟨[], by simp⟩⟩, rfl,
            fun s ha hf hp _ => ?_⟩
          · rcases List.mem_append.1 he with he | he
            · exact h.pend e he
            · rw [List.mem_singleton.1 he]; exact hrk
          · have hv := hp (r, m, c, w) (by simp)
            have hx : s.reg rs1 = offVal ((σ.b.vals inp).getD r 0) c w := by rw [ha.regs rs1, hr]; rfl
            have hz : s.reg rs2 = 0 := by rw [hr2]; rfl
            have hcd : op.cond (s.reg rs1) (s.reg rs2) = d := by
              rw [hx, hz]
              unfold neZero at hne
              cases op <;> cases d <;> simp_all [BOp.cond, PendHolds]
            have hef := step_branch hf (fun hcnd => by
              rw [hcd] at hcnd; subst hcnd; rw [ha.pc]; simpa using hal)
            rw [hcd, ha.pc] at hef
            exact agrees_jump ha hef
        · simp at hl
      · simp at hl
    · simp at hl
  · simp at hl

/-- **One instruction**: lazily, or with its operands written and then as `liftCore` says. -/
theorem liftInstr_ok (hinp : inp = cfg.srcs.map (srcVal s0)) {σ σ' : St} {i : Instr} {dirs dirs' : List Bool}
    (h : OkInv cfg inp σ) (hl : liftInstr cfg σ i dirs = some (σ', dirs')) :
    OkInv cfg inp σ' ∧ σ.Le σ' ∧ σ'.pcs = σ.pcs ∧
      ∀ s, Agrees s0 inp σ s → Fetched s i → (∀ q ∈ σ'.conds.toList, (σ'.b.vals inp).getD q 0 = 1) →
        (∀ e ∈ σ'.pend, PendHolds (σ'.b.vals inp) e) → RomOk cfg s0 σ' → Agrees s0 inp σ' (step s) := by
  unfold liftInstr at hl
  split at hl
  · rename_i p hp
    simp only [Option.some.injEq] at hl; subst hl
    obtain ⟨k1, k2, k3, k4⟩ := lazy_ok (s0 := s0) h hp
    exact ⟨k1, k2, k3, fun s ha hf _ hpd hr => k4 s ha hf hpd hr⟩
  · obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.1 hl
    have f := forceRegs_ok (s0 := s0) _ h h1
    obtain ⟨k1, k2, k3, k4⟩ := liftCore_ok (s0 := s0) hinp f.ok h2
    exact ⟨k1, f.le.trans k2, k3.trans f.pcs, fun s ha hf hc _ hr => k4 s (f.agrees s ha) hf hc hr⟩

theorem liftOne_ok (hinp : inp = cfg.srcs.map (srcVal s0)) {σ σ' : St} {dirs dirs' : List Bool}
    (h : OkInv cfg inp σ) (hl : liftOne cfg σ dirs = some (σ', dirs')) :
    OkInv cfg inp σ' ∧ σ.Le σ' ∧ σ.pc ∈ σ'.pcs.toList ∧
      ∀ s, Agrees s0 inp σ s → s0.mem.read32 σ.pc = cfg.code σ.pc →
        (∀ r ∈ σ.log, r.overlaps σ.pc 4 = false) →
        (∀ q ∈ σ'.conds.toList, (σ'.b.vals inp).getD q 0 = 1) →
        (∀ e ∈ σ'.pend, PendHolds (σ'.b.vals inp) e) → RomOk cfg s0 σ' → Agrees s0 inp σ' (step s) := by
  unfold liftOne at hl
  split at hl
  · rename_i hal
    split at hl
    · rename_i i hdec
      have hp : OkInv cfg inp { σ with pcs := σ.pcs.push σ.pc } := ⟨h.nin, h.regs, h.log, h.out, h.conds, h.pend⟩
      obtain ⟨k1, k2, k3, k4⟩ := liftInstr_ok (s0 := s0) hinp hp hl
      refine ⟨k1, St.Le.trans (b := { σ with pcs := σ.pcs.push σ.pc })
          ⟨B.Ext.refl _, ⟨[], by simp⟩, ⟨[σ.pc], by simp⟩, ⟨[], by simp⟩, LogLe.of_eq (by simp), ⟨[], by simp⟩⟩ k2,
        by rw [k3]; simp,
        fun s ha hcode hap hc hpd hr => k4 s ⟨ha.running, ha.pc, ha.regs, ha.mem, ha.input, ha.output⟩ ⟨ha.running,
          by rw [ha.pc]; exact hal, ?_⟩ hc hpd hr⟩
      show decode (s.mem.read32 s.pc) = some i
      rw [ha.mem, ha.pc, read32_storeMem _ _ _ _ hap, hcode]
      exact hdec
    · simp at hl
  · simp at hl

theorem liftN_le (hinp : inp = cfg.srcs.map (srcVal s0)) :
    ∀ (n : Nat) {σ σf : St} {dirs dirs' : List Bool}, OkInv cfg inp σ → liftN cfg n σ dirs = some (σf, dirs') →
      OkInv cfg inp σf ∧ σ.Le σf
  | 0, _, _, _, _, h, hl => by
    simp only [liftN, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    exact ⟨h, St.Le.refl _⟩
  | n + 1, σ, σf, dirs, dirs', h, hl => by
    obtain ⟨⟨σ', d'⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 hl
    obtain ⟨k1, k2, -, -⟩ := liftOne_ok (s0 := s0) hinp h h1
    obtain ⟨m1, m2⟩ := liftN_le hinp n k1 h2
    exact ⟨m1, k2.trans m2⟩

theorem runFrom_succ {n k : Nat} {s : State} (h : s.status = .running) :
    runFrom (n + 1) k s = runFrom n (k + 1) (step s) := by
  simp [runFrom, h]

theorem liftN_sound (hinp : inp = cfg.srcs.map (srcVal s0)) :
    ∀ (n : Nat) {σ σf : St} {dirs dirs' : List Bool} (s : State) (k : Nat), OkInv cfg inp σ → Agrees s0 inp σ s →
      liftN cfg n σ dirs = some (σf, dirs') →
      (∀ p ∈ σf.pcs.toList, s0.mem.read32 p = cfg.code p ∧ ∀ r ∈ σf.log, r.overlaps p 4 = false) →
      (∀ q ∈ σf.conds.toList, (σf.b.vals inp).getD q 0 = 1) →
      (∀ e ∈ σf.pend, PendHolds (σf.b.vals inp) e) → RomOk cfg s0 σf →
      Agrees s0 inp σf (runFrom n k s).2 ∧ (runFrom n k s).1 = k + n
  | 0, _, _, _, _, s, k, _, ha, hl, _, _, _, _ => by
    simp only [liftN, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    exact ⟨ha, rfl⟩
  | n + 1, σ, σf, dirs, dirs', s, k, h, ha, hl, hpc, hc, hpd, hr => by
    obtain ⟨⟨σ', d'⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 hl
    obtain ⟨k1, k2, k3, k4⟩ := liftOne_ok (s0 := s0) hinp h h1
    obtain ⟨-, ⟨e, ⟨tc, hcs⟩, ⟨tp, hps⟩, ⟨tq, hqs⟩, hls, ⟨tr, hrs⟩⟩⟩ := liftN_le (s0 := s0) hinp n k1 h2
    obtain ⟨-, -, -, -, hls0, -⟩ := k2
    have hp := hpc σ.pc (by rw [hps]; exact List.mem_append_left _ k3)
    have hap : ∀ r ∈ σ.log, r.overlaps σ.pc 4 = false := by
      intro r hr0
      obtain ⟨r', hr', hw⟩ := (hls0.trans hls) r hr0
      exact overlaps_within hw (by decide) (hp.2 r' hr')
    have hc' : ∀ q ∈ σ'.conds.toList, (σ'.b.vals inp).getD q 0 = 1 := by
      intro q hq
      obtain ⟨t, ht⟩ := e.vals (inp := inp)
      have := hc q (by rw [hcs]; exact List.mem_append_left _ hq)
      rw [ht, getD_append_lt (k1.conds q hq)] at this
      exact this
    have hpd' : ∀ e' ∈ σ'.pend, PendHolds (σ'.b.vals inp) e' := by
      intro e' he'
      obtain ⟨t, ht⟩ := e.vals (inp := inp)
      have := hpd e' (by rw [hqs]; exact List.mem_append_left _ he')
      unfold PendHolds at this ⊢
      rw [ht, getD_append_lt (k1.pend e' he').1] at this
      exact this
    have hr' : RomOk cfg s0 σ' := fun x hx => hr x (by rw [hrs]; exact List.mem_append_left _ hx)
    have a' := k4 s ha hp.1 hap hc' hpd' hr'
    rw [runFrom_succ ha.running]
    obtain ⟨r1, r2⟩ := liftN_sound hinp n (step s) (k + 1) k1 a' h2 hpc hc hpd hr
    exact ⟨r1, by rw [r2]; omega⟩

theorem knownOf_spec {cfg : Cfg} {r : Reg} {c : Word} (h : cfg.knownOf r = some c) : (r, c) ∈ cfg.known := by
  unfold Cfg.knownOf at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  have := List.mem_of_find?_eq_some hp
  have he : p.1 = r := by simpa using List.find?_some hp
  rw [← he]; exact this

theorem start_ok (hinp : inp = cfg.srcs.map (srcVal s0)) (pc : Word) :
    OkInv cfg inp (St.start cfg pc) ∧ ∀ s, s = s0 → s0.status = .running → s0.pc = pc →
      (∀ p ∈ cfg.known, s0.reg p.1 = p.2) → Agrees s0 inp (St.start cfg pc) s := by
  have hv : (St.start cfg pc).b.vals inp = inp := rfl
  have hn : inp.length = cfg.srcs.length := by rw [hinp, List.length_map]
  refine ⟨⟨hn, fun r => ?_, by simp [St.start], by simp [St.start], by simp [St.start],
    by simp [St.start]⟩, ?_⟩
  · rw [hv]
    simp only [St.rd, St.start]
    split; · trivial
    split; · trivial
    split
    · rename_i _ _ hm
      exact ⟨by rw [hn]; exact List.idxOf_lt_length_of_mem hm, mask_ones _⟩
    · trivial
  · rintro s rfl hrun hpc hknown
    refine ⟨hrun, hpc, fun r => ?_, rfl, rfl, by simp [St.start]⟩
    rw [hv]
    simp only [St.rd, St.start]
    split
    · rename_i hr; subst hr; rfl
    split
    · rename_i c hc; exact hknown _ (knownOf_spec hc)
    split
    · rename_i _ _ hm
      have hidx := List.idxOf_lt_length_of_mem hm
      simp only [Sym.val]
      rw [hinp, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
      simp only [Option.map_some, Option.getD_some, List.getElem_idxOf, srcVal]
    · rfl

/-- **The region's end.** `St.finish` adds one condition register per check and writes every lazy
sum: the machine values are the same, and if the final condition registers are `1`, so are the
earlier ones and every pending condition holds. -/
theorem finish_ok {σ σf : St} (h : OkInv cfg inp σ) (hf : σ.finish = some σf) :
    OkInv cfg inp σf ∧ σf.pcs = σ.pcs ∧ σf.pc = σ.pc ∧ σ.b.Ext σf.b ∧ σf.roms = σ.roms ∧
      (∀ s, Agrees s0 inp σ s → Agrees s0 inp σf s) ∧
      ((∀ q ∈ σf.conds.toList, (σf.b.vals inp).getD q 0 = 1) →
        (∀ q ∈ σ.conds.toList, (σ.b.vals inp).getD q 0 = 1) ∧ ∀ e ∈ σ.pend, PendHolds (σ.b.vals inp) e) := by
  unfold St.finish at hf
  dsimp only at hf
  split at hf
  · rename_i hck
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq] at hck
    obtain ⟨hcov, hks⟩ := hck
    have hr : ∀ k ∈ checksOf σ.pend, k.r < (σ.b.vals inp).length := by
      intro k hk; rw [B.vals_length h.nin]; exact (hks k hk).2
    obtain ⟨c1, -, c3, c4⟩ := chks_res (checksOf σ.pend) σ.b h.nin hr
    have h1 := h.ext c1
    have ok1 : OkInv cfg inp
        { σ with b := (σ.b.chks (checksOf σ.pend)).1, conds := σ.conds ++ (σ.b.chks (checksOf σ.pend)).2.toArray } := by
      refine ⟨h1.nin, h1.regs, h1.log, h1.out, fun q hq => ?_, h1.pend⟩
      simp only [Array.toList_append, List.mem_append, List.toList_toArray] at hq
      rcases hq with hq | hq
      · exact h1.conds q hq
      · exact c3 q hq
    obtain ⟨σ2, h2, hf2⟩ := Option.bind_eq_some_iff.1 hf
    have f2 := forceRegs_ok (s0 := s0) _ ok1 h2
    obtain ⟨σ3, h3, hf3⟩ := Option.bind_eq_some_iff.1 hf2
    have f3 := forceLog_ok (s0 := s0) _ _ f2.ok h3
    split at hf3
    · simp only [Option.some.injEq] at hf3; subst σ3
      have f := f2.trans f3
      refine ⟨f.ok, f.pcs, f.pc, c1.trans f.le.1, f.roms, fun s ha => f.agrees s ?_, fun hc => ?_⟩
      · have a1 := ha.ext h c1
        exact ⟨a1.running, a1.pc, a1.regs, a1.mem, a1.input, a1.output⟩
      · obtain ⟨t, ht⟩ := f.le.1.vals (inp := inp)
        obtain ⟨t1, ht1⟩ := c1.vals (inp := inp)
        have hc1 : ∀ q ∈ σ.conds.toList ++ (σ.b.chks (checksOf σ.pend)).2,
            ((σ.b.chks (checksOf σ.pend)).1.vals inp).getD q 0 = 1 := by
          intro q hq
          have hq' : q ∈ σf.conds.toList := by
            rw [f.conds]; simpa [Array.toList_append] using hq
          have := hc q hq'
          rcases List.mem_append.1 hq with hq | hq
          · rw [ht, getD_append_lt (h1.conds q hq)] at this; exact this
          · rw [ht, getD_append_lt (c3 q hq)] at this; exact this
        refine ⟨fun q hq => ?_, fun e he => ?_⟩
        · have := hc1 q (List.mem_append_left _ hq)
          rw [ht1, getD_append_lt (h.conds q hq)] at this; exact this
        · obtain ⟨k, hk, hcv⟩ := hcov e he
          obtain ⟨q, hq, hv⟩ := c4 k hk
          have h1q := hc1 q (List.mem_append_right _ hq)
          rw [hv] at h1q
          have hult := bit_eq_one h1q
          simp only [Chk.covers, Bool.and_eq_true, beq_iff_eq] at hcv
          obtain ⟨⟨her, hew⟩, hcov2⟩ := hcv
          unfold PendHolds
          rw [her, hew]
          exact chk_sound _ k.a k.K _ k.w (hks k hk).1 hult hcov2
    · simp at hf3
  · simp at hf

end inv

/-- `St.finish` leaves no lazy sum in a register or a stack slot. -/
theorem finish_noOff {σ σf : St} (hf : σ.finish = some σf) :
    (∀ r, (σf.rd r).isOff = false) ∧ (∀ e ∈ σf.log, e.y.isOff = false) ∧ ∀ z ∈ σf.out.toList, z.isOff = false := by
  unfold St.finish at hf
  dsimp only at hf
  split at hf
  · obtain ⟨σ2, -, hf2⟩ := Option.bind_eq_some_iff.1 hf
    obtain ⟨σ3, -, hf3⟩ := Option.bind_eq_some_iff.1 hf2
    split at hf3
    · rename_i hno
      simp only [Option.some.injEq] at hf3; subst hf3
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hno
      refine ⟨fun r => hno.1.1 r (List.mem_finRange r), hno.1.2, fun z hz => ?_⟩
      have := Array.all_eq_true.1 hno.2
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
      simpa using this k (by simpa using hk)
    · simp at hf3
  · simp at hf

/-- **A lifted region runs as its program says.** For every configuration `cfg`, start `pc`,
length `n`, directions and lifted region `L` (`lift cfg pc n dirs = some L`), and every machine
state `s0` running at `pc`: let `inp` be the input words `cfg.srcs` names at `s0` and `vs` the
registers of the program's run on them (`evalOps inp L.prog.ops`). If every condition register
of `L` is `1` in `vs`, the registers `cfg.known` names hold their values, and `s0`'s memory holds
`cfg.code` at each pc of the region and `cfg.rom` at each read-only address it read, then after
`n` steps the machine has executed `n` instructions, runs at `L.fin.pc`, and its registers, memory
(the entry memory with the region's stores applied, `storeMem`), input and output (the entry
output and the bytes the region wrote) are those `Agrees s0 inp L.fin` reads off `vs`. `lift`
itself checks that no store shares a byte with an instruction the region fetched.

Who discharges the hypotheses: `hinp`, the condition registers and the program registers' values
come from the proof of the program's relation (`Dsig.Compiler.Arx.rel_sound`, `lift_out`) with the
input words wired to the machine state's; `hknown` from the state the region starts in (the stack
pointer and return address the code before it set); `hcode` and `hrom` from the ELF loader (the
text and data segments in memory, `RvLift.Elf.initState`) and from no store having written them. -/
theorem lift_sound {cfg : Cfg} {pc : Word} {n : Nat} {dirs : List Bool} {L : Lifted}
    (hL : lift cfg pc n dirs = some L) (s0 : State) (hrun : s0.status = .running) (hpc : s0.pc = pc)
    (inp : List Word) (hinp : inp = cfg.srcs.map (srcVal s0))
    (hknown : ∀ p ∈ cfg.known, s0.reg p.1 = p.2)
    (hcode : ∀ p ∈ L.fin.pcs.toList, s0.mem.read32 p = cfg.code p)
    (hrom : ∀ x ∈ L.fin.roms.toList, s0.mem x = (cfg.rom x).getD 0)
    (hcond : ∀ q ∈ L.fin.conds.toList, (evalOps inp L.prog.ops).getD q 0 = 1) :
    (run n s0).1 = n ∧ Agrees s0 inp L.fin (run n s0).2 := by
  unfold lift at hL
  split at hL
  · rename_i σ hσ
    split at hL
    · rename_i hap
      obtain ⟨σf, hfin, rfl⟩ := Option.map_eq_some_iff.1 hL
      obtain ⟨o1, a1⟩ := start_ok (cfg := cfg) hinp pc
      obtain ⟨okσ, -⟩ := liftN_le (s0 := s0) hinp n o1 hσ
      obtain ⟨-, fpcs, -, -, froms, fag, fc⟩ := finish_ok (s0 := s0) okσ hfin
      obtain ⟨hc1, hc2⟩ := fc hcond
      have hap' : ∀ p ∈ σ.pcs.toList, ∀ r ∈ σ.log, r.overlaps p 4 = false := by
        intro p hp r hr
        have := List.all_eq_true.1 hap r hr
        rw [← Array.all_toList] at this
        simpa using List.all_eq_true.1 this p hp
      obtain ⟨r1, r2⟩ := liftN_sound hinp n s0 0 o1 (a1 s0 rfl hrun hpc hknown) hσ
        (fun p hp => ⟨hcode p (by simp only at hp ⊢; rw [fpcs]; exact hp), hap' p hp⟩) hc1 hc2
        (fun x hx => hrom x (by simp only; rw [froms]; exact hx))
      exact ⟨by simpa [run] using r2, fag _ r1⟩
    · simp at hL
  · simp at hL

/-! ## In the words an `ArxCo` instance commits -/

/-- A symbol's value read off the program's output words `out`: a register symbol is the output
word that carries it. -/
def Lifted.outVal (L : Lifted) (s0 : State) (out : List Word) : Sym → Word
  | .reg i _ => out.getD (L.prog.outputs.idxOf i) 0
  | y => y.val s0 []

theorem getD_map_idxOf {outs : List Nat} {f : Nat → Word} {i : Nat} (h : i ∈ outs) :
    (outs.map f).getD (outs.idxOf i) 0 = f i := by
  have hi := List.idxOf_lt_length_of_mem h
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
  simp

theorem outVal_eq {L : Lifted} {s0 : State} {inp : List Word} {y : Sym} (hn : y.isOff = false)
    (hy : ∀ i nz, y = .reg i nz → i ∈ L.prog.outputs) :
    L.outVal s0 (L.prog.eval inp) y = y.val s0 (evalOps inp L.prog.ops) := by
  cases y with
  | reg i nz =>
    simp only [Lifted.outVal, Prog.eval, Sym.val]
    exact getD_map_idxOf (hy i nz rfl)
  | off => simp [Sym.isOff] at hn
  | _ => rfl

theorem lift_prog {cfg : Cfg} {pc : Word} {n : Nat} {dirs : List Bool} {L : Lifted}
    (hL : lift cfg pc n dirs = some L) :
    L.prog = ⟨cfg.srcs.length, L.fin.b.ops.toList, outputsOf L.fin⟩ ∧
      (∀ r, (L.fin.rd r).isOff = false) ∧ (∀ e ∈ L.fin.log, e.y.isOff = false) ∧
      ∀ z ∈ L.fin.out.toList, z.isOff = false := by
  unfold lift at hL
  split at hL
  · split at hL
    · obtain ⟨σf, hfin, rfl⟩ := Option.map_eq_some_iff.1 hL
      exact ⟨rfl, finish_noOff hfin⟩
    · simp at hL
  · simp at hL

/-- **`lift_sound` for committed words.** If an `ArxCo` instance's input, advice and output
words `(inp, adv, out)` are in the relation of the lifted program (`Rel`, which `ArxCo` proves),
its input words are the machine's (`hinp`, the wiring), and its first `conds.size` output words
are `1` (public words the receiver pins), then the region runs as `lift_sound` says with every
register, store and output byte read off the output words (`Lifted.outVal`). -/
theorem lift_out {cfg : Cfg} {pc : Word} {n : Nat} {dirs : List Bool} {L : Lifted}
    (hL : lift cfg pc n dirs = some L) (s0 : State) (hrun : s0.status = .running) (hpc : s0.pc = pc)
    (inp adv out : List Word) (hinp : inp = cfg.srcs.map (srcVal s0))
    (hknown : ∀ p ∈ cfg.known, s0.reg p.1 = p.2)
    (hcode : ∀ p ∈ L.fin.pcs.toList, s0.mem.read32 p = cfg.code p)
    (hrom : ∀ x ∈ L.fin.roms.toList, s0.mem x = (cfg.rom x).getD 0)
    (hrel : Rel L.prog inp adv out) (hcond : ∀ q < L.fin.conds.size, out.getD q 0 = 1) :
    (run n s0).1 = n ∧ (run n s0).2.status = .running ∧ (run n s0).2.pc = L.fin.pc ∧
      (∀ r, (run n s0).2.reg r = L.outVal s0 out (L.fin.rd r)) ∧
      (run n s0).2.mem = storeMem s0.mem (L.outVal s0 out) L.fin.log ∧
      (run n s0).2.input = s0.input ∧
      (run n s0).2.output = s0.output ++ L.fin.out.toList.map fun y => (L.outVal s0 out y).setWidth 8 := by
  have hout := rel_sound _ _ _ _ hrel
  obtain ⟨hp, hno1, hno2, hno3⟩ := lift_prog hL
  have hcond' : ∀ q ∈ L.fin.conds.toList, (evalOps inp L.prog.ops).getD q 0 = 1 := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    have := hcond k (by simpa using hk)
    rw [hout, Prog.eval, hp] at this
    simp only [outputsOf] at this
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_append_left (by simpa using hk),
      List.getElem?_eq_getElem hk] at this
    simpa [hp] using this
  obtain ⟨r1, a⟩ := lift_sound hL s0 hrun hpc inp hinp hknown hcode hrom hcond'
  have hmem : ∀ y : Sym, (y ∈ (List.finRange 32).map L.fin.rd ∨ y ∈ L.fin.log.map (·.y) ∨ y ∈ L.fin.out.toList) →
      L.outVal s0 out y = y.val s0 (evalOps inp L.prog.ops) := by
    intro y hy
    rw [hout]
    apply outVal_eq
    · rcases hy with hy | hy | hy
      · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hy; exact hno1 r
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy; exact hno2 e he
      · exact hno3 y hy
    intro i nz rfl
    rw [hp]
    simp only [outputsOf, List.mem_append]
    right
    rw [List.mem_eraseDups]
    rcases hy with hy | hy | hy
    · obtain ⟨r, -, hr⟩ := List.mem_map.1 hy
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.2 ⟨r, List.mem_finRange r, by rw [hr]; simp [symOut]⟩))
    · obtain ⟨e, he, hr⟩ := List.mem_map.1 hy
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, by rw [hr]; simp [symOut]⟩))
    · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hy, by simp [symOut]⟩)
  refine ⟨r1, a.running, a.pc, fun r => ?_, ?_, a.input, ?_⟩
  · rw [a.regs r, hmem _ (Or.inl (List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩))]; rw [hp]; rfl
  · rw [a.mem]
    apply storeMem_congr
    intro e he
    rw [hmem _ (Or.inr (Or.inl (List.mem_map.2 ⟨e, he, rfl⟩))), hp]; rfl
  · rw [a.output]; congr 1; apply List.map_congr_left; intro y hy
    rw [hmem _ (Or.inr (Or.inr hy)), hp]; rfl

#assert_std_axioms lift_sound lift_out liftN_sound liftInstr_ok liftCore_ok lazy_ok force_ok finish_ok chks_res
  chk_sound addiw_offVal Op1.sym_res Op2.sym_res Term.sym_ok bytesAt_ok outByte_ok writeOut_ok load_storeMem_some load_storeMem_none
  add_res sub_res or_res and_res cond_res srliw_eq slliw_eq sraiw_eq sext_lo ext_res lookup_ok assemble_bits
  block_res bits_res

end RvLift.Arx
