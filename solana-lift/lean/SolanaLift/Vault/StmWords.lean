-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.StmEval

/-!
# The words that the compiler has in registers

`Cache.Has`: the registers have the words that the compiler's account says. Every piece of straight-line code that `Stm.comp` writes for expressions, comparisons, arguments and stores
comes to the words that they mean (`E.val`) and leaves registers that have what the account says afterwards; where the expression has no word, for a load that is none, neither has the
code. A store changes no word that the account keeps (`stays_ok`), in any memory.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

/-! ## Registers by number -/

def rg (n : Nat) : Reg := .ofNat n

theorem rg_toNat {n : Nat} (hn : n < 11) : (rg n).toNat = n := by simp [rg]; omega

theorem rg_ne {a b : Nat} (ha : a < 11) (hb : b < 11) (n : a ≠ b) : rg a ≠ rg b := fun e => n (by
  have := congrArg UInt8.toNat e
  rwa [rg_toNat ha, rg_toNat hb] at this)

theorem rg_lt10 {n : Nat} (hn : n < 10) : rg n < 10 := by
  rw [UInt8.lt_iff_toNat_lt, rg_toNat (by omega)]; exact hn

theorem rg_lt11 {n : Nat} (hn : n < 11) : rg n < 11 := by
  rw [UInt8.lt_iff_toNat_lt, rg_toNat hn]; exact hn

/-! ## Constants -/

theorem Bop.eval (op : Bop) (a b : UInt64) : evalAlu64 .v3 op.alu false a b = op.app a b := by
  cases op <;> simp [Bop.alu, evalAlu64, Bop.app, Bop.val]

theorem short_eq {v : UInt64} (h : isShort v = true) : sext32To64 (half v) = v := eq_of_beq h

theorem E.imm?_val {e : E} {i : Int32} (h : e.imm? = some i) (g : GuestMem) : e.val g = some (sext32To64 i) := by
  cases e with
  | lit v =>
    simp only [E.imm?] at h
    split at h
    · rename_i s; cases h; rw [short_eq s]; rfl
    · cases h
  | _ => cases h

theorem sext_zero {i : Int32} (h : sext32To64 i = 0) : i = 0 := by
  have h1 : Int64.ofInt i.toInt = 0 := by simpa [sext32To64] using congrArg UInt64.toInt64 h
  have h2 := congrArg Int64.toInt h1
  have := i.le_toInt; have := i.toInt_lt
  rw [Int64.toInt_ofInt, Int.bmod_eq_of_le (by simp [Int64.size]; omega) (by simp [Int64.size]; omega)] at h2
  exact Int32.toInt_inj.1 (by simpa using h2)

theorem Bop.imm?_val {op : Bop} {b : E} {o : AluOp} {i : Int32} (h : op.imm? b = some (o, i)) (g : GuestMem) :
    ∃ y, b.val g = some y ∧ ∀ x, evalAlu64 .v3 o true x (sext32To64 i) = some (op.val x y) ∧ op.app x y = some (op.val x y) := by
  have divs : ∀ {o'}, (b.imm?.filter (· != 0)).map (o', ·) = some (o, i) → o' = o ∧ b.imm? = some i ∧ (sext32To64 i == 0) = false := fun h => by
    simp only [Option.map_eq_some_iff, Option.filter_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨j, ⟨hj, ne⟩, rfl, rfl⟩ := h
    refine ⟨rfl, hj, ?_⟩
    simp only [bne_iff_ne, ne_eq] at ne
    simpa using fun e => ne (sext_zero e)
  cases op with
  | sub =>
    cases b with
    | lit v =>
      simp only [Bop.imm?, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨j, hj, rfl, rfl⟩ := h
      have e := Option.some.inj (E.imm?_val hj g)
      refine ⟨v, rfl, fun x => ⟨?_, by simp [Bop.app]⟩⟩
      show some (x + sext32To64 j) = some (x - v)
      rw [← e]; congr 1; grind
    | _ => cases h
  | div | mod =>
    obtain ⟨rfl, hj, ne⟩ := divs (by simpa only [Bop.imm?] using h)
    refine ⟨_, E.imm?_val hj g, fun x => ?_⟩
    have ne' : ¬ sext32To64 i = 0 := by simpa using ne
    refine ⟨?_, by simp [Bop.app, ne']⟩
    simp only [Bop.alu, evalAlu64, Version.enablePqr, Bool.and_false, Bool.false_eq_true, ite_false, ne]
    rfl
  | _ =>
    simp only [Bop.imm?, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨j, hj, rfl, rfl⟩ := h
    exact ⟨_, E.imm?_val hj g, fun x => ⟨rfl, by simp [Bop.app]⟩⟩

/-- An offset in an instruction, as a word. -/
theorem off_ofNat {n : Nat} (h : n < 32768) : off (.ofNat n) = .ofNat n := by
  unfold off
  rw [show (Int16.ofNat n).toInt = n from Int16.toInt_ofNat_of_lt (by omega)]
  rfl

/-! ## Instructions -/

theorem raw_append (a b : List Insn) (s : Regs × GuestMem) : rawRun (a ++ b) s = (rawRun a s).bind (rawRun b) := by
  induction a generalizing s with
  | nil => rfl
  | cons i a ih => simp only [List.cons_append, rawRun]; cases rawStep i s <;> simp [ih]

/-- The registers exist, and the instruction is one of the few kinds. -/
def _root_.Trjitt.Sbpf.Insn.plain : Insn → Bool
  | .alu64Imm _ r _ | .lddw r _ | .stImm _ r _ _ => r < 11
  | .alu64Reg _ r s | .ldx _ r s _ | .stx _ r s _ => r < 11 && s < 11
  | _ => false

/-- A register that no instruction writes keeps its word. -/
theorem raw_keeps {q : Reg} : ∀ (is : List Insn) {R R' : Regs} {g g' : GuestMem}, is.any (·.writes q) = false → rawRun is (R, g) = some (R', g') → R' q = R q
  | [], R, R', g, g', _, h => by cases h; rfl
  | i :: is, R, R', g, g', n, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at n
    simp only [rawRun, Option.bind_eq_some_iff] at h
    obtain ⟨⟨R1, g1⟩, h1, h2⟩ := h
    refine (raw_keeps is n.2 h2).trans ?_
    have ne : ∀ {d : Reg}, (d == q) = false → q ≠ d := fun h e => by rw [e] at h; simp at h
    have n1 := n.1
    cases i <;> simp only [rawStep, Option.map_eq_some_iff, Prod.mk.injEq, Option.some.injEq, reduceCtorEq] at h1 <;> simp only [Insn.writes] at n1
    all_goals first
      | (obtain ⟨_, _, rfl, _⟩ := h1; first | rfl | exact Regs.set_ne _ _ (ne n1))
      | (obtain ⟨rfl, _⟩ := h1; exact Regs.set_ne _ _ (ne n1))

/-! ## The account of the registers -/

/-- The registers have the words. -/
def Cache.Has (C : Cache) (g : GuestMem) (R : Regs) : Prop := ∀ x ∈ C, x.2.val g = some (R x.1)
/-- They are among the first ten. -/
def Cache.Low (C : Cache) : Prop := ∀ x ∈ C, x.1 < 10

theorem Cache.Has.sub {C D : Cache} {g : GuestMem} {R : Regs} (h : D.Has g R) (s : ∀ x ∈ C, x ∈ D) : C.Has g R := fun x hx => h x (s x hx)
theorem Cache.Low.sub {C D : Cache} (h : D.Low) (s : ∀ x ∈ C, x ∈ D) : C.Low := fun x hx => h x (s x hx)
theorem Cache.Has.nil {g : GuestMem} {R : Regs} : Cache.Has [] g R := fun _ h => by cases h

theorem Cache.mem_drop {C : Cache} {r : Reg} {x : Reg × E} : x ∈ C.drop r ↔ x ∈ C ∧ x.1 ≠ r := by simp [Cache.drop]
theorem Cache.Low.drop {C : Cache} (h : C.Low) (r : Reg) : (C.drop r).Low := h.sub fun _ hx => (Cache.mem_drop.1 hx).1

theorem Cache.Has.drop {C : Cache} {g : GuestMem} {R R' : Regs} (h : C.Has g R) {r : Reg} (e : ∀ q, q ≠ r → R' q = R q) : (C.drop r).Has g R' := fun x hx => by
  obtain ⟨m, ne⟩ := Cache.mem_drop.1 hx
  rw [e _ ne]; exact h x m

theorem Cache.find_mem {C : Cache} {e : E} {r : Reg} (h : C.find e = some r) : (r, e) ∈ C := by
  simp only [Cache.find, Option.map_eq_some_iff] at h
  obtain ⟨x, h, rfl⟩ := h
  have := List.find?_some h
  rw [← eq_of_beq this]; exact List.mem_of_find?_eq_some h

theorem Cache.near_mem {C : Cache} {e : E} {o d : Nat} {r : Reg} (h : C.near e o = some (r, d)) :
    ∃ v b, e = .lit v ∧ (r, .lit b) ∈ C ∧ d = (v - b).toNat + o ∧ d < 32768 := by
  cases e with
  | lit v =>
    obtain ⟨⟨q, x⟩, m, h⟩ := List.exists_of_findSome?_eq_some h
    cases x with
    | lit b =>
      simp only at h
      split at h
      · rename_i l; cases h; exact ⟨v, b, rfl, m, rfl, l⟩
      · cases h
    | _ => cases h
  | _ => cases h

theorem Cache.next_range (C : Cache) : 6 ≤ C.next ∧ C.next < 9 := by
  unfold Cache.next
  split; · decide
  split; · decide
  split; · decide
  cases h : C.reverse.find? fun x => decide (6 ≤ x.1) && decide (x.1 < r9) with
  | none => decide
  | some x => have := List.find?_some h; simpa using this

theorem Cache.lit_raw {C : Cache} {g : GuestMem} {R : Regs} (h : C.Has g R) (r : Reg) (v : UInt64) : rawStep (C.lit r v) (R, g) = some (R.set r v, g) := by
  unfold Cache.lit
  split
  · rename_i s
    simp only [movi, rawStep, evalAlu64, Option.map_some]
    rw [short_eq s]
  · split
    · rename_i i hi
      obtain ⟨⟨q, x⟩, m, e⟩ := List.exists_of_findSome?_eq_some hi
      cases x with
      | lit b =>
        simp only at e
        split at e
        · rename_i c
          cases e
          simp only [Bool.and_eq_true, beq_iff_eq] at c
          have := Option.some.inj (h _ m)
          simp only [addi, rawStep, evalAlu64, Option.map_some]
          rw [short_eq c.2, ← c.1, ← this]
          rw [show b + (v - b) = v by grind]
        · cases e
      | _ => cases e
    · rfl

theorem Cache.lit_plain (C : Cache) {r : Reg} (v : UInt64) (h : r < 11) : (C.lit r v).plain = true := by
  unfold Cache.lit
  split
  · exact decide_eq_true h
  · split <;> exact decide_eq_true h

/-! ## Expressions -/

theorem intoReg_raw {is : List Insn} {k : Nat} {r : Reg} {R : Regs} {g : GuestMem} :
    match rawRun is (R, g) with
    | some (R1, g1) => ∃ R2, rawRun (intoReg k is r) (R, g) = some (R2, g1) ∧ R2 (rg k) = R1 r ∧ ∀ q, q ≠ rg k → R2 q = R1 q
    | none => rawRun (intoReg k is r) (R, g) = none := by
  unfold intoReg
  cases h : rawRun is (R, g) with
  | none => dsimp only; split <;> simp [raw_append, h]
  | some x =>
    obtain ⟨R1, g1⟩ := x
    dsimp only
    split
    · rename_i e; rw [eq_of_beq e]; exact ⟨R1, h, rfl, fun _ _ => rfl⟩
    · refine ⟨R1.set (rg k) (R1 r), ?_, Regs.set_self _ _ _, fun q hq => Regs.set_ne _ _ hq⟩
      rw [raw_append, h]; rfl

theorem intoReg_plain {is : List Insn} {k : Nat} {r : Reg} (h : is.all Insn.plain = true) (hk : k < 11) (hr : r < 11) : (intoReg k is r).all Insn.plain = true := by
  unfold intoReg
  split
  · exact h
  · simp only [List.all_append, h, List.all_cons, List.all_nil, mov, Insn.plain, Bool.and_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨rg_lt11 hk, hr⟩

theorem Bop.shift_val {op : Bop} {b : E} {o d : Nat} (h : op.shift b o = some d) : ∃ n : UInt64, op = .add ∧ b = .lit n ∧ d = n.toNat + o ∧ d < 32768 := by
  unfold Bop.shift at h
  split at h
  · split at h
    · rename_i n l; cases h; exact ⟨n, rfl, rfl, rfl, l⟩
    · cases h
  · cases h

theorem lt11 {r : Reg} (h : r < 10) : r < 11 := by
  rw [UInt8.lt_iff_toNat_lt] at *; simp only [UInt8.reduceToNat] at *; omega

/-- What `E.comp` gives is made of registers that there are. -/
structure Got.Fine (G : Got) : Prop where
  is : G.is.all Insn.plain = true
  C : G.C.Low
  r : G.r < 10
  d : G.d < 32768

theorem E.comp_fine : ∀ (e : E) (at_ : Option Nat) (C : Cache) (k : Nat), k + e.need < 6 → e.fits = true → at_.getD 0 < 32768 → C.Low →
    (e.comp at_ C k).Fine ∧ (at_ = none → (e.comp at_ C k).d = 0) := by
  intro e
  induction e with
  | lit v =>
    intro at_ C k hk _ ha L
    unfold E.comp
    have k10 : rg k < 10 := rg_lt10 (by omega)
    split
    · rename_i r d h
      obtain ⟨o', rfl, h'⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, _, _, m, _, l⟩ := Cache.near_mem h'
      exact ⟨⟨rfl, L, L _ m, l⟩, fun e => by cases e⟩
    split
    · rename_i r h
      exact ⟨⟨rfl, L, L _ (Cache.find_mem h), ha⟩, fun e => by rw [e]; rfl⟩
    · refine ⟨⟨?_, ?_, k10, ha⟩, fun e => by rw [e]; rfl⟩
      · simp only [List.all_cons, List.all_nil, Bool.and_true]; exact C.lit_plain v (lt11 k10)
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact k10
        · exact L.drop _ x hx
  | ld w a o ih =>
    intro at_ C k hk f ha L
    unfold E.comp
    have k10 : rg k < 10 := rg_lt10 (by omega)
    simp only [E.fits, Bool.and_eq_true, decide_eq_true_eq] at f
    split
    · rename_i r d h
      obtain ⟨o', rfl, h'⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, _, e, _⟩ := Cache.near_mem h'
      cases e
    split
    · rename_i r h
      exact ⟨⟨rfl, L, L _ (Cache.find_mem h), ha⟩, fun e => by rw [e]; rfl⟩
    obtain ⟨F, -⟩ := ih (some o) C k hk f.1 f.2 L
    have nx := (a.comp (some o) C k).C.next_range
    have n10 : (a.comp (some o) C k).C.next < 10 := by
      have := nx.2; rw [UInt8.lt_iff_toNat_lt] at *; simp only [UInt8.reduceToNat] at *; omega
    dsimp only
    split
    · refine ⟨⟨?_, ?_, n10, ha⟩, fun e => by rw [e]; rfl⟩
      · simp only [List.all_append, F.is, List.all_cons, List.all_nil, Insn.plain, lt11 F.r, lt11 n10, decide_true, Bool.and_true]
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact n10
        · exact F.C.drop _ x hx
    · refine ⟨⟨?_, F.C.drop _, k10, ha⟩, fun e => by rw [e]; rfl⟩
      simp only [List.all_append, F.is, List.all_cons, List.all_nil, Insn.plain, lt11 F.r, lt11 (show UInt8.ofNat k < 10 from k10), decide_true, Bool.and_true]
  | bin op a b iha ihb =>
    intro at_ C k hk f ha L
    unfold E.comp
    have k10 : rg k < 10 := rg_lt10 (by omega)
    simp only [E.need] at hk
    simp only [E.fits, Bool.and_eq_true] at f
    split
    · rename_i r d h
      obtain ⟨o', rfl, h'⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, _, e, _⟩ := Cache.near_mem h'
      cases e
    split
    · rename_i r h
      exact ⟨⟨rfl, L, L _ (Cache.find_mem h), ha⟩, fun e => by rw [e]; rfl⟩
    obtain ⟨F, -⟩ := iha none C k (by omega) f.1 (by decide) L
    have M := intoReg_plain (k := k) F.is (by omega) (lt11 F.r)
    dsimp only
    split
    · split
      · rename_i d h
        obtain ⟨o', rfl, h'⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨n, _, _, _, l⟩ := Bop.shift_val h'
        exact ⟨(iha (some d) C k (by omega) f.1 l L).1, fun e => by cases e⟩
      · refine ⟨⟨?_, F.C.drop _, k10, ha⟩, fun e => by rw [e]; rfl⟩
        simp only [List.all_append, M, List.all_cons, List.all_nil, Insn.plain, lt11 (show UInt8.ofNat k < 10 from k10), decide_true, Bool.and_true]
    · obtain ⟨H, -⟩ := ihb none ((a.comp none C k).C.drop (.ofNat k)) (k + 1) (by omega) f.2 (by decide) (F.C.drop _)
      refine ⟨⟨?_, H.C.drop _, k10, ha⟩, fun e => by rw [e]; rfl⟩
      simp only [List.all_append, M, H.is, List.all_cons, List.all_nil, Insn.plain, lt11 H.r, lt11 (show UInt8.ofNat k < 10 from k10), decide_true, Bool.and_true]

/-- What instructions leave: a word, the registers below `k`, and what the account says; or they end the program, where there is no word. -/
def Leaves (y : Option UInt64) (g : GuestMem) (G : Got) (o k : Nat) (R : Regs) : Prop :=
  match y with
  | some v => ∃ R', rawRun G.is (R, g) = some (R', g) ∧ G.C.Has g R' ∧ R' G.r + .ofNat G.d = v + .ofNat o ∧ ∀ q, q < k → R' (rg q) = R (rg q)
  | none => rawRun G.is (R, g) = none

theorem next_ne {C : Cache} {q : Nat} (h : q < 6) : rg q ≠ C.next := fun e => by
  have := C.next_range.1
  rw [← e, UInt8.le_iff_toNat_le, rg_toNat (by omega)] at this
  simp only [UInt8.reduceToNat] at this; omega

theorem E.comp_leaves (g : GuestMem) : ∀ (e : E) (at_ : Option Nat) (C : Cache) (k : Nat) (R : Regs), k + e.need < 6 → e.fits = true → at_.getD 0 < 32768 → C.Low → C.Has g R →
    Leaves (e.val g) g (e.comp at_ C k) (at_.getD 0) k R := by
  have found : ∀ (e : E) (at_ : Option Nat) (C : Cache) (k : Nat) (R : Regs) {r : Reg}, C.find e = some r → C.Has g R → Leaves (e.val g) g ⟨[], C, r, at_.getD 0⟩ (at_.getD 0) k R := fun e at_ C k R r h H => by
    have := H _ (Cache.find_mem h)
    simp only [Leaves, this]
    exact ⟨R, rfl, H, rfl, fun _ _ => rfl⟩
  intro e
  induction e with
  | lit v =>
    intro at_ C k R hk _ ha L H
    unfold E.comp
    split
    · rename_i r d h
      obtain ⟨o', rfl, h'⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨v', b, e, m, hd, l⟩ := Cache.near_mem h'
      cases e
      refine ⟨R, rfl, H, ?_, fun _ _ => rfl⟩
      rw [← Option.some.inj (H _ m), hd]
      simp only [Option.getD_some, UInt64.ofNat_add, UInt64.ofNat_toNat]
      grind
    split
    · rename_i r h; exact found _ at_ C k R h H
    · refine ⟨R.set (rg k) v, ?_, ?_, ?_, fun q hq => Regs.set_ne _ _ (rg_ne (by omega) (by omega) (by omega))⟩
      · simp only [rawRun]; rw [Cache.lit_raw H]; rfl
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact congrArg some (Regs.set_self _ _ _).symm
        · exact H.drop (fun q hq => Regs.set_ne _ _ hq) x hx
      · dsimp only; rw [show R.set (rg k) v (UInt8.ofNat k) = v from Regs.set_self _ _ _]
  | ld w a o ih =>
    intro at_ C k R hk f ha L H
    unfold E.comp
    simp only [E.fits, Bool.and_eq_true, decide_eq_true_eq] at f
    split
    · rename_i r d h
      obtain ⟨o', rfl, h'⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, _, e, _⟩ := Cache.near_mem h'
      cases e
    split
    · rename_i r h; exact found _ at_ C k R h H
    have F := (E.comp_fine a (some o) C k hk f.1 f.2 L).1
    have I := ih (some o) C k R hk f.1 f.2 L H
    simp only [Leaves, Option.getD_some] at I
    dsimp only
    -- The load, into either register.
    have go : ∀ (r : Reg) (C' : Cache) (keep : Bool), (∀ q, q < k → rg q ≠ r) → (C' = if keep then (r, .ld w a o) :: (a.comp (some o) C k).C.drop r else (a.comp (some o) C k).C.drop r) →
        Leaves ((E.ld w a o).val g) g ⟨(a.comp (some o) C k).is ++ [.ldx w r (a.comp (some o) C k).r (.ofNat (a.comp (some o) C k).d)], C', r, at_.getD 0⟩ (at_.getD 0) k R := by
      intro r C' keep ne hC
      simp only [Leaves, E.val]
      cases ea : a.val g with
      | none => rw [ea] at I; simp only [Option.bind_none, raw_append, I]
      | some x =>
        rw [ea] at I
        obtain ⟨R1, h1, h2, h3, h4⟩ := I
        simp only [Option.bind_some, raw_append, h1, rawRun, rawStep]
        rw [off_ofNat F.d, h3, off_ofNat f.2]
        cases el : g.load w (x + .ofNat o) with
        | none => rfl
        | some y =>
          refine ⟨R1.set r y, rfl, ?_, by rw [Regs.set_self], fun q hq => (Regs.set_ne _ _ (ne q hq)).trans (h4 q hq)⟩
          have D : ((a.comp (some o) C k).C.drop r).Has g (R1.set r y) := h2.drop fun q hq => Regs.set_ne _ _ hq
          rw [hC]
          split
          · intro z hz
            rcases List.mem_cons.1 hz with rfl | hz
            · show (E.ld w a o).val g = some (R1.set r y r)
              simp only [E.val, ea, Option.bind_some, Regs.set_self]; rw [off_ofNat f.2]; exact el
            · exact D z hz
          · exact D
    split
    · exact go _ _ true (fun q hq => next_ne (by omega)) rfl
    · exact go _ _ false (fun q hq => rg_ne (by omega) (by omega) (by omega)) rfl
  | bin op a b iha ihb =>
    intro at_ C k R hk f ha L H
    unfold E.comp
    simp only [E.need] at hk
    simp only [E.fits, Bool.and_eq_true] at f
    split
    · rename_i r d h
      obtain ⟨o', rfl, h'⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, _, e, _⟩ := Cache.near_mem h'
      cases e
    split
    · rename_i r h; exact found _ at_ C k R h H
    obtain ⟨F, d0⟩ := E.comp_fine a none C k (by omega) f.1 (by decide) L
    have I := iha none C k R (by omega) f.1 (by decide) L H
    have M := intoReg_raw (is := (a.comp none C k).is) (k := k) (r := (a.comp none C k).r) (R := R) (g := g)
    dsimp only
    split
    · rename_i o i hi
      obtain ⟨y, hy, ho⟩ := Bop.imm?_val hi g
      split
      · rename_i d h
        obtain ⟨o', rfl, h'⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨n, rfl, rfl, hd, l⟩ := Bop.shift_val h'
        have J := iha (some d) C k R (by omega) f.1 l L H
        rw [E.bin_val (by decide)]
        simp only [Leaves, E.val, Option.getD_some, Option.map_some] at J ⊢
        cases ea : a.val g with
        | none => rw [ea] at J; exact J
        | some x =>
          rw [ea] at J
          obtain ⟨R1, h1, h2, h3, h4⟩ := J
          refine ⟨R1, h1, h2, ?_, h4⟩
          rw [h3, hd]
          simp only [Bop.val, UInt64.ofNat_add, UInt64.ofNat_toNat]
          grind
      · rw [E.val_bin]
        simp only [Leaves, hy, Option.bind_some] at I ⊢
        cases ea : a.val g with
        | none => rw [ea] at I; rw [I] at M; simp only [Option.bind_none, raw_append, M]
        | some x =>
          rw [ea] at I
          obtain ⟨R1, h1, h2, h3, h4⟩ := I
          rw [h1] at M
          obtain ⟨R2, m1, m2, m3⟩ := M
          simp only [Option.bind_some, raw_append, m1, rawRun, rawStep]
          have e : R2 (UInt8.ofNat k) = x := by
            refine m2.trans ?_
            rw [d0 rfl] at h3; simpa using h3
          rw [e, (ho x).1, (ho x).2]
          refine ⟨R2.set (rg k) (op.val x y), rfl, h2.drop fun q hq => (Regs.set_ne _ _ hq).trans (m3 q hq), by rw [show R2.set (rg k) (op.val x y) (UInt8.ofNat k) = _ from Regs.set_self _ _ _], fun q hq => ?_⟩
          have ne := rg_ne (a := q) (b := k) (by omega) (by omega) (by omega)
          exact (Regs.set_ne _ _ ne).trans ((m3 _ ne).trans (h4 q hq))
    · rename_i hi
      obtain ⟨H1, d1⟩ := E.comp_fine b none ((a.comp none C k).C.drop (.ofNat k)) (k + 1) (by omega) f.2 (by decide) (F.C.drop _)
      rw [E.val_bin]
      simp only [Leaves] at I ⊢
      cases ea : a.val g with
      | none => rw [ea] at I; rw [I] at M; simp only [Option.bind_none, raw_append, M]
      | some x =>
        rw [ea] at I
        obtain ⟨R1, h1, h2, h3, h4⟩ := I
        rw [h1] at M
        obtain ⟨R2, m1, m2, m3⟩ := M
        have e : R2 (rg k) = x := by
          refine m2.trans ?_
          rw [d0 rfl] at h3; simpa using h3
        have J := ihb none ((a.comp none C k).C.drop (.ofNat k)) (k + 1) R2 (by omega) f.2 (by decide) (F.C.drop _) (h2.drop m3)
        simp only [Leaves] at J
        simp only [Option.bind_some, raw_append, m1]
        cases eb : b.val g with
        | none => rw [eb] at J; simp only [J, Option.bind_none]
        | some y =>
          rw [eb] at J
          obtain ⟨R3, n1, n2, n3, n4⟩ := J
          have e' : R3 (b.comp none ((a.comp none C k).C.drop (.ofNat k)) (k + 1)).r = y := by rw [d1 rfl] at n3; simpa using n3
          simp only [n1, Option.bind_some, rawRun, rawStep]
          rw [show R3 (UInt8.ofNat k) = x from (n4 k (by omega)).trans e, e', Bop.eval op]
          cases eo : op.app x y with
          | none => rfl
          | some z =>
          have ez : z = op.val x y := by unfold Bop.app at eo; split at eo <;> cases eo; rfl
          subst ez
          refine ⟨R3.set (rg k) (op.val x y), rfl, n2.drop fun q hq => Regs.set_ne _ _ hq, by rw [show R3.set (rg k) (op.val x y) (UInt8.ofNat k) = _ from Regs.set_self _ _ _], fun q hq => ?_⟩
          have ne := rg_ne (a := q) (b := k) (by omega) (by omega) (by omega)
          exact (Regs.set_ne _ _ ne).trans ((n4 q (by omega)).trans ((m3 _ ne).trans (h4 q hq)))

/-! ## Memory -/

theorem widthOf_bytes (w : MemWidth) : w.bytes.toNat = widthOf w := by cases w <;> rfl

theorem get!_far (b : ByteArray) (i j : Nat) (w : MemWidth) (v : UInt64) (o : j < i ∨ i + widthOf w ≤ j) : (writeBytesLE b i w v).get! j = b.get! j := by
  cases w <;> simp only [writeBytesLE, get!_set!] <;> simp only [widthOf] at o <;> repeat rw [ite_eq_right (by omega)]

/-- What one region answers. -/
def readAt (r : MemRegion) (w : MemWidth) (p : UInt64) : Option UInt64 :=
  match r.offsetOf p w.bytes with
  | none => none
  | some off =>
    match w with
    | .b1 => some (r.data.get! off).toUInt64
    | .b2 => some (readU16LE r.data off).toUInt64
    | .b4 => some (readU32LE r.data off).toUInt64
    | .b8 => some (readU64LE r.data off)

theorem load_readAt (g : GuestMem) (w : MemWidth) (p : UInt64) : g.load w p =
    match readAt g.stack w p with
    | some v => some v
    | none => match readAt g.input w p with
      | some v => some v
      | none => match readAt g.heap w p with
        | some v => some v
        | none => match readAt g.rodata w p with
          | some v => some v
          | none => if g.extRegions.isEmpty then none else loadExtRegions g.extRegions w p := rfl

theorem offset_some {r : MemRegion} {a len : UInt64} {off : Nat} (h : r.offsetOf a len = some off) : r.vaddr.toNat ≤ a.toNat ∧ off = a.toNat - r.vaddr.toNat := by
  rw [offsetOf_eq] at h
  split at h
  · cases h; exact ⟨(And.left ‹_›), rfl⟩
  · cases h

/-- A region answers the same after it was written elsewhere. -/
theorem readAt_far (r : MemRegion) {w v : MemWidth} {a p : UInt64} (x : UInt64) {off : Nat} (h : r.offsetOf a w.bytes = some off)
    (ap : a.toNat + widthOf w ≤ p.toNat ∨ p.toNat + widthOf v ≤ a.toNat) : readAt { r with data := writeBytesLE r.data off w x } v p = readAt r v p := by
  obtain ⟨h1, rfl⟩ := offset_some h
  unfold readAt
  rw [show MemRegion.offsetOf { r with data := writeBytesLE r.data (a.toNat - r.vaddr.toNat) w x } p v.bytes = r.offsetOf p v.bytes from
    memRegion_offsetOf_congr_layout rfl (writeBytesLE_size _ _ _ _)]
  cases e : r.offsetOf p v.bytes with
  | none => rfl
  | some q =>
    obtain ⟨h2, rfl⟩ := offset_some e
    have far : ∀ k, k < widthOf v → (writeBytesLE r.data (a.toNat - r.vaddr.toNat) w x).get! (p.toNat - r.vaddr.toNat + k) = r.data.get! (p.toNat - r.vaddr.toNat + k) :=
      fun k hk => get!_far _ _ _ _ _ (by omega)
    have f0 := far 0 (by cases v <;> decide)
    rw [Nat.add_zero] at f0
    cases v <;> simp only [readU16LE, readU32LE, readU64LE, f0]
    · rw [far 1 (by decide)]
    · rw [far 1 (by decide), far 2 (by decide), far 3 (by decide)]
    · rw [far 1 (by decide), far 2 (by decide), far 3 (by decide), far 4 (by decide), far 5 (by decide), far 6 (by decide), far 7 (by decide)]

theorem loadExt_far {e e' : Array MemRegion} {w v : MemWidth} {a p x : UInt64} (h : storeExtRegions e w a x = some e')
    (ap : a.toNat + widthOf w ≤ p.toNat ∨ p.toNat + widthOf v ≤ a.toNat) : loadExtRegions e' v p = loadExtRegions e v p := by
  have lay := storeExtRegions_layout h
  unfold storeExtRegions at h
  split at h
  · cases h
  rename_i ne
  cases hf : findExtRegionIdx e a w.bytes with
  | none => simp only [hf] at h; cases h
  | some q =>
    obtain ⟨i, off⟩ := q
    simp only [hf] at h
    split at h
    · injection h with h
      obtain ⟨hi, ho, -⟩ := findExtRegionIdx_bounds hf
      have ne' : ¬ e'.isEmpty = true := fun c => ne (by simp only [Array.isEmpty_iff_size_eq_zero] at c ⊢; rw [lay.1]; exact c)
      -- As one region answers.
      have view : ∀ (e : Array MemRegion), ¬ e.isEmpty = true → loadExtRegions e v p = (findExtRegionIdx e p v.bytes).bind fun q => readAt e[q.1]! v p := fun e ne => by
        unfold loadExtRegions
        rw [ite_eq_right ne]
        cases k : findExtRegionIdx e p v.bytes with
        | none => rfl
        | some q =>
          obtain ⟨j, o⟩ := q
          simp only [Option.bind_some, readAt, (findExtRegionIdx_bounds k).2.1]
          cases v <;> rfl
      rw [view e' ne', view e ne, ← findExtRegionIdx_congr_layout lay]
      cases k : findExtRegionIdx e p v.bytes with
      | none => rfl
      | some q =>
        obtain ⟨j, o⟩ := q
        simp only [Option.bind_some]
        have hj := (findExtRegionIdx_bounds k).1
        rw [← h, Array.set!_eq_setIfInBounds]
        by_cases c : i = j
        · subst c
          rw [show (e.setIfInBounds i { e[i]! with data := writeBytesLE e[i]!.data off w x })[i]! = { e[i]! with data := writeBytesLE e[i]!.data off w x } by simp [getElem!_pos, hi]]
          exact readAt_far _ x ho ap
        · rw [show (e.setIfInBounds i { e[i]! with data := writeBytesLE e[i]!.data off w x })[j]! = e[j]! by simp [getElem!_pos, hj, c]]
    · cases h

/-- **A load from elsewhere answers as before a store**, in any memory. -/
theorem load_far {g g' : GuestMem} {w v : MemWidth} {a p x : UInt64} (h : g.store w a x = some g')
    (ap : a.toNat + widthOf w ≤ p.toNat ∨ p.toNat + widthOf v ≤ a.toNat) : g'.load v p = g.load v p := by
  rw [load_readAt, load_readAt]
  unfold GuestMem.store at h
  dsimp only at h
  split at h
  · rename_i off e
    split at h
    · cases h; dsimp only; rw [readAt_far _ x e ap]
    · cases h
  split at h
  · rename_i off e
    split at h
    · cases h; dsimp only; rw [readAt_far _ x e ap]
    · cases h
  split at h
  · rename_i off e
    split at h
    · cases h; dsimp only; rw [readAt_far _ x e ap]
    · cases h
  split at h
  · cases h
  rename_i ne
  split at h
  · cases h
  split at h
  · rename_i e' he
    cases h
    dsimp only
    have ne' : ¬ e'.isEmpty = true := fun c => ne (by simp only [Array.isEmpty_iff_size_eq_zero] at c ⊢; rw [(storeExtRegions_layout he).1]; exact c)
    rw [loadExt_far he ap, ite_eq_right ne, ite_eq_right ne']
  · cases h

theorem Cache.apart_or {a n b m : Nat} (h : Cache.apart a n b m = true) : a + n ≤ b ∨ b + m ≤ a := by
  simp only [Cache.apart, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h; exact h.1.1

theorem stays_ok {e a : E} {w : MemWidth} {o : Nat} (h : e.stays w a o = true) {g g' : GuestMem} {x y : UInt64} (ha : a.val g = some x)
    (s : g.store w (x + off (.ofNat o)) y = some g') : e.val g' = e.val g := by
  unfold E.stays at h
  split at h
  · rfl
  · rename_i v p q x'
    cases ha
    exact load_far s (Cache.apart_or h)
  · cases h

theorem Cache.Has.after {C : Cache} {g g' : GuestMem} {R : Regs} (H : C.Has g R) {w : MemWidth} {a : E} {o : Nat} {x y : UInt64} (ha : a.val g = some x)
    (s : g.store w (x + off (.ofNat o)) y = some g') : (C.after w a o).Has g' R := fun z hz => by
  obtain ⟨m, st⟩ := List.mem_filter.1 hz
  rw [stays_ok st ha s]; exact H z m

theorem Cache.mem_consts {C : Cache} {p : Reg → Bool} {x : Reg × E} (h : x ∈ C.consts p) : x ∈ C ∧ p x.1 = true ∧ ∃ v, x.2 = .lit v := by
  obtain ⟨m, st⟩ := List.mem_filter.1 h
  obtain ⟨r, e⟩ := x
  simp only [Bool.and_eq_true] at st
  refine ⟨m, st.1, ?_⟩
  cases e with
  | lit v => exact ⟨v, rfl⟩
  | _ => cases st.2

theorem Cache.mem_both {C D : Cache} {x : Reg × E} (h : x ∈ C.both D) : x ∈ C ∧ x ∈ D := by
  obtain ⟨m, st⟩ := List.mem_filter.1 h
  exact ⟨m, List.contains_iff_mem.1 st⟩

theorem Cache.Low.start : Cache.start.Low := fun x hx => by
  cases hx with
  | head => exact (by decide : r9 < 10)
  | tail _ h => cases h

/-! ## Two words, stores, comparisons, arguments -/

theorem E.first_fine {a : E} {C : Cache} {f : Cache → Got} (ha : a.ok 1 = true) (L : C.Low) (F : ∀ C', C'.Low → (f C').Fine) :
    (a.first C f).1.all Insn.plain = true ∧ (a.first C f).2.1 < 10 ∧ (a.first C f).2.2.Fine := by
  simp only [E.ok, Bool.and_eq_true, decide_eq_true_eq] at ha
  have A := (a.comp_fine none C 1 ha.1 ha.2 (by decide) L).1
  unfold E.first
  dsimp only
  split
  · have H := F _ A.C
    exact ⟨by simp only [List.all_append, A.is, H.is, Bool.and_self], A.r, H⟩
  · have H := F _ (A.C.drop r1)
    refine ⟨?_, (by decide : r1 < 10), H⟩
    simp only [List.all_append, A.is, H.is, List.all_cons, List.all_nil, mov, Insn.plain, lt11 A.r, decide_true, Bool.and_true]
    decide

/-- What two words, one after the other, leave: the first in a register, the second, or an address, in another. -/
def Both (x y : Option UInt64) (g : GuestMem) (R : Regs) (o : Nat) (G : List Insn × Reg × Got) : Prop :=
  match x, y with
  | some x, some v => ∃ R', rawRun G.1 (R, g) = some (R', g) ∧ G.2.2.C.Has g R' ∧ R' G.2.1 = x ∧ R' G.2.2.r + .ofNat G.2.2.d = v + .ofNat o
  | _, _ => rawRun G.1 (R, g) = none

/-- The first word is in its register still when the second is there. -/
theorem E.first_leaves {a : E} {C : Cache} {f : Cache → Got} {g : GuestMem} {R : Regs} {y : Option UInt64} {o : Nat} (ha : a.ok 1 = true) (L : C.Low) (H : C.Has g R)
    (F : ∀ C' R', C'.Low → C'.Has g R' → Leaves y g (f C') o 2 R') :
    Both (a.val g) y g R o (a.first C f) := by
  simp only [E.ok, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨A, d0⟩ := a.comp_fine none C 1 ha.1 ha.2 (by decide) L
  have I := a.comp_leaves g none C 1 R ha.1 ha.2 (by decide) L H
  unfold E.first
  dsimp only
  have hx : ∀ {x : UInt64} {R1 : Regs}, a.val g = some x → R1 (a.comp none C 1).r + .ofNat (a.comp none C 1).d = x + .ofNat ((none : Option Nat).getD 0) → R1 (a.comp none C 1).r = x := fun _ h => by
    rw [d0 rfl] at h; simpa using h
  by_cases c : ((a.comp none C 1).r == r1 || (f (a.comp none C 1).C).C.contains ((a.comp none C 1).r, a)) = true
  · rw [ite_eq_left c]
    unfold Both
    cases ea : a.val g with
    | none => rw [ea] at I; simp only [Leaves] at I; simp only [raw_append, I, Option.bind_none]
    | some x =>
      rw [ea] at I
      obtain ⟨R1, h1, h2, h3, h4⟩ := I
      have hx := hx ea h3
      have J := F _ R1 A.C h2
      cases y with
      | none => simp only [Leaves] at J; simp only [raw_append, h1, Option.bind_some, J]
      | some v =>
        obtain ⟨R2, n1, n2, n3, n4⟩ := J
        refine ⟨R2, by simp only [raw_append, h1, Option.bind_some, n1], n2, ?_, n3⟩
        rcases Bool.or_eq_true_iff.1 c with c | c
        · dsimp only; rw [eq_of_beq c] at hx ⊢; exact (n4 1 (by decide)).trans hx
        · exact Option.some.inj ((n2 _ (List.contains_iff_mem.1 c)).symm.trans ea)
  · rw [ite_eq_right c]
    unfold Both
    cases ea : a.val g with
    | none => rw [ea] at I; simp only [Leaves] at I; simp only [raw_append, I, Option.bind_none]
    | some x =>
      rw [ea] at I
      obtain ⟨R1, h1, h2, h3, h4⟩ := I
      have hx := hx ea h3
      have J := F _ (R1.set r1 x) (A.C.drop r1) (h2.drop fun q hq => Regs.set_ne _ _ hq)
      have mv : rawRun ((a.comp none C 1).is ++ [mov r1 (a.comp none C 1).r]) (R, g) = some (R1.set r1 x, g) := by
        rw [raw_append, h1]
        show some (R1.set r1 (R1 (a.comp none C 1).r), g) = _
        rw [hx]
      cases y with
      | none => simp only [Leaves] at J; dsimp only; rw [raw_append, mv]; exact J
      | some v =>
        obtain ⟨R2, n1, n2, n3, n4⟩ := J
        exact ⟨R2, by dsimp only; rw [raw_append, mv]; exact n1, n2, (n4 1 (by decide)).trans (Regs.set_self _ _ _), n3⟩

/-- Whether a jump is taken from these registers. -/
def _root_.SolanaLift.Asm.Cond.on (c : Cond) (R : Regs) : Bool := evalJcc64 c.op (R c.dst) (match c.src with | .reg r => R r | .imm i => sext32To64 i)

theorem Test.comp_fine {t : Test} (ha : t.a.ok 1 = true) (hb : t.b.ok 2 = true) {C : Cache} (L : C.Low) : (t.comp C).1.all Insn.plain = true ∧ (t.comp C).2.1.Low ∧ (t.comp C).2.2.dst < 10 ∧
    ∀ r, (t.comp C).2.2.src = .reg r → r < 10 := by
  unfold Test.comp
  split
  · simp only [E.ok, Bool.and_eq_true, decide_eq_true_eq] at ha
    have A := (t.a.comp_fine none C 1 ha.1 ha.2 (by decide) L).1
    exact ⟨A.is, A.C, A.r, fun r h => by cases h⟩
  · simp only [E.ok, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨h1, h2, h3⟩ := E.first_fine (f := fun C => t.b.comp none C 2) ha L fun C' L' => (t.b.comp_fine none C' 2 hb.1 hb.2 (by decide) L').1
    exact ⟨h1, h3.C, h2, fun r h => by cases h; exact h3.r⟩

/-- **A comparison comes to what the test says.** -/
theorem Test.comp_leaves {t : Test} (ha : t.a.ok 1 = true) (hb : t.b.ok 2 = true) {C : Cache} {g : GuestMem} {R : Regs} (L : C.Low) (H : C.Has g R) :
    match t.val g with
    | some b => ∃ R', rawRun (t.comp C).1 (R, g) = some (R', g) ∧ (t.comp C).2.1.Has g R' ∧ (t.comp C).2.2.on R' = b
    | none => rawRun (t.comp C).1 (R, g) = none := by
  unfold Test.comp Test.val
  cases hi : t.b.imm? with
  | some i =>
    rw [E.imm?_val hi g]
    dsimp only
    simp only [E.ok, Bool.and_eq_true, decide_eq_true_eq] at ha
    have d0 := (t.a.comp_fine none C 1 ha.1 ha.2 (by decide) L).2 rfl
    have I := t.a.comp_leaves g none C 1 R ha.1 ha.2 (by decide) L H
    cases ea : t.a.val g with
    | none => rw [ea] at I; exact I
    | some x =>
      rw [ea] at I
      obtain ⟨R1, h1, h2, h3, -⟩ := I
      refine ⟨R1, h1, h2, ?_⟩
      rw [d0] at h3
      have : R1 (t.a.comp none C 1).r = x := by simpa using h3
      simp only [Cond.on, this]
  | none =>
    dsimp only
    simp only [E.ok, Bool.and_eq_true, decide_eq_true_eq] at hb
    have K := E.first_leaves (f := fun C => t.b.comp none C 2) (y := t.b.val g) (o := 0) ha L H fun C' R' L' H' => t.b.comp_leaves g none C' 2 R' hb.1 hb.2 (by decide) L' H'
    unfold Both at K
    have d0 : (t.a.first C fun C => t.b.comp none C 2).2.2.d = 0 := by
      have A := (t.a.comp_fine none C 1 (by simp only [E.ok, Bool.and_eq_true, decide_eq_true_eq] at ha; exact ha.1) (by simp only [E.ok, Bool.and_eq_true] at ha; exact ha.2) (by decide) L).1
      unfold E.first; dsimp only
      split
      · exact (t.b.comp_fine none _ 2 hb.1 hb.2 (by decide) A.C).2 rfl
      · exact (t.b.comp_fine none _ 2 hb.1 hb.2 (by decide) (A.C.drop r1)).2 rfl
    cases ea : t.a.val g with
    | none => rw [ea] at K; exact K
    | some x =>
      cases eb : t.b.val g with
      | none => rw [ea, eb] at K; exact K
      | some y =>
        rw [ea, eb] at K
        obtain ⟨R1, h1, h2, h3, h4⟩ := K
        refine ⟨R1, h1, h2, ?_⟩
        rw [d0] at h4
        have : R1 (t.a.first C fun C => t.b.comp none C 2).2.2.r = y := by simpa using h4
        simp only [Cond.on, h3, this]

theorem Cond.not?_on {c d : Cond} (h : c.not? = some d) (R : Regs) : d.on R = !c.on R := by
  obtain ⟨op, dst, src⟩ := c
  cases op <;> simp only [Cond.not?, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> simp only [Cond.on, evalJcc64] <;>
    generalize R dst = a <;> generalize (match src with | .reg r => R r | .imm i => sext32To64 i) = b <;>
    first
      | rfl
      | (simp only [gt_iff_lt, ge_iff_le, ← UInt64.not_lt, ← Int64.not_lt, decide_not, Bool.not_not]; done)
      | simp [bne]

theorem store_fine {w : MemWidth} {a v : E} {o : Nat} (ha : a.ok 2 = true) (hv : v.ok 1 = true) (ho : o < 32768) {C : Cache} (L : C.Low) :
    (store C w a o v).1.all Insn.plain = true ∧ (store C w a o v).2.Low := by
  simp only [E.ok, Bool.and_eq_true, decide_eq_true_eq] at ha
  unfold store
  split
  · have A := (a.comp_fine (some o) C 1 (by omega) ha.2 ho L).1
    exact ⟨by simp only [List.all_append, A.is, List.all_cons, List.all_nil, Insn.plain, lt11 A.r, decide_true, Bool.and_true], A.C.sub fun _ hx => (List.mem_filter.1 hx).1⟩
  · obtain ⟨h1, h2, h3⟩ := E.first_fine (f := fun C => a.comp (some o) C 2) hv L fun C' L' => (a.comp_fine (some o) C' 2 ha.1 ha.2 ho L').1
    exact ⟨by simp only [List.all_append, h1, List.all_cons, List.all_nil, Insn.plain, lt11 h2, lt11 h3.r, decide_true, Bool.and_true], h3.C.sub fun _ hx => (List.mem_filter.1 hx).1⟩

/-- **A store is the one that is meant.** -/
theorem store_leaves {w : MemWidth} {a v : E} {o : Nat} (ha : a.ok 2 = true) (hv : v.ok 1 = true) (ho : o < 32768) {C : Cache} {g : GuestMem} {R : Regs} (L : C.Low) (H : C.Has g R) :
    match (a.val g).bind fun x => (v.val g).bind fun y => g.store w (x + off (.ofNat o)) y with
    | some g' => ∃ R', rawRun (store C w a o v).1 (R, g) = some (R', g') ∧ (store C w a o v).2.Has g' R'
    | none => rawRun (store C w a o v).1 (R, g) = none := by
  have ha' := ha
  simp only [E.ok, Bool.and_eq_true, decide_eq_true_eq] at ha
  unfold store
  cases hi : v.imm? with
  | some i =>
    rw [E.imm?_val hi g]
    dsimp only
    have A := (a.comp_fine (some o) C 1 (by omega) ha.2 ho L).1
    have I := a.comp_leaves g (some o) C 1 R (by omega) ha.2 ho L H
    cases ea : a.val g with
    | none => rw [ea] at I; simp only [Leaves] at I; simp only [Option.bind_none, raw_append, I]
    | some x =>
      rw [ea] at I
      obtain ⟨R1, h1, h2, h3, -⟩ := I
      simp only [Option.bind_some, raw_append, h1, rawRun, rawStep]
      rw [off_ofNat A.d, h3, Option.getD_some, ← off_ofNat ho]
      cases es : g.store w (x + off (.ofNat o)) (sext32To64 i) with
      | none => rfl
      | some g' => exact ⟨R1, rfl, h2.after ea es⟩
  | none =>
    dsimp only
    have K := E.first_leaves (f := fun C => a.comp (some o) C 2) (y := a.val g) (o := o) hv L H fun C' R' L' H' => a.comp_leaves g (some o) C' 2 R' ha.1 ha.2 ho L' H'
    unfold Both at K
    have F := (E.first_fine (f := fun C => a.comp (some o) C 2) hv L fun C' L' => (a.comp_fine (some o) C' 2 ha.1 ha.2 ho L').1).2.2
    cases ea : a.val g with
    | none =>
      rw [ea] at K
      have : rawRun (v.first C fun C => a.comp (some o) C 2).1 (R, g) = none := by cases ev : v.val g <;> rw [ev] at K <;> exact K
      simp only [Option.bind_none, raw_append, this]
    | some x =>
      cases ev : v.val g with
      | none => rw [ea, ev] at K; simp only at K; simp only [Option.bind_some, Option.bind_none, raw_append, K]
      | some y =>
        rw [ea, ev] at K
        obtain ⟨R1, h1, h2, h3, h4⟩ := K
        simp only [Option.bind_some, raw_append, h1, rawRun, rawStep]
        rw [off_ofNat F.d, h4, h3, ← off_ofNat ho]
        cases es : g.store w (x + off (.ofNat o)) y with
        | none => rfl
        | some g' => exact ⟨R1, rfl, h2.after ea es⟩

theorem vals_length {g : GuestMem} : ∀ {es : List E} {vs : List UInt64}, vals g es = some vs → vs.length = es.length
  | [], _, h => by cases h; rfl
  | e :: es, vs, h => by
    simp only [vals, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, ws, h, rfl⟩ := h
    simp [vals_length h]

theorem args_fine : ∀ (es : List E) (k : Nat) (C : Cache), (es.zipIdx k).all (fun (e, k) => e.ok k) = true → C.Low → (argsComp C k es).1.all Insn.plain = true ∧ (argsComp C k es).2.Low
  | [], _, _, _, L => ⟨rfl, L⟩
  | e :: es, k, C, ok, L => by
    simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true, E.ok, decide_eq_true_eq] at ok
    have A := (e.comp_fine none C k ok.1.1 ok.1.2 (by decide) L).1
    obtain ⟨h1, h2⟩ := args_fine es (k + 1) _ ok.2 (A.C.drop (.ofNat k))
    exact ⟨by simp only [argsComp, List.all_append, intoReg_plain (k := k) A.is (by omega) (lt11 A.r), h1, Bool.and_self], h2⟩

/-- **The arguments come to their registers.** -/
theorem args_leaves (g : GuestMem) : ∀ (es : List E) (k : Nat) (C : Cache) (R : Regs), (es.zipIdx k).all (fun (e, k) => e.ok k) = true → C.Low → C.Has g R →
    match vals g es with
    | some vs => ∃ R', rawRun (argsComp C k es).1 (R, g) = some (R', g) ∧ (argsComp C k es).2.Has g R' ∧ (∀ i v, vs[i]? = some v → R' (rg (k + i)) = v) ∧ ∀ q, q < k → R' (rg q) = R (rg q)
    | none => rawRun (argsComp C k es).1 (R, g) = none
  | [], k, C, R, _, _, H => ⟨R, rfl, H, fun i v h => by simp at h, fun _ _ => rfl⟩
  | e :: es, k, C, R, ok, L, H => by
    simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true, E.ok, decide_eq_true_eq] at ok
    obtain ⟨A, d0⟩ := e.comp_fine none C k ok.1.1 ok.1.2 (by decide) L
    have I := e.comp_leaves g none C k R ok.1.1 ok.1.2 (by decide) L H
    have M := intoReg_raw (is := (e.comp none C k).is) (k := k) (r := (e.comp none C k).r) (R := R) (g := g)
    simp only [vals, argsComp, raw_append]
    cases ev : e.val g with
    | none => rw [ev] at I; simp only [Leaves] at I; rw [I] at M; simp only [Option.bind_none]; rw [M]; rfl
    | some v =>
      rw [ev] at I
      obtain ⟨R0, h1, h2, h3, h4⟩ := I
      rw [h1] at M
      obtain ⟨R1, m1, m2, m3⟩ := M
      have a2 : R1 (rg k) = v := by refine m2.trans ?_; rw [d0 rfl] at h3; simpa using h3
      have a3 : ∀ q, q < k → R1 (rg q) = R (rg q) := fun q hq => (m3 _ (rg_ne (by omega) (by omega) (by omega))).trans (h4 q hq)
      have J := args_leaves g es (k + 1) _ R1 ok.2 (A.C.drop (.ofNat k)) (h2.drop m3)
      simp only [m1, Option.bind_some]
      cases es' : vals g es with
      | none => rw [es'] at J; exact J
      | some vs =>
        rw [es'] at J
        obtain ⟨R2, b1, b0, b2, b3⟩ := J
        refine ⟨R2, b1, b0, fun i w hi => ?_, fun q hq => (b3 q (by omega)).trans (a3 q hq)⟩
        cases i with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact (b3 k (by omega)).trans a2
        | succ i => rw [show k + (i + 1) = k + 1 + i by omega]; exact b2 i w (by simpa using hi)

/-- **A result that is stored is the one that is meant.** -/
theorem storeResult_leaves {C : Cache} {g : GuestMem} {R : Regs} (H : C.Has g R) (out : Nat) :
    match g.store .b8 (.ofNat out) (R r0) with
    | some g' => ∃ R', rawRun (storeResult C out) (R, g) = some (R', g') ∧ ∀ q, 6 ≤ q → R' q = R q
    | none => rawRun (storeResult C out) (R, g) = none := by
  unfold storeResult
  cases h : C.near (.lit (.ofNat out)) 0 with
  | some x =>
    obtain ⟨r, d⟩ := x
    obtain ⟨v, b, e, m, hd, l⟩ := Cache.near_mem h
    cases e
    have a : R r + off (.ofNat d) = .ofNat out := by
      rw [off_ofNat l, ← Option.some.inj (H _ m), hd]
      simp only [Nat.add_zero, UInt64.ofNat_toNat]; grind
    simp only [st64, rawRun, rawStep, a]
    cases g.store .b8 (.ofNat out) (R r0) with
    | none => rfl
    | some g' => exact ⟨R, rfl, fun _ _ => rfl⟩
  | none =>
    simp only [const, st64, rawRun, rawStep, Option.bind_some, Regs.set_self]
    rw [show off 0 = 0 by decide, UInt64.add_zero, show R.set r1 (.ofNat out) r0 = R r0 from Regs.set_ne _ _ (by decide)]
    cases g.store .b8 (.ofNat out) (R r0) with
    | none => rfl
    | some g' => exact ⟨_, rfl, fun q hq => Regs.set_ne _ _ fun e => by subst e; exact absurd hq (by decide)⟩

theorem storeResult_plain {C : Cache} (L : C.Low) (out : Nat) : (storeResult C out).all Insn.plain = true := by
  unfold storeResult
  split
  · rename_i r d h
    obtain ⟨_, _, _, m, _⟩ := Cache.near_mem h
    simp only [st64, List.all_cons, List.all_nil, Insn.plain, lt11 (L _ m), decide_true, Bool.and_true, Bool.true_and]; decide
  · rfl

/-! ## Statements -/

/-- What one round of a loop is. -/
def round (s : Stm) (t : Test) (L : Cache) : Code × Cache :=
  (.loop (.seq (s.comp L).1 (.ops (t.comp (s.comp L).2).1)) (t.comp (s.comp L).2).2.2, (t.comp (s.comp L).2).2.1)

/-- A loop starts with what its rounds leave, and is the same code from there. -/
theorem loop_round (C : Cache) (s : Stm) (t : Test) : ∃ L : Cache, (Stm.loop s t).comp C = round s t L ∧ (Stm.loop s t).comp L = round s t L ∧ (∀ x ∈ L, x ∈ C) ∧ ∀ x ∈ L, x ∈ (round s t L).2 := by
  have u : ∀ C : Cache, (Stm.loop s t).comp C = if (C.both .start).all (round s t (C.both .start)).2.contains then round s t (C.both .start) else round s t [] := fun _ => rfl
  by_cases h : (C.both .start).all (round s t (C.both .start)).2.contains = true
  · have e : (C.both .start).both .start = C.both .start := by simp only [Cache.both, List.filter_filter, Bool.and_self]
    refine ⟨C.both .start, by rw [u, ite_eq_left h], by rw [u, e, ite_eq_left h], fun x hx => (Cache.mem_both hx).1, fun x hx => ?_⟩
    exact List.contains_iff_mem.1 (List.all_eq_true.1 h x hx)
  · exact ⟨[], by rw [u, ite_eq_right h], rfl, fun _ hx => (by cases hx), fun _ hx => (by cases hx)⟩

theorem Stm.comp_low : ∀ (s : Stm) (C : Cache), s.ok = true → C.Low → (s.comp C).2.Low := by
  intro s
  induction s with
  | skip | refuse => intro C _ L; exact L
  | st w a o v =>
    intro C ok L
    simp only [Stm.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact (store_fine ok.1.2 ok.1.1 ok.2 L).2
  | sys name es =>
    intro C ok L
    simp only [Stm.ok, Bool.and_eq_true] at ok
    exact (args_fine es 1 C ok.2 L).2.sub fun _ hx => (Cache.mem_consts (C := (argsComp C 1 es).2) (p := (6 ≤ ·)) hx).1
  | ask name es out =>
    intro C ok L
    simp only [Stm.ok, Bool.and_eq_true] at ok
    exact (args_fine es 1 C ok.2 L).2.sub fun _ hx => (Cache.mem_consts (C := (argsComp C 1 es).2) (p := (6 ≤ ·)) hx).1
  | seq a b iha ihb =>
    intro C ok L
    simp only [Stm.ok, Bool.and_eq_true] at ok
    exact ihb _ ok.2 (iha C ok.1 L)
  | «unless» t s ih =>
    intro C ok L
    simp only [Stm.ok, Bool.and_eq_true] at ok
    have T := (Test.comp_fine ok.1.1 ok.1.2 L).2.1
    simp only [Stm.comp]
    split
    · exact T
    · exact T.sub fun _ hx => (Cache.mem_both hx).1
  | loop s t ih =>
    intro C ok L
    simp only [Stm.ok, Bool.and_eq_true] at ok
    obtain ⟨M, e, -, m, -⟩ := loop_round C s t
    rw [e]
    exact (Test.comp_fine ok.1.1 ok.1.2 (ih M ok.2 (L.sub m))).2.1
  | ite t a b iha ihb =>
    intro C ok L
    simp only [Stm.ok, Bool.and_eq_true] at ok
    have T := (Test.comp_fine ok.1.1.1 ok.1.1.2 L).2.1
    simp only [Stm.comp]
    split
    · exact ihb _ ok.2 T
    · split
      · exact iha _ ok.1.2 T
      · exact (iha _ ok.1.2 T).sub fun _ hx => (Cache.mem_both hx).1
  | call => intro C _ _; exact .start
  | raw is => intro C _ L; exact L.sub fun _ hx => (Cache.mem_consts (p := fun r => !is.any (·.writes r)) hx).1

#assert_std_axioms E.comp_leaves load_far Test.comp_leaves store_leaves storeResult_leaves args_leaves Stm.comp_low

end SolanaLift.Vault
