import SailBridge.Decode
import SailBridge.Pc
import RvLift.Isa.Decode16
import LeanRV64D.InstsEnd

/-!
# The compressed decoder against Sail's

`decode16_sail` (`SailBridge.DecodeSail16`): a parcel `RvLift.Isa.decode16` reads as an instruction `i` is decoded by Sail's
`ext_decode_compressed` to a compressed form whose `execute` is `ExecuteAs (sailOf i)`, from every
Sail state in which compressed instructions are enabled (`ZcaOn`). The one exception is `c.nop`,
which Sail retires directly; `i` is then `addi x0, x0, imm`, which changes nothing but the pc.

Sail's `encdec_compressed_backwards` is a sequence of stages, `match ← (if test then some form else
none)`. Each stage's test is a conjunction of field equations, which `ctest` decides as arithmetic
on the parcel's value. This module has the stage lemmas, the
leaf tactic and quadrant 0; `DecodeAlu16`, `DecodeQ1` and `DecodeQ2` have the rest.
-/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge

/-- What Sail does with the compressed form `c` that stands for `i`, at every state. -/
def ExpandsTo (i : Instr) (c : instruction) : Prop :=
  (∀ σ : SState, seq (execute c) σ = .ok (.ExecuteAs (sailOf i)) σ) ∨
    ((∀ σ : SState, seq (execute c) σ = .ok RETIRE_SUCCESS σ) ∧ ∃ imm, i = .itype .addi 0 0 imm)

/-- `m` decodes, from `σ` and without changing it, to a form with the property `Q`. -/
def Dec (m : SailM instruction) (σ : SState) (Q : instruction → Prop) : Prop :=
  ∃ c, seq m σ = .ok c σ ∧ Q c

section
variable {A B : SailM (Option instruction)} {f : Option instruction → SailM instruction} {σ : SState}
  {Q : instruction → Prop}

theorem dec_skip {c : Bool} (h : c = false) (k : Dec (B >>= f) σ Q) :
    Dec ((if c = true then A else B) >>= f) σ Q := by subst h; exact k

theorem dec_none (k : Dec (f none) σ Q) : Dec ((pure none : SailM (Option instruction)) >>= f) σ Q := k

/-- A stage whose test asks the state first. -/
theorem dec_test {m : SailM Bool} {b : Bool} {g : Bool → SailM (Option instruction)}
    (hm : seq m σ = .ok b σ) (k : Dec (g b >>= f) σ Q) : Dec ((m >>= g) >>= f) σ Q := by
  obtain ⟨c, h1, h2⟩ := k
  refine ⟨c, ?_, h2⟩
  simp only [bind, seq_freeBind, EStateM.bind, hm] at h1 ⊢
  exact h1

/-- The stage whose test holds: its action returns the form, and decoding ends. -/
theorem dec_take {c : Bool} (h : c = true) (hA : ∃ i, seq A σ = .ok (some i) σ ∧ Q i)
    (hf : ∀ i, f (some i) = pure i) : Dec ((if c = true then A else B) >>= f) σ Q := by
  subst h
  obtain ⟨i, h1, h2⟩ := hA
  refine ⟨i, ?_, h2⟩
  simp only [ite_true, bind, seq_freeBind, EStateM.bind, h1, hf]; rfl

/-- A stage whose fields match and whose side condition does not. -/
theorem dec_fall {c : Bool} (h : c = true) (hA : seq A σ = .ok none σ) (k : Dec (f none) σ Q) :
    Dec ((if c = true then A else B) >>= f) σ Q := by
  subst h
  obtain ⟨i, h1, h2⟩ := k
  refine ⟨i, ?_, h2⟩
  simp only [ite_true, bind, seq_freeBind, EStateM.bind, hA]; exact h1

end

/-- Sail's `p && e` where `e` asks the state. -/
theorem seq_and {σ : SState} {m : SailM Bool} {b : Bool} (p : Bool) (hm : seq m σ = .ok b σ) :
    seq ((pure p : SailM Bool) <&&> m) σ = .ok (p && b) σ := by
  cases p
  · rfl
  · simp only [Bool.true_and]
    exact hm

section
variable {σ : SState} {Q : instruction → Prop} {X : instruction}

theorem act_pure (h : Q X) : ∃ i, seq (pure (some X)) σ = .ok (some i) σ ∧ Q i := ⟨X, rfl, h⟩

theorem act_reg {x : BitVec 5} {f : regidx → SailM (Option instruction)}
    (k : ∃ i, seq (f (.Regidx x)) σ = .ok (some i) σ ∧ Q i) :
    ∃ i, seq (encdec_reg_backwards x >>= f) σ = .ok (some i) σ ∧ Q i := by
  rw [reg_backwards]; exact k

theorem act_if {m : SailM Bool} {b : Bool} (hm : seq m σ = .ok b σ) (hb : b = true) (h : Q X) :
    ∃ i, seq (m >>= fun c => if c = true then pure (some X) else pure none) σ = .ok (some i) σ ∧ Q i := by
  subst hb
  refine ⟨X, ?_, h⟩
  simp only [bind, seq_freeBind, EStateM.bind, hm]; rfl

theorem none_reg {x : BitVec 5} {f : regidx → SailM (Option instruction)}
    (k : seq (f (.Regidx x)) σ = .ok none σ) : seq (encdec_reg_backwards x >>= f) σ = .ok none σ := by
  rw [reg_backwards]; exact k

theorem none_if {m : SailM Bool} {b : Bool} {Y : SailM (Option instruction)} (hm : seq m σ = .ok b σ) (hb : b = false) :
    seq (m >>= fun c => if c = true then Y else pure none) σ = .ok none σ := by
  subst hb
  simp only [bind, seq_freeBind, EStateM.bind, hm]; rfl

end

theorem creg_matches (x : BitVec 3) : encdec_creg_backwards_matches x = true := rfl

theorem bv_iff {n : Nat} (x y : BitVec n) : (x = y) ↔ x.toNat = y.toNat := BitVec.toNat_inj.symm

theorem field_toNat {n : Nat} (x : BitVec n) (hi lo : Nat) :
    (Sail.BitVec.extractLsb x hi lo).toNat = x.toNat / 2 ^ lo % 2 ^ (hi - lo + 1) := by
  simp [Sail.BitVec.extractLsb, BitVec.extractLsb_toNat, Nat.shiftRight_eq_div_pow]

theorem field'_toNat {n : Nat} (x : BitVec n) (lo len : Nat) :
    (x.extractLsb' lo len).toNat = x.toNat / 2 ^ lo % 2 ^ len := by
  simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem bne_zreg (x : BitVec 5) : bne (regidx.Regidx x) zreg = decide (x.toNat ≠ 0) := by
  revert x; decide

theorem bne_sp (x : BitVec 5) : bne (regidx.Regidx x) sp = decide (x.toNat ≠ 2) := by
  revert x; decide

theorem append_toNat {m n : Nat} (x : BitVec m) (y : BitVec n) :
    (x ++ y).toNat = x.toNat * 2 ^ n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

theorem rd_iff (h : BitVec 16) (r : Reg) : C.rd h = r ↔ h.toNat / 2 ^ 7 % 2 ^ 5 = r.val := by
  rw [← field'_toNat, Fin.ext_iff]; rfl
theorem rs2_iff (h : BitVec 16) (r : Reg) : C.rs2 h = r ↔ h.toNat / 2 ^ 2 % 2 ^ 5 = r.val := by
  rw [← field'_toNat, Fin.ext_iff]; rfl
theorem val0 : (0 : Reg).val = 0 := rfl
theorem val2 : (2 : Reg).val = 2 := rfl

/-- Field equations in the hypotheses as arithmetic on the parcel's value. -/
macro "cnat" : tactic => `(tactic|
  simp only [rd_iff, rs2_iff, val0, val2, C.imm6, C.imm16sp, C.uimm4spn, bv_iff, append_toNat, field'_toNat,
    BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat, isWide, beq_iff_eq, Bool.not_eq_true, beq_eq_false_iff_ne, ne_eq, imp_false] at *)

open Lean Meta in
/-- The value of a slice or of an append, read off its own indices: Sail states the pieces of a split
immediate at literal widths (`BitVec 4` for a slice of width `10 - 7 + 1`), where `field_toNat` and
`append_toNat` do not match as rewrite rules. -/
simproc_decl bitsNat (BitVec.toNat _) := fun e => do
  let_expr BitVec.toNat _ x := e | return .continue
  let prf? ← match_expr x with
    | Sail.BitVec.extractLsb n y hi lo => pure (some (mkApp4 (mkConst ``field_toNat) n y hi lo))
    | HAppend.hAppend α β _ _ a b =>
      let_expr BitVec m := α | return .continue
      let_expr BitVec n := β | return .continue
      pure (some (mkApp4 (mkConst ``append_toNat) m n a b))
    | _ => pure none
  let some prf := prf? | return .continue
  let some (_, _, rhs) := (← inferType prf).eq? | return .continue
  return .visit { expr := rhs, proof? := some prf }

/-- Decide a stage's test, `true` or `false`, from field facts about the parcel in the context. -/
macro "ctest" : tactic => `(tactic| (
  first | rw [Bool.eq_false_iff] | skip
  simp only [creg_matches, reg_matches, Functions.xlen, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
    ne_eq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, bne_zreg, bne_sp, decide_eq_true_eq, reduceCtorEq,
    not_false_eq_true, not_true_eq_false, true_and, and_true, false_and, and_false, true_or, Bool.false_eq_true,
    bv_iff, bitsNat, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd,
    Int.reduceEq, Nat.reduceEqDiff]
  try omega))

/-- Pass the stages that do not hold. `hz` is `ZcaOn σ`. -/
macro "cskip" hz:term : tactic => `(tactic|
  repeat first
    | refine dec_none ?_
    | (refine dec_skip ?_ ?_; (focus (ctest; done)))
    | refine dec_test $hz ?_
    | refine dec_test (seq_and _ $hz) ?_
    | (refine dec_fall ?_ ?_ ?_
       (focus (ctest; done))
       (focus (
         (repeat refine none_reg ?_)
         first
           | refine none_if $hz ?_
           | refine none_if (seq_and _ $hz) ?_
           | refine none_if (seq_and _ (seq_and _ $hz)) ?_
         ctest; done))))

/-- The compressed form's `execute` is the base form's. -/
macro "cexpand" : tactic => `(tactic|
  first
    | exact Or.inl fun _ => rfl
    | exact Or.inr ⟨fun _ => rfl, _, rfl⟩)

/-- Pass the failing stages, take the one that holds, and expand its form. -/
macro "cleaf" hz:term : tactic => `(tactic| (
  cskip $hz
  refine dec_take ?_ ?_ ?_
  · ctest; done
  · repeat refine act_reg ?_
    first
      | (refine act_pure ?_; cexpand)
      | (refine act_if $hz rfl ?_; cexpand)
      | (refine act_if (seq_and _ $hz) ?_ ?_
         · ctest; done
         · cexpand)
      | (refine act_if (seq_and _ (seq_and _ $hz)) ?_ ?_
         · ctest; done
         · cexpand)
  · exact fun _ => rfl))

variable {h : BitVec 16} {σ : SState} {i : Instr}

theorem dec_quad0 (hz : ZcaOn σ) (hq : h.toNat % 4 = 0) (hi : C.quad0 h = some i) :
    Dec (ext_decode_compressed h) σ (ExpandsTo i) := by
  unfold ext_decode_compressed encdec_compressed_backwards
  unfold C.quad0 at hi
  split at hi <;> rename_i h3
  · split at hi
    · cases hi
    · cases hi; cnat; cleaf hz
  · cases hi; cnat; cleaf hz
  · cases hi; cnat; cleaf hz
  · cases hi; cnat; cleaf hz
  · cases hi; cnat; cleaf hz
  · cases hi

end RvLift.SailBridge
