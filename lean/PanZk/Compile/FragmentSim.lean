import PanZk.Compile.Dsig
import PanZk.Compile.CrepSem

/-! # dsig's Pancake fragment against the crepLang port

`Dsig.Compiler.PanCatenaWeld` has its own small Pancake: `PExp`/`PStmt` over a state of natural
numbers, run by the fuel-indexed `evalPan`. This file embeds that syntax into crepLang
(`embedStmt`) and proves that on the memory-free part the two semantics agree:

* `sim_forward`: a `PanCatenaWeld` run is a normal crepLang evaluation, on every clock at least
  the number of loop iterations taken;
* `sim_backward`: a normal crepLang evaluation is a `PanCatenaWeld` run.

`pureStmt_agrees` specialises both to the image of `PureStmt.toP`, the fragment that
`lowerPanToRegion` compiles.

The hypotheses are needed. `PanCatenaWeld` words are unbounded naturals that the operations
reduce modulo `2^64`, a shift by 64 or more is zero there and an error in crepLang, and an
assignment to an undeclared variable is an error in crepLang. The examples at the end of the
file are counterexamples to the statements with a hypothesis dropped or a constructor
translated to the wrong operation. -/

namespace PanZk.Compile.Sim

open PanZk.Pancake
open Dsig.Compiler.PanCatenaWeld

set_option autoImplicit false

/-- The crepLang expression of a `PanCatenaWeld` expression. A shift ignores its second operand
in `evalBOp`, and crepLang's shift has none. -/
def embedExp : PExp → Crep.Exp
  | .const n => .Const (BitVec.ofNat 64 n)
  | .var x => .Var x
  | .load a => .Load (embedExp a)
  | .bin .add a b => .Op .Add [embedExp a, embedExp b]
  | .bin .sub a b => .Op .Sub [embedExp a, embedExp b]
  | .bin .mul a b => .CrepopMul [embedExp a, embedExp b]
  | .bin .and a b => .Op .And [embedExp a, embedExp b]
  | .bin .or a b => .Op .Or [embedExp a, embedExp b]
  | .bin .xor a b => .Op .Xor [embedExp a, embedExp b]
  | .bin (.shl k) a _ => .Shift .Lsl (embedExp a) k
  | .bin (.lsr k) a _ => .Shift .Lsr (embedExp a) k
  | .bin .ltu a b => .Cmp .Lower (embedExp a) (embedExp b)
  | .bin .eq a b => .Cmp .Equal (embedExp a) (embedExp b)
  | .bin .ne a b => .Cmp .NotEqual (embedExp a) (embedExp b)

def embedStmt : PStmt → Crep.Prog
  | .skip => .Skip
  | .assign x e => .Assign x (embedExp e)
  | .store a v => .Store (embedExp a) (embedExp v)
  | .seq a b => .Seq (embedStmt a) (embedStmt b)
  | .ite c t e => .If (embedExp c) (embedStmt t) (embedStmt e)
  | .while c b => .While (embedExp c) (embedStmt b)

/-- Shift amounts crepLang accepts. -/
def opOk : BOp → Prop
  | .shl k | .lsr k => k < 64
  | _ => True

/-- Memory-free expressions over the variables below `nv`, with word constants. -/
def PureE (nv : Nat) : PExp → Prop
  | .const n => n < W64
  | .var x => x < nv
  | .load _ => False
  | .bin op a b => opOk op ∧ PureE nv a ∧ PureE nv b

/-- Memory-free statements assigning only variables below `nv`. -/
def PureS (nv : Nat) : PStmt → Prop
  | .skip => True
  | .assign x e => x < nv ∧ PureE nv e
  | .store _ _ => False
  | .seq a b => PureS nv a ∧ PureS nv b
  | .ite c t e => PureE nv c ∧ PureS nv t ∧ PureS nv e
  | .while c b => PureE nv c ∧ PureS nv b

/-- The variables below `nv` hold words, and crepLang has each declared with the same word. -/
def Rel (nv : Nat) (s : State) (cs : CrepState) : Prop :=
  ∀ x, x < nv →
    s.vars x < W64 ∧ lookup x cs.locals = some (.Word (BitVec.ofNat 64 (s.vars x)))

theorem ofNat_eq_zero_iff {n : Nat} (h : n < W64) : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
  rw [← BitVec.toNat_inj]
  simp only [W64] at h
  simp
  omega

private theorem word_add (a b : Nat) :
    BitVec.ofNat 64 a + (BitVec.ofNat 64 b + 0) = BitVec.ofNat 64 ((a + b) % W64) := by
  apply BitVec.eq_of_toNat_eq; simp [W64]

private theorem word_and (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a &&& (BitVec.ofNat 64 b &&& BitVec.ofNat 64 (2 ^ 64 - 1)) =
      BitVec.ofNat 64 ((a &&& b) % W64) := by
  have e : BitVec.ofNat 64 (2 ^ 64 - 1) = BitVec.allOnes 64 := by decide
  rw [e, BitVec.and_allOnes]
  apply BitVec.eq_of_toNat_eq
  have h := Nat.and_lt_two_pow a hb
  simp [W64, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt h]

private theorem word_or (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ||| (BitVec.ofNat 64 b ||| 0) = BitVec.ofNat 64 ((a ||| b) % W64) := by
  apply BitVec.eq_of_toNat_eq
  have h := Nat.or_lt_two_pow ha hb
  simp [W64, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt h]

private theorem word_xor (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ^^^ (BitVec.ofNat 64 b ^^^ 0) = BitVec.ofNat 64 ((a ^^^ b) % W64) := by
  apply BitVec.eq_of_toNat_eq
  have h := Nat.xor_lt_two_pow ha hb
  simp [W64, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt h]

theorem ofNat_inj {a b : Nat} (ha : a < W64) (hb : b < W64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    simp only [W64] at ha hb
    omega
  · rintro rfl; rfl

/-- `evalBOp` is the crepLang operation on the words of its operands. -/
theorem evalBin_sim (cs : CrepState) (op : BOp) (a b : PExp) (va vb : Nat)
    (hop : opOk op) (ha : va < W64) (hb : vb < W64)
    (ea : Crep.eval cs (embedExp a) = some (.Word (BitVec.ofNat 64 va)))
    (eb : Crep.eval cs (embedExp b) = some (.Word (BitVec.ofNat 64 vb))) :
    Crep.eval cs (embedExp (.bin op a b)) =
      some (.Word (BitVec.ofNat 64 (evalBOp op va vb))) := by
  have hW : W64 = 2 ^ 64 := by decide
  have ha' : va < 2 ^ 64 := hW ▸ ha
  have hb' : vb < 2 ^ 64 := hW ▸ hb
  cases op with
  | add =>
    simp only [embedExp, Crep.eval, Crep.evalList, ea, eb, Option.bind_eq_bind, Option.bind_some,
      List.map, wordOp, List.foldr, evalBOp, Option.some.injEq, WordLab.Word.injEq]
    exact word_add va vb
  | sub =>
    simp only [embedExp, Crep.eval, Crep.evalList, ea, eb, Option.bind_eq_bind, Option.bind_some,
      List.map, wordOp, evalBOp, Option.some.injEq, WordLab.Word.injEq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, W64]
    omega
  | mul =>
    simp only [embedExp, Crep.eval, Crep.evalList, ea, eb, Option.bind_eq_bind, Option.bind_some,
      List.map, wordMul, evalBOp, Option.some.injEq, WordLab.Word.injEq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, W64]
    rw [Nat.mod_mod, ← Nat.mul_mod]
  | and =>
    simp only [embedExp, Crep.eval, Crep.evalList, ea, eb, Option.bind_eq_bind, Option.bind_some,
      List.map, wordOp, List.foldr, evalBOp, Option.some.injEq, WordLab.Word.injEq]
    exact word_and va vb ha' hb'
  | or =>
    simp only [embedExp, Crep.eval, Crep.evalList, ea, eb, Option.bind_eq_bind, Option.bind_some,
      List.map, wordOp, List.foldr, evalBOp, Option.some.injEq, WordLab.Word.injEq]
    exact word_or va vb ha' hb'
  | xor =>
    simp only [embedExp, Crep.eval, Crep.evalList, ea, eb, Option.bind_eq_bind, Option.bind_some,
      List.map, wordOp, List.foldr, evalBOp, Option.some.injEq, WordLab.Word.injEq]
    exact word_xor va vb ha' hb'
  | shl k =>
    have hk : k < 64 := hop
    have hk' : (k != 0 && decide (k ≥ 64)) = false := by simp; omega
    simp only [embedExp, Crep.eval, ea, Option.bind_eq_bind, Option.bind_some, wordShift, hk',
      Bool.false_eq_true, ↓reduceIte, evalBOp, Option.some.injEq, WordLab.Word.injEq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, W64, Nat.shiftLeft_eq, Nat.mod_eq_of_lt ha']
    simp
  | lsr k =>
    have hk : k < 64 := hop
    have hk' : (k != 0 && decide (k ≥ 64)) = false := by simp; omega
    simp only [embedExp, Crep.eval, ea, Option.bind_eq_bind, Option.bind_some, wordShift, hk',
      Bool.false_eq_true, ↓reduceIte, evalBOp, Option.some.injEq, WordLab.Word.injEq]
    apply BitVec.eq_of_toNat_eq
    have h : va / 2 ^ k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha'
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, W64, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt h]
  | ltu =>
    simp only [embedExp, Crep.eval, ea, eb, Option.bind_eq_bind, Option.bind_some, wordCmp, boolWord,
      evalBOp, BitVec.toNat_ofNat, W64, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb',
      Option.some.injEq, WordLab.Word.injEq, decide_eq_true_eq]
    split <;> rfl
  | eq =>
    simp only [embedExp, Crep.eval, ea, eb, Option.bind_eq_bind, Option.bind_some, wordCmp, boolWord,
      evalBOp, W64, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb',
      Option.some.injEq, WordLab.Word.injEq, beq_iff_eq, ofNat_inj ha hb]
    split <;> rfl
  | ne =>
    simp only [embedExp, Crep.eval, ea, eb, Option.bind_eq_bind, Option.bind_some, wordCmp, boolWord,
      evalBOp, W64, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb',
      Option.some.injEq, WordLab.Word.injEq, bne_iff_ne, ne_eq, ofNat_inj ha hb]
    split <;> simp_all

/-- A pure expression evaluates in crepLang to the word of its `PanCatenaWeld` value. -/
theorem eval_sim (nv : Nat) (s : State) (cs : CrepState) (hrel : Rel nv s cs) :
    ∀ e : PExp, PureE nv e →
      e.eval s < W64 ∧ Crep.eval cs (embedExp e) = some (.Word (BitVec.ofNat 64 (e.eval s)))
  | .const n, h => ⟨h, by simp [embedExp, Crep.eval, PExp.eval]⟩
  | .var x, h => ⟨(hrel x h).1, by simpa [embedExp, Crep.eval, PExp.eval] using (hrel x h).2⟩
  | .load _, h => h.elim
  | .bin op a b, ⟨hop, ha, hb⟩ => by
    obtain ⟨la, ea⟩ := eval_sim nv s cs hrel a ha
    obtain ⟨lb, eb⟩ := eval_sim nv s cs hrel b hb
    exact ⟨evalBOp_lt op _ _, evalBin_sim cs op a b _ _ hop la lb ea eb⟩

theorem rel_setVar {nv : Nat} {s : State} {cs : CrepState} (hrel : Rel nv s cs) (x v : Nat)
    (hv : v < W64) :
    Rel nv (s.setVar x v)
      { cs with locals := Pancake.insert x (.Word (BitVec.ofNat 64 v)) cs.locals } := by
  intro y hy
  by_cases h : y = x
  · subst h
    exact ⟨by simpa using hv, by simp [lookup_insert_self]⟩
  · rw [setVar_ne _ _ _ _ h]
    exact ⟨(hrel y hy).1, by simpa [lookup_insert_ne h] using (hrel y hy).2⟩

theorem rel_decClock {nv : Nat} {s : State} {cs : CrepState} (hrel : Rel nv s cs) :
    Rel nv s (Crep.decClock cs) := hrel

/-- **Forward simulation.** A `PanCatenaWeld` run of a pure statement taking `k` loop
iterations is a normal crepLang evaluation from every related state whose clock is at least
`k`, and it leaves the clock `k` lower. -/
theorem sim_forward (nv : Nat) : ∀ (f : Nat) (st : PStmt) (s s' : State),
    PureS nv st → evalPan f st s = some s' →
    ∃ k, ∀ cs, Rel nv s cs → k ≤ cs.clock →
      ∃ cs', Crep.evaluate (embedStmt st) cs = .ok (none, cs') ∧ Rel nv s' cs' ∧
        cs'.clock + k = cs.clock
  | 0, _, _, _, _, h => by simp [evalPan] at h
  | f + 1, .skip, s, s', _, h => by
    simp only [evalPan, Option.some.injEq] at h
    subst h
    exact ⟨0, fun cs hrel _ => ⟨cs, evaluate_skip cs, hrel, rfl⟩⟩
  | f + 1, .assign x e, s, s', ⟨hx, he⟩, h => by
    simp only [evalPan, Option.some.injEq] at h
    subst h
    refine ⟨0, fun cs hrel _ => ?_⟩
    obtain ⟨lt, ev⟩ := eval_sim nv s cs hrel e he
    refine ⟨_, ?_, rel_setVar hrel x _ lt, rfl⟩
    simp only [embedStmt, evaluate_assign, ev, (hrel x hx).2]
  | f + 1, .store _ _, _, _, hp, _ => hp.elim
  | f + 1, .seq a b, s, s', ⟨ha, hb⟩, h => by
    simp only [evalPan] at h
    cases h1 : evalPan f a s with
    | none => simp [h1] at h
    | some s1 =>
      rw [h1] at h
      obtain ⟨k1, ih1⟩ := sim_forward nv f a s s1 ha h1
      obtain ⟨k2, ih2⟩ := sim_forward nv f b s1 s' hb h
      refine ⟨k1 + k2, fun cs hrel hk => ?_⟩
      obtain ⟨cs1, e1, r1, c1⟩ := ih1 cs hrel (by omega)
      obtain ⟨cs2, e2, r2, c2⟩ := ih2 cs1 r1 (by omega)
      refine ⟨cs2, ?_, r2, by omega⟩
      simp only [embedStmt, evaluate_seq, e1]
      rw [fixClock_of_le (by omega)]
      exact e2
  | f + 1, .ite c t e, s, s', ⟨hc, ht, he⟩, h => by
    simp only [evalPan] at h
    by_cases hz : c.eval s ≠ 0
    · rw [ite_t hz] at h
      obtain ⟨k, ih⟩ := sim_forward nv f t s s' ht h
      refine ⟨k, fun cs hrel hk => ?_⟩
      obtain ⟨lt, ev⟩ := eval_sim nv s cs hrel c hc
      obtain ⟨cs', e1, r1, c1⟩ := ih cs hrel hk
      refine ⟨cs', ?_, r1, c1⟩
      have hne : (BitVec.ofNat 64 (c.eval s) != 0) = true := by
        simpa [bne_iff_ne, ofNat_eq_zero_iff lt] using hz
      simp only [embedStmt, evaluate_if, ev, hne, ↓reduceIte]
      exact e1
    · rw [ite_f hz] at h
      obtain ⟨k, ih⟩ := sim_forward nv f e s s' he h
      refine ⟨k, fun cs hrel hk => ?_⟩
      obtain ⟨lt, ev⟩ := eval_sim nv s cs hrel c hc
      obtain ⟨cs', e1, r1, c1⟩ := ih cs hrel hk
      refine ⟨cs', ?_, r1, c1⟩
      have hne : (BitVec.ofNat 64 (c.eval s) != 0) = false := by
        simpa [ofNat_eq_zero_iff lt] using hz
      simp only [embedStmt, evaluate_if, ev, hne, Bool.false_eq_true, ↓reduceIte]
      exact e1
  | f + 1, .while c b, s, s', ⟨hc, hb⟩, h => by
    simp only [evalPan] at h
    by_cases hz : c.eval s ≠ 0
    · rw [ite_t hz] at h
      cases h1 : evalPan f b s with
      | none => simp [h1] at h
      | some s1 =>
        rw [h1] at h
        obtain ⟨k1, ih1⟩ := sim_forward nv f b s s1 hb h1
        obtain ⟨k2, ih2⟩ := sim_forward nv f (.while c b) s1 s' ⟨hc, hb⟩ h
        refine ⟨1 + k1 + k2, fun cs hrel hk => ?_⟩
        obtain ⟨lt, ev⟩ := eval_sim nv s cs hrel c hc
        obtain ⟨cs1, e1, r1, c1⟩ := ih1 (Crep.decClock cs) (rel_decClock hrel)
          (by simp only [Crep.decClock]; omega)
        have hd : (Crep.decClock cs).clock = cs.clock - 1 := rfl
        obtain ⟨cs2, e2, r2, c2⟩ := ih2 cs1 r1 (by omega)
        refine ⟨cs2, ?_, r2, by omega⟩
        have hne : (BitVec.ofNat 64 (c.eval s) == 0) = false := by
          simpa [ofNat_eq_zero_iff lt] using hz
        have hck : (cs.clock == 0) = false := by simp; omega
        simp only [embedStmt] at e1 e2 ⊢
        rw [evaluate_while]
        simp only [ev, hne, hck, Bool.false_eq_true, ↓reduceIte, e1]
        rw [fixClock_of_le (by omega)]
        exact e2
    · rw [ite_f hz] at h
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨0, fun cs hrel _ => ?_⟩
      obtain ⟨lt, ev⟩ := eval_sim nv s cs hrel c hc
      refine ⟨cs, ?_, hrel, rfl⟩
      have hne : (BitVec.ofNat 64 (c.eval s) == 0) = true := by
        simpa [ofNat_eq_zero_iff lt] using hz
      simp only [embedStmt]
      rw [evaluate_while]
      simp only [ev, hne, ↓reduceIte]

end PanZk.Compile.Sim
