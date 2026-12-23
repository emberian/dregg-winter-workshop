import Dsig.Compiler.RegionDescriptor.WordOps
import Dsig.Compiler.PanCatenaWeld
import Dsig.Ir.LogUpBridge
import Dsig.Emit.DcborEmit
import Dsig.Tooth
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
  | .bin (.asr k) a _ => .Shift .Asr (embedExp a) k
  | .bin .notLower a b => .Cmp .NotLower (embedExp a) (embedExp b)
  -- crepLang has no unsigned division or remainder expression.
  | .bin .div _ _ | .bin .rem _ _ => .Op .Sub []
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
  | .shl k | .lsr k | .asr k => k < 64
  | .div | .rem => False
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
  | div | rem => exact hop.elim
  | notLower =>
    simp [embedExp, Crep.eval, ea, eb, wordCmp, boolWord, evalBOp, W64,
      Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb', Nat.not_lt]
    split <;> rfl
  | asr k =>
    have hk : k < 64 := hop
    have hk' : (k != 0 && decide (k ≥ 64)) = false := by simp; omega
    simp only [embedExp, Crep.eval, ea, Option.bind_eq_bind, Option.bind_some, wordShift,
      hk', Bool.false_eq_true, ↓reduceIte, Option.some.injEq, WordLab.Word.injEq]
    exact (Dsig.Compiler.RegionDescriptor.evalBOp_word (.asr k) va vb ha hb).symm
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

/-- Every crepLang evaluation of an embedded pure statement from a related state ends normally
in a state related to a `PanCatenaWeld` run, or with `Error` or `TimeOut`. -/
theorem sim_backward_result (nv : Nat) : ∀ (n : Nat) (st : PStmt) (s : State) (cs cs' : CrepState)
    (r : Option CrepResult), cs.clock ≤ n → PureS nv st → Rel nv s cs →
    Crep.evaluate (embedStmt st) cs = .ok (r, cs') →
    (r = none ∧ ∃ s', Runs st s s' ∧ Rel nv s' cs' ∧ cs'.clock ≤ cs.clock) ∨
      r = some .Error ∨ r = some .TimeOut := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
    intro st
    induction st with
    | skip =>
      intro s cs cs' r _ _ hrel h
      rw [embedStmt, evaluate_skip] at h
      cases h
      exact .inl ⟨rfl, s, runs_skip s, hrel, Nat.le_refl _⟩
    | assign x e =>
      intro s cs cs' r _ hp hrel h
      obtain ⟨lt, ev⟩ := eval_sim nv s cs hrel e hp.2
      simp only [embedStmt, evaluate_assign, ev, (hrel x hp.1).2] at h
      cases h
      exact .inl ⟨rfl, _, runs_assign x e s, rel_setVar hrel x _ lt, Nat.le_refl _⟩
    | store _ _ => intro _ _ _ _ _ hp; exact hp.elim
    | seq a b iha ihb =>
      intro s cs cs' r hn hp hrel h
      simp only [embedStmt, evaluate_seq] at h
      cases h1 : Crep.evaluate (embedStmt a) cs with
      | error m => rw [h1] at h; cases h
      | ok p =>
        obtain ⟨r1, cs1⟩ := p
        rw [h1] at h
        rcases iha s cs cs1 r1 hn hp.1 hrel h1 with ⟨rfl, s1, run1, rel1, c1⟩ | rfl | rfl
        · simp only at h
          rw [fixClock_of_le c1] at h
          rcases ihb s1 cs1 cs' r (by omega) hp.2 rel1 h with ⟨rfl, s2, run2, rel2, c2⟩ | hr | hr
          · exact .inl ⟨rfl, s2, runs_seq run1 run2, rel2, by omega⟩
          · exact .inr (.inl hr)
          · exact .inr (.inr hr)
        · cases h; exact .inr (.inl rfl)
        · cases h; exact .inr (.inr rfl)
    | ite c t e iht ihe =>
      intro s cs cs' r hn hp hrel h
      obtain ⟨lt, ev⟩ := eval_sim nv s cs hrel c hp.1
      simp only [embedStmt, evaluate_if, ev] at h
      by_cases hz : c.eval s ≠ 0
      · have hne : (BitVec.ofNat 64 (c.eval s) != 0) = true := by
          simpa [bne_iff_ne, ofNat_eq_zero_iff lt] using hz
        simp only [hne, ↓reduceIte] at h
        rcases iht s cs cs' r hn hp.2.1 hrel h with ⟨rfl, s', run, rel, cl⟩ | hr | hr
        · exact .inl ⟨rfl, s', runs_ite_true hz run, rel, cl⟩
        · exact .inr (.inl hr)
        · exact .inr (.inr hr)
      · have hne : (BitVec.ofNat 64 (c.eval s) != 0) = false := by
          simpa [ofNat_eq_zero_iff lt] using hz
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
        rcases ihe s cs cs' r hn hp.2.2 hrel h with ⟨rfl, s', run, rel, cl⟩ | hr | hr
        · exact .inl ⟨rfl, s', runs_ite_false (by simpa using hz) run, rel, cl⟩
        · exact .inr (.inl hr)
        · exact .inr (.inr hr)
    | «while» c b ihb =>
      intro s cs cs' r hn hp hrel h
      obtain ⟨lt, ev⟩ := eval_sim nv s cs hrel c hp.1
      simp only [embedStmt] at h
      rw [evaluate_while] at h
      simp only [ev] at h
      by_cases hz : c.eval s ≠ 0
      · have hne : (BitVec.ofNat 64 (c.eval s) == 0) = false := by
          simpa [ofNat_eq_zero_iff lt] using hz
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hck : cs.clock = 0
        · simp only [hck, beq_self_eq_true, ↓reduceIte] at h
          cases h
          exact .inr (.inr rfl)
        · have hck' : (cs.clock == 0) = false := by simpa using hck
          simp only [hck', Bool.false_eq_true, ↓reduceIte] at h
          have hd : (Crep.decClock cs).clock = cs.clock - 1 := rfl
          cases h1 : Crep.evaluate (embedStmt b) (Crep.decClock cs) with
          | error m => rw [h1] at h; cases h
          | ok p =>
            obtain ⟨r1, cs1⟩ := p
            rw [h1] at h
            rcases ihb s (Crep.decClock cs) cs1 r1 (by omega) hp.2 (rel_decClock hrel) h1 with
              ⟨rfl, s1, run1, rel1, c1⟩ | rfl | rfl
            · simp only at h
              rw [fixClock_of_le c1] at h
              rcases ihn (cs.clock - 1) (by omega) (.while c b) s1 cs1 cs' r (by omega) hp rel1 h with
                ⟨rfl, s2, run2, rel2, c2⟩ | hr | hr
              · exact .inl ⟨rfl, s2, runs_while_step hz run1 run2, rel2, by omega⟩
              · exact .inr (.inl hr)
              · exact .inr (.inr hr)
            · cases h; exact .inr (.inl rfl)
            · cases h; exact .inr (.inr rfl)
      · have hne : (BitVec.ofNat 64 (c.eval s) == 0) = true := by
          simpa [ofNat_eq_zero_iff lt] using hz
        simp only [hne, ↓reduceIte] at h
        cases h
        exact .inl ⟨rfl, s, runs_while_false (by simpa using hz), hrel, Nat.le_refl _⟩

/-- **Backward simulation.** A normal crepLang evaluation of an embedded pure statement from a
related state is a `PanCatenaWeld` run to a related state. -/
theorem sim_backward (nv : Nat) (st : PStmt) (s : State) (cs cs' : CrepState)
    (hp : PureS nv st) (hrel : Rel nv s cs)
    (h : Crep.evaluate (embedStmt st) cs = .ok (none, cs')) :
    ∃ s', Runs st s s' ∧ Rel nv s' cs' := by
  rcases sim_backward_result nv cs.clock st s cs cs' none (Nat.le_refl _) hp hrel h with
    ⟨_, s', run, rel, _⟩ | hr | hr
  · exact ⟨s', run, rel⟩
  · cases hr
  · cases hr

/-! ## The image of `PureStmt` -/

def expOk {k : Nat} : PureExp k → Prop
  | .const c => c < W64
  | .var _ => True
  | .bin op a b => opOk op ∧ expOk a ∧ expOk b

/-- Constants and loop bounds are words and shift amounts are below 64. -/
def stmtOk {k : Nat} : PureStmt k → Prop
  | .assign _ e => expOk e
  | .seq a b => stmtOk a ∧ stmtOk b
  | .ite c t e => expOk c ∧ stmtOk t ∧ stmtOk e
  | .rep n b => n < W64 ∧ stmtOk b

/-- Loop nesting depth: `toP` uses that many counter variables above the environment. -/
def depth {k : Nat} : PureStmt k → Nat
  | .assign _ _ => 0
  | .seq a b => max (depth a) (depth b)
  | .ite _ t e => max (depth t) (depth e)
  | .rep _ b => depth b + 1

theorem PureE.mono {nv nv' : Nat} (h : nv ≤ nv') : ∀ e : PExp, PureE nv e → PureE nv' e
  | .const _, he => he
  | .var _, he => Nat.lt_of_lt_of_le he h
  | .load _, he => he
  | .bin _ a b, ⟨ho, ha, hb⟩ => ⟨ho, PureE.mono h a ha, PureE.mono h b hb⟩

theorem PureS.mono {nv nv' : Nat} (h : nv ≤ nv') : ∀ st : PStmt, PureS nv st → PureS nv' st
  | .skip, _ => trivial
  | .assign _ e, ⟨hx, he⟩ => ⟨Nat.lt_of_lt_of_le hx h, PureE.mono h e he⟩
  | .store _ _, hs => hs
  | .seq a b, ⟨ha, hb⟩ => ⟨PureS.mono h a ha, PureS.mono h b hb⟩
  | .ite c t e, ⟨hc, ht, he⟩ => ⟨PureE.mono h c hc, PureS.mono h t ht, PureS.mono h e he⟩
  | .while c b, ⟨hc, hb⟩ => ⟨PureE.mono h c hc, PureS.mono h b hb⟩

theorem pureE_toP {k : Nat} : ∀ e : PureExp k, expOk e → PureE k e.toP
  | .const _, h => h
  | .var x, _ => x.2
  | .bin _ a b, ⟨ho, ha, hb⟩ => ⟨ho, pureE_toP a ha, pureE_toP b hb⟩

theorem pureS_toP {k : Nat} : ∀ (st : PureStmt k) (d : Nat), stmtOk st →
    PureS (k + d + depth st) (st.toP d)
  | .assign x e, d, h =>
    ⟨by have := x.2; omega, PureE.mono (by omega) _ (pureE_toP e h)⟩
  | .seq a b, d, ⟨ha, hb⟩ =>
    ⟨PureS.mono (by simp only [depth]; omega) _ (pureS_toP a d ha),
      PureS.mono (by simp only [depth]; omega) _ (pureS_toP b d hb)⟩
  | .ite c t e, d, ⟨hc, ht, he⟩ =>
    ⟨PureE.mono (by omega) _ (pureE_toP c hc),
      PureS.mono (by simp only [depth]; omega) _ (pureS_toP t d ht),
      PureS.mono (by simp only [depth]; omega) _ (pureS_toP e d he)⟩
  | .rep n b, d, ⟨hn, hb⟩ => by
    have hb' := PureS.mono (nv' := k + d + (depth b + 1)) (by omega) _ (pureS_toP b (d + 1) hb)
    have hi : k + d < k + d + (depth b + 1) := by omega
    have h0 : (0 : Nat) < W64 := by decide
    have h1 : (1 : Nat) < W64 := by decide
    exact ⟨⟨hi, h0⟩, ⟨trivial, hi, hn⟩, hb', hi, trivial, hi, h1⟩

theorem stmtOk_repsOk {k : Nat} : ∀ {st : PureStmt k}, stmtOk st → st.repsOk
  | .assign _ _, _ => trivial
  | .seq _ _, ⟨ha, hb⟩ => ⟨stmtOk_repsOk ha, stmtOk_repsOk hb⟩
  | .ite _ _ _, ⟨_, ht, he⟩ => ⟨stmtOk_repsOk ht, stmtOk_repsOk he⟩
  | .rep _ _, ⟨hn, hb⟩ => ⟨hn, stmtOk_repsOk hb⟩

/-- **Agreement on `PureStmt`.** For a well-formed pure statement and related states:
a `PanCatenaWeld` run of `st.toP d` is a normal crepLang evaluation on every sufficient clock,
and a normal crepLang evaluation is a `PanCatenaWeld` run. -/
theorem pureStmt_agrees {k : Nat} (st : PureStmt k) (d : Nat) (hok : stmtOk st) (s : State) :
    (∀ s', Runs (st.toP d) s s' →
      ∃ n, ∀ cs, Rel (k + d + depth st) s cs → n ≤ cs.clock →
        ∃ cs', Crep.evaluate (embedStmt (st.toP d)) cs = .ok (none, cs') ∧
          Rel (k + d + depth st) s' cs' ∧ cs'.clock + n = cs.clock) ∧
    (∀ cs cs', Rel (k + d + depth st) s cs →
      Crep.evaluate (embedStmt (st.toP d)) cs = .ok (none, cs') →
      ∃ s', Runs (st.toP d) s s' ∧ Rel (k + d + depth st) s' cs') :=
  ⟨fun s' ⟨f, hf⟩ => sim_forward _ f _ s s' (pureS_toP st d hok) hf,
    fun cs cs' hrel h => sim_backward _ _ s cs cs' (pureS_toP st d hok) hrel h⟩

/-- A normal crepLang evaluation of a pure statement leaves in its `k` environment variables the
denotation of the region `lowerPanToRegion` compiles the statement to. -/
theorem pureStmt_region {k : Nat} (st : PureStmt k) (d : Nat) (hok : stmtOk st) (s : State)
    (cs cs' : CrepState) (hrel : Rel (k + d + depth st) s cs)
    (h : Crep.evaluate (embedStmt (st.toP d)) cs = .ok (none, cs')) (x : Fin k) :
    lookup x.val cs'.locals =
      some (.Word (BitVec.ofNat 64 ((lowerPanToRegion st).eval (restrict k s) x))) := by
  obtain ⟨s', run, rel⟩ := (pureStmt_agrees st d hok s).2 cs cs' hrel h
  obtain ⟨s'', run', hreg, _⟩ := lowerPanToRegion_sound st d s (stmtOk_repsOk hok)
  have e := Runs.det run run'
  subst e
  rw [← hreg]
  exact (rel x.val (by have := x.2; omega)).2

/-! ## Teeth

Each example is a concrete run on which the simulation conclusion fails once a hypothesis is
dropped or one constructor is translated differently. -/

def toothState (locals : List (Nat × WordLab)) : CrepState :=
  { locals := locals, globals := [], memaddrs := [], memory := [], sh_memaddrs := [], clock := 0,
    be := false, base_addr := 0, top_addr := 0, code := [], ffi := 0, io_events := [] }

def zeroState : State := ⟨fun _ => 0, fun _ => 0⟩

theorem rel_zeroState : Rel 1 zeroState (toothState [(0, .Word 0)]) := by
  intro x hx
  have : x = 0 := by omega
  subst this
  exact ⟨by decide, rfl⟩

def ltuStmt : PStmt := .assign 0 (.bin .ltu (.const 1) (.const (2 ^ 63)))

/-- Translating the unsigned `<+` to crepLang's signed `Less` is not a simulation: `1 <+ 2^63`
holds, and `1 < -2^63` does not. -/
#tooth tooth_signed_compare :
    PureS 1 ltuStmt ∧
    (∃ s', evalPan 1 ltuStmt zeroState = some s' ∧ s'.vars 0 = 1) ∧
    Crep.evaluate (.Assign 0 (.Cmp .Less (.Const 1) (.Const (BitVec.ofNat 64 (2 ^ 63)))))
        (toothState [(0, .Word 0)]) = .ok (none, toothState [(0, .Word 0)]) ∧
    ¬ Rel 1 (zeroState.setVar 0 1) (toothState [(0, .Word 0)]) := by
  refine ⟨⟨by decide, trivial, (by decide : 1 < W64), (by decide : 2 ^ 63 < W64)⟩, ⟨_, rfl, by decide⟩, ?_, ?_⟩
  · rw [evaluate_assign]
    simp [Crep.eval, toothState, lookup, Pancake.insert, wordCmp, boolWord]
  · intro h
    have := (h 0 (by decide)).2
    simp [toothState, lookup, State.setVar] at this

def shl64Stmt : PStmt := .assign 0 (.bin (.shl 64) (.const 1) (.const 0))

/-- Without `opOk`: `PanCatenaWeld` shifts `1` by 64 to `0`, and crepLang reports an error. -/
#tooth tooth_shift_64 :
    ¬ PureS 1 shl64Stmt ∧
    (∃ s', evalPan 1 shl64Stmt zeroState = some s' ∧ s'.vars 0 = 0) ∧
    Crep.evaluate (embedStmt shl64Stmt) (toothState [(0, .Word 0)]) =
      .ok (some .Error, toothState [(0, .Word 0)]) := by
  refine ⟨fun h => Nat.lt_irrefl 64 h.2.1, ⟨_, rfl, by decide⟩, ?_⟩
  simp [shl64Stmt, embedStmt, embedExp, evaluate_assign, Crep.eval, wordShift]

def constStmt : PStmt := .assign 0 (.const 5)

/-- Without the declaration half of `Rel`: crepLang rejects an assignment to an undeclared
variable. -/
#tooth tooth_undeclared :
    PureS 1 constStmt ∧ ¬ Rel 1 zeroState (toothState []) ∧
    (∃ s', evalPan 1 constStmt zeroState = some s') ∧
    Crep.evaluate (embedStmt constStmt) (toothState []) = .ok (some .Error, toothState []) := by
  refine ⟨⟨by decide, (by decide : 5 < W64)⟩, fun h => ?_, ⟨_, rfl⟩, ?_⟩
  · have := (h 0 (by decide)).2
    simp [toothState, lookup] at this
  · simp [constStmt, embedStmt, embedExp, evaluate_assign, Crep.eval, toothState, lookup]

def wideIteStmt : PStmt := .ite (.const W64) (.assign 0 (.const 1)) .skip

/-- Without word constants: `2^64` is nonzero in `PanCatenaWeld` and the zero word in crepLang,
so the two take different branches. -/
#tooth tooth_wide_constant :
    ¬ PureS 1 wideIteStmt ∧
    (∃ s', evalPan 2 wideIteStmt zeroState = some s' ∧ s'.vars 0 = 1) ∧
    Crep.evaluate (embedStmt wideIteStmt) (toothState [(0, .Word 0)]) =
      .ok (none, toothState [(0, .Word 0)]) := by
  refine ⟨fun h => Nat.lt_irrefl W64 h.1, ⟨_, rfl, by decide⟩, ?_⟩
  simp [wideIteStmt, embedStmt, embedExp, evaluate_if, evaluate_skip, Crep.eval, W64]

end PanZk.Compile.Sim

