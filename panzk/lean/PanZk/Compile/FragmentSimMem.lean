import PanZk.Compile.FragmentSim

/-! # The simulation with memory

`FragmentSim` relates `PanCatenaWeld`'s Pancake fragment to crepLang on the statements without
`load` and `store`. This file allows both.

The two memories differ. `PanCatenaWeld` memory is a total function on the naturals. crepLang
memory is a finite map over the declared addresses `memaddrs`, and a load or a store at any other
address is `Error`. So the two semantics agree up to crepLang reporting `Error`:

* `simM_forward`: a `PanCatenaWeld` run is, on every sufficient clock, the same crepLang
  evaluation or `Error`;
* `simM_forward_precise`: and `Error` happens only when the run leaves the declared memory
  (`SafeRun` fails);
* `simM_forward_safe`: a run that stays in the declared memory is a normal crepLang evaluation;
* `safeRun_of_pureS`: every run of a statement without `load` and `store` does, whatever is declared;
  `loadStmt_declared_runs`: so does a load of a declared cell, and `embedStmt_run` evaluates it;
* `simM_backward`: a normal crepLang evaluation is a `PanCatenaWeld` run;
* `embedStmt_run`, `embedStmt_sound`: the last two from any crepLang state that has the variables and a cell at
  every declared address, with the `PanCatenaWeld` state read off it.

The examples at the end show that the `Error` alternative, the memory half of the state relation
and the operand order of `Store` are each needed. -/

namespace PanZk.Compile.Sim

open PanZk.Pancake
open Dsig.Compiler.PanCatenaWeld

set_option autoImplicit false

/-! ## Association lists keyed by words -/

theorem lookupL_insert_self {α β : Type} [BEq α] [LawfulBEq α] (k : α) (v : β)
    (l : List (α × β)) : lookup k (Pancake.insert k v l) = some v := by
  induction l with
  | nil => simp [Pancake.insert, Pancake.lookup]
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    by_cases h : k = k'
    · subst h; simp [Pancake.insert, Pancake.lookup]
    · have hb : (k == k') = false := by simpa using h
      simp [Pancake.insert, Pancake.lookup, hb, ih]

theorem lookupL_insert_ne {α β : Type} [BEq α] [LawfulBEq α] {k j : α} (h : j ≠ k) (v : β)
    (l : List (α × β)) : lookup j (Pancake.insert k v l) = lookup j l := by
  induction l with
  | nil =>
    have hb : (j == k) = false := by simpa using h
    simp [Pancake.insert, Pancake.lookup, hb]
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    by_cases hk : k = k'
    · subst hk
      have hb : (j == k) = false := by simpa using h
      simp [Pancake.insert, Pancake.lookup, hb]
    · have hb : (k == k') = false := by simpa using hk
      by_cases hj : j = k'
      · subst hj; simp [Pancake.insert, Pancake.lookup, hb]
      · have hb' : (j == k') = false := by simpa using hj
        simp [Pancake.insert, Pancake.lookup, hb, hb', ih]

theorem memLoadWord_mem {M : List Word} {mem : List (Word × WordLab)} {w : Word} (h : w ∈ M) :
    memLoadWord M mem w = lookup w mem := by
  simp [memLoadWord, h]

theorem memLoadWord_not_mem {M : List Word} {mem : List (Word × WordLab)} {w : Word}
    (h : w ∉ M) : memLoadWord M mem w = none := by
  simp [memLoadWord, h]

theorem memStoreWord_mem {M : List Word} {mem : List (Word × WordLab)} {w : Word} (v : WordLab)
    (h : w ∈ M) : memStoreWord M mem w v = some (Pancake.insert w v mem) := by
  simp [memStoreWord, h]

theorem memStoreWord_not_mem {M : List Word} {mem : List (Word × WordLab)} {w : Word}
    (v : WordLab) (h : w ∉ M) : memStoreWord M mem w v = none := by
  simp [memStoreWord, h]

theorem toNat_ofNat_of_lt {n : Nat} (h : n < W64) : (BitVec.ofNat 64 n).toNat = n := by
  simp only [W64] at h
  simp only [BitVec.toNat_ofNat]
  omega

/-! ## The fragment and the state relation -/

/-- Expressions over the variables below `nv`, with word constants; `load` is allowed. -/
def MemE (nv : Nat) : PExp → Prop
  | .const n => n < W64
  | .var x => x < nv
  | .load a => MemE nv a
  | .bin op a b => opOk op ∧ MemE nv a ∧ MemE nv b

/-- Statements assigning only variables below `nv`; `store` is allowed. -/
def MemS (nv : Nat) : PStmt → Prop
  | .skip => True
  | .assign x e => x < nv ∧ MemE nv e
  | .store a v => MemE nv a ∧ MemE nv v
  | .seq a b => MemS nv a ∧ MemS nv b
  | .ite c t e => MemE nv c ∧ MemS nv t ∧ MemS nv e
  | .while c b => MemE nv c ∧ MemS nv b

/-- Every declared crepLang address holds the word of the `PanCatenaWeld` cell at that address,
and that cell holds a word. Nothing is said about cells outside `memaddrs`. -/
def MemRel (s : State) (cs : CrepState) : Prop :=
  ∀ w : Word, w ∈ cs.memaddrs →
    s.mem w.toNat < W64 ∧ lookup w cs.memory = some (.Word (BitVec.ofNat 64 (s.mem w.toNat)))

/-- `Rel` on the variables and `MemRel` on the memory. -/
def RelM (nv : Nat) (s : State) (cs : CrepState) : Prop :=
  Rel nv s cs ∧ MemRel s cs

/-- The number in a crepLang cell, and 0 where there is none. -/
def labNat : Option WordLab → Nat
  | some (.Word w) => w.toNat
  | none => 0

/-- The `PanCatenaWeld` state that a crepLang state is: its variables and its memory, read as numbers. -/
def ofCrep (cs : CrepState) : State where
  vars x := labNat (lookup x cs.locals)
  mem n := labNat (lookup (BitVec.ofNat 64 n) cs.memory)

theorem labNat_spec : ∀ {o : Option WordLab}, o.isSome = true →
    labNat o < W64 ∧ o = some (.Word (BitVec.ofNat 64 (labNat o)))
  | some (.Word w), _ => ⟨by rw [W64_eq]; exact w.isLt, by simp [labNat]⟩

/-- **A crepLang memory with a cell at every declared address is the memory of `ofCrep`.** This is all a
caller owes of the memory it hands to a compiled statement. -/
theorem memRel_ofCrep {cs : CrepState} (h : ∀ w, w ∈ cs.memaddrs → (lookup w cs.memory).isSome = true) :
    MemRel (ofCrep cs) cs := by
  intro w hw
  have hc : (ofCrep cs).mem w.toNat = labNat (lookup w cs.memory) := by simp [ofCrep]
  rw [hc]
  exact labNat_spec (h w hw)

/-- **At entry the states are related** when the caller has set the first `nv` variables and the declared
memory. -/
theorem relM_ofCrep {nv : Nat} {cs : CrepState} (hv : ∀ x, x < nv → (lookup x cs.locals).isSome = true)
    (hm : ∀ w, w ∈ cs.memaddrs → (lookup w cs.memory).isSome = true) : RelM nv (ofCrep cs) cs :=
  ⟨fun x hx => labNat_spec (hv x hx), memRel_ofCrep hm⟩

/-- Every address the expression loads from, in state `s`, is among the addresses `M`. -/
def SafeE (M : List Word) (s : State) : PExp → Prop
  | .const _ => True
  | .var _ => True
  | .load a => SafeE M s a ∧ BitVec.ofNat 64 (a.eval s) ∈ M
  | .bin _ a b => SafeE M s a ∧ SafeE M s b

/-- Every address loaded from or stored to by the run of the statement from `s` on fuel `f` is
among the addresses `M`. The recursion is that of `evalPan`. -/
def SafeRun (M : List Word) : Nat → PStmt → State → Prop
  | 0, _, _ => True
  | _ + 1, .skip, _ => True
  | _ + 1, .assign _ e, s => SafeE M s e
  | _ + 1, .store a v, s => SafeE M s a ∧ SafeE M s v ∧ BitVec.ofNat 64 (a.eval s) ∈ M
  | f + 1, .seq a b, s =>
    SafeRun M f a s ∧ ∀ s1, evalPan f a s = some s1 → SafeRun M f b s1
  | f + 1, .ite c t e, s =>
    SafeE M s c ∧ (c.eval s ≠ 0 → SafeRun M f t s) ∧ (c.eval s = 0 → SafeRun M f e s)
  | f + 1, .while c b, s =>
    SafeE M s c ∧ (c.eval s ≠ 0 →
      SafeRun M f b s ∧ ∀ s1, evalPan f b s = some s1 → SafeRun M f (.while c b) s1)

theorem pureE_memE {nv : Nat} : ∀ e : PExp, PureE nv e → MemE nv e
  | .const _, h => h
  | .var _, h => h
  | .load _, h => h.elim
  | .bin _ a b, ⟨ho, ha, hb⟩ => ⟨ho, pureE_memE a ha, pureE_memE b hb⟩

theorem pureS_memS {nv : Nat} : ∀ st : PStmt, PureS nv st → MemS nv st
  | .skip, _ => trivial
  | .assign _ e, ⟨hx, he⟩ => ⟨hx, pureE_memE e he⟩
  | .store _ _, h => h.elim
  | .seq a b, ⟨ha, hb⟩ => ⟨pureS_memS a ha, pureS_memS b hb⟩
  | .ite c t e, ⟨hc, ht, he⟩ => ⟨pureE_memE c hc, pureS_memS t ht, pureS_memS e he⟩
  | .while c b, ⟨hc, hb⟩ => ⟨pureE_memE c hc, pureS_memS b hb⟩

/-- An expression without `load` asks nothing of the declared addresses. -/
theorem safeE_of_pureE {nv : Nat} (M : List Word) (s : State) : ∀ e : PExp, PureE nv e → SafeE M s e
  | .const _, _ => trivial
  | .var _, _ => trivial
  | .load _, h => h.elim
  | .bin _ a b, ⟨_, ha, hb⟩ => ⟨safeE_of_pureE M s a ha, safeE_of_pureE M s b hb⟩

/-- **A statement without `load` and `store` is safe for every set of declared addresses**, the empty one
included, on every fuel and from every state: the statements of `FragmentSim` meet the premise of
`simM_forward_safe` and `embedStmt_run` whatever memory the caller declares. -/
theorem safeRun_of_pureS {nv : Nat} (M : List Word) :
    ∀ (f : Nat) (st : PStmt) (s : State), PureS nv st → SafeRun M f st s
  | 0, _, _, _ => by simp only [SafeRun]
  | _ + 1, .skip, _, _ => by simp only [SafeRun]
  | _ + 1, .assign _ e, s, ⟨_, he⟩ => by
    simp only [SafeRun]
    exact safeE_of_pureE M s e he
  | _ + 1, .store _ _, _, h => h.elim
  | f + 1, .seq a b, s, ⟨ha, hb⟩ => by
    simp only [SafeRun]
    exact ⟨safeRun_of_pureS M f a s ha, fun s1 _ => safeRun_of_pureS M f b s1 hb⟩
  | f + 1, .ite c t e, s, ⟨hc, ht, he⟩ => by
    simp only [SafeRun]
    exact ⟨safeE_of_pureE M s c hc, fun _ => safeRun_of_pureS M f t s ht,
      fun _ => safeRun_of_pureS M f e s he⟩
  | f + 1, .while c b, s, ⟨hc, hb⟩ => by
    simp only [SafeRun]
    exact ⟨safeE_of_pureE M s c hc, fun _ =>
      ⟨safeRun_of_pureS M f b s hb, fun s1 _ => safeRun_of_pureS M f (.while c b) s1 ⟨hc, hb⟩⟩⟩

/-- A store of a word at a word address keeps the memories related, whether or not the address
is declared. -/
theorem memRel_store {s : State} {cs : CrepState} (h : MemRel s cs) {a v : Nat} (ha : a < W64)
    (hv : v < W64) :
    MemRel (s.store a v)
      { cs with memory :=
          Pancake.insert (BitVec.ofNat 64 a) (.Word (BitVec.ofNat 64 v)) cs.memory } := by
  intro w hw
  by_cases e : w = BitVec.ofNat 64 a
  · subst e
    rw [toNat_ofNat_of_lt ha, store_eq]
    exact ⟨hv, lookupL_insert_self _ _ _⟩
  · have hne : w.toNat ≠ a := fun h' => e (by rw [← h']; simp)
    rw [store_ne _ _ _ _ hne]
    exact ⟨(h w hw).1, by
      show lookup w (Pancake.insert _ _ cs.memory) = _
      rw [lookupL_insert_ne e]; exact (h w hw).2⟩

/-! ## Expressions -/

/-- An expression evaluates in crepLang to the word of its `PanCatenaWeld` value, or fails to
evaluate, and it fails only when it loads from an undeclared address. -/
theorem eval_simM (nv : Nat) (s : State) (cs : CrepState) (hrel : RelM nv s cs) :
    ∀ e : PExp, MemE nv e →
      (e.eval s < W64 ∧
          Crep.eval cs (embedExp e) = some (.Word (BitVec.ofNat 64 (e.eval s)))) ∨
        (Crep.eval cs (embedExp e) = none ∧ ¬ SafeE cs.memaddrs s e)
  | .const n, h => .inl ⟨h, by simp [embedExp, Crep.eval, PExp.eval]⟩
  | .var x, h =>
    .inl ⟨(hrel.1 x h).1, by simpa [embedExp, Crep.eval, PExp.eval] using (hrel.1 x h).2⟩
  | .load a, h => by
    rcases eval_simM nv s cs hrel a h with ⟨la, ea⟩ | ⟨ea, na⟩
    · by_cases hm : BitVec.ofNat 64 (a.eval s) ∈ cs.memaddrs
      · obtain ⟨lt, lk⟩ := hrel.2 _ hm
        rw [toNat_ofNat_of_lt la] at lt lk
        exact .inl ⟨lt, by
          simp only [embedExp, Crep.eval, ea, Option.bind_eq_bind, Option.bind_some,
            memLoadWord_mem hm, lk, PExp.eval]⟩
      · exact .inr ⟨by
          simp only [embedExp, Crep.eval, ea, Option.bind_eq_bind, Option.bind_some,
            memLoadWord_not_mem hm], fun hs => hm hs.2⟩
    · exact .inr ⟨by simp [embedExp, Crep.eval, ea], fun hs => na hs.1⟩
  | .bin op a b, ⟨hop, ha, hb⟩ => by
    rcases eval_simM nv s cs hrel a ha with ⟨la, ea⟩ | ⟨ea, na⟩
    · rcases eval_simM nv s cs hrel b hb with ⟨lb, eb⟩ | ⟨eb, nb⟩
      · exact .inl ⟨evalBOp_lt op _ _, evalBin_sim cs op a b _ _ hop la lb ea eb⟩
      · -- a shift does not evaluate its second operand
        have h0 : Crep.eval cs (embedExp (.const 0)) = some (.Word (BitVec.ofNat 64 0)) := by
          simp [embedExp, Crep.eval]
        cases op with
        | div | rem => exact hop.elim
        | asr k =>
          exact .inl ⟨evalBOp_lt _ _ _,
            evalBin_sim cs (.asr k) a (.const 0) _ 0 hop la (by decide) ea h0⟩
        | shl k =>
          exact .inl ⟨evalBOp_lt _ _ _,
            evalBin_sim cs (.shl k) a (.const 0) _ 0 hop la (by decide) ea h0⟩
        | lsr k =>
          exact .inl ⟨evalBOp_lt _ _ _,
            evalBin_sim cs (.lsr k) a (.const 0) _ 0 hop la (by decide) ea h0⟩
        | _ =>
          exact .inr ⟨by simp [embedExp, Crep.eval, Crep.evalList, ea, eb], fun hs => nb hs.2⟩
    · exact .inr ⟨by cases op <;> simp [embedExp, Crep.eval, Crep.evalList, wordOp, ea],
        fun hs => na hs.1⟩

/-! ## Forward -/

/-- **Forward simulation, with the reason for `Error`.** A `PanCatenaWeld` run taking `k` loop
iterations is, from every related crepLang state whose clock is at least `k`, either the same
run, leaving the clock `k` lower and the declared addresses unchanged, or `Error`; and `Error`
only when the run is not `SafeRun` for the declared addresses. -/
theorem simM_forward_precise (nv : Nat) : ∀ (f : Nat) (st : PStmt) (s s' : State),
    MemS nv st → evalPan f st s = some s' →
    ∃ k, ∀ cs, RelM nv s cs → k ≤ cs.clock →
      ∃ r cs', Crep.evaluate (embedStmt st) cs = .ok (r, cs') ∧
        ((r = none ∧ RelM nv s' cs' ∧ cs'.clock + k = cs.clock ∧
            cs'.memaddrs = cs.memaddrs) ∨
          (r = some .Error ∧ ¬ SafeRun cs.memaddrs f st s))
  | 0, _, _, _, _, h => by simp [evalPan] at h
  | f + 1, .skip, s, s', _, h => by
    simp only [evalPan, Option.some.injEq] at h
    subst h
    exact ⟨0, fun cs hrel _ => ⟨none, cs, evaluate_skip cs, .inl ⟨rfl, hrel, rfl, rfl⟩⟩⟩
  | f + 1, .assign x e, s, s', ⟨hx, he⟩, h => by
    simp only [evalPan, Option.some.injEq] at h
    subst h
    refine ⟨0, fun cs hrel _ => ?_⟩
    rcases eval_simM nv s cs hrel e he with ⟨lt, ev⟩ | ⟨ev, ns⟩
    · refine ⟨none, _, ?_, .inl ⟨rfl, ⟨rel_setVar hrel.1 x _ lt, hrel.2⟩, rfl, rfl⟩⟩
      simp only [embedStmt, evaluate_assign, ev, (hrel.1 x hx).2]
    · exact ⟨some .Error, cs, by simp only [embedStmt, evaluate_assign, ev],
        .inr ⟨rfl, fun hs => ns (by simpa only [SafeRun] using hs)⟩⟩
  | f + 1, .store a v, s, s', ⟨ha, hv⟩, h => by
    simp only [evalPan, Option.some.injEq] at h
    subst h
    refine ⟨0, fun cs hrel _ => ?_⟩
    rcases eval_simM nv s cs hrel a ha with ⟨la, ea⟩ | ⟨ea, na⟩
    · rcases eval_simM nv s cs hrel v hv with ⟨lv, ev⟩ | ⟨ev, nv'⟩
      · by_cases hm : BitVec.ofNat 64 (a.eval s) ∈ cs.memaddrs
        · have hmr := memRel_store hrel.2 la lv
          refine ⟨none, _, ?eq, .inl ⟨rfl, ⟨?rel, hmr⟩, rfl, rfl⟩⟩
          case rel => exact hrel.1
          case eq => simp only [embedStmt, evaluate_store, ea, ev, memStoreWord_mem _ hm]
        · refine ⟨some .Error, cs, ?_, .inr ⟨rfl, fun hs => ?_⟩⟩
          · simp only [embedStmt, evaluate_store, ea, ev, memStoreWord_not_mem _ hm]
          · simp only [SafeRun] at hs
            exact hm hs.2.2
      · refine ⟨some .Error, cs, ?_, .inr ⟨rfl, fun hs => ?_⟩⟩
        · simp only [embedStmt, evaluate_store, ea, ev]
        · simp only [SafeRun] at hs
          exact nv' hs.2.1
    · refine ⟨some .Error, cs, ?_, .inr ⟨rfl, fun hs => ?_⟩⟩
      · simp only [embedStmt, evaluate_store, ea]
      · simp only [SafeRun] at hs
        exact na hs.1
  | f + 1, .seq a b, s, s', ⟨ha, hb⟩, h => by
    simp only [evalPan] at h
    cases h1 : evalPan f a s with
    | none => simp [h1] at h
    | some s1 =>
      rw [h1] at h
      obtain ⟨k1, ih1⟩ := simM_forward_precise nv f a s s1 ha h1
      obtain ⟨k2, ih2⟩ := simM_forward_precise nv f b s1 s' hb h
      refine ⟨k1 + k2, fun cs hrel hk => ?_⟩
      obtain ⟨r1, cs1, e1, d1⟩ := ih1 cs hrel (by omega)
      rcases d1 with ⟨rfl, rel1, c1, m1⟩ | ⟨rfl, n1⟩
      · obtain ⟨r2, cs2, e2, d2⟩ := ih2 cs1 rel1 (by omega)
        refine ⟨r2, cs2, ?_, ?_⟩
        · simp only [embedStmt, evaluate_seq, e1]
          rw [fixClock_of_le (by omega)]
          exact e2
        · rcases d2 with ⟨rfl, rel2, c2, m2⟩ | ⟨rfl, n2⟩
          · exact .inl ⟨rfl, rel2, by omega, m2.trans m1⟩
          · refine .inr ⟨rfl, fun hs => ?_⟩
            simp only [SafeRun] at hs
            rw [m1] at n2
            exact n2 (hs.2 s1 h1)
      · refine ⟨some .Error, Crep.fixClock cs cs1, ?_, .inr ⟨rfl, fun hs => ?_⟩⟩
        · simp only [embedStmt, evaluate_seq, e1]
        · simp only [SafeRun] at hs
          exact n1 hs.1
  | f + 1, .ite c t e, s, s', ⟨hc, ht, he⟩, h => by
    simp only [evalPan] at h
    by_cases hz : c.eval s ≠ 0
    · rw [ite_t hz] at h
      obtain ⟨k, ih⟩ := simM_forward_precise nv f t s s' ht h
      refine ⟨k, fun cs hrel hk => ?_⟩
      rcases eval_simM nv s cs hrel c hc with ⟨lt, ev⟩ | ⟨ev, nc⟩
      · obtain ⟨r, cs', e1, d⟩ := ih cs hrel hk
        have hne : (BitVec.ofNat 64 (c.eval s) != 0) = true := by
          simpa [bne_iff_ne, ofNat_eq_zero_iff lt] using hz
        refine ⟨r, cs', ?_, ?_⟩
        · simp only [embedStmt, evaluate_if, ev, hne, ↓reduceIte]
          exact e1
        · rcases d with d | ⟨rfl, n⟩
          · exact .inl d
          · refine .inr ⟨rfl, fun hs => ?_⟩
            simp only [SafeRun] at hs
            exact n (hs.2.1 hz)
      · refine ⟨some .Error, cs, ?_, .inr ⟨rfl, fun hs => ?_⟩⟩
        · simp only [embedStmt, evaluate_if, ev]
        · simp only [SafeRun] at hs
          exact nc hs.1
    · rw [ite_f hz] at h
      obtain ⟨k, ih⟩ := simM_forward_precise nv f e s s' he h
      refine ⟨k, fun cs hrel hk => ?_⟩
      rcases eval_simM nv s cs hrel c hc with ⟨lt, ev⟩ | ⟨ev, nc⟩
      · obtain ⟨r, cs', e1, d⟩ := ih cs hrel hk
        have hne : (BitVec.ofNat 64 (c.eval s) != 0) = false := by
          simpa [ofNat_eq_zero_iff lt] using hz
        refine ⟨r, cs', ?_, ?_⟩
        · simp only [embedStmt, evaluate_if, ev, hne, Bool.false_eq_true, ↓reduceIte]
          exact e1
        · rcases d with d | ⟨rfl, n⟩
          · exact .inl d
          · refine .inr ⟨rfl, fun hs => ?_⟩
            simp only [SafeRun] at hs
            exact n (hs.2.2 (by omega))
      · refine ⟨some .Error, cs, ?_, .inr ⟨rfl, fun hs => ?_⟩⟩
        · simp only [embedStmt, evaluate_if, ev]
        · simp only [SafeRun] at hs
          exact nc hs.1
  | f + 1, .while c b, s, s', ⟨hc, hb⟩, h => by
    simp only [evalPan] at h
    by_cases hz : c.eval s ≠ 0
    · rw [ite_t hz] at h
      cases h1 : evalPan f b s with
      | none => simp [h1] at h
      | some s1 =>
        rw [h1] at h
        obtain ⟨k1, ih1⟩ := simM_forward_precise nv f b s s1 hb h1
        obtain ⟨k2, ih2⟩ := simM_forward_precise nv f (.while c b) s1 s' ⟨hc, hb⟩ h
        refine ⟨1 + k1 + k2, fun cs hrel hk => ?_⟩
        rcases eval_simM nv s cs hrel c hc with ⟨lt, ev⟩ | ⟨ev, nc⟩
        · have hd : (Crep.decClock cs).clock = cs.clock - 1 := rfl
          have hdm : (Crep.decClock cs).memaddrs = cs.memaddrs := rfl
          have hne : (BitVec.ofNat 64 (c.eval s) == 0) = false := by
            simpa [ofNat_eq_zero_iff lt] using hz
          have hck : (cs.clock == 0) = false := by simp; omega
          obtain ⟨r1, cs1, e1, d1⟩ := ih1 (Crep.decClock cs) hrel (by omega)
          rcases d1 with ⟨rfl, rel1, c1, m1⟩ | ⟨rfl, n1⟩
          · obtain ⟨r2, cs2, e2, d2⟩ := ih2 cs1 rel1 (by omega)
            simp only [embedStmt] at e2
            refine ⟨r2, cs2, ?_, ?_⟩
            · simp only [embedStmt]
              rw [evaluate_while]
              simp only [ev, hne, hck, Bool.false_eq_true, ↓reduceIte, e1]
              rw [fixClock_of_le (by omega)]
              exact e2
            · rcases d2 with ⟨rfl, rel2, c2, m2⟩ | ⟨rfl, n2⟩
              · exact .inl ⟨rfl, rel2, by omega, m2.trans (m1.trans hdm)⟩
              · refine .inr ⟨rfl, fun hs => ?_⟩
                simp only [SafeRun] at hs
                rw [m1, hdm] at n2
                exact n2 ((hs.2 hz).2 s1 h1)
          · refine ⟨some .Error, Crep.fixClock (Crep.decClock cs) cs1, ?_,
              .inr ⟨rfl, fun hs => ?_⟩⟩
            · simp only [embedStmt]
              rw [evaluate_while]
              simp only [ev, hne, hck, Bool.false_eq_true, ↓reduceIte, e1]
            · simp only [SafeRun] at hs
              exact n1 (hs.2 hz).1
        · refine ⟨some .Error, cs, ?_, .inr ⟨rfl, fun hs => ?_⟩⟩
          · simp only [embedStmt]
            rw [evaluate_while]
            simp only [ev]
          · simp only [SafeRun] at hs
            exact nc hs.1
    · rw [ite_f hz] at h
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨0, fun cs hrel _ => ?_⟩
      rcases eval_simM nv s cs hrel c hc with ⟨lt, ev⟩ | ⟨ev, nc⟩
      · refine ⟨none, cs, ?_, .inl ⟨rfl, hrel, rfl, rfl⟩⟩
        have hne : (BitVec.ofNat 64 (c.eval s) == 0) = true := by
          simpa [ofNat_eq_zero_iff lt] using hz
        simp only [embedStmt]
        rw [evaluate_while]
        simp only [ev, hne, ↓reduceIte]
      · refine ⟨some .Error, cs, ?_, .inr ⟨rfl, fun hs => ?_⟩⟩
        · simp only [embedStmt]
          rw [evaluate_while]
          simp only [ev]
        · simp only [SafeRun] at hs
          exact nc hs.1

/-- **Forward simulation.** A run of the `PanCatenaWeld` fragment is, in crepLang on every
sufficient clock, either the same run or `Error`. -/
theorem simM_forward (nv : Nat) : ∀ (f : Nat) (st : PStmt) (s s' : State),
    MemS nv st → evalPan f st s = some s' →
    ∃ k, ∀ cs, RelM nv s cs → k ≤ cs.clock →
      ∃ r cs', Crep.evaluate (embedStmt st) cs = .ok (r, cs') ∧
        ((r = none ∧ RelM nv s' cs' ∧ cs'.clock + k = cs.clock) ∨ r = some .Error) := by
  intro f st s s' hp h
  obtain ⟨k, ih⟩ := simM_forward_precise nv f st s s' hp h
  refine ⟨k, fun cs hrel hk => ?_⟩
  obtain ⟨r, cs', e, d⟩ := ih cs hrel hk
  refine ⟨r, cs', e, ?_⟩
  rcases d with ⟨hr, rel, c, _⟩ | ⟨hr, _⟩
  · exact .inl ⟨hr, rel, c⟩
  · exact .inr hr

/-- **Forward simulation of a safe run.** A run that loads from and stores to declared addresses
only is a normal crepLang evaluation. -/
theorem simM_forward_safe (nv : Nat) (f : Nat) (st : PStmt) (s s' : State) (hp : MemS nv st)
    (h : evalPan f st s = some s') :
    ∃ k, ∀ cs, RelM nv s cs → SafeRun cs.memaddrs f st s → k ≤ cs.clock →
      ∃ cs', Crep.evaluate (embedStmt st) cs = .ok (none, cs') ∧ RelM nv s' cs' ∧
        cs'.clock + k = cs.clock ∧ cs'.memaddrs = cs.memaddrs := by
  obtain ⟨k, ih⟩ := simM_forward_precise nv f st s s' hp h
  refine ⟨k, fun cs hrel hsafe hk => ?_⟩
  obtain ⟨r, cs', e, d⟩ := ih cs hrel hk
  rcases d with ⟨rfl, rel, c, m⟩ | ⟨_, n⟩
  · exact ⟨cs', e, rel, c, m⟩
  · exact (n hsafe).elim

/-! ## Backward -/

/-- Every crepLang evaluation of an embedded statement from a related state ends normally in a
state related to a `PanCatenaWeld` run, or with `Error` or `TimeOut`. -/
theorem simM_backward_result (nv : Nat) : ∀ (n : Nat) (st : PStmt) (s : State)
    (cs cs' : CrepState) (r : Option CrepResult), cs.clock ≤ n → MemS nv st → RelM nv s cs →
    Crep.evaluate (embedStmt st) cs = .ok (r, cs') →
    (r = none ∧ ∃ s', Runs st s s' ∧ RelM nv s' cs' ∧ cs'.clock ≤ cs.clock) ∨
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
      rcases eval_simM nv s cs hrel e hp.2 with ⟨lt, ev⟩ | ⟨ev, _⟩
      · simp only [embedStmt, evaluate_assign, ev, (hrel.1 x hp.1).2] at h
        cases h
        exact .inl ⟨rfl, _, runs_assign x e s, ⟨rel_setVar hrel.1 x _ lt, hrel.2⟩,
          Nat.le_refl _⟩
      · simp only [embedStmt, evaluate_assign, ev] at h
        cases h
        exact .inr (.inl rfl)
    | store a v =>
      intro s cs cs' r _ hp hrel h
      rcases eval_simM nv s cs hrel a hp.1 with ⟨la, ea⟩ | ⟨ea, _⟩
      · rcases eval_simM nv s cs hrel v hp.2 with ⟨lv, ev⟩ | ⟨ev, _⟩
        · by_cases hm : BitVec.ofNat 64 (a.eval s) ∈ cs.memaddrs
          · simp only [embedStmt, evaluate_store, ea, ev, memStoreWord_mem _ hm] at h
            cases h
            exact .inl ⟨rfl, _, runs_store a v s, ⟨hrel.1, memRel_store hrel.2 la lv⟩,
              Nat.le_refl _⟩
          · simp only [embedStmt, evaluate_store, ea, ev, memStoreWord_not_mem _ hm] at h
            cases h
            exact .inr (.inl rfl)
        · simp only [embedStmt, evaluate_store, ea, ev] at h
          cases h
          exact .inr (.inl rfl)
      · simp only [embedStmt, evaluate_store, ea] at h
        cases h
        exact .inr (.inl rfl)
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
      rcases eval_simM nv s cs hrel c hp.1 with ⟨lt, ev⟩ | ⟨ev, _⟩
      · simp only [embedStmt, evaluate_if, ev] at h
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
      · simp only [embedStmt, evaluate_if, ev] at h
        cases h
        exact .inr (.inl rfl)
    | «while» c b ihb =>
      intro s cs cs' r hn hp hrel h
      simp only [embedStmt] at h
      rw [evaluate_while] at h
      rcases eval_simM nv s cs hrel c hp.1 with ⟨lt, ev⟩ | ⟨ev, _⟩
      · simp only [ev] at h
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
              rcases ihb s (Crep.decClock cs) cs1 r1 (by omega) hp.2 hrel h1 with
                ⟨rfl, s1, run1, rel1, c1⟩ | rfl | rfl
              · simp only at h
                rw [fixClock_of_le c1] at h
                rcases ihn (cs.clock - 1) (by omega) (.while c b) s1 cs1 cs' r (by omega) hp
                    rel1 h with ⟨rfl, s2, run2, rel2, c2⟩ | hr | hr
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
      · simp only [ev] at h
        cases h
        exact .inr (.inl rfl)

/-- **Backward simulation.** A normal crepLang evaluation of an embedded statement from a
related state is a `PanCatenaWeld` run to a related state. -/
theorem simM_backward (nv : Nat) (st : PStmt) (s : State) (cs cs' : CrepState)
    (hp : MemS nv st) (hrel : RelM nv s cs)
    (h : Crep.evaluate (embedStmt st) cs = .ok (none, cs')) :
    ∃ s', Runs st s s' ∧ RelM nv s' cs' := by
  rcases simM_backward_result nv cs.clock st s cs cs' none (Nat.le_refl _) hp hrel h with
    ⟨_, s', run, rel, _⟩ | hr | hr
  · exact ⟨s', run, rel⟩
  · cases hr
  · cases hr

/-! ## From the caller's state

The caller hands over a crepLang state whose first `nv` variables are set and whose declared addresses
hold cells. Nothing else is asked, and the `PanCatenaWeld` state is read off it. -/

/-- **A safe run is the crepLang evaluation from the caller's state**, for every clock from some bound. The clock
is not part of `ofCrep`, so the bound is one for all of them. -/
theorem embedStmt_run (nv f : Nat) (st : PStmt) (cs : CrepState) (s' : State) (hp : MemS nv st)
    (hv : ∀ x, x < nv → (lookup x cs.locals).isSome = true)
    (hm : ∀ w, w ∈ cs.memaddrs → (lookup w cs.memory).isSome = true)
    (h : evalPan f st (ofCrep cs) = some s') (hsafe : SafeRun cs.memaddrs f st (ofCrep cs)) :
    ∃ k, ∀ clock, k ≤ clock → ∃ cs', Crep.evaluate (embedStmt st) { cs with clock := clock } = .ok (none, cs') ∧
      RelM nv s' cs' ∧ cs'.clock + k = clock ∧ cs'.memaddrs = cs.memaddrs := by
  obtain ⟨k, hk⟩ := simM_forward_safe nv f st (ofCrep cs) s' hp h
  exact ⟨k, fun clock hc => hk { cs with clock := clock } (relM_ofCrep (cs := { cs with clock := clock }) hv hm)
    hsafe hc⟩

/-- **A normal crepLang evaluation from the caller's state is a run** from the state read off it. -/
theorem embedStmt_sound (nv : Nat) (st : PStmt) (cs cs' : CrepState) (hp : MemS nv st)
    (hv : ∀ x, x < nv → (lookup x cs.locals).isSome = true)
    (hm : ∀ w, w ∈ cs.memaddrs → (lookup w cs.memory).isSome = true)
    (h : Crep.evaluate (embedStmt st) cs = .ok (none, cs')) :
    ∃ s', Runs st (ofCrep cs) s' ∧ RelM nv s' cs' :=
  simM_backward nv st (ofCrep cs) cs cs' hp (relM_ofCrep hv hm) h

/-! ## Teeth

Each example is a concrete run on which the simulation conclusion fails once the `Error`
alternative or the memory relation is dropped, or the operands of `Store` are exchanged. -/

def memState (locals : List (Nat × WordLab)) (memaddrs : List Word)
    (memory : List (Word × WordLab)) : CrepState :=
  { locals := locals, globals := [], memaddrs := memaddrs, memory := memory, sh_memaddrs := [],
    clock := 0, be := false, base_addr := 0, top_addr := 0, code := [], ffi := 0,
    io_events := [] }

theorem rel_memState (M : List Word) (mem : List (Word × WordLab)) :
    Rel 1 zeroState (memState [(0, .Word 0)] M mem) := by
  intro x hx
  have : x = 0 := by omega
  subst this
  exact ⟨by decide, rfl⟩

def loadStmt : PStmt := .assign 0 (.load (.const 8))

theorem memS_loadStmt : MemS 1 loadStmt := ⟨by decide, (by decide : 8 < W64)⟩

/-- The `Error` alternative of `simM_forward` is needed: with no declared address the states are
related, `PanCatenaWeld` loads cell 8, and crepLang reports `Error`. The run is not `SafeRun`. -/
#tooth tooth_load_undeclared :
    MemS 1 loadStmt ∧ RelM 1 zeroState (memState [(0, .Word 0)] [] []) ∧
    (∃ s', evalPan 1 loadStmt zeroState = some s') ∧
    Crep.evaluate (embedStmt loadStmt) (memState [(0, .Word 0)] [] []) =
      .ok (some .Error, memState [(0, .Word 0)] [] []) ∧
    ¬ SafeRun [] 1 loadStmt zeroState := by
  refine ⟨memS_loadStmt, ⟨rel_memState _ _, fun w hw => by cases hw⟩, ⟨_, rfl⟩, ?_, ?_⟩
  · simp [loadStmt, embedStmt, embedExp, evaluate_assign, Crep.eval, memLoadWord, memState]
  · simp [loadStmt, SafeRun, SafeE]

/-- With cell 8 declared the same load is `SafeRun`, from every state. -/
theorem safeRun_loadStmt (s : State) : SafeRun [8] 1 loadStmt s := by
  simp [loadStmt, SafeRun, SafeE, PExp.eval]

/-- **The premises of `embedStmt_run` are met together by a statement that reads memory.** From any crepLang
state that declares cell 8 alone, with variable 0 set and a word in the cell, the load of
`tooth_load_undeclared` is a normal evaluation on every clock from some bound, and ends related to the
`PanCatenaWeld` state with the cell's word in variable 0. -/
theorem loadStmt_declared_runs (cs : CrepState) (hM : cs.memaddrs = [8])
    (hv : (lookup 0 cs.locals).isSome = true) (hm : (lookup (8 : Word) cs.memory).isSome = true) :
    ∃ k, ∀ clock, k ≤ clock → ∃ cs',
      Crep.evaluate (embedStmt loadStmt) { cs with clock := clock } = .ok (none, cs') ∧
      RelM 1 ((ofCrep cs).setVar 0 ((ofCrep cs).mem 8)) cs' ∧ cs'.clock + k = clock ∧
      cs'.memaddrs = cs.memaddrs := by
  refine embedStmt_run 1 1 loadStmt cs _ memS_loadStmt (fun x hx => ?_) (fun w hw => ?_) rfl ?_
  · have h0 : x = 0 := by omega
    subst h0
    exact hv
  · rw [hM] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    exact hm
  · rw [hM]
    exact safeRun_loadStmt (ofCrep cs)

/-- Without the memory half of `RelM`: the variables are related and cell 8 is declared, but it
holds 5 in crepLang and 0 in `PanCatenaWeld`. Both sides load it normally and the results are not
related. -/
#tooth tooth_memory_unrelated :
    MemS 1 loadStmt ∧ Rel 1 zeroState (memState [(0, .Word 0)] [8] [(8, .Word 5)]) ∧
    ¬ MemRel zeroState (memState [(0, .Word 0)] [8] [(8, .Word 5)]) ∧
    evalPan 1 loadStmt zeroState = some (zeroState.setVar 0 0) ∧
    Crep.evaluate (embedStmt loadStmt) (memState [(0, .Word 0)] [8] [(8, .Word 5)]) =
      .ok (none, memState [(0, .Word 5)] [8] [(8, .Word 5)]) ∧
    ¬ Rel 1 (zeroState.setVar 0 0) (memState [(0, .Word 5)] [8] [(8, .Word 5)]) := by
  refine ⟨memS_loadStmt, rel_memState _ _, fun h => ?_, rfl, ?_, fun h => ?_⟩
  · have := (h 8 (by simp [memState])).2
    simp [memState, lookup, zeroState] at this
  · simp [loadStmt, embedStmt, embedExp, evaluate_assign, Crep.eval, memLoadWord, memState,
      lookup, Pancake.insert]
  · have := (h 0 (by decide)).2
    simp [memState, lookup, State.setVar] at this

def storeStmt : PStmt := .store (.const 8) (.const 5)

/-- Translating `store a v` with the operands exchanged is not a simulation: from related states
with cells 5 and 8 declared, `PanCatenaWeld` writes 5 to cell 8, the exchanged `Store` writes 8 to
cell 5, and the memories are no longer related. The translation `embedStmt` writes cell 8. -/
#tooth tooth_store_swapped :
    MemS 1 storeStmt ∧
    RelM 1 zeroState (memState [(0, .Word 0)] [5, 8] [(5, .Word 0), (8, .Word 0)]) ∧
    evalPan 1 storeStmt zeroState = some (zeroState.store 8 5) ∧
    Crep.evaluate (.Store (.Const 5) (.Const 8))
        (memState [(0, .Word 0)] [5, 8] [(5, .Word 0), (8, .Word 0)]) =
      .ok (none, memState [(0, .Word 0)] [5, 8] [(5, .Word 8), (8, .Word 0)]) ∧
    ¬ RelM 1 (zeroState.store 8 5)
        (memState [(0, .Word 0)] [5, 8] [(5, .Word 8), (8, .Word 0)]) ∧
    Crep.evaluate (embedStmt storeStmt)
        (memState [(0, .Word 0)] [5, 8] [(5, .Word 0), (8, .Word 0)]) =
      .ok (none, memState [(0, .Word 0)] [5, 8] [(5, .Word 0), (8, .Word 5)]) := by
  refine ⟨⟨(by decide : 8 < W64), (by decide : 5 < W64)⟩, ⟨rel_memState _ _, fun w hw => ?_⟩,
    rfl, ?_, fun h => ?_, ?_⟩
  · simp only [memState, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> exact ⟨by decide, by simp [memState, lookup, zeroState]⟩
  · simp [evaluate_store, Crep.eval, memStoreWord, memState, Pancake.insert]
  · have := (h.2 5 (by simp [memState])).2
    simp [memState, lookup, State.store, zeroState] at this
  · simp [storeStmt, embedStmt, embedExp, evaluate_store, Crep.eval, memStoreWord, memState,
      Pancake.insert]

end PanZk.Compile.Sim
