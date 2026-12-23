import PanZk.Zkvm.WordCompile

/-! # `PanZk.Zkvm.WordFuse` — an AND with a constant that needs no committed word

A comparison's value is the mask `sar 63` of its borrow scan, and `mask & 1` is `srl 63` of the same
word: the AND of a linear form with a constant is often a linear form again, with operations the
two-byte tags carry (`ShiftOp.InWprg`). `WordLin.andFuse?` finds it when it does, and the region
compiler (`SemVmRegionsEmit.SemReg.opAnd`) then keeps the form where it would commit a word and a row.

`Dsig.Compiler.SlabMask` searches all operations, `rsm` included. The rules here are the ones regions
hit, decided by comparing shift amounts so that a compiled region stays cheap to reduce. -/

namespace PanZk.Zkvm.WordCompile

set_option autoImplicit false

/-- `op x &&& c` as one operation, by its shift amount. -/
def ShiftOp.andC? (c : BitVec 64) : ShiftOp → Option ShiftOp
  | .sar s => if s = 63 ∧ c = 1#64 then some (.srl 63) else none
  | .srl s => if s.toNat < 64 ∧ (BitVec.allOnes 64 >>> s.toNat) &&& c = BitVec.allOnes 64 >>> s.toNat
      then some (.srl s) else none
  | _ => none

private theorem ones_shr (s i : Nat) :
    (BitVec.allOnes 64 >>> s).getLsbD i = decide (s + i < 64) := by
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]

theorem ShiftOp.andC?_eval {op op' : ShiftOp} {c : BitVec 64} (h : op.andC? c = some op')
    (x : BitVec 64) : op'.eval x = op.eval x &&& c := by
  cases op <;> simp only [ShiftOp.andC?] at h <;> try cases h
  case sar s =>
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      cases h
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have h1 : (1#64 : BitVec 64).getLsbD i = decide (i = 0) := by
        simp [BitVec.getLsbD_one]
      show (x >>> 63).getLsbD i = (x.sshiftRight 63 &&& 1#64).getLsbD i
      rw [BitVec.getLsbD_and, h1, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_sshiftRight]
      by_cases h0 : i = 0
      · subst h0; simp
      · simp only [h0, decide_false, Bool.and_false]
        exact BitVec.getLsbD_of_ge x _ (by omega)
    · cases h
  case srl s =>
    split at h
    · rename_i hc
      obtain ⟨hs, hm⟩ := hc
      cases h
      simp only [ShiftOp.eval, show ¬ s.toNat ≥ 64 by omega, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
      by_cases hin : s.toNat + i < 64
      · have := congrArg (fun v => v.getLsbD i) hm
        simp only [BitVec.getLsbD_and, ones_shr, hin, decide_true, Bool.true_and] at this
        rw [this, Bool.and_true]
      · rw [BitVec.getLsbD_of_ge x _ (by omega), Bool.false_and]
    · cases h

theorem ShiftOp.andC?_inWprg {op op' : ShiftOp} {c : BitVec 64} (h : op.andC? c = some op') :
    op'.InWprg = true := by
  cases op <;> simp only [ShiftOp.andC?] at h <;> first | cases h | (split at h <;> cases h; rfl)

/-! ## Forms -/

/-- Each term's operation replaced by `f` of it, when `f` answers for all of them. -/
def mapOps? (f : ShiftOp → Option ShiftOp) : List (Nat × ShiftOp) → Option (List (Nat × ShiftOp))
  | [] => some []
  | t :: ts =>
    match f t.2, mapOps? f ts with
    | some op, some rest => some ((t.1, op) :: rest)
    | _, _ => none

theorem mapOps?_mem {f : ShiftOp → Option ShiftOp} :
    ∀ {ts ts' : List (Nat × ShiftOp)}, mapOps? f ts = some ts' →
      ∀ t ∈ ts', ∃ u ∈ ts, u.1 = t.1 ∧ f u.2 = some t.2
  | [], ts', h, t, ht => by cases h; cases ht
  | u :: ts, ts', h, t, ht => by
    simp only [mapOps?] at h
    split at h
    · rename_i op rest ho hr
      cases h
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨u, List.mem_cons_self, rfl, ho⟩
      · obtain ⟨v, hv, e⟩ := mapOps?_mem hr t ht
        exact ⟨v, List.mem_cons_of_mem _ hv, e⟩
    · cases h

private theorem eval_cons (c : BitVec 64) (t : Nat × ShiftOp) (ts : List (Nat × ShiftOp))
    (w : Nat → BitVec 64) :
    WordLin.eval ⟨c, t :: ts⟩ w = t.2.eval (w t.1) ^^^ WordLin.eval ⟨c, ts⟩ w := by
  have h := WordLin.eval_xor (WordLin.shift t.1 t.2) ⟨c, ts⟩ w
  rw [WordLin.eval_shift] at h
  rw [← h]
  simp [WordLin.xor, WordLin.shift]

/-- A map `g` of words that distributes over XOR, computed term by term. -/
theorem mapOps?_eval {f : ShiftOp → Option ShiftOp} {g : BitVec 64 → BitVec 64}
    (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y)
    (hf : ∀ op op', f op = some op' → ∀ x, op'.eval x = g (op.eval x)) (c : BitVec 64) :
    ∀ {ts ts' : List (Nat × ShiftOp)}, mapOps? f ts = some ts' →
      ∀ w : Nat → BitVec 64, WordLin.eval ⟨g c, ts'⟩ w = g (WordLin.eval ⟨c, ts⟩ w)
  | [], ts', h, w => by cases h; rfl
  | u :: ts, ts', h, w => by
    simp only [mapOps?] at h
    split at h
    · rename_i op rest ho hr
      cases h
      rw [eval_cons, eval_cons, hg, hf _ _ ho, mapOps?_eval hg hf c hr w]
    · cases h

/-- `l &&& c` as a form, when it needs no word. -/
def WordLin.andC? (l : WordLin) (c : BitVec 64) : Option WordLin :=
  if c = BitVec.allOnes 64 then some l
  else if c = 0#64 then some WordLin.zero
  else (mapOps? (ShiftOp.andC? c) l.terms).map fun ts => ⟨l.constWord &&& c, ts⟩

theorem WordLin.andC?_eval {l l' : WordLin} {c : BitVec 64} (h : l.andC? c = some l')
    (w : Nat → BitVec 64) : l'.eval w = l.eval w &&& c := by
  unfold WordLin.andC? at h
  split at h
  · rename_i hc; cases h; subst hc; exact BitVec.and_allOnes.symm
  · split at h
    · rename_i hc; cases h; subst hc; simp
    · obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.mp h
      refine mapOps?_eval (g := (· &&& c)) (fun x y => ?_) (fun _ _ ho x => ShiftOp.andC?_eval ho x) _ hts w
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
      cases x.getLsbD i <;> cases y.getLsbD i <;> cases c.getLsbD i <;> rfl

/-- `a &&& b` as a form, when one side is a constant and the result needs no word. -/
def WordLin.andFuse? (a b : WordLin) : Option WordLin :=
  if b.terms = [] then a.andC? b.constWord
  else if a.terms = [] then b.andC? a.constWord
  else none

private theorem eval_const_of {l : WordLin} (h : l.terms = []) (w : Nat → BitVec 64) :
    l.eval w = l.constWord := by
  obtain ⟨c, ts⟩ := l; cases h; rfl

theorem WordLin.andFuse?_eval {a b l : WordLin} (h : a.andFuse? b = some l) (w : Nat → BitVec 64) :
    l.eval w = a.eval w &&& b.eval w := by
  unfold WordLin.andFuse? at h
  split at h
  · rename_i hb; rw [WordLin.andC?_eval h, eval_const_of hb]
  · split at h
    · rename_i ha; rw [WordLin.andC?_eval h, eval_const_of ha, BitVec.and_comm]
    · cases h

/-- A fused form reads only words its arguments read. -/
theorem WordLin.andFuse?_mem {a b l : WordLin} (h : a.andFuse? b = some l) :
    ∀ t ∈ l.terms, ∃ u ∈ a.terms ++ b.terms, u.1 = t.1 := by
  have go : ∀ {x l : WordLin} {c : BitVec 64}, x.andC? c = some l → ∀ t ∈ l.terms, ∃ u ∈ x.terms, u.1 = t.1 := by
    intro x l c h t ht
    unfold WordLin.andC? at h
    split at h
    · cases h; exact ⟨t, ht, rfl⟩
    · split at h
      · cases h; cases ht
      · obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨u, hu, e, _⟩ := mapOps?_mem hts t ht
        exact ⟨u, hu, e⟩
  intro t ht
  unfold WordLin.andFuse? at h
  split at h
  · obtain ⟨u, hu, e⟩ := go h t ht; exact ⟨u, List.mem_append_left _ hu, e⟩
  · split at h
    · obtain ⟨u, hu, e⟩ := go h t ht; exact ⟨u, List.mem_append_right _ hu, e⟩
    · cases h

/-- Fusing keeps a form's words below `n` and its operations in the two-byte tags. -/
theorem WordLin.bounded_andFuse? {n : Nat} {a b l : WordLin} (h : a.andFuse? b = some l)
    (ha : a.Bounded n) (hb : b.Bounded n) : l.Bounded n := by
  have go : ∀ {x l : WordLin} {c : BitVec 64}, x.andC? c = some l → x.Bounded n → l.Bounded n := by
    intro x l c h hx
    unfold WordLin.andC? at h
    split at h
    · cases h; exact hx
    · split at h
      · cases h; exact WordLin.bounded_zero n
      · obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.mp h
        intro t ht
        obtain ⟨u, hu, e, ho⟩ := mapOps?_mem hts t ht
        exact ⟨e ▸ (hx u hu).1, ShiftOp.andC?_inWprg ho⟩
  unfold WordLin.andFuse? at h
  split at h
  · exact go h ha
  · split at h
    · exact go h hb
    · cases h

#assert_std_axioms PanZk.Zkvm.WordCompile.WordLin.andFuse?_eval

end PanZk.Zkvm.WordCompile
