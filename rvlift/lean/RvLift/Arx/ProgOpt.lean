import RvLift.Arx.Ops

/-!
# A smaller program with the same values, checked

`simOk nin nin' ops ops' μ` decides that the program `ops'` holds the values of `ops`: `μ` names, for a
register of `ops`, the register of `ops'` with its value, or nothing (`sim_vals`). It asks one thing of
each op of `ops` that `μ` names a register for: that register is the same op on the renamed operands, or
the op is an identity and the register is its operand's. So the optimizer that wrote `ops'` and `μ`
(`RvLift.Arx.PlanOpt.shrink`) is not trusted: an op it dropped has no register, two equal ops share one.

`widthsOk` decides upper bounds of the registers' widths (`widths_vals`), and `packTs` lays registers of
known widths side by side in one word with shifts, which cost no committed word. `fieldsVal_inj`: the word
determines every field, so one pinned word pins them all.
-/

namespace RvLift.Arx

open RvLift.Isa
open Dsig.Compiler.Arx (Op Sh Prog evalOp evalOps linVal OpsWF evalOps_length evalOps_prefix getD_append_lt)

set_option autoImplicit false

/-! ## The same values -/

/-- An op on the registers `μ` names for its operands; `none` when it names none for one of them. -/
def renOp (μ : Nat → Option Nat) : AOp → Option AOp
  | .add i j => (μ i).bind fun a => (μ j).map fun b => .add a b
  | .addc i c => (μ i).map (.addc · c)
  | .lin c ts => (ts.mapM fun t => (μ t.1).map (·, t.2)).map (.lin c)
  | .andx i j k => (μ i).bind fun a => (μ j).bind fun b => (μ k).map fun d => .andx a b d
  | .mul i j => (μ i).bind fun a => (μ j).map fun b => .mul a b
  | .mulhi i j => (μ i).bind fun a => (μ j).map fun b => .mulhi a b
  | .copy i => (μ i).map .copy
  | .sub i j => (μ i).bind fun a => (μ j).map fun b => .sub a b
  | .ltu i j => (μ i).bind fun a => (μ j).map fun b => .ltu a b
  | .andc i c => (μ i).map (.andc · c)
  | .sar i k => (μ i).map (.sar · k)

theorem linVal_ren {μ : Nat → Option Nat} {V V' : List Word} {r : Nat}
    (h : ∀ i j, i < r → μ i = some j → V.getD i 0 = V'.getD j 0) :
    ∀ (ts ts' : List (Nat × Sh)) (c : Word), (∀ t ∈ ts, t.1 < r) →
      ts.mapM (fun t => (μ t.1).map (·, t.2)) = some ts' → linVal V c ts = linVal V' c ts'
  | [], ts', c, _, hm => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm; subst hm; rfl
  | t :: ts, ts', c, hw, hm => by
    rw [List.mapM_cons] at hm
    obtain ⟨a, ha, hm⟩ := Option.bind_eq_some_iff.1 hm
    obtain ⟨as, has, hm⟩ := Option.bind_eq_some_iff.1 hm
    simp only [Option.pure_def, Option.some.injEq] at hm; subst hm
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 ha
    have hv := h t.1 j (hw t (List.mem_cons_self ..)) hj
    show linVal V (c ^^^ t.2.eval (V.getD t.1 0)) ts = linVal V' (c ^^^ t.2.eval (V'.getD j 0)) as
    rw [hv]
    exact linVal_ren h ts as _ (fun x hx => hw x (List.mem_cons_of_mem _ hx)) has

theorem renOp_eval {μ : Nat → Option Nat} {V V' : List Word} {r : Nat}
    (h : ∀ i j, i < r → μ i = some j → V.getD i 0 = V'.getD j 0) {op op' : AOp} (hw : op.WF r)
    (hr : renOp μ op = some op') : evalOp V op = evalOp V' op' := by
  cases op with
  | lin c ts =>
    obtain ⟨ts', hm, rfl⟩ := Option.map_eq_some_iff.1 hr
    exact linVal_ren h ts ts' c (fun t ht => (hw t ht).1) hm
  | addc i c | copy i | andc i c =>
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hr
    simp only [evalOp, h i a hw ha]
  | sar i k =>
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hr
    simp only [evalOp, h i a hw.1 ha]
  | andx i j k =>
    obtain ⟨a, ha, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨b, hb, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hr
    simp only [evalOp, h i a hw.1 ha, h j b hw.2.1 hb, h k d hw.2.2 hd]
  | add i j | mul i j | mulhi i j | sub i j | ltu i j =>
    obtain ⟨a, ha, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hr
    simp only [evalOp, h i a hw.1 ha, h j b hw.2 hb]

/-- Register `r` of a program with `nin` inputs is the op `op`, which reads only registers before it. -/
def isOp (nin : Nat) (ops : Array AOp) (r : Nat) (op : AOp) : Bool :=
  decide (nin ≤ r) && decide (ops[r - nin]? = some op) && decide (op.WF r)

theorem isOp_val {nin : Nat} {ops : Array AOp} {r : Nat} {op : AOp} (h : isOp nin ops r op = true) {inp : List Word}
    (hl : inp.length = nin) :
    (evalOps inp ops.toList).getD r 0 = evalOp (evalOps inp ops.toList) op := by
  let b : B := { nin, ops }
  have hb : b.holds r op = true := h
  exact (B.holds_get (b := b) (inp := inp) hl hb).2

/-- The register `μ` names for op `op`, register `r` of the old program, holds its value. -/
def simOp (nin' : Nat) (ops' : Array AOp) (μ : Nat → Option Nat) (r : Nat) (op : AOp) : Bool :=
  match μ r with
  | none => true
  | some r' =>
    ((renOp μ op).any fun op' => isOp nin' ops' r' op') ||
      match op with
      | .lin c [(i, .id)] => c == 0 && μ i == some r'
      | _ => false

def simOps (nin' : Nat) (ops' : Array AOp) (μ : Nat → Option Nat) : Nat → List AOp → Bool
  | _, [] => true
  | r, op :: ops => simOp nin' ops' μ r op && simOps nin' ops' μ (r + 1) ops

theorem simOps_get {nin' : Nat} {ops' : Array AOp} {μ : Nat → Option Nat} :
    ∀ (ops : List AOp) (r : Nat), simOps nin' ops' μ r ops = true →
      ∀ k (hk : k < ops.length), simOp nin' ops' μ (r + k) ops[k] = true
  | [], _, _, k, hk => by cases hk
  | op :: ops, r, h, k, hk => by
    simp only [simOps, Bool.and_eq_true] at h
    cases k with
    | zero => exact h.1
    | succ k =>
      have := simOps_get ops (r + 1) h.2 k (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

theorem opsWF_get : ∀ (ops : List AOp) (n : Nat), OpsWF n ops → ∀ k (hk : k < ops.length), ops[k].WF (n + k)
  | [], _, _, k, hk => by cases hk
  | op :: ops, n, h, k, hk => by
    cases k with
    | zero => exact h.1
    | succ k =>
      have := opsWF_get ops (n + 1) h.2 k (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

/-- **The new program holds the old one's values**, at the registers `μ` names, on inputs that agree
where `μ` names one. -/
theorem sim_vals {nin nin' : Nat} {ops : List AOp} {ops' : Array AOp} {μ : Nat → Option Nat} (hw : OpsWF nin ops)
    (hs : simOps nin' ops' μ nin ops = true) {inp inp' : List Word} (hl : inp.length = nin) (hl' : inp'.length = nin')
    (hin : ∀ i j, i < nin → μ i = some j → j < nin' ∧ inp.getD i 0 = inp'.getD j 0) :
    ∀ r r', r < nin + ops.length → μ r = some r' →
      (evalOps inp ops).getD r 0 = (evalOps inp' ops'.toList).getD r' 0 := by
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
    intro r' hr hμ
    by_cases h : r < nin
    · obtain ⟨hj, he⟩ := hin r r' h hμ
      obtain ⟨t, ht, -⟩ := evalOps_prefix ops inp
      obtain ⟨t', ht', -⟩ := evalOps_prefix ops'.toList inp'
      rw [ht, ht', getD_append_lt (by omega), getD_append_lt (by omega), he]
    · obtain ⟨k, rfl⟩ : ∃ k, r = nin + k := ⟨r - nin, by omega⟩
      have hk : k < ops.length := by omega
      have hwf := opsWF_get ops nin hw k hk
      have hv : (evalOps inp ops).getD (nin + k) 0 = evalOp (evalOps inp ops) ops[k] :=
        isOp_val (nin := nin) (ops := ops.toArray) (by simp [isOp, hk, hwf]) hl
      have hop := simOps_get ops nin hs k hk
      have ih' : ∀ i j, i < nin + k → μ i = some j →
          (evalOps inp ops).getD i 0 = (evalOps inp' ops'.toList).getD j 0 :=
        fun i j hi hj => ih i hi j (by omega) hj
      simp only [simOp, hμ, Bool.or_eq_true] at hop
      rw [hv]
      rcases hop with hop | hop
      · obtain ⟨op', hren, hat⟩ := (Option.any_eq_true ..).1 hop
        rw [renOp_eval ih' hwf hren, isOp_val hat hl']
      · split at hop
        · rename_i c i heq
          simp only [Bool.and_eq_true, beq_iff_eq] at hop
          obtain ⟨rfl, hi⟩ := hop
          rw [heq] at hwf ⊢
          have := ih' i r' (hwf _ (List.mem_singleton_self _)).1 hi
          simp only [evalOp, linVal, List.foldl_cons, List.foldl_nil, Sh.eval, this]
          exact BitVec.zero_xor
        · cases hop

/-! ## Widths -/

/-- The register's value is below `2 ^ n`: every bit from `n` on is zero. -/
def Below (x : Word) (n : Nat) : Prop := ∀ i, n ≤ i → x.getLsbD i = false

theorem below64 (x : Word) : Below x 64 := fun i hi => BitVec.getLsbD_of_ge x i hi

theorem Below.mono {x : Word} {n m : Nat} (h : Below x n) (hm : n ≤ m) : Below x m := fun i hi => h i (by omega)

/-- The width of a shifted register, from the register's. -/
def shWidth : Sh → Nat → Nat
  | .id, n => n
  | .shl k, n => n + k
  | .shr k, n => n - k
  | .rotr _, _ => 64

theorem shWidth_below {s : Sh} {x : Word} {n : Nat} (h : Below x n) : Below (s.eval x) (shWidth s n) := by
  intro i hi
  cases s with
  | id => exact h i hi
  | shl k =>
    simp only [shWidth] at hi
    simp only [Sh.eval, BitVec.getLsbD_shiftLeft, h (i - k) (by omega), Bool.and_false]
  | shr k =>
    simp only [shWidth] at hi
    simp only [Sh.eval, BitVec.getLsbD_ushiftRight]; exact h (k + i) (by omega)
  | rotr k => exact below64 _ i hi

/-- `n` bounds the width of op `op`'s value, the registers before it having the widths `wd`. -/
def widthOp (wd : Nat → Nat) (n : Nat) : AOp → Bool
  | .ltu .. => decide (1 ≤ n)
  | .lin c ts => decide (64 ≤ n) || (decide (c.toNat < 2 ^ n) && ts.all fun t => decide (shWidth t.2 (wd t.1) ≤ n))
  | .andc i c => decide (64 ≤ n) || decide (c.toNat < 2 ^ n) || decide (wd i ≤ n)
  | _ => decide (64 ≤ n)

theorem below_of_lt {c : Word} {n : Nat} (h : c.toNat < 2 ^ n) : Below c n := fun i hi => by
  rw [BitVec.getLsbD, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi))]

theorem linVal_below {V : List Word} {wd : Nat → Nat} {n r : Nat} (h : ∀ i < r, Below (V.getD i 0) (wd i)) :
    ∀ (ts : List (Nat × Sh)) (c : Word), Below c n → (∀ t ∈ ts, t.1 < r ∧ shWidth t.2 (wd t.1) ≤ n) →
      Below (linVal V c ts) n
  | [], _, hc, _ => hc
  | t :: ts, c, hc, ht => by
    refine linVal_below h ts _ (fun i hi => ?_) fun x hx => ht x (List.mem_cons_of_mem _ hx)
    obtain ⟨h1, h2⟩ := ht t (List.mem_cons_self ..)
    rw [BitVec.getLsbD_xor, hc i hi, shWidth_below (h _ h1) i (by omega)]; rfl

theorem widthOp_below {V : List Word} {wd : Nat → Nat} {n r : Nat} (h : ∀ i < r, Below (V.getD i 0) (wd i))
    {op : AOp} (hw : op.WF r) (hn : widthOp wd n op = true) : Below (evalOp V op) n := by
  cases op with
  | ltu i j =>
    have hn : 1 ≤ n := of_decide_eq_true hn
    refine Below.mono (n := 1) (fun k hk => ?_) hn
    simp only [evalOp, Dsig.Compiler.Arx.ltWord]
    split
    · exact below_of_lt (n := 1) (by decide) k hk
    · exact below_of_lt (n := 1) (by decide) k hk
  | lin c ts =>
    simp only [widthOp, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hn
    rcases hn with hn | ⟨hc, ht⟩
    · exact (below64 _).mono hn
    · exact linVal_below h ts c (below_of_lt hc) fun t hm => ⟨(hw t hm).1, ht t hm⟩
  | andc i c =>
    simp only [widthOp, Bool.or_eq_true, decide_eq_true_eq] at hn
    rcases hn with (hn | hn) | hn
    · exact (below64 _).mono hn
    · intro k hk; simp only [evalOp, BitVec.getLsbD_and, below_of_lt hn k hk, Bool.and_false]
    · intro k hk; simp only [evalOp, BitVec.getLsbD_and, h i hw k (by omega), Bool.false_and]
  | _ => exact (below64 _).mono (of_decide_eq_true hn)

/-- `wd` bounds the width of every register it does not give `64` or more: the op there is checked. -/
def widthsOk (nin : Nat) (wd : Nat → Nat) : Nat → List AOp → Bool
  | _, [] => true
  | r, op :: ops => widthOp wd (wd r) op && widthsOk nin wd (r + 1) ops

theorem widthsOk_get {nin : Nat} {wd : Nat → Nat} : ∀ (ops : List AOp) (r : Nat), widthsOk nin wd r ops = true →
    ∀ k (hk : k < ops.length), widthOp wd (wd (r + k)) ops[k] = true
  | [], _, _, k, hk => by cases hk
  | op :: ops, r, h, k, hk => by
    simp only [widthsOk, Bool.and_eq_true] at h
    cases k with
    | zero => exact h.1
    | succ k =>
      have := widthsOk_get ops (r + 1) h.2 k (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

theorem widths_vals {nin : Nat} {ops : List AOp} {wd : Nat → Nat} (hw : OpsWF nin ops)
    (hin : ∀ i < nin, 64 ≤ wd i) (h : widthsOk nin wd nin ops = true) {inp : List Word} (hl : inp.length = nin) :
    ∀ r, r < nin + ops.length → Below ((evalOps inp ops).getD r 0) (wd r) := by
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
    intro hr
    by_cases h' : r < nin
    · exact (below64 _).mono (hin r h')
    · obtain ⟨k, rfl⟩ : ∃ k, r = nin + k := ⟨r - nin, by omega⟩
      have hk : k < ops.length := by omega
      have hwf := opsWF_get ops nin hw k hk
      rw [show (evalOps inp ops).getD (nin + k) 0 = evalOp (evalOps inp ops) ops[k] from
        isOp_val (nin := nin) (ops := ops.toArray) (by simp [isOp, hk, hwf]) hl]
      exact widthOp_below (fun i hi => ih i hi (by omega)) hwf (widthsOk_get ops nin h k hk)

/-! ## Fields side by side in one word -/

/-- The terms that put registers of the given widths side by side from bit `off`. -/
def packTs : Nat → List (Nat × Nat) → List (Nat × Sh)
  | _, [] => []
  | off, (r, n) :: fs => (r, .shl off) :: packTs (off + n) fs

/-- Values of the given widths side by side from bit `off`. -/
def fieldsVal : Nat → List (Word × Nat) → Word
  | _, [] => 0
  | off, (x, n) :: fs => (x <<< off) ^^^ fieldsVal (off + n) fs

theorem linVal_packTs (V : List Word) : ∀ (fs : List (Nat × Nat)) (off : Nat) (c : Word),
    linVal V c (packTs off fs) = c ^^^ fieldsVal off (fs.map fun f => (V.getD f.1 0, f.2))
  | [], _, c => (BitVec.xor_zero).symm
  | f :: fs, off, c => by
    show linVal V (c ^^^ (V.getD f.1 0) <<< off) (packTs (off + f.2) fs) = _
    rw [linVal_packTs V fs]
    simp only [List.map_cons, fieldsVal, BitVec.xor_assoc]

theorem fieldsVal_low : ∀ (fs : List (Word × Nat)) (off i : Nat), i < off → (fieldsVal off fs).getLsbD i = false
  | [], _, _, _ => by simp [fieldsVal]
  | (x, n) :: fs, off, i, hi => by
    simp only [fieldsVal, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.not_true, Bool.and_false,
      Bool.false_and, fieldsVal_low fs (off + n) i (by omega), Bool.xor_false]

/-- **One word pins its fields**: two lists of values of the same widths, each value within its width and
all of them within 64 bits, that give the same word are equal. -/
theorem fieldsVal_inj : ∀ (fs gs : List (Word × Nat)) (off : Nat), fs.map (·.2) = gs.map (·.2) →
    (∀ f ∈ fs, Below f.1 f.2) → (∀ g ∈ gs, Below g.1 g.2) → off + (fs.map (·.2)).sum ≤ 64 →
    fieldsVal off fs = fieldsVal off gs → fs = gs
  | [], [], _, _, _, _, _, _ => rfl
  | [], _ :: _, _, h, _, _, _, _ => by cases h
  | _ :: _, [], _, h, _, _, _, _ => by cases h
  | (x, n) :: fs, (y, m) :: gs, off, h, hf, hg, hs, he => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, ht⟩ := h
    simp only [List.map_cons, List.sum_cons] at hs
    have bx : Below x n := hf _ (List.mem_cons_self ..)
    have bw : Below y n := hg _ (List.mem_cons_self ..)
    have hxy : x = y := by
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      by_cases hi : i < n
      · have := congrArg (fun v : Word => v.getLsbD (off + i)) he
        simp only [fieldsVal, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, fieldsVal_low _ (off + n) (off + i) (by omega),
          Bool.xor_false, show off + i < 64 by omega, show ¬ off + i < off by omega, decide_true, decide_false,
          Bool.not_false, Bool.true_and, Nat.add_sub_cancel_left] at this
        exact this
      · rw [bx i (by omega), bw i (by omega)]
    subst hxy
    have he' : fieldsVal (off + n) fs = fieldsVal (off + n) gs := by
      simpa only [fieldsVal, BitVec.xor_right_inj] using he
    rw [fieldsVal_inj fs gs (off + n) ht (fun f hm => hf f (List.mem_cons_of_mem _ hm))
      (fun g hm => hg g (List.mem_cons_of_mem _ hm)) (by omega) he']

/-- The word that holds `1` in every field. -/
def packOnes (fs : List (Nat × Nat)) : Word := fieldsVal 0 (fs.map fun f => (1, f.2))

/-- **One pinned word pins every condition it packs.** -/
theorem pack_ones {V : List Word} {fs : List (Nat × Nat)} (hb : ∀ f ∈ fs, Below (V.getD f.1 0) f.2)
    (h1 : ∀ f ∈ fs, 1 ≤ f.2) (hs : (fs.map (·.2)).sum ≤ 64) (h : linVal V 0 (packTs 0 fs) = packOnes fs) :
    ∀ f ∈ fs, V.getD f.1 0 = 1 := by
  rw [linVal_packTs, show ∀ x : Word, (0 : Word) ^^^ x = x from fun _ => BitVec.zero_xor] at h
  have hw : ∀ (g : Nat × Nat → Word), (fs.map fun f => (g f, f.2)).map (·.2) = fs.map (·.2) := by
    intro g; rw [List.map_map]; rfl
  have := fieldsVal_inj _ _ 0 ((hw _).trans (hw fun _ => 1).symm)
    (fun f hf => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hf; exact hb x hx)
    (fun f hf => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hf
      exact (below_of_lt (c := 1) (n := 1) (by decide)).mono (h1 x hx))
    (by rw [hw]; omega) h
  intro f hf
  have := List.map_inj_left.1 this f hf
  exact (Prod.mk.inj this).1

#assert_std_axioms sim_vals widths_vals pack_ones

end RvLift.Arx
