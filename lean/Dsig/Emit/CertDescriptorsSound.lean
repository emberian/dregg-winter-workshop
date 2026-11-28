import Dsig.Emit.CertDescriptors

/-! # Soundness of the `nfa_absence` descriptor generator

`compileNfaAbsenceDescriptor_sound`: every assignment satisfying
`compileNfaAbsenceDescriptor A logRows` certifies that its committed word `nfaWord σ logRows w`
(the one-hot letters of rows `0 .. 2^logRows - 1`, padding letter `σ` dropped) is not in `L(A)`.

The proof extracts row facts from `Sat` (booleanity, `onehot`, `close_r`, `init`, `final`, and the
`nfa_run` bus chaining `cur (r + 1) = nxt r` through injective 30-bit limbs), then runs the
upper-closed subset argument of `Dsig.Automata.nfaUpperSubset_implies_absent` on the padded trace
(`trace_absent`). `sat_letter_spec` shows the decoding is the unique set one-hot bit.
`tooth_nfa_missing_close_forges_absence` shows the `close_*` gates are load-bearing.
-/

namespace Dsig.Emit.Certs.Sound
open Dsig.Piop Dsig.Ir Dsig.Automata Dsig.Emit.Certs
set_option autoImplicit false

/-! ### The descriptor's pieces, restated (each identity is `rfl`) -/

def nfaFirstVals (T : Nat) : List Nat := 1 :: (List.range (T - 1)).map fun _ => 0
def nfaLastVals (T : Nat) : List Nat := (List.range (T - 1)).map (fun _ => 0) ++ [1]

def nfaStepTable (σ n logRows : Nat) : EmitTable :=
  { name := "step"
    logRows := logRows
    columns :=
      [.preprocessedIndex "i", .preprocessedValues "is_first" (nfaFirstVals (1 <<< logRows)),
       .preprocessedValues "is_last" (nfaLastVals (1 <<< logRows))] ++
      (List.range (σ + 1)).map (fun x => .committed (selCol x)) ++
      (List.finRange n).map (fun q => .committed (curCol q.val)) ++
      (List.finRange n).map (fun q => .committed (nxtCol q.val)) }

def nfaBndTable (n logRows : Nat) : EmitTable :=
  { name := "bnd"
    logRows := 1
    columns :=
      [.preprocessedValues "pos" [0, 1 <<< logRows], .preprocessedValues "push" [1, 0],
       .preprocessedValues "pop" [0, 1]] ++
      (List.range (limbCount n)).map (fun k => .committed s!"limb{k}") }

theorem find_step {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) :
    (compileNfaAbsenceDescriptor A logRows).tables.find? (fun t => t.name == "step") =
      some (nfaStepTable σ n logRows) := rfl
theorem find_bnd {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) :
    (compileNfaAbsenceDescriptor A logRows).tables.find? (fun t => t.name == "bnd") =
      some (nfaBndTable n logRows) := rfl

def initGates {σ n : Nat} (A : Nfa (Fin σ) n) : List EmitPolyGate :=
  let inits := ((List.finRange n).filter A.init).map Fin.val
  if inits.isEmpty then [] else
      [{ name := "init", table := "step",
         expr := .mul [.col "is_first", sumE (inits.map fun q => .sub (.const 1) (.col (curCol q)))] }]
def finalGates {σ n : Nat} (A : Nfa (Fin σ) n) : List EmitPolyGate :=
  let accs := ((List.finRange n).filter A.accept).map Fin.val
  if accs.isEmpty then [] else
      [{ name := "final", table := "step",
         expr := .mul [.col "is_last", sumE (accs.map fun q => .col (nxtCol q))] }]
def onehotGate (σ : Nat) : EmitPolyGate :=
  { name := "onehot", table := "step",
    expr := .sub (sumE ((List.range (σ + 1)).map fun x => .col (selCol x))) (.const 1) }
def boolGates (σ n : Nat) : List EmitPolyGate :=
    (List.range (σ + 1)).map (fun x => mkBoolGate s!"bool_s{x}" "step" (selCol x)) ++
    (List.finRange n).map (fun q => mkBoolGate s!"bool_c{q.val}" "step" (curCol q.val)) ++
    (List.finRange n).map (fun q => mkBoolGate s!"bool_n{q.val}" "step" (nxtCol q.val))
def closeGates {σ n : Nat} (A : Nfa (Fin σ) n) : List EmitPolyGate :=
  ((List.finRange n).filter fun r => !(List.range (σ + 1)).all fun x => (preds A r x).isEmpty).map
    (closeGate A)

theorem polyGates_eq {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) :
    (compileNfaAbsenceDescriptor A logRows).polyGates =
      boolGates σ n ++ [onehotGate σ] ++ initGates A ++ closeGates A ++ finalGates A := rfl

def pushStep (n : Nat) : EmitLinMemTerm :=
  { op := "push", table := "step", multiplicity := .const 1, tuple := .add [.col "i", .const 1] :: packed nxtCol n }
def popStep (n : Nat) : EmitLinMemTerm :=
  { op := "pop", table := "step", multiplicity := .const 1, tuple := .col "i" :: packed curCol n }
def pushBnd (n : Nat) : EmitLinMemTerm :=
  { op := "push", table := "bnd", multiplicity := .col "push",
    tuple := .col "pos" :: (List.range (limbCount n)).map fun k => .col s!"limb{k}" }
def popBnd (n : Nat) : EmitLinMemTerm :=
  { op := "pop", table := "bnd", multiplicity := .col "pop",
    tuple := .col "pos" :: (List.range (limbCount n)).map fun k => .col s!"limb{k}" }
def nfaBus (n : Nat) : EmitLinMemBus := { name := "nfa_run", terms := [pushStep n, popStep n, pushBnd n, popBnd n] }

theorem buses_eq {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) :
    (compileNfaAbsenceDescriptor A logRows).linmemBuses = [nfaBus n] := rfl

theorem collect_pushBnd {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) (pub w : TableAssignment) :
    linmemTermCollect (compileNfaAbsenceDescriptor A logRows) pub w (pushBnd n) =
      some [evalEmitTuple (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w (nfaBndTable n logRows) 0) (pushBnd n).tuple] := rfl
theorem collect_popBnd {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) (pub w : TableAssignment) :
    linmemTermCollect (compileNfaAbsenceDescriptor A logRows) pub w (popBnd n) =
      some [evalEmitTuple (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w (nfaBndTable n logRows) 1) (popBnd n).tuple] := rfl
theorem pos0 {d : CanonicalDescriptor} (n logRows : Nat) (pub w : TableAssignment) :
    evalEmitColAt (d := d) pub w (nfaBndTable n logRows) 0 "pos" = Fp61.ofNat 0 := rfl
theorem env_i {d : CanonicalDescriptor} (σ n logRows : Nat) (pub w : TableAssignment) (r : Nat) :
    evalEmitColAt (d := d) pub w (nfaStepTable σ n logRows) r "i" = Fp61.ofNat r := rfl
theorem env_first {d : CanonicalDescriptor} (σ n logRows : Nat) (pub w : TableAssignment) (r : Nat) :
    evalEmitColAt (d := d) pub w (nfaStepTable σ n logRows) r "is_first" = Fp61.ofNat ((nfaFirstVals (1 <<< logRows))[r]?.getD 0) := rfl
theorem env_last {d : CanonicalDescriptor} (σ n logRows : Nat) (pub w : TableAssignment) (r : Nat) :
    evalEmitColAt (d := d) pub w (nfaStepTable σ n logRows) r "is_last" = Fp61.ofNat ((nfaLastVals (1 <<< logRows))[r]?.getD 0) := rfl


/-! ### Column lookup -/

private theorem find_committed {s : String} : ∀ {l : List EmitColumn},
    (∀ c ∈ l, c.name = s → c = .committed s) → EmitColumn.committed s ∈ l →
    l.find? (fun c => c.name == s) = some (.committed s)
  | [], _, hex => absurd hex List.not_mem_nil
  | c :: l, hall, hex => by
    by_cases hc : c.name = s
    · rw [List.find?_cons, show (c.name == s) = true from beq_iff_eq.mpr hc,
        hall c List.mem_cons_self hc]
    · rw [List.find?_cons, show (c.name == s) = false from beq_eq_false_iff_ne.mpr hc]
      refine find_committed (fun c' hc' => hall c' (List.mem_cons_of_mem _ hc')) ?_
      rcases List.mem_cons.mp hex with h | h
      · exact absurd (by rw [← h]; rfl) hc
      · exact h

theorem head_selCol (x : Nat) : (selCol x).toList.head? = some 's' := by
  change ("s" ++ toString x).toList.head? = some 's'
  rw [String.toList_append]; rfl
theorem head_curCol (x : Nat) : (curCol x).toList.head? = some 'c' := by
  change ("c" ++ toString x).toList.head? = some 'c'
  rw [String.toList_append]; rfl
theorem head_nxtCol (x : Nat) : (nxtCol x).toList.head? = some 'n' := by
  change ("n" ++ toString x).toList.head? = some 'n'
  rw [String.toList_append]; rfl

private theorem ne_of_head {s t : String} {a b : Char} (hs : s.toList.head? = some a)
    (ht : t.toList.head? = some b) (hab : a ≠ b) : t ≠ s := by
  intro h; rw [h, hs] at ht; exact hab (Option.some.inj ht)

theorem step_find {σ n logRows : Nat} {s : String} (hs : ∃ a, s.toList.head? = some a ∧ a ≠ 'i')
    (hmem : EmitColumn.committed s ∈ (nfaStepTable σ n logRows).columns) :
    (nfaStepTable σ n logRows).columns.find? (fun c => c.name == s) = some (.committed s) := by
  obtain ⟨a, ha, hai⟩ := hs
  apply find_committed _ hmem
  intro c hc hname
  simp only [nfaStepTable, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.mem_finRange, List.not_mem_nil, or_false, true_and] at hc
  rcases hc with (((h | h | h) | ⟨x, _, h⟩) | ⟨q, h⟩) | ⟨q, h⟩
  · subst h; exact absurd hname (ne_of_head ha (show ("i").toList.head? = some 'i' by decide) hai)
  · subst h; exact absurd hname (ne_of_head ha (show ("is_first").toList.head? = some 'i' by decide) hai)
  · subst h; exact absurd hname (ne_of_head ha (show ("is_last").toList.head? = some 'i' by decide) hai)
  all_goals (subst h; rw [← hname]; rfl)

theorem env_sel {d : CanonicalDescriptor} {σ n logRows : Nat} (pub w : TableAssignment) (r : Nat)
    {x : Nat} (hx : x ≤ σ) :
    evalEmitColAt (d := d) pub w (nfaStepTable σ n logRows) r (selCol x) = w "step" (selCol x) r := by
  unfold evalEmitColAt
  rw [step_find ⟨'s', head_selCol x, by decide⟩ (by
    simp only [nfaStepTable, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl (Or.inr ⟨x, by omega, rfl⟩)))]
  rfl

theorem env_cur {d : CanonicalDescriptor} {σ n logRows : Nat} (pub w : TableAssignment) (r : Nat)
    {q : Nat} (hq : q < n) :
    evalEmitColAt (d := d) pub w (nfaStepTable σ n logRows) r (curCol q) = w "step" (curCol q) r := by
  unfold evalEmitColAt
  rw [step_find ⟨'c', head_curCol q, by decide⟩ (by
    simp only [nfaStepTable, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨⟨q, hq⟩, List.mem_finRange _, rfl⟩))]
  rfl

theorem env_nxt {d : CanonicalDescriptor} {σ n logRows : Nat} (pub w : TableAssignment) (r : Nat)
    {q : Nat} (hq : q < n) :
    evalEmitColAt (d := d) pub w (nfaStepTable σ n logRows) r (nxtCol q) = w "step" (nxtCol q) r := by
  unfold evalEmitColAt
  rw [step_find ⟨'n', head_nxtCol q, by decide⟩ (by
    simp only [nfaStepTable, List.mem_append, List.mem_map]
    exact Or.inr ⟨⟨q, hq⟩, List.mem_finRange _, rfl⟩)]
  rfl

/-! ### Field arithmetic on small naturals -/

private theorem ofNat_val (x : Fp61) : Fp61.ofNat x.val = x :=
  Fp61.ext (Nat.mod_eq_of_lt x.isLt)

private theorem ofNat_inj {a b : Nat} (ha : a < p61) (hb : b < p61) (h : Fp61.ofNat a = Fp61.ofNat b) :
    a = b := by
  have hv := congrArg Fp61.val h
  simp only [Fp61.ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact hv

private theorem ofNat_mul (a b : Nat) :
    CommRingOps.mul (Fp61.ofNat a) (Fp61.ofNat b) = Fp61.ofNat (a * b) := by
  apply Fp61.ext
  show (a % p61 * (b % p61)) % p61 = (a * b) % p61
  rw [← Nat.mul_mod]


private theorem one_sub_bit {b : Nat} (hb : b ≤ 1) :
    CommRingOps.sub (Fp61.ofNat 1) (Fp61.ofNat b) = Fp61.ofNat (1 - b) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> decide

private theorem val_le_one_of_bool {x : Fp61}
    (h : CommRingOps.mul x (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) x) CommRingOps.one) =
      Fp61.ofNat 0) : x.val ≤ 1 := by
  rw [LawfulCommRing.mul_one] at h
  rcases LawfulIntegralDomain.mul_eq_zero _ _ h with h0 | h1
  · have : x.val = 0 := congrArg Fp61.val h0
    omega
  · have : Fp61.ofNat 1 = x := LawfulCommRing.eq_of_sub_eq_zero h1
    have : x.val = 1 := (congrArg Fp61.val this).symm
    omega

/-- Folded sum of a list of expressions. -/
def fsum (env : String → Fp61) (xs : List EmitExpr) : Fp61 :=
  xs.foldr (fun e acc => CommRingOps.add (evalEmitExpr env e) acc) CommRingOps.zero

private theorem evalEmitAdd_eq (env : String → Fp61) : ∀ xs, evalEmitAdd env xs = fsum env xs
  | [] => rfl
  | e :: es => by
    show CommRingOps.add (evalEmitExpr env e) (evalEmitAdd env es) = _
    rw [evalEmitAdd_eq env es]; rfl

theorem eval_sumE (env : String → Fp61) (xs : List EmitExpr) :
    evalEmitExpr env (sumE xs) = fsum env xs := by
  match xs with
  | [] => rfl
  | [x] =>
    show evalEmitExpr env x = CommRingOps.add (evalEmitExpr env x) CommRingOps.zero
    rw [LawfulCommRing.add_zero]
  | x :: y :: zs =>
    show evalEmitAdd env (x :: y :: zs) = _
    exact evalEmitAdd_eq env _

private theorem fsum_map_nat {α : Type} (env : String → Fp61) (F : α → EmitExpr) (g : α → Nat) :
    ∀ L : List α, (∀ a ∈ L, evalEmitExpr env (F a) = Fp61.ofNat (g a)) →
      fsum env (L.map F) = Fp61.ofNat (L.map g).sum
  | [], _ => rfl
  | a :: L, h => by
    show CommRingOps.add (evalEmitExpr env (F a)) (fsum env (L.map F)) = _
    rw [h a List.mem_cons_self, fsum_map_nat env F g L (fun b hb => h b (List.mem_cons_of_mem _ hb)),
      List.map_cons, List.sum_cons, Fp61.ofNat_add_ring]

theorem eval_col (env : String → Fp61) (c : String) :
    evalEmitExpr env (.col c) = Fp61.ofNat (env c).val := (ofNat_val _).symm

theorem eval_mul2 (env : String → Fp61) (a b : EmitExpr) {x y : Nat}
    (ha : evalEmitExpr env a = Fp61.ofNat x) (hb : evalEmitExpr env b = Fp61.ofNat y) :
    evalEmitExpr env (.mul [a, b]) = Fp61.ofNat (x * y) := by
  show CommRingOps.mul (evalEmitExpr env a) (CommRingOps.mul (evalEmitExpr env b) CommRingOps.one) = _
  rw [LawfulCommRing.mul_one, ha, hb, ofNat_mul]

private theorem sum_le_of_le {α : Type} (f : α → Nat) (c : Nat) :
    ∀ L : List α, (∀ a ∈ L, f a ≤ c) → (L.map f).sum ≤ L.length * c
  | [], _ => by simp
  | a :: L, h => by
    have h1 := h a List.mem_cons_self
    have h2 := sum_le_of_le f c L (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem eq_zero_of_sum_eq_zero {α : Type} (f : α → Nat) :
    ∀ L : List α, (L.map f).sum = 0 → ∀ a ∈ L, f a = 0
  | [], _, _, h => absurd h List.not_mem_nil
  | b :: L, h, a, ha => by
    simp only [List.map_cons, List.sum_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · exact eq_zero_of_sum_eq_zero f L (by omega) a ha

/-! ### Gates as row equations -/

theorem gate_rows {σ n : Nat} {A : Nfa (Fin σ) n} {logRows : Nat} {pub w : TableAssignment}
    {g : EmitPolyGate} (ht : g.table = "step")
    (h : polyGateSat (compileNfaAbsenceDescriptor A logRows) pub w g = true) :
    ∀ r, r < 1 <<< logRows →
      evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
        (nfaStepTable σ n logRows) r) g.expr = Fp61.ofNat 0 := by
  unfold polyGateSat at h
  rw [ht, find_step] at h
  intro r hr
  exact eq_of_beq (List.all_eq_true.mp h r (List.mem_range.mpr hr))

private theorem fsum_filterMap (env : String → Fp61) (F : Nat → Option EmitExpr) (g : Nat → Nat) :
    ∀ L : List Nat, (∀ x ∈ L, (F x = none ∧ g x = 0) ∨
        ∃ e, F x = some e ∧ evalEmitExpr env e = Fp61.ofNat (g x)) →
      fsum env (L.filterMap F) = Fp61.ofNat (L.map g).sum
  | [], _ => rfl
  | x :: L, h => by
    have ih := fsum_filterMap env F g L (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rcases h x List.mem_cons_self with ⟨hF, hg⟩ | ⟨e, hF, he⟩
    · rw [List.filterMap_cons_none hF, ih, List.map_cons, List.sum_cons, hg, Nat.zero_add]
    · rw [List.filterMap_cons_some hF]
      show CommRingOps.add (evalEmitExpr env e) (fsum env (L.filterMap F)) = _
      rw [he, ih, List.map_cons, List.sum_cons, Fp61.ofNat_add_ring]

/-- Natural value of the inner closure sum `Σ_x sel_x · Σ_{q ∈ preds(r, x)} cur_q`. -/
def closeSum {σ n : Nat} (A : Nfa (Fin σ) n) (env : String → Fp61) (r : Fin n) : Nat :=
  ((List.range (σ + 1)).map fun x =>
    (env (selCol x)).val * ((preds A r x).map fun q => (env (curCol q)).val).sum).sum

theorem eval_closeGate {σ n : Nat} (A : Nfa (Fin σ) n) (env : String → Fp61) (r : Fin n)
    (hn : (env (nxtCol r.val)).val ≤ 1) :
    evalEmitExpr env (closeGate A r).expr =
      Fp61.ofNat ((1 - (env (nxtCol r.val)).val) * closeSum A env r) := by
  unfold closeGate closeSum
  apply eval_mul2
  · show CommRingOps.sub (Fp61.ofNat 1) (env (nxtCol r.val)) = _
    conv => lhs; rw [← ofNat_val (env (nxtCol r.val))]
    exact one_sub_bit hn
  · rw [eval_sumE, fsum_filterMap]
    intro x _
    cases h : preds A r x with
    | nil => exact Or.inl ⟨rfl, by simp⟩
    | cons p ps =>
      refine Or.inr ⟨_, rfl, ?_⟩
      apply eval_mul2 _ _ _ (eval_col env _)
      rw [eval_sumE, fsum_map_nat env _ (fun q => (env (curCol q)).val) _ (fun q _ => eval_col env _)]

theorem preds_lt {σ n : Nat} (A : Nfa (Fin σ) n) (r : Fin n) (x : Nat) :
    ∀ q ∈ preds A r x, q < n := by
  intro q hq
  unfold preds at hq
  split at hq
  · obtain ⟨q', _, rfl⟩ := List.mem_map.mp hq
    exact q'.isLt
  · rw [List.mem_singleton.mp hq]; exact r.isLt

theorem preds_length {σ n : Nat} (A : Nfa (Fin σ) n) (r : Fin n) (x : Nat) :
    (preds A r x).length ≤ n := by
  unfold preds
  split
  · rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)
  · have := r.isLt
    simp only [List.length_singleton]; omega

theorem mem_preds_edge {σ n : Nat} (A : Nfa (Fin σ) n) (r q : Fin n) (x : Fin σ)
    (h : A.edge q x r = true) : q.val ∈ preds A r x.val := by
  unfold preds
  split
  · exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨List.mem_finRange _, h⟩, rfl⟩
  · exact absurd x.isLt ‹_›

theorem mem_preds_pad {σ n : Nat} (A : Nfa (Fin σ) n) (r : Fin n) : r.val ∈ preds A r σ := by
  unfold preds
  split
  · exact absurd ‹σ < σ› (Nat.lt_irrefl σ)
  · exact List.mem_singleton_self _

/-! ### Packed limbs -/

/-- Natural value of limb `k` of a bit vector held in columns `col`. -/
def limbNat (env : String → Fp61) (col : Nat → String) (n k : Nat) : Nat :=
  ((List.range limbBits).map fun j =>
    2 ^ j * (if limbBits * k + j < n then (env (col (limbBits * k + j))).val else 0)).sum

theorem eval_packLimb (env : String → Fp61) (col : Nat → String) (n k : Nat) :
    evalEmitExpr env (packLimb col n k) = Fp61.ofNat (limbNat env col n k) := by
  unfold packLimb limbNat
  rw [eval_sumE, fsum_filterMap]
  intro j _
  by_cases hq : limbBits * k + j < n
  · by_cases hj : j = 0
    · subst hj
      refine Or.inr ⟨_, by simp only [hq, ↓reduceIte]; rfl, ?_⟩
      simp only [hq, ↓reduceIte, Nat.pow_zero, Nat.one_mul]
      exact eval_col env _
    · refine Or.inr ⟨_, by simp only [hq, hj, ↓reduceIte]; rfl, ?_⟩
      simp only [hq, ↓reduceIte]
      exact eval_mul2 env _ _ rfl (eval_col env _)
  · exact Or.inl ⟨by simp only [hq, ↓reduceIte], by simp only [hq, ↓reduceIte, Nat.mul_zero]⟩

private theorem bitsum_lt (b : Nat → Nat) (hb : ∀ j, b j ≤ 1) :
    ∀ m, ((List.range m).map fun j => 2 ^ j * b j).sum < 2 ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := bitsum_lt b hb m
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Nat.pow_succ]
    have h1 : 2 ^ m * b m ≤ 2 ^ m := by
      have := hb m
      calc 2 ^ m * b m ≤ 2 ^ m * 1 := Nat.mul_le_mul_left _ this
        _ = 2 ^ m := Nat.mul_one _
    omega

private theorem bitsum_inj (b b' : Nat → Nat) (hb : ∀ j, b j ≤ 1) (hb' : ∀ j, b' j ≤ 1) :
    ∀ m, ((List.range m).map fun j => 2 ^ j * b j).sum =
        ((List.range m).map fun j => 2 ^ j * b' j).sum → ∀ j < m, b j = b' j
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | m + 1, h, j, hj => by
    have lt1 := bitsum_lt b hb m
    have lt2 := bitsum_lt b' hb' m
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at h
    have hm : b m = b' m := by
      have h1 := hb m
      have h2 := hb' m
      generalize ((List.range m).map fun j => 2 ^ j * b j).sum = s1 at h lt1
      generalize ((List.range m).map fun j => 2 ^ j * b' j).sum = s2 at h lt2
      generalize 2 ^ m = P at h lt1 lt2
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with e1 | e1 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with e2 | e2 <;>
      rw [e1, e2] at h ⊢ <;> omega
    rw [hm] at h
    by_cases hjm : j = m
    · subst hjm; exact hm
    · exact bitsum_inj b b' hb hb' m (by omega) j (by omega)

theorem limbNat_lt (env : String → Fp61) (col : Nat → String) (n k : Nat)
    (hb : ∀ q, q < n → (env (col q)).val ≤ 1) : limbNat env col n k < p61 := by
  have h := bitsum_lt (fun j => if limbBits * k + j < n then (env (col (limbBits * k + j))).val else 0)
    (fun j => by
      by_cases hq : limbBits * k + j < n
      · simp only [hq, ↓reduceIte]; exact hb _ hq
      · simp only [hq, ↓reduceIte]; omega) limbBits
  unfold limbNat
  exact Nat.lt_trans h (by decide)

theorem limbNat_inj (env env' : String → Fp61) (col col' : Nat → String) (n k : Nat)
    (hb : ∀ q, q < n → (env (col q)).val ≤ 1) (hb' : ∀ q, q < n → (env' (col' q)).val ≤ 1)
    (h : limbNat env col n k = limbNat env' col' n k) :
    ∀ j < limbBits, limbBits * k + j < n →
      (env (col (limbBits * k + j))).val = (env' (col' (limbBits * k + j))).val := by
  intro j hj hq
  have := bitsum_inj
    (fun j => if limbBits * k + j < n then (env (col (limbBits * k + j))).val else 0)
    (fun j => if limbBits * k + j < n then (env' (col' (limbBits * k + j))).val else 0)
    (fun j => by
      by_cases hq : limbBits * k + j < n
      · simp only [hq, ↓reduceIte]; exact hb _ hq
      · simp only [hq, ↓reduceIte]; omega)
    (fun j => by
      by_cases hq : limbBits * k + j < n
      · simp only [hq, ↓reduceIte]; exact hb' _ hq
      · simp only [hq, ↓reduceIte]; omega) limbBits h j hj
  simpa only [hq, ↓reduceIte] using this

/-! ### The `nfa_run` bus -/

theorem collect_step {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) (pub w : TableAssignment)
    (op : String) (tuple : List EmitExpr) :
    linmemTermCollect (compileNfaAbsenceDescriptor A logRows) pub w
        { op := op, table := "step", multiplicity := .const 1, tuple := tuple } =
      some ((List.range (1 <<< logRows)).map fun r =>
        evalEmitTuple (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
          (nfaStepTable σ n logRows) r) tuple) := by
  have hAll : ((List.range (1 <<< logRows)).all fun _ =>
      Fp61.ofNat 1 == Fp61.ofNat 0 || Fp61.ofNat 1 == Fp61.ofNat 1) = true :=
    List.all_eq_true.mpr fun _ _ => by decide
  have hFilt : (List.range (1 <<< logRows)).filter (fun _ => Fp61.ofNat 1 == Fp61.ofNat 1) =
      List.range (1 <<< logRows) :=
    List.filter_eq_self.mpr fun _ _ => by decide
  have h : linmemTermCollect (compileNfaAbsenceDescriptor A logRows) pub w
        { op := op, table := "step", multiplicity := .const 1, tuple := tuple } =
      (if ((List.range (1 <<< logRows)).all fun _ =>
          Fp61.ofNat 1 == Fp61.ofNat 0 || Fp61.ofNat 1 == Fp61.ofNat 1) = true then
        some (((List.range (1 <<< logRows)).filter (fun _ => Fp61.ofNat 1 == Fp61.ofNat 1)).map fun r =>
          evalEmitTuple (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
            (nfaStepTable σ n logRows) r) tuple)
      else none) := rfl
  rw [h, ite_eq_left hAll, hFilt]

private theorem collect_cons {d : CanonicalDescriptor} {pub w : TableAssignment} (wantOp : String)
    (term : EmitLinMemTerm) (rest : List EmitLinMemTerm) {tups restTups : List (List Fp61)}
    (h1 : linmemTermCollect d pub w term = some tups)
    (h2 : collectLinMemOp d pub w wantOp rest = some restTups) :
    collectLinMemOp d pub w wantOp (term :: rest) =
      some (if term.op == wantOp then tups ++ restTups else restTups) := by
  have h : collectLinMemOp d pub w wantOp (term :: rest) =
      (match linmemTermCollect d pub w term, collectLinMemOp d pub w wantOp rest with
       | some tups, some restTups =>
         if term.op == wantOp then some (tups ++ restTups) else some restTups
       | _, _ => none) := rfl
  rw [h, h1, h2]
  cases term.op == wantOp <;> rfl

abbrev stepTups {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) (pub w : TableAssignment)
    (tuple : List EmitExpr) : List (List Fp61) :=
  (List.range (1 <<< logRows)).map fun r => evalEmitTuple (evalEmitColAt
    (d := compileNfaAbsenceDescriptor A logRows) pub w (nfaStepTable σ n logRows) r) tuple

abbrev bndTup {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) (pub w : TableAssignment)
    (j : Nat) (tuple : List EmitExpr) : List Fp61 :=
  evalEmitTuple (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
    (nfaBndTable n logRows) j) tuple

theorem collect_push {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) (pub w : TableAssignment) :
    collectLinMemOp (compileNfaAbsenceDescriptor A logRows) pub w "push" (nfaBus n).terms =
      some (stepTups A logRows pub w (pushStep n).tuple ++
        ([bndTup A logRows pub w 0 (pushBnd n).tuple] ++ [])) := by
  have h4 := collect_cons "push" _ [] (collect_popBnd A logRows pub w)
    (rfl : collectLinMemOp (compileNfaAbsenceDescriptor A logRows) pub w "push" [] = some [])
  have h3 := collect_cons "push" _ _ (collect_pushBnd A logRows pub w) h4
  have h2 := collect_cons "push" _ _ (collect_step A logRows pub w "pop" (popStep n).tuple) h3
  have h1 := collect_cons "push" _ _ (collect_step A logRows pub w "push" (pushStep n).tuple) h2
  exact h1

theorem collect_pop {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) (pub w : TableAssignment) :
    collectLinMemOp (compileNfaAbsenceDescriptor A logRows) pub w "pop" (nfaBus n).terms =
      some (stepTups A logRows pub w (popStep n).tuple ++
        [bndTup A logRows pub w 1 (popBnd n).tuple]) := by
  have h4 := collect_cons "pop" _ [] (collect_popBnd A logRows pub w)
    (rfl : collectLinMemOp (compileNfaAbsenceDescriptor A logRows) pub w "pop" [] = some [])
  have h3 := collect_cons "pop" _ _ (collect_pushBnd A logRows pub w) h4
  have h2 := collect_cons "pop" _ _ (collect_step A logRows pub w "pop" (popStep n).tuple) h3
  have h1 := collect_cons "pop" _ _ (collect_step A logRows pub w "push" (pushStep n).tuple) h2
  exact h1

/-- Every popped tuple was pushed. -/
theorem pop_mem_push {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) (pub w : TableAssignment)
    (hBus : linmemBusSat (compileNfaAbsenceDescriptor A logRows) pub w (nfaBus n) = true)
    {tup : List Fp61} (htup : tup ∈ stepTups A logRows pub w (popStep n).tuple) :
    tup ∈ stepTups A logRows pub w (pushStep n).tuple ∨
      tup = bndTup A logRows pub w 0 (pushBnd n).tuple := by
  unfold linmemBusSat at hBus
  rw [collect_push, collect_pop] at hBus
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hBus
  have hpop : tup ∈ stepTups A logRows pub w (popStep n).tuple ++
      [bndTup A logRows pub w 1 (popBnd n).tuple] := List.mem_append_left _ htup
  have hc := hBus.2 tup (List.mem_append_right _ hpop)
  have hpos : 0 < List.count tup (stepTups A logRows pub w (popStep n).tuple ++
      [bndTup A logRows pub w 1 (popBnd n).tuple]) := List.count_pos_iff.mpr hpop
  rw [← hc] at hpos
  have hmem := List.count_pos_iff.mp hpos
  simpa only [List.append_nil, List.mem_append, List.mem_singleton] using hmem

/-! ### Row facts extracted from `Sat` -/

/-- Bit of letter column `s{x}` on row `r`. -/
abbrev selBit (w : TableAssignment) (r x : Nat) : Nat := (w "step" (selCol x) r).val
/-- Bit of state column `c{q}` (the set before the letter) on row `r`. -/
abbrev curBit (w : TableAssignment) (r q : Nat) : Nat := (w "step" (curCol q) r).val
/-- Bit of state column `n{q}` (the superset of the successor set) on row `r`. -/
abbrev nxtBit (w : TableAssignment) (r q : Nat) : Nat := (w "step" (nxtCol q) r).val

section
variable {σ n : Nat} {A : Nfa (Fin σ) n} {logRows : Nat} {pub w : TableAssignment}

theorem mem_gates_of_bool {g : EmitPolyGate} (hg : g ∈ boolGates σ n) :
    g ∈ (compileNfaAbsenceDescriptor A logRows).polyGates := by
  rw [polyGates_eq]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ hg)))

theorem sat_sel_bit (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w) {r : Nat}
    (hr : r < 1 <<< logRows) {x : Nat} (hx : x ≤ σ) : selBit w r x ≤ 1 := by
  have hmem : mkBoolGate s!"bool_s{x}" "step" (selCol x) ∈
      (compileNfaAbsenceDescriptor A logRows).polyGates :=
    mem_gates_of_bool (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨x, List.mem_range.mpr (by omega), rfl⟩)))
  have h0 := gate_rows rfl (h.1 _ hmem) r hr
  change CommRingOps.mul (evalEmitColAt pub w _ r (selCol x)) (CommRingOps.mul
    (CommRingOps.sub (Fp61.ofNat 1) (evalEmitColAt pub w _ r (selCol x))) CommRingOps.one) = _ at h0
  rw [env_sel pub w r hx] at h0
  exact val_le_one_of_bool h0

theorem sat_cur_bit (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w) {r : Nat}
    (hr : r < 1 <<< logRows) {q : Nat} (hq : q < n) : curBit w r q ≤ 1 := by
  have hmem : mkBoolGate s!"bool_c{q}" "step" (curCol q) ∈
      (compileNfaAbsenceDescriptor A logRows).polyGates :=
    mem_gates_of_bool (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨⟨q, hq⟩, List.mem_finRange _, rfl⟩)))
  have h0 := gate_rows rfl (h.1 _ hmem) r hr
  change CommRingOps.mul (evalEmitColAt pub w _ r (curCol q)) (CommRingOps.mul
    (CommRingOps.sub (Fp61.ofNat 1) (evalEmitColAt pub w _ r (curCol q))) CommRingOps.one) = _ at h0
  rw [env_cur pub w r hq] at h0
  exact val_le_one_of_bool h0

theorem sat_nxt_bit (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w) {r : Nat}
    (hr : r < 1 <<< logRows) {q : Nat} (hq : q < n) : nxtBit w r q ≤ 1 := by
  have hmem : mkBoolGate s!"bool_n{q}" "step" (nxtCol q) ∈
      (compileNfaAbsenceDescriptor A logRows).polyGates :=
    mem_gates_of_bool (List.mem_append_right _
      (List.mem_map.mpr ⟨⟨q, hq⟩, List.mem_finRange _, rfl⟩))
  have h0 := gate_rows rfl (h.1 _ hmem) r hr
  change CommRingOps.mul (evalEmitColAt pub w _ r (nxtCol q)) (CommRingOps.mul
    (CommRingOps.sub (Fp61.ofNat 1) (evalEmitColAt pub w _ r (nxtCol q))) CommRingOps.one) = _ at h0
  rw [env_nxt pub w r hq] at h0
  exact val_le_one_of_bool h0

/-- `onehot`: the letter bits of every row sum to one. -/
theorem sat_onehot (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w) (hσ : σ + 1 < p61)
    {r : Nat} (hr : r < 1 <<< logRows) :
    ((List.range (σ + 1)).map fun x => selBit w r x).sum = 1 := by
  have hmem : onehotGate σ ∈ (compileNfaAbsenceDescriptor A logRows).polyGates := by
    rw [polyGates_eq]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ List.mem_cons_self)))
  have h0 := gate_rows rfl (h.1 _ hmem) r hr
  change CommRingOps.sub (evalEmitExpr _ (sumE ((List.range (σ + 1)).map fun x => .col (selCol x))))
    (Fp61.ofNat 1) = _ at h0
  rw [eval_sumE, fsum_map_nat _ _ (fun x => selBit w r x) _ (fun x hx => by
    rw [eval_col, env_sel pub w r (Nat.le_of_lt_succ (List.mem_range.mp hx))])] at h0
  have h1 := LawfulCommRing.eq_of_sub_eq_zero h0
  have hle := sum_le_of_le (fun x => selBit w r x) 1 (List.range (σ + 1)) (fun x hx =>
    sat_sel_bit h hr (Nat.le_of_lt_succ (List.mem_range.mp hx)))
  rw [List.length_range, Nat.mul_one] at hle
  exact ofNat_inj (by omega) (by decide) h1

end

section
variable {σ n : Nat} {A : Nfa (Fin σ) n} {logRows : Nat} {pub w : TableAssignment}

theorem one_le_T (logRows : Nat) : 1 ≤ 1 <<< logRows := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.one_le_two_pow

theorem closeGate_mem (r : Fin n) : closeGate A r ∈ (compileNfaAbsenceDescriptor A logRows).polyGates := by
  rw [polyGates_eq]
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨r, ?_, rfl⟩))
  refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
  rw [Bool.not_eq_true', List.all_eq_false]
  refine ⟨σ, List.mem_range.mpr (Nat.lt_succ_self σ), ?_⟩
  have hp := mem_preds_pad A r
  cases hc : preds A r σ with
  | nil => rw [hc] at hp; exact absurd hp List.not_mem_nil
  | cons _ _ => simp

/-- `close_r`: if `r ∉ nxt` then no active predecessor reaches `r` on the row's letter. -/
theorem sat_close (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w)
    (hσn : (σ + 1) * n < p61) {r : Nat} (hr : r < 1 <<< logRows) (r' : Fin n)
    (hn0 : nxtBit w r r'.val = 0) {x : Nat} (hx : x ≤ σ) (hs : selBit w r x = 1)
    {q : Nat} (hq : q ∈ preds A r' x) : curBit w r q = 0 := by
  have h0 := gate_rows rfl (h.1 _ (closeGate_mem (logRows := logRows) r')) r hr
  have hnb : (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
      (nfaStepTable σ n logRows) r (nxtCol r'.val)).val ≤ 1 := by
    rw [env_nxt pub w r r'.isLt]; exact sat_nxt_bit h hr r'.isLt
  rw [eval_closeGate A _ r' hnb, env_nxt pub w r r'.isLt] at h0
  change Fp61.ofNat ((1 - nxtBit w r r'.val) * _) = _ at h0
  rw [hn0, Nat.sub_zero, Nat.one_mul] at h0
  have hcs : closeSum A (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
      (nfaStepTable σ n logRows) r) r' = ((List.range (σ + 1)).map fun x =>
        selBit w r x * ((preds A r' x).map fun q => curBit w r q).sum).sum := by
    unfold closeSum
    congr 1
    apply List.map_congr_left
    intro x hx
    rw [env_sel pub w r (Nat.le_of_lt_succ (List.mem_range.mp hx))]
    congr 2
    apply List.map_congr_left
    intro q hq
    rw [env_cur pub w r (preds_lt A r' x q hq)]
  rw [hcs] at h0
  have hle : ((List.range (σ + 1)).map fun x =>
      selBit w r x * ((preds A r' x).map fun q => curBit w r q).sum).sum ≤ (σ + 1) * n := by
    have := sum_le_of_le (fun x => selBit w r x * ((preds A r' x).map fun q => curBit w r q).sum)
      n (List.range (σ + 1)) (fun x hx => by
      have hx' : x ≤ σ := Nat.le_of_lt_succ (List.mem_range.mp hx)
      have hin := sum_le_of_le (fun q => curBit w r q) 1 (preds A r' x) (fun q hq =>
        sat_cur_bit h hr (preds_lt A r' x q hq))
      rw [Nat.mul_one] at hin
      have hsb := sat_sel_bit h hr hx'
      have hpl := preds_length A r' x
      calc selBit w r x * _ ≤ 1 * _ := Nat.mul_le_mul_right _ hsb
        _ ≤ n := by rw [Nat.one_mul]; omega)
    rwa [List.length_range] at this
  have hz := ofNat_inj (by omega) (by decide) h0
  have hterm := eq_zero_of_sum_eq_zero _ _ hz x (List.mem_range.mpr (by omega))
  rw [hs, Nat.one_mul] at hterm
  exact eq_zero_of_sum_eq_zero _ _ hterm q hq

def initGate {σ n : Nat} (A : Nfa (Fin σ) n) : EmitPolyGate :=
  { name := "init", table := "step",
    expr := .mul [.col "is_first", sumE ((((List.finRange n).filter A.init).map Fin.val).map
      fun q => .sub (.const 1) (.col (curCol q)))] }

def finalGate {σ n : Nat} (A : Nfa (Fin σ) n) : EmitPolyGate :=
  { name := "final", table := "step",
    expr := .mul [.col "is_last", sumE ((((List.finRange n).filter A.accept).map Fin.val).map
      fun q => .col (nxtCol q))] }

theorem initGate_mem {q : Fin n} (hq : A.init q = true) :
    initGate A ∈ (compileNfaAbsenceDescriptor A logRows).polyGates := by
  have hne : (((List.finRange n).filter A.init).map Fin.val).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff_exists_mem]
    exact ⟨q.val, List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨List.mem_finRange _, hq⟩, rfl⟩⟩
  have hg : initGates A = [initGate A] := by
    unfold initGates; simp only [hne, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [polyGates_eq, hg]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))

theorem finalGate_mem {q : Fin n} (hq : A.accept q = true) :
    finalGate A ∈ (compileNfaAbsenceDescriptor A logRows).polyGates := by
  have hne : (((List.finRange n).filter A.accept).map Fin.val).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff_exists_mem]
    exact ⟨q.val, List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨List.mem_finRange _, hq⟩, rfl⟩⟩
  have hg : finalGates A = [finalGate A] := by
    unfold finalGates; simp only [hne, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [polyGates_eq, hg]
  exact List.mem_append_right _ List.mem_cons_self

theorem mem_vals_lt {P : Fin n → Bool} {q : Nat} (hq : q ∈ ((List.finRange n).filter P).map Fin.val) :
    q < n := by
  obtain ⟨q', _, rfl⟩ := List.mem_map.mp hq
  exact q'.isLt

/-- `init`: every initial state is in `cur` on row `0`. -/
theorem sat_init (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w) (hn : n < p61)
    (q : Fin n) (hq : A.init q = true) : curBit w 0 q.val = 1 := by
  have h0 := gate_rows rfl (h.1 _ (initGate_mem (logRows := logRows) hq)) 0 (one_le_T logRows)
  have hsum : ∀ q ∈ ((List.finRange n).filter A.init).map Fin.val,
      evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
        (nfaStepTable σ n logRows) 0) (.sub (.const 1) (.col (curCol q))) =
        Fp61.ofNat (1 - curBit w 0 q) := fun q hq' => by
    show CommRingOps.sub (Fp61.ofNat 1) (evalEmitColAt pub w _ 0 (curCol q)) = _
    rw [env_cur pub w 0 (mem_vals_lt hq'), ← one_sub_bit (sat_cur_bit h (one_le_T logRows)
      (mem_vals_lt hq')), ofNat_val]
  have hfirst : evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
      (nfaStepTable σ n logRows) 0) (.col "is_first") = Fp61.ofNat 1 := rfl
  change evalEmitExpr _ (.mul [.col "is_first", sumE ((((List.finRange n).filter A.init).map
    Fin.val).map fun q => .sub (.const 1) (.col (curCol q)))]) = _ at h0
  rw [eval_mul2 _ _ _ hfirst (by rw [eval_sumE]; exact fsum_map_nat _ _ _ _ hsum), Nat.one_mul] at h0
  have hle := sum_le_of_le (fun q => 1 - curBit w 0 q) 1
    (((List.finRange n).filter A.init).map Fin.val) (fun _ _ => Nat.sub_le _ _)
  rw [Nat.mul_one, List.length_map] at hle
  have hlen := Nat.le_trans (List.length_filter_le A.init (List.finRange n))
    (Nat.le_of_eq List.length_finRange)
  have hz := ofNat_inj (by omega) (by decide) h0
  have hq0 := eq_zero_of_sum_eq_zero _ _ hz q.val
    (List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨List.mem_finRange _, hq⟩, rfl⟩)
  have := sat_cur_bit h (one_le_T logRows) q.isLt
  omega

theorem lastVals_last (T : Nat) : ((nfaLastVals T)[T - 1]?).getD 0 = 1 := by
  have hLen : ((List.range (T - 1)).map (fun _ => (0 : Nat))).length = T - 1 := by
    rw [List.length_map, List.length_range]
  unfold nfaLastVals
  rw [List.getElem?_append_right (Nat.le_of_eq hLen), hLen, Nat.sub_self]
  rfl

/-- `final`: no accepting state is in `nxt` on the last row. -/
theorem sat_final (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w) (hn : n < p61)
    (q : Fin n) (hq : A.accept q = true) : nxtBit w ((1 <<< logRows) - 1) q.val = 0 := by
  have hT := one_le_T logRows
  have hr : (1 <<< logRows) - 1 < 1 <<< logRows := by omega
  have h0 := gate_rows rfl (h.1 _ (finalGate_mem (logRows := logRows) hq)) _ hr
  have hsum : ∀ q ∈ ((List.finRange n).filter A.accept).map Fin.val,
      evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
        (nfaStepTable σ n logRows) ((1 <<< logRows) - 1)) (.col (nxtCol q)) =
        Fp61.ofNat (nxtBit w ((1 <<< logRows) - 1) q) := fun q hq' => by
    rw [eval_col, env_nxt pub w _ (mem_vals_lt (P := A.accept) hq')]
  have hlast : evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
      (nfaStepTable σ n logRows) ((1 <<< logRows) - 1)) (.col "is_last") = Fp61.ofNat 1 := by
    show evalEmitColAt pub w _ _ "is_last" = _
    rw [env_last, lastVals_last]
  change evalEmitExpr _ (.mul [.col "is_last", sumE ((((List.finRange n).filter A.accept).map
    Fin.val).map fun q => .col (nxtCol q))]) = _ at h0
  rw [eval_mul2 _ _ _ hlast
    (by rw [eval_sumE]; exact fsum_map_nat _ _ _ _ hsum), Nat.one_mul] at h0
  have hle := sum_le_of_le (nxtBit w ((1 <<< logRows) - 1)) 1
    (((List.finRange n).filter A.accept).map Fin.val) (fun q hq' =>
    sat_nxt_bit h hr (mem_vals_lt (P := A.accept) hq'))
  rw [Nat.mul_one, List.length_map] at hle
  have hlen := Nat.le_trans (List.length_filter_le A.accept (List.finRange n))
    (Nat.le_of_eq List.length_finRange)
  have hz := ofNat_inj (by omega) (by decide) h0
  exact eq_zero_of_sum_eq_zero _ _ hz q.val
    (List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨List.mem_finRange _, hq⟩, rfl⟩)

end

section
variable {σ n : Nat} {A : Nfa (Fin σ) n} {logRows : Nat} {pub w : TableAssignment}

/-- The `nfa_run` bus: `cur` of row `r + 1` equals `nxt` of row `r`, bit by bit. -/
theorem sat_chain (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w)
    (hT : 1 <<< logRows < p61) {r : Nat} (hr : r + 1 < 1 <<< logRows) {q : Nat} (hq : q < n) :
    curBit w (r + 1) q = nxtBit w r q := by
  have hBus := h.2.2.1 (nfaBus n) (by rw [buses_eq]; exact List.mem_singleton_self _)
  have hmem : evalEmitTuple (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
      (nfaStepTable σ n logRows) (r + 1)) (popStep n).tuple ∈
      stepTups A logRows pub w (popStep n).tuple :=
    List.mem_map.mpr ⟨r + 1, List.mem_range.mpr hr, rfl⟩
  rcases pop_mem_push A logRows pub w hBus hmem with hpush | hbnd
  · obtain ⟨ρ, hρ, heq⟩ := List.mem_map.mp hpush
    have hρT := List.mem_range.mp hρ
    obtain ⟨hhead, htail⟩ := List.cons.inj heq
    have e1 : evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
        (nfaStepTable σ n logRows) ρ) (.add [.col "i", .const 1]) = Fp61.ofNat (ρ + 1) := by
      show CommRingOps.add (evalEmitColAt pub w _ ρ "i")
        (CommRingOps.add (Fp61.ofNat 1) CommRingOps.zero) = _
      rw [env_i, LawfulCommRing.add_zero, ← Fp61.ofNat_add_ring]
    have e2 : evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
        (nfaStepTable σ n logRows) (r + 1)) (.col "i") = Fp61.ofNat (r + 1) := env_i _ _ _ _ _ _
    rw [e1, e2] at hhead
    have hρr : ρ = r := by
      have := ofNat_inj (by omega) (by omega) hhead
      omega
    subst hρr
    have hk : q / limbBits < limbCount n := by unfold limbCount limbBits; omega
    have hget := congrArg (fun l => l[q / limbBits]?) htail
    simp only [packed, List.map_map, List.getElem?_map, List.getElem?_range hk, Option.map_some,
      Function.comp_def] at hget
    have hv := Option.some.inj hget
    rw [eval_packLimb, eval_packLimb] at hv
    have hbN : ∀ q, q < n → ((evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
        (nfaStepTable σ n logRows) ρ) (nxtCol q)).val ≤ 1 := fun q hq => by
      rw [env_nxt pub w ρ hq]; exact sat_nxt_bit h hρT hq
    have hbC : ∀ q, q < n → ((evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
        (nfaStepTable σ n logRows) (ρ + 1)) (curCol q)).val ≤ 1 := fun q hq => by
      rw [env_cur pub w (ρ + 1) hq]; exact sat_cur_bit h hr hq
    have hnat := ofNat_inj (limbNat_lt _ _ n _ hbN) (limbNat_lt _ _ n _ hbC) hv
    have hbit := limbNat_inj _ _ _ _ n _ hbN hbC hnat (q % limbBits)
      (Nat.mod_lt _ (by unfold limbBits; omega)) (by rw [Nat.div_add_mod]; exact hq)
    rw [Nat.div_add_mod, env_nxt pub w ρ hq, env_cur pub w (ρ + 1) hq] at hbit
    exact hbit.symm
  · have hhead := (List.cons.inj hbnd).1
    have e2 : evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
        (nfaStepTable σ n logRows) (r + 1)) (.col "i") = Fp61.ofNat (r + 1) := env_i _ _ _ _ _ _
    have e3 : evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
        (nfaBndTable n logRows) 0) (.col "pos") = Fp61.ofNat 0 := pos0 _ _ _ _
    rw [e2, e3] at hhead
    have := ofNat_inj (by omega) (by decide) hhead
    omega

end

/-! ### Decoded word and the masks argument -/

/-- Letter of row `r`: the `x < σ` whose one-hot bit is set, or `none` for the padding letter `σ`. -/
def nfaLetterAt (σ : Nat) (w : TableAssignment) (r : Nat) : Option (Fin σ) :=
  (List.finRange σ).find? fun x => selBit w r x.val == 1

/-- The committed word: letters of rows `0 .. T - 1`, padding dropped. -/
def nfaWord (σ logRows : Nat) (w : TableAssignment) : List (Fin σ) :=
  (List.range (1 <<< logRows)).filterMap (nfaLetterAt σ w)

/-- Upper-closed subset traces refute acceptance: if `cur 0 ⊇ init`, each row's `nxt` contains the
successors of `cur` on its letter (all of `cur` on padding), `nxt r = cur (r + 1)`, and the last
`nxt` has no accepting state, then the unpadded word is not in the language. -/
theorem trace_absent {σ n : Nat} (A : Nfa (Fin σ) n) (T : Nat) (hT : 1 ≤ T)
    (letter : Nat → Option (Fin σ)) (cur nxt : Nat → Nat → Nat)
    (hpad : ∀ r, r < T → letter r = none → ∀ q : Fin n, cur r q.val = 1 → nxt r q.val = 1)
    (hstep : ∀ r, r < T → ∀ x, letter r = some x → ∀ q r' : Fin n, cur r q.val = 1 →
      A.edge q x r' = true → nxt r r'.val = 1)
    (hchain : ∀ r, r + 1 < T → ∀ q : Fin n, cur (r + 1) q.val = nxt r q.val)
    (hinit : ∀ q : Fin n, A.init q = true → cur 0 q.val = 1)
    (hfinal : ∀ q : Fin n, A.accept q = true → nxt (T - 1) q.val ≠ 1) :
    ¬ A.Lang ((List.range T).filterMap letter) := by
  let S : Nat → Fin n → Prop := fun r q => (r < T ∧ cur r q.val = 1) ∨ (r = T ∧ nxt (T - 1) q.val = 1)
  have advance : ∀ r, r < T → ∀ q : Fin n, nxt r q.val = 1 → S (r + 1) q := by
    intro r hr q hq
    by_cases hr1 : r + 1 < T
    · exact Or.inl ⟨hr1, (hchain r hr1 q).trans hq⟩
    · have : r = T - 1 := by omega
      subst this
      exact Or.inr ⟨by omega, hq⟩
  have claim : ∀ k r, r + k = T → ∀ q, S r q →
      ¬ AcceptsFrom A q ((List.range' r k).filterMap letter) := by
    intro k
    induction k with
    | zero =>
      intro r hrk q hS hacc
      have hrT : r = T := by omega
      cases hacc with
      | done hacc =>
        rcases hS with ⟨hlt, _⟩ | ⟨_, hn⟩
        · omega
        · exact hfinal q hacc hn
    | succ k ih =>
      intro r hrk q hS hacc
      have hrT : r < T := by omega
      have hc : cur r q.val = 1 := by
        rcases hS with ⟨_, hc⟩ | ⟨hr, _⟩
        · exact hc
        · omega
      have hrange : List.range' r (k + 1) = r :: List.range' (r + 1) k := rfl
      rw [hrange, List.filterMap_cons] at hacc
      cases hl : letter r with
      | none =>
        rw [hl] at hacc
        exact ih (r + 1) (by omega) q (advance r hrT q (hpad r hrT hl q hc)) hacc
      | some x =>
        rw [hl] at hacc
        cases hacc with
        | step he hrest =>
          exact ih (r + 1) (by omega) _ (advance r hrT _ (hstep r hrT x hl q _ hc he)) hrest
  rintro ⟨q, hq, hacc⟩
  rw [List.range_eq_range'] at hacc
  exact claim T 0 (Nat.zero_add T) q (Or.inl ⟨by omega, hinit q hq⟩) hacc

theorem T_lt_p61 {logRows : Nat} (h : logRows ≤ 60) : 1 <<< logRows < p61 := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) h) (by decide)


/-! ### Decoding is well defined -/

private theorem single_le_sum (f : Nat → Nat) : ∀ m x, x < m → f x ≤ ((List.range m).map f).sum
  | 0, _, hx => absurd hx (Nat.not_lt_zero _)
  | m + 1, x, hx => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases hxm : x < m
    · have := single_le_sum f m x hxm; omega
    · have : x = m := by omega
      subst this; omega

private theorem pair_le_sum (f : Nat → Nat) : ∀ m x y, x < y → y < m →
    f x + f y ≤ ((List.range m).map f).sum
  | 0, _, _, _, hy => absurd hy (Nat.not_lt_zero _)
  | m + 1, x, y, hxy, hy => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases hym : y < m
    · have := pair_le_sum f m x y hxy hym; omega
    · have : y = m := by omega
      subst this
      have := single_le_sum f y x hxy; omega

section
variable {σ n : Nat} {A : Nfa (Fin σ) n} {logRows : Nat} {pub w : TableAssignment}

/-- Under `onehot`, at most one letter bit of a row is set. -/
theorem sat_sel_unique (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w) (hσ : σ + 1 < p61)
    {r : Nat} (hr : r < 1 <<< logRows) {x y : Nat} (hx : x ≤ σ) (hy : y ≤ σ)
    (h1 : selBit w r x = 1) (h2 : selBit w r y = 1) : x = y := by
  have hsum := sat_onehot h hσ hr
  rcases Nat.lt_trichotomy x y with hxy | hxy | hxy
  · have := pair_le_sum (fun x => selBit w r x) (σ + 1) x y hxy (by omega)
    omega
  · exact hxy
  · have := pair_le_sum (fun x => selBit w r x) (σ + 1) y x hxy (by omega)
    omega

/-- The decoded letter of each row is exactly the `x ≤ σ` whose one-hot bit is set:
`some x` for a real letter `x < σ`, `none` for the padding letter `σ`. -/
theorem sat_letter_spec (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w) (hσ : σ + 1 < p61)
    {r : Nat} (hr : r < 1 <<< logRows) :
    (nfaLetterAt σ w r = none ↔ selBit w r σ = 1) ∧
      ∀ x : Fin σ, nfaLetterAt σ w r = some x ↔ selBit w r x.val = 1 := by
  refine ⟨⟨fun hl => ?_, fun hpad => ?_⟩, fun x => ⟨fun hl => ?_, fun hx => ?_⟩⟩
  · have hzero : ∀ x : Fin σ, selBit w r x.val = 0 := by
      intro x
      have hne := List.find?_eq_none.mp hl x (List.mem_finRange x)
      have hb := sat_sel_bit h hr (Nat.le_of_lt x.isLt)
      simp only [beq_iff_eq] at hne
      omega
    have hsum := sat_onehot h hσ hr
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton] at hsum
    have hle := sum_le_of_le (fun x => selBit w r x) 0 (List.range σ) (fun x hx =>
      Nat.le_of_eq (hzero ⟨x, List.mem_range.mp hx⟩))
    rw [Nat.mul_zero] at hle
    omega
  · apply List.find?_eq_none.mpr
    intro x _ hx
    have := sat_sel_unique h hσ hr (Nat.le_of_lt x.isLt) (Nat.le_refl σ) (beq_iff_eq.mp hx) hpad
    exact absurd x.isLt (by omega)
  · simpa only [beq_iff_eq] using List.find?_some hl
  · cases hl : nfaLetterAt σ w r with
    | none =>
      have := List.find?_eq_none.mp hl x (List.mem_finRange x)
      simp only [beq_iff_eq] at this
      exact absurd hx this
    | some y =>
      have hy : selBit w r y.val = 1 := by simpa only [beq_iff_eq] using List.find?_some hl
      exact congrArg some (Fin.ext (sat_sel_unique h hσ hr (Nat.le_of_lt y.isLt)
        (Nat.le_of_lt x.isLt) hy hx))

end
/-- **Soundness of `compileNfaAbsenceDescriptor`**: a satisfying assignment certifies that the
committed word (padding dropped) is not in `L(A)`. -/
theorem compileNfaAbsenceDescriptor_sound {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat)
    (hRows : logRows ≤ 60) (hSize : (σ + 1) * n < p61)
    (pub w : TableAssignment) (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w) :
    ¬ A.Lang (nfaWord σ logRows w) := by
  intro hL
  have hn1 : 1 ≤ n := by
    obtain ⟨q, _⟩ := hL
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) q.isLt
  have hσ : σ + 1 < p61 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hn1) hSize
  have hn : n < p61 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left n (Nat.succ_pos σ)) hSize
  refine trace_absent A (1 <<< logRows) (one_le_T logRows) (nfaLetterAt σ w) (curBit w) (nxtBit w)
    ?_ ?_ ?_ ?_ ?_ hL
  · intro r hr hl q hc
    have hpadBit : selBit w r σ = 1 := (sat_letter_spec h hσ hr).1.mp hl
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (sat_nxt_bit h hr q.isLt) with h0 | h1
    · have := sat_close h hSize hr q h0 (Nat.le_refl σ) hpadBit (mem_preds_pad A q)
      omega
    · exact h1
  · intro r hr x hl q r' hc he
    have hsel : selBit w r x.val = 1 := ((sat_letter_spec h hσ hr).2 x).mp hl
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (sat_nxt_bit h hr r'.isLt) with h0 | h1
    · have := sat_close h hSize hr r' h0 (Nat.le_of_lt x.isLt) hsel (mem_preds_edge A r' q x he)
      omega
    · exact h1
  · intro r hr q
    exact sat_chain h (T_lt_p61 hRows) hr q.isLt
  · intro q hq
    exact sat_init h hn q hq
  · intro q hq
    rw [sat_final h hn q hq]
    decide

/-! ### Emitted instances -/

theorem nfaKthFromEnd_shape :
    nfaKthFromEndDescriptor.polyGates.length = 72 ∧
    (nfaKthFromEndDescriptor.tables.map fun t => t.columns.length) = [50, 4] ∧
    nfaKthFromEndDescriptor.linmemBuses.length = 1 := by decide

theorem nfaAkia_shape :
    nfaAkiaDescriptor.polyGates.length = 36 ∧
    (nfaAkiaDescriptor.tables.map fun t => t.columns.length) = [27, 4] ∧
    nfaAkiaDescriptor.linmemBuses.length = 1 := by decide

theorem nfaKthFromEnd_sound (pub w : TableAssignment) (h : Sat nfaKthFromEndDescriptor pub w) :
    ¬ (kthFromEndNfa 20).Lang (nfaWord 2 6 w) :=
  compileNfaAbsenceDescriptor_sound _ 6 (by decide) (by decide) pub w h

theorem nfaAkia_sound (pub w : TableAssignment) (h : Sat nfaAkiaDescriptor pub w) :
    ¬ akiaNfa.Lang (nfaWord 5 7 w) :=
  compileNfaAbsenceDescriptor_sound _ 7 (by decide) (by decide) pub w h

/-! ### Mutation: without the `close_*` gates the certificate forges absence -/

/-- One state, one letter, everything initial, accepting and connected: `L = Σ*`. -/
def allNfa : Nfa (Fin 1) 1 := ⟨fun _ => true, fun _ => true, fun _ _ _ => true⟩

/-- `compileNfaAbsenceDescriptor` with every `close_*` gate dropped. -/
def noCloseDescriptor {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) : CanonicalDescriptor :=
  { compileNfaAbsenceDescriptor A logRows with
    polyGates := (compileNfaAbsenceDescriptor A logRows).polyGates.filter
      fun g => !g.name.startsWith "close_" }

/-- One row reading letter `0` with `cur = {0}`, `nxt = ∅`; the boundary limbs close the bus. -/
def forgedWitness : TableAssignment := fun tbl col r =>
  if tbl == "step" && r == 0 && (col == "s0" || col == "c0") then Fp61.ofNat 1
  else if tbl == "bnd" && col == "limb0" && r == 0 then Fp61.ofNat 1
  else Fp61.ofNat 0

#tooth tooth_nfa_missing_close_forges_absence :
    Sat (noCloseDescriptor allNfa 0) forgedWitness forgedWitness ∧
      allNfa.Lang (nfaWord 1 0 forgedWitness) ∧
      ¬ Sat (compileNfaAbsenceDescriptor allNfa 0) forgedWitness forgedWitness :=
  ⟨by decide +kernel, ⟨0, rfl, by
    have hw : nfaWord 1 0 forgedWitness = [0] := by decide +kernel
    rw [hw]; exact .step (r := 0) rfl (.done rfl)⟩, by decide +kernel⟩
end Dsig.Emit.Certs.Sound
