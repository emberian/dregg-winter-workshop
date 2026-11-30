/-
# `Dsig.Piop.PiopSoundBal` — the balance check on true roots, and a bus clause of the run

In an accepting run of `verify` every bus root the balance check folds comes from the GKR of
its term's table (`rootOf` looks it up in the GKR outputs). If no table touching bus `bi` has
a top message with roots other than the true trees' (`BusBad` false), those roots are the
true roots `upN (leafTab …) n 0`, and the balance passing is `BalEvent` on the bus's rows
(`busRows`: numerator and tuple of each term on each row of the true columns) at the first two
challenges (`runGood_bal`).

`verify_bus_sound` is the union of the two ways a run of an unbalanced bus can pass:
a table of the bus with false roots (`verify_gkr_sound`, per table) or true roots on which the
balance event holds (`logup_count`, on `alpha`, `beta`).
-/
import Dsig.Piop.PiopSoundBus

namespace Dsig.Piop.Verifier

open Dsig.Ir Dsig.Piop.Twist CommRingOps LawfulCommRing LawfulIntegralDomain

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ## 1. Every output of a `mapM'` comes from one of its elements -/

section Mem

variable {F : Type}

theorem mapM'_mem {α β : Type} (f : α → ISt F → Except Err (List β × ISt F)) (cf mf : α → Nat)
    (hf : ∀ x s s' o, f x s = .ok (o, s') → Adv (cf x) (mf x) s s') :
    ∀ (l : List α) (s s' : ISt F) (o : List β), mapM' f l s = .ok (o, s') → ∀ y ∈ o,
      ∃ l1 x l2, l = l1 ++ x :: l2 ∧ ∃ s1 s2 ox, Adv (l1.map cf).sum (l1.map mf).sum s s1 ∧
        f x s1 = .ok (ox, s2) ∧ y ∈ ox
  | [], s, s', o, h, y, hy => by cases h; cases hy
  | x :: l, s, s', o, h, y, hy => by
    unfold mapM' at h
    obtain ⟨⟨a, s1⟩, h1, h⟩ := bind_ok h
    obtain ⟨⟨b, s2⟩, h2, h⟩ := bind_ok h
    cases h
    rcases List.mem_append.mp hy with hy | hy
    · exact ⟨[], x, l, rfl, s, s1, a, adv_refl s, h1, hy⟩
    · obtain ⟨l1, z, l2, rfl, t1, t2, oz, hadv, hz, hyz⟩ := mapM'_mem f cf mf hf l s1 s' b h2 y hy
      exact ⟨x :: l1, z, l2, rfl, t1, t2, oz,
        adv_eq (adv_trans (hf x s s1 a h1) hadv) (by simp) (by simp), hz, hyz⟩

theorem mem_zip_map {α β : Type} (g : α → β) : ∀ (l : List α) (a : α) (b : β),
    (a, b) ∈ l.zip (l.map g) → b = g a
  | [], _, _, h => by cases h
  | x :: l, a, b, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · rfl
    · exact mem_zip_map g l a b h

end Mem

/-! ## 2. The roots a GKR step outputs, and the balance check -/

section Roots

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F) (P : List F → Nat → List F)
  (d : CanonicalDescriptor) (pub C : TableAssignment) (deferred : List (Nat × Nat))

/-- A GKR step outputs its terms zipped with the roots of the first message it receives. -/
theorem gkrV_rs (alpha : F) (bp : List F) (ti : Nat) {s s' : ISt F}
    {rs : List ((Nat × Nat) × (F × F))} {cls : List (Claim F)}
    (h : gkrV ι (interactive P) d pub deferred alpha bp ti s = .ok ((rs, cls), s')) :
    rs = (termsOf d ti).zip (roots (P s.pre s.k) (termsOf d ti).length) := by
  unfold gkrV at h
  obtain ⟨⟨top, s1⟩, h1, h⟩ := bind_ok h
  rw [interactive_recv] at h1
  by_cases hl : (P s.pre s.k).length = 4 * (termsOf d ti).length
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hl)] at h1
    cases h1
    obtain ⟨⟨mu, s2⟩, h2, h⟩ := bind_ok h
    obtain ⟨⟨⟨leaves, pt⟩, s3⟩, h3, h⟩ := bind_ok h
    obtain ⟨⟨⟨value, cls'⟩, s4⟩, h4, h⟩ := bind_ok h
    dsimp only at h
    split at h
    · injection h with h
      injection h with h _
      injection h with h _
      exact h.symm
    · cases h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hl)] at h1
    cases h1

theorem mem_termsOf {ti bi k : Nat} (h : (bi, k) ∈ termsOf d ti) :
    (termAt d (bi, k)).table = ti := by
  simp only [termsOf, List.mem_flatten, List.mem_map] at h
  obtain ⟨_, ⟨⟨b, bi'⟩, hb, rfl⟩, hbk⟩ := h
  simp only [List.mem_map, List.mem_filter] at hbk
  obtain ⟨⟨tm, k'⟩, ⟨htm, hti⟩, he⟩ := hbk
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [List.mk_mem_zipIdx_iff_getElem?] at hb htm
  simp only [beq_iff_eq] at hti
  unfold termAt
  simp only [List.getD_eq_getElem?_getD, hb, Option.getD_some, htm]
  exact hti

/-- **What a passing balance check says of one bus**: its folded roots have a nonzero
denominator and a zero numerator. -/
theorem balance_ok {rootOf : Nat → Nat → F × F} {bs : List (List Term)}
    (h : balance rootOf bs = .ok ()) (bi : Nat) (hbi : bi < bs.length) :
    (fracFold ((List.range (bs.getD bi []).length).map (rootOf bi))).2 ≠ zero ∧
    (fracFold ((List.range (bs.getD bi []).length).map (rootOf bi))).1 = zero := by
  unfold balance at h
  have hmem : (bs.getD bi [], bi) ∈ bs.zipIdx := by
    rw [List.mk_mem_zipIdx_iff_getElem?, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbi]
    rfl
  dsimp only at h
  split at h
  · cases h
  · rename_i hnone
    rw [List.find?_eq_none] at hnone
    have hx := hnone _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)
    simp only [decide_eq_true_eq] at hx
    refine ⟨hx, ?_⟩
    split at h
    · rename_i hub
      rw [List.isEmpty_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at hub
      have := hub _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)
      simpa using this
    · cases h

/-- `balance_ok` for a lookup that is `R` wherever its denominator is nonzero. -/
theorem balance_ok_of {rootOf R : Nat → Nat → F × F} {bs : List (List Term)}
    (h : balance rootOf bs = .ok ()) (bi : Nat) (hbi : bi < bs.length)
    (hR : ∀ k, k < (bs.getD bi []).length → (rootOf bi k).2 ≠ zero → rootOf bi k = R bi k) :
    (fracFold ((List.range (bs.getD bi []).length).map (R bi))).2 ≠ zero ∧
    (fracFold ((List.range (bs.getD bi []).length).map (R bi))).1 = zero := by
  obtain ⟨hden, hnum⟩ := balance_ok h bi hbi
  obtain ⟨hall, -⟩ := fracFold_frac _ hden
  have e : (List.range (bs.getD bi []).length).map (rootOf bi)
      = (List.range (bs.getD bi []).length).map (R bi) :=
    List.map_congr_left (fun k hk => hR k (List.mem_range.mp hk)
      (hall _ (List.mem_map.mpr ⟨k, hk, rfl⟩)))
  rw [e] at hden hnum
  exact ⟨hden, hnum⟩

end Roots

/-! ## 3. True roots and the bus's rows -/

section Rows

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F)
  (d : CanonicalDescriptor) (pub C : TableAssignment) (deferred : List (Nat × Nat))

theorem tupleSum_scale (v : EmitExpr → F) (x : F) : ∀ (es : List EmitExpr) (pw : List F),
    ((es.zip (pw.map (mul x))).map (fun (e, b) => mul b (v e))).foldr add zero
      = mul x (((es.zip pw).map (fun (e, b) => mul b (v e))).foldr add zero)
  | [], _ => (mul_zero _).symm
  | _ :: _, [] => (mul_zero _).symm
  | e :: es, b :: pw => by
    simp only [List.map_cons, List.zip_cons_cons, List.foldr_cons]
    rw [tupleSum_scale v x es pw, left_distrib, mul_assoc]

/-- The leaf's denominator sum over `powers beta n` is the compressed tuple, for a tuple of at
most `n` entries. -/
theorem tupleSum_powers (v : EmitExpr → F) (x : F) : ∀ (es : List EmitExpr) (n : Nat),
    es.length ≤ n →
    ((es.zip (powers x n)).map (fun (e, b) => mul b (v e))).foldr add zero = comp (es.map v) x
  | [], _, _ => rfl
  | e :: es, 0, h => absurd h (by simp)
  | e :: es, n + 1, h => by
    simp only [powers, List.zip_cons_cons, List.map_cons, List.foldr_cons]
    rw [one_mul, tupleSum_scale, tupleSum_powers v x es n (by simp at h; omega)]
    rfl

theorem termAt_mem (bi k : Nat) (hbi : bi < (buses d).length)
    (hk : k < ((buses d).getD bi []).length) : termAt d (bi, k) ∈ (buses d).flatten := by
  unfold termAt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbi, Option.getD_some] at hk ⊢
  rw [List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.mem_flatten.mpr ⟨_, List.getElem_mem hbi, List.getElem_mem hk⟩

theorem tuple_le_maxArity (bi k : Nat) (hbi : bi < (buses d).length)
    (hk : k < ((buses d).getD bi []).length) : (termAt d (bi, k)).tuple.length ≤ maxArity d :=
  le_foldr_max (fun tm => tm.tuple.length) _ _ (termAt_mem d bi k hbi hk)

/-- Row `x` of table `ti`'s true columns, by column name. -/
def rowEnv (ti x : Nat) : String → F := fun nm =>
  colTab ι d pub C deferred ti (colIdx (d.tables.getD ti ⟨"", 0, []⟩) nm) x

/-- The rows of bus `bi`: for each term, on each row of its table, the numerator and the tuple
read on the true columns. -/
def busRows (bi : Nat) : List (F × List F) :=
  (List.range ((buses d).getD bi []).length).flatMap (fun k =>
    (List.range (2 ^ (d.tables.getD (termAt d (bi, k)).table ⟨"", 0, []⟩).logRows)).map (fun x =>
      (evalF ι (rowEnv ι d pub C deferred (termAt d (bi, k)).table x) (termAt d (bi, k)).num,
       (termAt d (bi, k)).tuple.map (evalF ι (rowEnv ι d pub C deferred (termAt d (bi, k)).table x)))))

/-- The root of term `k` of bus `bi`'s true tree. -/
def trueRoot (alpha : F) (bp : List F) (bi k : Nat) : F × F :=
  upN (leafTab ι d pub C deferred alpha bp (termAt d (bi, k)).table (bi, k))
    (d.tables.getD (termAt d (bi, k)).table ⟨"", 0, []⟩).logRows 0

theorem sumF_range (f : Nat → F) : ∀ n, sumF ((List.range n).map f) = sumTo f n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, sumF_append, sumF_range f n]
    show add (sumTo f n) (add (f n) zero) = add (sumTo f n) (f n)
    rw [add_zero]

theorem sumF_flatMap {α β : Type} (g : β → F) (f : α → List β) : ∀ l : List α,
    sumF ((l.flatMap f).map g) = sumF (l.map (fun a => sumF ((f a).map g)))
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.map_append, sumF_append, sumF_flatMap g f l]
    rfl

/-- **Balance on true roots is the balance event.** If bus `bi`'s true roots fold to a nonzero
denominator and a zero numerator, no row's compressed tuple is `alpha` and the rows'
fractions sum to zero. -/
theorem bal_of_fold (alpha beta : F) (bi : Nat) (hbi : bi < (buses d).length)
    (hden : (fracFold ((List.range ((buses d).getD bi []).length).map
        (trueRoot ι d pub C deferred alpha (powers beta (maxArity d)) bi))).2 ≠ zero)
    (hnum : (fracFold ((List.range ((buses d).getD bi []).length).map
        (trueRoot ι d pub C deferred alpha (powers beta (maxArity d)) bi))).1 = zero) :
    BalEvent (busRows ι d pub C deferred bi) alpha beta := by
  obtain ⟨hall, hfv⟩ := fracFold_frac _ hden
  have hfv0 : fv (fracFold ((List.range ((buses d).getD bi []).length).map
      (trueRoot ι d pub C deferred alpha (powers beta (maxArity d)) bi))) = zero := by
    unfold fv; rw [hnum, zero_mul]
  have hk : ∀ k, k < ((buses d).getD bi []).length →
      (∀ y, y < 2 ^ (d.tables.getD (termAt d (bi, k)).table ⟨"", 0, []⟩).logRows →
        (leafTab ι d pub C deferred alpha (powers beta (maxArity d)) (termAt d (bi, k)).table
          (bi, k) y).2 ≠ zero) ∧
      fv (trueRoot ι d pub C deferred alpha (powers beta (maxArity d)) bi k)
        = sumTo (fun y => fv (leafTab ι d pub C deferred alpha (powers beta (maxArity d))
            (termAt d (bi, k)).table (bi, k) y))
          (2 ^ (d.tables.getD (termAt d (bi, k)).table ⟨"", 0, []⟩).logRows) := by
    intro k hk
    have := upN_frac _ _ 0 (hall _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))
    simpa only [Nat.zero_mul, Nat.zero_add, trueRoot] using this
  have hleaf : ∀ k, k < ((buses d).getD bi []).length → ∀ y,
      leafTab ι d pub C deferred alpha (powers beta (maxArity d)) (termAt d (bi, k)).table (bi, k) y
        = (evalF ι (rowEnv ι d pub C deferred (termAt d (bi, k)).table y) (termAt d (bi, k)).num,
           sub alpha (comp ((termAt d (bi, k)).tuple.map
             (evalF ι (rowEnv ι d pub C deferred (termAt d (bi, k)).table y))) beta)) := by
    intro k hk y
    unfold leafTab leaf
    rw [tupleSum_powers _ _ _ _ (tuple_le_maxArity d bi k hbi hk)]
    rfl
  refine ⟨?_, ?_⟩
  · intro r hr
    simp only [busRows, List.mem_flatMap, List.mem_map, List.mem_range] at hr
    obtain ⟨k, hk', y, hy, rfl⟩ := hr
    intro e
    apply (hk k hk').1 y hy
    rw [hleaf k hk' y]
    show sub alpha _ = zero
    rw [← e]
    exact sub_self _
  · unfold busRows
    rw [sumF_flatMap, ← hfv0, hfv, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k hk'
    have hk' := List.mem_range.mp hk'
    show _ = fv (trueRoot ι d pub C deferred alpha (powers beta (maxArity d)) bi k)
    rw [(hk k hk').2, ← sumF_range, List.map_map]
    congr 1
    apply List.map_congr_left
    intro y _
    simp only [Function.comp, hleaf k hk' y, fv]

end Rows

/-! ## 4. The balance check in the whole run -/

section RunBal

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F) (P : List F → Nat → List F)
  (d : CanonicalDescriptor) (pub C : TableAssignment) (deferred : List (Nat × Nat))

/-- Table `ti` has a term of bus `bi`. -/
def relevant (bi ti : Nat) : Bool := (termsOf d ti).any (fun bk => bk.1 == bi)

/-- Some GKR table with a term of bus `bi` has a top message whose roots are not the true
trees'. -/
def BusBad (bi : Nat) (u : List F) : Bool :=
  (List.range (gkrTables d).length).any (fun i =>
    relevant d bi ((gkrTables d).getD i 0) &&
    GkrBad ι P d pub C deferred ((gkrTables d).take i) ((gkrTables d).getD i 0)
      (u.take (gkrOff d ((gkrTables d).take i))))

theorem take_getD_of_split (L l1 l2 : List Nat) (x : Nat) (h : L = l1 ++ x :: l2) :
    L.take l1.length = l1 ∧ L.getD l1.length 0 = x ∧ l1.length < L.length := by
  subst h
  refine ⟨List.take_left, ?_, by simp⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- **Balance on true roots in a run.** In a run that accepts with its claims holding on `C`,
if every GKR table with a term of bus `bi` has true roots (`BusBad` false), the bus's rows
satisfy the balance event at the first two challenges. -/
theorem runGood_bal (u : List F) (bi : Nat) (hbi : bi < (buses d).length)
    (h : RunGood ι P d pub C deferred u = true) (hb : BusBad ι P d pub C deferred bi u = false) :
    BalEvent (busRows ι d pub C deferred bi) (u.getD 0 zero) (u.getD 1 zero) := by
  unfold RunGood at h
  generalize hv : verify ι (interactive P) d pub deferred ⟨[], u, 0⟩ = v at h
  rcases v with e | cls
  · cases h
  unfold verify at hv
  dsimp only at hv
  split at hv
  · obtain ⟨_, h, _⟩ := bind_ok hv; cases h
  obtain ⟨s0, h0, hv⟩ := bind_ok hv
  rw [blobs_interactive] at h0
  cases h0
  obtain ⟨⟨alpha, s1⟩, h1, hv⟩ := bind_ok hv
  obtain ⟨⟨beta, s2⟩, h2, hv⟩ := bind_ok hv
  dsimp only at hv
  obtain ⟨⟨zcl, s3⟩, h3, hv⟩ := bind_ok hv
  obtain ⟨⟨gk, s4⟩, h4, hv⟩ := bind_ok hv
  obtain ⟨_, _, hv⟩ := bind_ok hv
  obtain ⟨_, hbal, _⟩ := bind_ok hv
  have hzc := mapM'_adv (zerocheckV ι (interactive P) d pub deferred) (zcC d) (zcM d)
    (fun x s s' o h => zerocheckV_adv ι P d pub deferred x h) _ _ _ _ h3
  obtain ⟨ha1, hs1⟩ := draw_adv P h1
  obtain ⟨ha2, hs2⟩ := draw_adv P h2
  have h12 := adv_trans ha1 ha2
  obtain ⟨_, rfl⟩ := ha1
  obtain ⟨_, rfl⟩ := ha2
  have hu0 : u.getD 0 zero = alpha := by
    cases u with
    | nil => simp at hs1
    | cons a u => simp at hs1; simp [hs1]
  have hu1 : u.getD 1 zero = beta := by
    cases u with
    | nil => simp at hs1
    | cons a u =>
      cases u with
      | nil => simp at hs2
      | cons b u => simp at hs2; simp [hs2]
  rw [hu0, hu1]
  -- every root the GKRs output for bus `bi` is a true root
  have hent : ∀ e ∈ gk.flatMap Prod.fst, e.1.1 = bi →
      e.2 = trueRoot ι d pub C deferred alpha (powers beta (maxArity d)) e.1.1 e.1.2 := by
    intro e he hebi
    obtain ⟨y, hy, hey⟩ := List.mem_flatMap.mp he
    obtain ⟨l1, x, l2, hL, t1, t2, ox, hadv, hx, hyox⟩ := mapM'_mem
      (gkrStep ι P d pub deferred alpha (powers beta (maxArity d))) (gkrC d) (gkrM d)
      (fun x s s' o h => gkrStep_adv ι P d pub deferred _ _ x s s' o h) _ _ _ _ h4 y hy
    unfold gkrStep at hx
    obtain ⟨⟨⟨rs, cls'⟩, t3⟩, h5, hx⟩ := bind_ok hx
    cases hx
    rcases List.mem_singleton.mp hyox with rfl
    have hrs := gkrV_rs ι P d pub deferred _ _ x h5
    rw [hrs] at hey
    have hmem : e.1 ∈ termsOf d x := List.of_mem_zip hey |>.1
    have htab : (termAt d (e.1.1, e.1.2)).table = x := mem_termsOf d hmem
    obtain ⟨htake, hget, hlt⟩ := take_getD_of_split _ _ _ _ hL
    have hrel : relevant d bi x = true := List.any_eq_true.mpr ⟨e.1, hmem, by simp [hebi]⟩
    have hgb : GkrBad ι P d pub C deferred l1 x (u.take (gkrOff d l1)) = false := by
      have := List.any_eq_false.mp hb l1.length (List.mem_range.mpr hlt)
      rw [htake, hget, hrel, Bool.true_and] at this
      simpa using this
    have ha := adv_trans (adv_trans h12 hzc) hadv
    obtain ⟨hal, rfl⟩ := ha
    have eo : 1 + 1 + ((zcTables d).map (zcC d)).sum + (l1.map (gkrC d)).sum = gkrOff d l1 := by
      unfold gkrOff; omega
    have ek : 0 + 0 + ((zcTables d).map (zcM d)).sum + (l1.map (gkrM d)).sum = gkrK d l1 := by
      unfold gkrK; omega
    simp only [List.nil_append, Nat.zero_add] at hey hal
    rw [show 1 + 1 + ((zcTables d).map (zcC d)).sum + (l1.map (gkrC d)).sum = gkrOff d l1 from eo,
      show ((zcTables d).map (zcM d)).sum + (l1.map (gkrM d)).sum = gkrK d l1 by
        unfold gkrK; rfl] at hey
    have hroots := of_decide_eq_false hgb
    simp only [ne_eq, Decidable.not_not] at hroots
    rw [hroots] at hey
    have ho : 2 ≤ gkrOff d l1 := by unfold gkrOff; omega
    have hg0 : (u.take (gkrOff d l1)).getD 0 zero = alpha := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
        ← List.getD_eq_getElem?_getD, hu0]
    have hg1 : (u.take (gkrOff d l1)).getD 1 zero = beta := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
        ← List.getD_eq_getElem?_getD, hu1]
    rw [hg0, hg1] at hey
    unfold trueRoots leafTabs at hey
    rw [List.map_map] at hey
    have := mem_zip_map _ _ _ _ hey
    rw [this]
    unfold trueRoot
    rw [htab]
    rfl
  obtain ⟨hden, hnum⟩ := balance_ok_of (R := trueRoot ι d pub C deferred alpha
      (powers beta (maxArity d))) hbal bi (by simpa using hbi) (by
    intro k _ hd
    dsimp only at hd ⊢
    generalize hf : (gk.flatMap Prod.fst).find? (fun x => x.1 == (bi, k)) = o at hd ⊢
    rcases o with _ | ⟨bk, r⟩
    · exact absurd rfl hd
    · have hm := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [beq_iff_eq] at hp
      have := hent _ hm (by rw [hp])
      show r = _
      simp only at this
      rw [this, hp])
  exact bal_of_fold ι d pub C deferred alpha beta bi hbi hden hnum

end RunBal

/-! ## 5. The bus clause of the run -/

section BusClause

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F) (P : List F → Nat → List F)
  (d : CanonicalDescriptor) (pub C : TableAssignment) (deferred : List (Nat × Nat))

theorem flatMap_single_map {α : Type} (a : α) : ∀ T : List α,
    (T.flatMap (fun r => [[r]])).map (fun rs => a :: rs) = T.map (fun b => [a, b])
  | [] => rfl
  | b :: T => by simp only [List.flatMap_cons, List.map_append, List.map_cons, flatMap_single_map a T]; rfl

theorem tuples_two {α : Type} (S : List α) :
    tuples S 2 = S.flatMap (fun a => S.map (fun b => [a, b])) := by
  show S.flatMap (fun r => (S.flatMap (fun r' => [[r']])).map (fun rs => r :: rs)) = _
  congr 1
  funext a
  exact flatMap_single_map a S

/-- **The balance event on the first two challenges of a run.** -/
theorem bal_count (S : List F) (hS : S.Nodup) (rows : List (F × List F)) (A : Nat)
    (hA : ∀ r ∈ rows, r.2.length = A) (t : List F) (ht : t.length = A) (hW : tupleW rows t ≠ zero)
    (n : Nat) (hn : 2 ≤ n) :
    ((tuples S n).filter (fun u => decide (BalEvent rows (u.getD 0 zero) (u.getD 1 zero)))).length
        * S.length
      ≤ (rows.length * (A - 1) + (rows.length - 1)) * S.length ^ n := by
  have hn' : n = 0 + 2 + (n - 2) := by omega
  rw [hn']
  apply count_middle S 0 2 (n - 2) _ _
    (fun _ _ y => decide (BalEvent rows (y.getD 0 zero) (y.getD 1 zero)))
  · intro x y z hx hy _ hg
    have hyl := tuples_length S 2 y hy
    have hx0 : x = [] := by simpa [tuples] using hx
    subst hx0
    simp only [decide_eq_true_eq] at hg ⊢
    rw [List.nil_append,
      getD_append_left' y z 0 zero (by omega), getD_append_left' y z 1 zero (by omega)] at hg
    exact hg
  · intro _ _
    rw [tuples_two]
    have := logup_count S hS rows A hA t ht hW
    have := Nat.mul_le_mul_right S.length this
    rw [Nat.mul_assoc, ← Nat.pow_two] at this
    exact this

theorem filter_split_le {α : Type} (S : List α) (p q : α → Bool) :
    (S.filter p).length
      ≤ (S.filter (fun x => p x && q x)).length + (S.filter (fun x => p x && !q x)).length := by
  induction S with
  | nil => simp
  | cons x S ih => simp only [List.filter_cons]; cases p x <;> cases q x <;> simp <;> omega

theorem sum_mul_le_sum {β : Type} (f g : β → Nat) (m M : Nat) : ∀ l : List β,
    (∀ x ∈ l, f x * m ≤ g x * M) → (l.map f).sum * m ≤ (l.map g).sum * M
  | [], _ => by simp
  | x :: l, h => by
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (sum_mul_le_sum f g m M l (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem sum_range_getD (L : List Nat) (f : Nat → Nat) :
    ((List.range L.length).map (fun i => f (L.getD i 0))).sum = (L.map f).sum := by
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa using h1), Option.getD_some]

/-- The GKR error of table `ti`: `1 + Σ_{m=1}^{n-1} (2K + 3m)`. -/
def gkrErr (ti : Nat) : Nat :=
  1 + gkrLE (termsOf d ti).length ((d.tables.getD ti ⟨"", 0, []⟩).logRows - 1) 1

/-- The GKR error of the tables with a term of bus `bi`. -/
def busGkrErr (bi : Nat) : Nat :=
  ((gkrTables d).map (fun ti => if relevant d bi ti then gkrErr d ti else 0)).sum

/-- **The bus clause of `piop_sound`.** If the rows of bus `bi` (one arity `A`) have a tuple
`t` whose total weight is nonzero, then for any prover the runs of `verify` that accept with
every output claim holding on `C` number at most
`Σ_{ti with a term of bi} (1 + Σ_{m=1}^{n_ti-1} (2 K_ti + 3m)) + M (A - 1) + M - 1` of `|S|`,
`M` the bus's rows: either a GKR of the bus has false roots (`verify_gkr_sound`) or the
balance event holds on the true rows (`logup_count`). -/
theorem verify_bus_sound (hι : NodeEmb ι) (S : List F) (hS : S.Nodup) (bi : Nat)
    (hbi : bi < (buses d).length)
    (hN : ∀ ti ∈ gkrTables d, 1 ≤ (d.tables.getD ti ⟨"", 0, []⟩).logRows)
    (haff : ∀ ti ∈ gkrTables d, ∀ bk ∈ termsOf d ti, TermAffine (termAt d bk))
    (A : Nat) (hA : ∀ r ∈ busRows ι d pub C deferred bi, r.2.length = A)
    (t : List F) (ht : t.length = A) (hW : tupleW (busRows ι d pub C deferred bi) t ≠ zero) :
    ((tuples S (numChallenges d)).filter (RunGood ι P d pub C deferred)).length * S.length
      ≤ (busGkrErr d bi + ((busRows ι d pub C deferred bi).length * (A - 1)
          + ((busRows ι d pub C deferred bi).length - 1))) * S.length ^ numChallenges d := by
  let L := gkrTables d
  let T := tuples S (numChallenges d)
  let G := RunGood ι P d pub C deferred
  let Bd := BusBad ι P d pub C deferred bi
  let Bi : Nat → List F → Bool := fun i u =>
    G u && (relevant d bi (L.getD i 0) &&
      GkrBad ι P d pub C deferred (L.take i) (L.getD i 0) (u.take (gkrOff d (L.take i))))
  have hsplit := filter_split_le T G Bd
  -- the runs with a false root
  have hbad : (T.filter (fun u => G u && Bd u)).length
      ≤ ((List.range L.length).map (fun i => (T.filter (Bi i)).length)).sum := by
    refine Nat.le_trans (length_filter_mono _ _ _ ?_) (filter_any_le T Bi (List.range L.length))
    intro u _ hu
    simp only [Bool.and_eq_true] at hu
    obtain ⟨hg, hb⟩ := hu
    obtain ⟨i, hi, hbi'⟩ := List.any_eq_true.mp hb
    exact List.any_eq_true.mpr ⟨i, hi, by simp only [Bi, hg, Bool.true_and]; exact hbi'⟩
  have hbadB : ((List.range L.length).map (fun i => (T.filter (Bi i)).length)).sum * S.length
      ≤ busGkrErr d bi * S.length ^ numChallenges d := by
    unfold busGkrErr
    rw [← sum_range_getD (gkrTables d) (fun ti => if relevant d bi ti then gkrErr d ti else 0)]
    apply sum_mul_le_sum
    intro i hi
    have hi := List.mem_range.mp hi
    have hL : L = L.take i ++ L.getD i 0 :: L.drop (i + 1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      rw [List.getElem_cons_drop]
      exact (List.take_append_drop i L).symm
    by_cases hrel : relevant d bi (L.getD i 0) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hrel)]
      have hmem : L.getD i 0 ∈ gkrTables d := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi
      have := verify_gkr_sound ι P d pub C deferred hι S hS (L.take i) (L.drop (i + 1)) (L.getD i 0)
        hL (hN _ hmem) (haff _ hmem)
      refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ ?_)) this
      intro u _ hu
      simp only [Bi, hrel, Bool.true_and, Bool.and_eq_true] at hu ⊢
      exact hu
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hrel)]
      rw [List.filter_eq_nil_iff.mpr (fun u _ hu => by
        simp only [Bi, Bool.and_eq_true] at hu; exact hrel hu.2.1)]
      simp
  -- the runs with true roots
  have hgood : (T.filter (fun u => G u && !Bd u)).length
      ≤ (T.filter (fun u => decide (BalEvent (busRows ι d pub C deferred bi)
          (u.getD 0 zero) (u.getD 1 zero)))).length := by
    refine length_filter_mono _ _ _ (fun u _ hu => ?_)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu
    exact decide_eq_true (runGood_bal ι P d pub C deferred u bi hbi hu.1 hu.2)
  have hn2 : 2 ≤ numChallenges d := by unfold numChallenges; omega
  have hgoodB := bal_count S hS _ A hA t ht hW _ hn2
  have := Nat.mul_le_mul_right S.length hsplit
  rw [Nat.add_mul] at this ⊢
  refine Nat.le_trans this (Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_right _ hbad) hbadB)
    (Nat.le_trans (Nat.mul_le_mul_right _ hgood) hgoodB))

end BusClause

end Dsig.Piop.Verifier
