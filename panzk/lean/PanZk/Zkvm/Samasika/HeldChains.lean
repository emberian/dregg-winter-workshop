-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.CertifiedGrowth

/-!
# The chain that a party holds is viable

`Theorem2` says that the chain a producer on the rules builds a block on is as long as every block on the rules that is `delay` slots old, and is a chain of the run. Here that is said of the chain that anybody
holds who takes what it is shown by the rule, whether or not it makes a block: a staker votes for a block of the chain it holds, in slots that it did not win.

* `Run.held_viable`: whoever was shown by slot `n` what `Seen` says, and holds `tipAfter` of it, holds a viable chain.
* `CertifiedRun.held_viable`: the same above a certified block, for `tipHaving`.
-/

namespace PanZk.Zkvm.Samasika

set_option autoImplicit false

variable {β : Type} {slot : β → Nat} {W : Wins} {delay upto : Nat} {better : Nat → List β → List β → Bool}

/-- What the rule holds after the chains it was shown is a chain of the run, no later than they are. With `Run.fold`, which has its length. -/
theorem Run.fold_chain {R : Run slot W delay upto better} {near : Nat → List β → List β → Prop} (rule : Rule R near) {m : Nat} (hm : m < upto) (h : R.HeardTo m)
    {evs : List (Nat × List β)} (seen : Seen slot R.ruled R.shown delay (m + 1) evs) :
    ∀ (rest done : List (Nat × List β)) (cur : List β), evs = done ++ rest → R.chain cur → label slot cur ≤ m →
      (∀ e ∈ rest, label slot cur ≤ e.1) →
      (∀ e ∈ done, R.ruled e.2 = true → e.1 < label slot e.2 + delay → e.2.length ≤ cur.length) →
      R.chain (rest.foldl (fun cur e => if better e.1 e.2 cur then e.2 else cur) cur) ∧
        label slot (rest.foldl (fun cur e => if better e.1 e.2 cur then e.2 else cur) cur) ≤ m
  | [], _, _, _, cc, lc, _, _ => ⟨cc, lc⟩
  | e :: rest, done, cur, eq, cc, lc, lr, inv => by
    have ord : (e :: rest).Pairwise fun e e' => e.1 ≤ e'.1 := by
      have := seen.order
      rw [eq, List.pairwise_append] at this
      exact this.2.1
    obtain ⟨o1, o2⟩ := List.pairwise_cons.mp ord
    obtain ⟨et, es, el⟩ := seen.early e (eq ▸ by simp)
    have viable : (R.cut m hm h).Viable e.1 cur := by
      refine ⟨⟨cc, lc⟩, lr e (by simp), fun l' r' due => ?_⟩
      have r'' : R.ruled l' = true := by
        simp only [Run.cut, Bool.and_eq_true] at r'
        exact r'.1
      obtain ⟨e₁, m₁, rfl, t₁⟩ := seen.told l' r'' (by omega)
      rw [eq] at m₁
      rcases List.mem_append.mp m₁ with d | d
      · exact inv e₁ d r'' t₁
      · rcases List.mem_cons.mp d with d | d
        · subst d; omega
        · have := o1 e₁ d; omega
    show R.chain (rest.foldl _ (if better e.1 e.2 cur then e.2 else cur)) ∧ label slot (rest.foldl _ (if better e.1 e.2 cur then e.2 else cur)) ≤ m
    by_cases b : better e.1 e.2 cur = true
    · have nr : near e.1 e.2 cur := Classical.byContradiction fun no => by
        rw [rule.long hm h viable es el (Nat.le_of_lt_succ et) no] at b; exact absurd b (by decide)
      have len := (rule.short nr).1 b
      rw [ite_eq_left b]
      refine Run.fold_chain rule hm h seen rest (done ++ [e]) e.2 (by rw [eq, List.append_assoc]; rfl)
        (rule.alike hm h viable es el (Nat.le_of_lt_succ et) nr)
        (by omega) (fun e' he' => Nat.le_trans el (o1 e' he')) fun e' he' r' t' => ?_
      rcases List.mem_append.mp he' with d | d
      · exact Nat.le_trans (inv e' d r' t') len
      · rw [List.mem_singleton.mp d]; exact Nat.le_refl _
    · rw [ite_eq_right b]
      refine Run.fold_chain rule hm h seen rest (done ++ [e]) cur (by rw [eq, List.append_assoc]; rfl) cc lc
        (fun e' he' => lr e' (by simp [he'])) fun e' he' r' t' => ?_
      rcases List.mem_append.mp he' with d | d
      · exact inv e' d r' t'
      · rw [List.mem_singleton.mp d] at r' t' ⊢
        have r'' : (R.cut m hm h).ruled e.2 = true := by
          simp only [Run.cut, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨r', by omega⟩
        exact (rule.short (rule.close hm h viable r'' el (Nat.le_of_lt_succ et) t')).2 (Bool.eq_false_iff.mpr b)

/-- **Whoever holds what the rule takes of the chains it was shown holds a viable chain.** -/
theorem Run.held_viable {R : Run slot W delay upto better} {near : Nat → List β → List β → Prop} (rule : Rule R near) {n : Nat} (hn : n ≤ upto)
    {evs : List (Nat × List β)} (seen : Seen slot R.ruled R.shown delay n evs) : (R.tree rule).Viable n (tipAfter better evs) := by
  have dp := R.delay_pos
  cases n with
  | zero =>
    have : evs = [] := List.eq_nil_iff_forall_not_mem.mpr fun e he => absurd (seen.early e he).1 (Nat.not_lt_zero _)
    subst this
    exact ⟨R.root, Nat.le_refl _, fun l' _ due => by omega⟩
  | succ m =>
    have hm : m < upto := hn
    have h : R.HeardTo m := Run.heard rule m
    obtain ⟨c, l⟩ := Run.fold_chain rule hm h seen evs [] [] rfl R.root (Nat.zero_le _) (fun _ _ => Nat.zero_le _) (fun _ he => absurd he List.not_mem_nil)
    have all := Run.fold rule hm h seen evs [] [] rfl R.root (Nat.zero_le _) (fun _ _ => Nat.zero_le _) (fun _ he => absurd he List.not_mem_nil)
    refine ⟨c, Nat.le_succ_of_le l, fun l' r' due => ?_⟩
    obtain ⟨e, he, rfl, te⟩ := seen.told l' r' due
    exact all e he r' te

namespace Finality

variable [DecidableEq β]

/-- What was shown to a party by slot `n` is, above the certified block, what `Seen` says for the run above it. -/
theorem CertifiedRun.seen_above (R : CertifiedRun slot W delay upto better) {n : Nat} {evs : List (Nat × List β)}
    (seen : Seen slot R.ruled R.shown delay n evs) : Seen slot R.after.ruled R.after.shown delay n (aboveEvents R.cert evs) := by
  refine ⟨fun e he => ?_, ?_, fun g rg due => ?_⟩
  · obtain ⟨m, x⟩ := e
    obtain ⟨lt, sh, lb⟩ := seen.early _ (mem_aboveEvents.mp he)
    refine ⟨lt, sh, ?_⟩
    cases x with
    | nil => exact Nat.zero_le _
    | cons y x => exact lb
  · refine seen.order.filterMap _ fun a a' le c hc c' hc' => ?_
    have fst : ∀ (a c : Nat × List β),
        (if R.cert.isSuffixOf a.2 then some (a.1, a.2.take (a.2.length - R.cert.length)) else none) = some c → c.1 = a.1 := fun a c h => by
      by_cases s : R.cert.isSuffixOf a.2 = true
      · simp only [s, ↓reduceIte, Option.some.injEq] at h
        rw [← h]
      · simp only [s] at h
        cases h
    rw [fst a c hc, fst a' c' hc']
    exact le
  · simp only [CertifiedRun.after, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq] at rg
    obtain ⟨e, he, e2, lt⟩ := seen.told (g ++ R.cert) rg.1.1 (by rw [label_append R.cert rg.1.2]; exact due)
    refine ⟨(e.1, g), mem_aboveEvents.mpr (by rw [← e2]; exact he), rfl, ?_⟩
    rw [label_append R.cert rg.1.2] at lt
    exact lt

/-- **Above a certified block**: whoever holds what `tipHaving` takes of the chains it was shown holds, above the block, a viable chain of the run above it. -/
theorem CertifiedRun.held_viable (R : CertifiedRun slot W delay upto better) {near : Nat → List β → List β → Prop} (rule : Rule R.after near) {n : Nat} (hn : n ≤ upto)
    {evs : List (Nat × List β)} (seen : Seen slot R.ruled R.shown delay n evs) {x : List β} (e : tipHaving better R.cert evs = x ++ R.cert) :
    (R.after.tree rule).Viable n x := by
  have v := Run.held_viable rule hn (R.seen_above seen)
  have f := fold_above better R.cert evs []
  have : tipAfter (fun n c l => better n (c ++ R.cert) (l ++ R.cert)) (aboveEvents R.cert evs) = x := by
    unfold tipHaving at e
    rw [List.nil_append, e] at f
    exact List.append_cancel_right f
  exact this ▸ v

end Finality

#assert_std_axioms Run.fold_chain Run.held_viable Finality.CertifiedRun.seen_above Finality.CertifiedRun.held_viable

end PanZk.Zkvm.Samasika
