/-
# `Dsig.Piop.PiopSoundRun` — the whole verifier run, and its gate clause

`Dsig.Piop.PiopSound.zerocheck_sound` bounds one table's zerocheck run from any prefix. This
file places it inside `verify` on the interactive channel.

1. Every phase of the verifier consumes a static number of challenges and messages (`Adv`): on
   success it leaves `pre ++ rest` fixed and moves `c` challenges from `rest` to `pre`.
2. `zcOffset`: the zerocheck of table `ti` starts after `2 + Σ (1 + 2 n)` challenges (`alpha`,
   `beta` and the earlier zerochecks); `numChallenges d` is the whole run's count.
3. `count_middle`: a predicate on `a ++ b ++ c` that forces a predicate on `b` bounded for every
   `(a, c)` is bounded by the same fraction.
4. `verify_gate_sound`: if a gate of table `ti` fails on a row of `C`, the runs of `verify` that
   accept with their claims holding on `C` are at most `(G - 1) + n + n · deg` of `|S|`.
-/
import Dsig.Piop.PiopSound

namespace Dsig.Piop.Verifier

open Dsig.Ir Dsig.Piop.Twist CommRingOps LawfulCommRing

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ## 1. Static challenge and message counts -/

section Static

variable {F : Type}

/-- `s'` is `s` after `c` challenges and `m` messages. -/
def Adv (c m : Nat) (s s' : ISt F) : Prop :=
  c ≤ s.rest.length ∧ s' = ⟨s.pre ++ s.rest.take c, s.rest.drop c, s.k + m⟩

theorem adv_refl (s : ISt F) : Adv 0 0 s s := by
  refine ⟨Nat.zero_le _, ?_⟩
  cases s; simp

theorem adv_trans {c m c' m' : Nat} {s s' s'' : ISt F} (h1 : Adv c m s s') (h2 : Adv c' m' s' s'') :
    Adv (c + c') (m + m') s s'' := by
  obtain ⟨h1l, rfl⟩ := h1
  obtain ⟨h2l, rfl⟩ := h2
  simp only [List.length_drop] at h2l
  refine ⟨by omega, ?_⟩
  simp only [List.drop_drop, List.take_add, List.append_assoc, Nat.add_assoc]

theorem adv_eq {c m c' m' : Nat} {s s' : ISt F} (h : Adv c m s s') (hc : c = c') (hm : m = m') :
    Adv c' m' s s' := hc ▸ hm ▸ h

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

variable [LawfulField F] [DecidableEq F] (ι : Fp61 → F) (P : List F → Nat → List F)

theorem recv_adv {s s' : ISt F} {l : List UInt8} {n : Nat} {m : List F}
    (h : (interactive P).recv s l n = .ok (m, s')) : Adv 0 1 s s' := by
  rw [interactive_recv] at h
  split at h
  · cases h; refine ⟨Nat.zero_le _, ?_⟩; simp
  · cases h

theorem draw_adv {s s' : ISt F} {r : F} (h : (interactive P).draw s = .ok (r, s')) :
    Adv 1 0 s s' ∧ s.rest.head? = some r := by
  obtain ⟨pre, rest, k⟩ := s
  cases rest with
  | nil => cases h
  | cons r' rs =>
    rw [interactive_draw] at h
    cases h
    exact ⟨⟨by simp, by simp⟩, rfl⟩

theorem sumcheckV_adv (deg : Nat) : ∀ (n : Nat) (c : F) (pt : List F) (s s' : ISt F) (o : List F × F),
    sumcheckV ι (interactive P) deg n c pt s = .ok (o, s') → Adv n n s s'
  | 0, c, pt, s, s', o, h => by
    cases h; exact adv_refl s
  | n + 1, c, pt, s, s', o, h => by
    obtain ⟨⟨msg, s1⟩, h1, h⟩ := bind_ok h
    obtain ⟨⟨r, s2⟩, h2, h⟩ := bind_ok h
    have := adv_trans (adv_trans (recv_adv P h1) (draw_adv P h2).1)
      (sumcheckV_adv deg n _ _ s2 s' o h)
    exact adv_eq this (by omega) (by omega)

theorem drawN_adv : ∀ (n : Nat) (s s' : ISt F) (o : List F),
    zerocheckV.drawN (interactive P) n s = .ok (o, s') → Adv n 0 s s'
  | 0, s, s', o, h => by cases h; exact adv_refl s
  | n + 1, s, s', o, h => by
    obtain ⟨⟨r, s1⟩, h1, h⟩ := bind_ok h
    obtain ⟨⟨rs, s2⟩, h2, h⟩ := bind_ok h
    cases h
    exact adv_eq (adv_trans (draw_adv P h1).1 (drawN_adv n s1 s' rs h2)) (by omega) rfl

theorem readEvals_adv (d : CanonicalDescriptor) (pub : TableAssignment) (deferred : List (Nat × Nat))
    (ti : Nat) (refs : List Nat) (pt : List F) {s s' : ISt F} {o : (Nat → F) × List (Claim F)}
    (h : readEvals ι (interactive P) d pub deferred ti refs pt s = .ok (o, s')) : Adv 0 1 s s' := by
  unfold readEvals at h
  obtain ⟨⟨vals, s1⟩, h1, h⟩ := bind_ok h
  cases h
  exact recv_adv P h1

/-- Challenges and messages of table `ti`'s zerocheck: `1 + 2n` and `n + 1`. -/
def zcC (d : CanonicalDescriptor) (ti : Nat) : Nat :=
  1 + (d.tables.getD ti ⟨"", 0, []⟩).logRows + (d.tables.getD ti ⟨"", 0, []⟩).logRows

def zcM (d : CanonicalDescriptor) (ti : Nat) : Nat := (d.tables.getD ti ⟨"", 0, []⟩).logRows + 1

theorem zerocheckV_adv (d : CanonicalDescriptor) (pub : TableAssignment) (deferred : List (Nat × Nat))
    (ti : Nat) {s s' : ISt F} {cls : List (Claim F)}
    (h : zerocheckV ι (interactive P) d pub deferred ti s = .ok (cls, s')) :
    Adv (zcC d ti) (zcM d ti) s s' := by
  unfold zerocheckV at h
  obtain ⟨⟨g, s1⟩, h1, h⟩ := bind_ok h
  obtain ⟨⟨tau, s2⟩, h2, h⟩ := bind_ok h
  obtain ⟨⟨⟨pt, red⟩, s3⟩, h3, h⟩ := bind_ok h
  obtain ⟨⟨⟨value, cls'⟩, s4⟩, h4, h⟩ := bind_ok h
  by_cases hc : red = mul (eqPt tau pt) (gateComb ι (gatesOf d ti)
      (powers g (gatesOf d ti).length) (envOf (d.tables.getD ti ⟨"", 0, []⟩) value))
  · dsimp only at h
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
    injection h with h
    injection h with _ h
    subst h
    have := adv_trans (adv_trans (adv_trans (draw_adv P h1).1 (drawN_adv P _ _ _ _ h2))
      (sumcheckV_adv ι P _ _ _ _ _ _ _ h3)) (readEvals_adv ι P d pub deferred ti _ _ h4)
    exact adv_eq this (by unfold zcC; omega) (by unfold zcM; omega)
  · dsimp only at h; rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h; cases h

/-- Challenges and messages of the GKR layers `m, m+1, …` (`left` of them): `m + 2` and
`m + 1` per layer. -/
def gkrLC : Nat → Nat → Nat
  | 0, _ => 0
  | left + 1, m => m + 2 + gkrLC left (m + 1)

def gkrLM : Nat → Nat → Nat
  | 0, _ => 0
  | left + 1, m => m + 1 + gkrLM left (m + 1)

theorem gkrLayers_adv (ti K : Nat) : ∀ (left m : Nat) (cl : List (F × F)) (pt : List F)
    (s s' : ISt F) (o : List (F × F) × List F),
    gkrLayers ι (interactive P) ti K left m cl pt s = .ok (o, s') → Adv (gkrLC left m) (gkrLM left m) s s'
  | 0, m, cl, pt, s, s', o, h => by cases h; exact adv_refl s
  | left + 1, m, cl, pt, s, s', o, h => by
    unfold gkrLayers at h
    obtain ⟨⟨lam, s1⟩, h1, h⟩ := bind_ok h
    obtain ⟨⟨⟨sp, red⟩, s2⟩, h2, h⟩ := bind_ok h
    obtain ⟨⟨vals, s3⟩, h3, h⟩ := bind_ok h
    by_cases hc : red = mul (eqPt pt sp) (layerSum vals (powers lam (2 * K)) K)
    · dsimp only at h
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
      obtain ⟨⟨mu, s4⟩, h4, h⟩ := bind_ok h
      have := adv_trans (adv_trans (adv_trans (adv_trans (draw_adv P h1).1
        (sumcheckV_adv ι P _ _ _ _ _ _ _ h2)) (recv_adv P h3)) (draw_adv P h4).1)
        (gkrLayers_adv ti K left (m + 1) _ _ s4 s' o h)
      exact adv_eq this (by simp only [gkrLC]; omega) (by simp only [gkrLM]; omega)
    · dsimp only at h; rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h; cases h

/-- Challenges and messages of table `ti`'s term-folded GKR (`log_rows + termVars K` variables). -/
def gkrC (d : CanonicalDescriptor) (ti : Nat) : Nat :=
  1 + gkrLC ((d.tables.getD ti ⟨"", 0, []⟩).logRows + termVars (termsOf d ti).length - 1) 1

def gkrM (d : CanonicalDescriptor) (ti : Nat) : Nat :=
  1 + gkrLM ((d.tables.getD ti ⟨"", 0, []⟩).logRows + termVars (termsOf d ti).length - 1) 1 + 1

theorem gkrV_adv (d : CanonicalDescriptor) (pub : TableAssignment) (deferred : List (Nat × Nat))
    (alpha busPow : F) (bp : List F) (ti : Nat) {s s' : ISt F}
    {o : (F × F) × List (Claim F)}
    (h : gkrV ι (interactive P) d pub deferred alpha busPow bp ti s = .ok (o, s')) :
    Adv (gkrC d ti) (gkrM d ti) s s' := by
  unfold gkrV at h
  obtain ⟨⟨top, s1⟩, h1, h⟩ := bind_ok h
  obtain ⟨⟨mu, s2⟩, h2, h⟩ := bind_ok h
  obtain ⟨⟨⟨leaves, pt⟩, s3⟩, h3, h⟩ := bind_ok h
  obtain ⟨⟨⟨value, cls'⟩, s4⟩, h4, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · injection h with h
    injection h with _ h
    subst h
    have := adv_trans (adv_trans (adv_trans (recv_adv P h1) (draw_adv P h2).1)
      (gkrLayers_adv ι P _ _ _ _ _ _ _ _ _ h3)) (readEvals_adv ι P d pub deferred ti _ _ h4)
    exact adv_eq this (by unfold gkrC; omega) (by unfold gkrM; omega)
  · cases h

/-- Challenges and messages of table `ti`'s eval sum-check: `n` and `n + 2` (the sum, the rounds,
the column values). -/
def evC (d : CanonicalDescriptor) (ti : Nat) : Nat := (d.tables.getD ti ⟨"", 0, []⟩).logRows

def evM (d : CanonicalDescriptor) (ti : Nat) : Nat := (d.tables.getD ti ⟨"", 0, []⟩).logRows + 2

theorem evalTableV_adv (d : CanonicalDescriptor) (pub : TableAssignment) (deferred : List (Nat × Nat))
    (rho : F) (cw : List F) (ti : Nat) {s s' : ISt F} {o : List (F × List (Claim F))}
    (h : evalTableV ι (interactive P) d pub deferred rho cw ti s = .ok (o, s')) :
    Adv (evC d ti) (evM d ti) s s' := by
  unfold evalTableV at h
  obtain ⟨⟨sm, s1⟩, h1, h⟩ := bind_ok h
  obtain ⟨⟨⟨pt, red⟩, s2⟩, h2, h⟩ := bind_ok h
  obtain ⟨⟨⟨value, cls'⟩, s3⟩, h3, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · injection h with h
    injection h with _ h
    subst h
    have := adv_trans (adv_trans (recv_adv P h1) (sumcheckV_adv ι P _ _ _ _ _ _ _ h2))
      (readEvals_adv ι P d pub deferred ti _ _ h3)
    exact adv_eq this (by unfold evC; omega) (by unfold evM; omega)
  · cases h

/-- `mapM'` of phases with static counts: the counts add. -/
theorem mapM'_adv {α β : Type} (f : α → ISt F → Except Err (List β × ISt F)) (cf mf : α → Nat)
    (hf : ∀ x s s' o, f x s = .ok (o, s') → Adv (cf x) (mf x) s s') :
    ∀ (l : List α) (s s' : ISt F) (o : List β), mapM' f l s = .ok (o, s') →
      Adv (l.map cf).sum (l.map mf).sum s s'
  | [], s, s', o, h => by cases h; exact adv_refl s
  | x :: l, s, s', o, h => by
    unfold mapM' at h
    obtain ⟨⟨a, s1⟩, h1, h⟩ := bind_ok h
    obtain ⟨⟨b, s2⟩, h2, h⟩ := bind_ok h
    cases h
    exact adv_eq (adv_trans (hf x s s1 a h1) (mapM'_adv f cf mf hf l s1 s' b h2))
      (by simp) (by simp)

/-- **A successful `mapM'` passes through every element.** For `l = l1 ++ x :: l2`, the run of
`f x` starts at the state after `l1` and its output is part of the whole output. -/
theorem mapM'_mid {α β : Type} (f : α → ISt F → Except Err (List β × ISt F)) (cf mf : α → Nat)
    (hf : ∀ x s s' o, f x s = .ok (o, s') → Adv (cf x) (mf x) s s') (x : α) :
    ∀ (l1 l2 : List α) (s s' : ISt F) (o : List β), mapM' f (l1 ++ x :: l2) s = .ok (o, s') →
      ∃ s1 s2 ox, Adv (l1.map cf).sum (l1.map mf).sum s s1 ∧ f x s1 = .ok (ox, s2) ∧
        ∀ y ∈ ox, y ∈ o
  | [], l2, s, s', o, h => by
    unfold mapM' at h
    obtain ⟨⟨a, s1⟩, h1, h⟩ := bind_ok h
    obtain ⟨⟨b, s2⟩, h2, h⟩ := bind_ok h
    cases h
    exact ⟨s, s1, a, adv_refl s, h1, fun y hy => List.mem_append_left _ hy⟩
  | z :: l1, l2, s, s', o, h => by
    simp only [List.cons_append] at h
    unfold mapM' at h
    obtain ⟨⟨a, s1⟩, h1, h⟩ := bind_ok h
    obtain ⟨⟨b, s2⟩, h2, h⟩ := bind_ok h
    cases h
    obtain ⟨t1, t2, ox, hadv, hx, hsub⟩ := mapM'_mid f cf mf hf x l1 l2 s1 s' b h2
    refine ⟨t1, t2, ox, adv_eq (adv_trans (hf z s s1 a h1) hadv) (by simp) (by simp), hx,
      fun y hy => List.mem_append_right _ (hsub y hy)⟩

/-- Challenges and messages of the eval phase: none without an eval table, else `rho`, `λ` and
each eval table's. -/
def evalC (d : CanonicalDescriptor) : Nat :=
  if evalTables d = [] then 0 else 2 + ((evalTables d).map (evC d)).sum

def evalM (d : CanonicalDescriptor) : Nat :=
  if evalTables d = [] then 0 else ((evalTables d).map (evM d)).sum

theorem evalPhaseV_adv (d : CanonicalDescriptor) (pub : TableAssignment) (deferred : List (Nat × Nat))
    {s s' : ISt F} {o : F × List (Claim F)}
    (h : evalPhaseV ι (interactive P) d pub deferred s = .ok (o, s')) :
    Adv (evalC d) (evalM d) s s' := by
  unfold evalPhaseV at h
  unfold evalC evalM
  by_cases he : evalTables d = []
  · simp only [he, ↓reduceIte] at h ⊢
    cases h
    exact adv_refl s
  · simp only [he, ↓reduceIte] at h ⊢
    obtain ⟨⟨rho, s1⟩, h1, h⟩ := bind_ok h
    obtain ⟨⟨lam, s2⟩, h2, h⟩ := bind_ok h
    obtain ⟨⟨es, s3⟩, h3, h⟩ := bind_ok h
    cases h
    have := adv_trans (adv_trans (draw_adv P h1).1 (draw_adv P h2).1)
      (mapM'_adv (evalTableV ι (interactive P) d pub deferred rho (powers lam d.evalChecks.length))
        (evC d) (evM d) (fun x s s' o h => evalTableV_adv ι P d pub deferred _ _ x h) _ _ _ _ h3)
    exact adv_eq this (by omega) (by omega)

end Static

/-! ## 2. The run of `verify` -/

section Run

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F) (P : List F → Nat → List F)

theorem blobs_interactive : ∀ (l : List Nat) (s : ISt F), blobs (interactive P) l s = .ok s
  | [], _ => rfl
  | _ :: l, s => blobs_interactive l s

/-- The challenges of a whole run: `alpha`, `beta`, the zerochecks, the GKRs, the eval phase. -/
def numChallenges (d : CanonicalDescriptor) : Nat :=
  2 + ((zcTables d).map (zcC d)).sum + ((gkrTables d).map (gkrC d)).sum + evalC d

/-- Without eval checks the run's challenges are `alpha`, `beta`, the zerochecks and the GKRs. -/
theorem numChallenges_of_evalChecks_nil (d : CanonicalDescriptor) (h : d.evalChecks = []) :
    numChallenges d = 2 + ((zcTables d).map (zcC d)).sum + ((gkrTables d).map (gkrC d)).sum := by
  simp [numChallenges, evalC, evalTables_nil d h]

variable (d : CanonicalDescriptor) (pub C : TableAssignment) (deferred : List (Nat × Nat))

/-- The run of `verify` on the challenges `u` accepts and its output claims hold on `C`. -/
def RunGood (u : List F) : Bool :=
  match verify ι (interactive P) d pub deferred ⟨[], u, 0⟩ with
  | .ok cls => decide (ClaimsOk ι d pub C deferred cls)
  | .error _ => false

/-- **Where each zerocheck runs.** In an accepting run whose claims hold, the zerocheck of the
table `ti` with `zcTables d = l1 ++ ti :: l2` runs on the challenges after `alpha`, `beta` and the
zerochecks of `l1`, and accepts with its claims holding. -/
theorem runGood_zc (u : List F) (l1 l2 : List Nat) (ti : Nat) (hz : zcTables d = l1 ++ ti :: l2)
    (h : RunGood ι P d pub C deferred u = true) :
    2 + (l1.map (zcC d)).sum + zcC d ti ≤ u.length ∧
    ZcGood ι d pub C deferred P ti (u.take (2 + (l1.map (zcC d)).sum)) (l1.map (zcM d)).sum
      (u.drop (2 + (l1.map (zcC d)).sum + zcC d ti))
      ((u.drop (2 + (l1.map (zcC d)).sum)).take (zcC d ti)) = true := by
  unfold RunGood at h
  generalize hv : verify ι (interactive P) d pub deferred ⟨[], u, 0⟩ = v at h
  rcases v with e | cls
  · cases h
  have hcl : ClaimsOk ι d pub C deferred cls := of_decide_eq_true h
  unfold verify at hv
  dsimp only at hv
  split at hv
  · obtain ⟨_, h, _⟩ := bind_ok hv; cases h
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
  obtain ⟨⟨⟨_, _⟩, _⟩, _, hv⟩ := bind_ok hv
  obtain ⟨_, _, hv⟩ := bind_ok hv
  obtain ⟨_, _, hv⟩ := bind_ok hv
  obtain ⟨_, _, hv⟩ := bind_ok hv
  cases hv
  rw [hz] at h3
  obtain ⟨t1, t2, ox, hadv, hx, hsub⟩ := mapM'_mid (zerocheckV ι (interactive P) d pub deferred)
    (zcC d) (zcM d) (fun x s s' o h => zerocheckV_adv ι P d pub deferred x h) ti l1 l2 s2 s3 zcl h3
  have ha := adv_trans (adv_trans (draw_adv P h1).1 (draw_adv P h2).1) hadv
  have hb := zerocheckV_adv ι P d pub deferred ti hx
  obtain ⟨hal, rfl⟩ := ha
  obtain ⟨hbl, -⟩ := hb
  simp only [List.length_drop] at hal hbl
  have e2 : 0 + 1 + 1 = 2 := rfl
  rw [e2] at hal hbl hx
  refine ⟨by omega, ?_⟩
  unfold ZcGood
  have esplit : ∀ (o c : Nat), (u.drop o).take c ++ u.drop (o + c) = u.drop o := by
    intro o c; rw [← List.drop_drop, List.take_append_drop]
  rw [esplit]
  simp only [Nat.zero_add, List.nil_append] at hx
  rw [hx]
  exact decide_eq_true (fun c hc => hcl c (List.mem_append_left _ (List.mem_append_left _ (hsub c hc))))

end Run

/-! ## 3. Counting a middle segment -/

section Middle

variable {α : Type}

theorem sum_map_add' {β : Type} (f g : β → Nat) : ∀ l : List β,
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum
  | [] => rfl
  | x :: l => by simp only [List.map_cons, List.sum_cons, sum_map_add' f g l]; omega

theorem length_filter_eq_sum {β : Type} (q : β → Bool) : ∀ l : List β,
    (l.filter q).length = (l.map (fun x => if q x then 1 else 0)).sum
  | [] => rfl
  | x :: l => by
    simp only [List.filter_cons, List.map_cons, List.sum_cons, ← length_filter_eq_sum q l]
    cases q x <;> simp <;> omega

theorem sum_filter_swap {β γ : Type} (q : β → γ → Bool) : ∀ (ys : List β) (zs : List γ),
    (ys.map (fun y => (zs.filter (fun z => q y z)).length)).sum
      = (zs.map (fun z => (ys.filter (fun y => q y z)).length)).sum
  | [], zs => by
    simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil]
    induction zs with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ← ih, Nat.add_zero]
  | y :: ys, zs => by
    simp only [List.map_cons, List.sum_cons, sum_filter_swap q ys zs]
    have : ∀ z, ((y :: ys).filter (fun y => q y z)).length
        = (if q y z then 1 else 0) + (ys.filter (fun y => q y z)).length := by
      intro z; simp only [List.filter_cons]; cases q y z <;> simp <;> omega
    simp only [this, sum_map_add', length_filter_eq_sum (q y) zs]

theorem sum_le_sum' {β : Type} (f g : β → Nat) : ∀ l : List β,
    (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (sum_le_sum' f g l (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem sum_mul_le {β : Type} (f : β → Nat) (m B : Nat) : ∀ l : List β,
    (∀ x ∈ l, f x * m ≤ B) → (l.map f).sum * m ≤ l.length * B
  | [], _ => by simp
  | x :: l, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]
    have := sum_mul_le f m B l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have := h x List.mem_cons_self
    omega

/-- **A bound on a middle segment.** If `G (x ++ y ++ z)` forces `Q x z y` and, for every `x` and
`z`, `Q x z` holds on at most a `K / |S|` fraction of the `b`-tuples, then `G` holds on at most a
`K / |S|` fraction of the `a + b + c`-tuples. -/
theorem count_middle (S : List α) (a b c K : Nat) (G : List α → Bool)
    (Q : List α → List α → List α → Bool)
    (hG : ∀ x y z, x ∈ tuples S a → y ∈ tuples S b → z ∈ tuples S c →
      G (x ++ y ++ z) = true → Q x z y = true)
    (hQ : ∀ x z, ((tuples S b).filter (Q x z)).length * S.length ≤ K * S.length ^ b) :
    ((tuples S (a + b + c)).filter G).length * S.length ≤ K * S.length ^ (a + b + c) := by
  rw [Nat.add_assoc, tuples_append_count]
  have hx : ∀ x ∈ tuples S a,
      ((tuples S (b + c)).filter (fun s => G (x ++ s))).length * S.length
        ≤ S.length ^ c * (K * S.length ^ b) := by
    intro x _
    rw [tuples_append_count]
    have h1 : ((tuples S b).map (fun y => ((tuples S c).filter (fun z => G (x ++ (y ++ z)))).length)).sum
        ≤ ((tuples S b).map (fun y => ((tuples S c).filter (fun z => Q x z y)).length)).sum :=
      sum_le_sum' _ _ _ (fun y hy => length_filter_mono _ _ _ (fun z hz hg =>
        hG x y z ‹_› hy hz (by rw [List.append_assoc]; exact hg)))
    rw [sum_filter_swap (fun y z => Q x z y)] at h1
    have h2 := sum_mul_le _ S.length (K * S.length ^ b) (tuples S c) (fun z _ => hQ x z)
    have h3 := Nat.mul_le_mul_right (K * S.length ^ b) (tuples_length_le S c)
    exact Nat.le_trans (Nat.mul_le_mul_right _ h1) (Nat.le_trans h2 h3)
  have h4 := sum_mul_le _ S.length _ (tuples S a) hx
  have h5 := Nat.mul_le_mul_right (S.length ^ c * (K * S.length ^ b)) (tuples_length_le S a)
  refine Nat.le_trans h4 (Nat.le_trans h5 (Nat.le_of_eq ?_))
  rw [Nat.pow_add, Nat.pow_add]
  ac_rfl

end Middle

/-! ## 4. The gate clause of the whole run -/

section GateClause

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F) (P : List F → Nat → List F)
  (d : CanonicalDescriptor) (pub C : TableAssignment) (deferred : List (Nat × Nat))

/-- **The gate clause of `piop_sound`.** If some gate of a zerocheck table `ti` is nonzero on
some row of the true columns (`C` on committed and deferred columns), then for any prover the
runs of `verify` on `numChallenges d` challenges from `S` that accept with every output claim
holding on `C` number at most `(G - 1) + n + n · deg` in `|S|`, the bound of `ti`'s zerocheck. -/
theorem verify_gate_sound (hι : NodeEmb ι) (S : List F) (hS : S.Nodup) (ti : Nat)
    (hti : ti ∈ zcTables d) (hdeg : zcDeg d ti + 1 ≤ p61)
    (hbad : ∃ g ∈ gatesOf d ti, ∃ x, x < 2 ^ (zcTable d ti).logRows ∧
      evalF ι (fun nm => zcTab ι d pub C deferred ti nm x) g.expr ≠ zero) :
    ((tuples S (numChallenges d)).filter (RunGood ι P d pub C deferred)).length * S.length
      ≤ ((gatesOf d ti).length - 1 + (zcTable d ti).logRows
          + (zcTable d ti).logRows * zcDeg d ti) * S.length ^ numChallenges d := by
  obtain ⟨l1, l2, hz⟩ := List.append_of_mem hti
  have hle : 2 + (l1.map (zcC d)).sum + zcC d ti ≤ numChallenges d := by
    unfold numChallenges
    rw [hz]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega
  have hN : numChallenges d = (2 + (l1.map (zcC d)).sum) + zcC d ti
      + (numChallenges d - (2 + (l1.map (zcC d)).sum + zcC d ti)) := by omega
  rw [hN]
  apply count_middle S _ _ _ _ _
    (fun x z y => ZcGood ι d pub C deferred P ti x (l1.map (zcM d)).sum z y)
  · intro x y z hx hy _ hg
    have hxl := tuples_length S _ x hx
    have hyl := tuples_length S _ y hy
    have := (runGood_zc ι P d pub C deferred (x ++ y ++ z) l1 l2 ti hz hg).2
    rwa [List.append_assoc, ← hxl, List.take_left, List.drop_left, ← hyl, List.take_left,
      hxl, hyl, ← List.append_assoc,
      show (2 + (l1.map (zcC d)).sum + zcC d ti) = (x ++ y).length by
        simp only [List.length_append, hxl, hyl],
      List.drop_left] at this
  · intro x z
    exact zerocheck_sound ι d pub C deferred P ti hι S hS x _ z hdeg hbad

theorem tableIdx_mem_zcTables (g : EmitPolyGate) (hg : g ∈ d.polyGates)
    (ht : (findTable d g.table).isSome) : tableIdx d g.table ∈ zcTables d := by
  obtain ⟨t, hft⟩ := Option.isSome_iff_exists.mp ht
  unfold findTable at hft
  rw [List.find?_eq_getElem?_findIdx] at hft
  have hlt : tableIdx d g.table < d.tables.length := by
    unfold tableIdx
    refine Nat.lt_of_not_le (fun hge => ?_)
    rw [List.getElem?_eq_none hge] at hft
    cases hft
  simp only [zcTables, List.mem_filter, List.mem_range, hlt, true_and, Bool.not_eq_true',
    List.isEmpty_eq_false_iff]
  exact List.ne_nil_of_mem (a := g) (by simp [gatesOf, hg])

/-- **The gate clause against `Sat`.** If `polyGateSat` rejects a gate whose table exists, the
accepting runs of `verify` (no deferred columns) whose claims hold on `C` number at most the
zerocheck bound of that gate's table. -/
theorem verify_gate_sound_of_not_polyGateSat (hι : FpHom ι) (S : List F) (hS : S.Nodup)
    (g : EmitPolyGate) (hg : g ∈ d.polyGates) (ht : (findTable d g.table).isSome)
    (hsat : polyGateSat d pub C g = false) (hdeg : zcDeg d (tableIdx d g.table) + 1 ≤ p61) :
    ((tuples S (numChallenges d)).filter (RunGood ι P d pub C [])).length * S.length
      ≤ ((gatesOf d (tableIdx d g.table)).length - 1 + (zcTable d (tableIdx d g.table)).logRows
          + (zcTable d (tableIdx d g.table)).logRows * zcDeg d (tableIdx d g.table))
        * S.length ^ numChallenges d :=
  verify_gate_sound ι P d pub C [] hι.toNodeEmb S hS _ (tableIdx_mem_zcTables d g hg ht) hdeg
    (zerocheck_hbad_of_not_polyGateSat ι hι d pub C g hg ht hsat)

end GateClause

end Dsig.Piop.Verifier
