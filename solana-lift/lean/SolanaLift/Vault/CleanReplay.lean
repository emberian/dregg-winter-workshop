-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CleanAsks
import SolanaLift.Vault.CleanTag
import SolanaLift.Vault.StakeAside

/-!
# The custody program under a runtime that answers well laid out questions alone

`loaders_scan`: the scan of each of the seven handlers goes through for an account that is not the program's, nor the System program's, nor a token program's, as an executable one is, and for no account at all. `main_same`: so the
program leaves under `S` what it leaves under `S'`, when `S` has every answer of `S'` to a question that the scan found laid out (`Site`).
-/

namespace SolanaLift.Vault.Clean
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit AccountScan

set_option autoImplicit false
set_option maxRecDepth 8000

/-- An account of which nothing but the lamports may change. -/
def loaders (c : Nat) : Asked where
  c := c
  self := none
  ours := false
  known := []
  fixed := [(aOwner, some 32), (aLen, some 8), (aData, none)]
  amt := .ix 1

theorem init_asks : ends (loaders 3) statements initVault (fun _ => true) = true := by decide +kernel
theorem enqueue_asks : ([4, 8].all fun c => ends (loaders c) statements enqueue fun _ => true) = true := by decide +kernel
theorem settle_asks : ends (loaders 7) statements settle (fun _ => true) = true := by decide +kernel
theorem claim_asks : ([4, 5, 8].all fun c => ends (loaders c) statements claimExit fun _ => true) = true := by decide +kernel
theorem close_asks : ends (loaders 3) statements closeConsumedInbox (fun _ => true) = true := by decide +kernel
theorem reclaim_asks : ([3, 7].all fun c => ends (loaders c) statements reclaimUnconsumedInbox fun _ => true) = true := by decide +kernel
theorem escape_asks : ([6, 10].all fun c => ends (loaders c) statements escapeFrozen fun _ => true) = true := by decide +kernel

theorem loaders_scan : (handlers.all fun x => (accountCounts x.1).all fun c => ends (loaders c) statements x.2 fun _ => true) = true := by
  simp only [handlers, accountCounts, opInitVault, opEnqueue, opSettle, opClaimExit, opCloseConsumedInbox, opReclaimUnconsumedInbox, opEscapeFrozen, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  have e := enqueue_asks; have c := claim_asks; have r := reclaim_asks; have x := escape_asks
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at e c r x
  exact ⟨init_asks, e, settle_asks, c, close_asks, r, x⟩

section
variable {S S' : Runtime} {g₀ g m m' g' : GuestMem} {c D l : Nat} {A L : Nat → Nat}

/-- The settings of the scan for these accounts: one of them is watched, which is of none of the three owners, or none is. -/
def Watched (S : Runtime) (g : GuestMem) (c : Nat) (A L : Nat → Nat) (D l : Nat) (Γ : Ctx) : Prop :=
  ∃ (i : Nat) (on : Prop), Γ = ⟨S, g, c, A, L, D, l, i, (wd g (D + 1)).getD 0, g, on⟩ ∧ i < c ∧ (on → Stake.Foreign g (D + l) (A i))

/-- An invocation where the scan has it laid out. -/
def Site (S : Runtime) (g : GuestMem) (c : Nat) (A L : Nat → Nat) (D l : Nat) (m : GuestMem) (vs : List UInt64) : Prop :=
  ∃ s, ∀ Γ, Watched S g c A L D l Γ → Inv (loaders c) Γ s m ∧ AccountScan.Laid Γ m vs

theorem loaders_fits (B : Began g₀ g c A L D l) {Γ : Ctx} (w : Watched S g c A L D l Γ) (sd : (loaders c).sound = true) : Fits (loaders c) Γ := by
  obtain ⟨i, on, rfl, hi, al⟩ := w
  exact { flat := B.flat, walk := B.walked, count := rfl, here := hi, self := fun _ q => (by cases q), no := fun _ _ h => (by cases h), ours := fun h => (by cases h), alien := fun _ h => ⟨(al h).program, (al h).known⟩,
          known := fun _ h => (by cases h), held := fun _ h => (by cases h), sound := sd,
          amt := fun x h => (by have h : wd g (D + 1) = some x := h; show x = (wd g (D + 1)).getD 0; rw [h]; rfl) }

theorem Dispatched.of {n : Nat} {x : Nat × Stm} (hx : x ∈ handlers) (r : x.2.eval S statements (n + 1) 1 g = .ok m) : Dispatched S g m x.1 := by
  simp only [handlers, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .initVault r
  · exact .enqueue r
  · exact .settle r
  · exact .claimExit r
  · exact .closeConsumedInbox r
  · exact .reclaimUnconsumedInbox r
  · exact .escapeFrozen r

/-- Where the scan goes through an invocation, for every setting, it is laid out. -/
theorem scan_site (B : Began g₀ g c A L D l) (sd : (loaders c).sound = true) {s s' : AccountScan.St} {args : List E} {vs : List UInt64} (I : ∀ Γ, Watched S g c A L D l Γ → Inv (loaders c) Γ s m)
    (h : invoked_ (loaders c) s args = some s') (hv : vals m args = some vs) : Site S g c A L D l m vs :=
  ⟨s, fun Γ w => ⟨I Γ w, invoked_laid (loaders_fits B w sd) (I Γ w) rfl (by simp [loaders]) h hv⟩⟩

/-- A handler, from the walk of the accounts. -/
theorem handler_same (H : Calls S) (O : OwnersPay S) (T : Frames S) (other : ∀ name, name ≠ sysInvoke → S name = S' name) (B : Began g₀ g c A L D l)
    (site : 3 ≤ c → ∀ {vs : List UInt64} {m m' : GuestMem}, Site S g c A L D l m vs → S' sysInvoke vs m = some (0, m') → S sysInvoke vs m = some (0, m'))
    {x : Nat × Stm} (hx : x ∈ handlers) {n : Nat} (r : x.2.eval S' statements n 1 g = .ok m) : x.2.eval S statements (n + 2) 1 g = .ok m ∧ wd m tagAt = wd g tagAt := by
  cases n with
  | zero => cases r
  | succ n =>
    have hc := (Dispatched.of hx r).counts B
    have h := List.all_eq_true.mp (List.all_eq_true.mp loaders_scan x hx) c hc
    have sd : (loaders c).sound = true := by unfold ends at h; exact (Bool.and_eq_true_iff.1 h).1
    have some_ : 3 ≤ c := (by decide : ∀ x ∈ handlers, ∀ c ∈ accountCounts x.1, 3 ≤ c) x hx c hc
    have go := ends_same (K := Watched S g c A L D l) (S := S) (S' := S') (d := 1) (k := n) ⟨_, 0, False, rfl, by omega, fun h => h.elim⟩ (fun Γ w => by obtain ⟨_, _, rfl, -⟩ := w; rfl)
      (fun Γ w => loaders_fits B w sd) H (fun _ => O) other
      (fun {s s' args vs m m'} I h hv back => site some_ (scan_site B sd I h hv) back) h (by decide) (fun Γ w => by obtain ⟨_, _, rfl, -⟩ := w; rfl) r
    refine ⟨go, (Dispatched.of hx (n := n + 2) go).tag B T ?_⟩
    have := (by decide : ∀ x ∈ handlers, ∀ c ∈ accountCounts x.1, 3 ≤ c ∧ (x.1 = opClaimExit → 4 ≤ c) ∧ (x.1 = opSettle → 7 ≤ c) ∧ (x.1 = opEscapeFrozen → 6 ≤ c) ∧ (x.1 = opEnqueue → 4 ≤ c)) x hx c hc
    exact this

def branch (x : (Nat × Stm) × Nat) : Stm := .unless (Kit.ne (at_ tagAt) (lit x.1.1)) (.call (fCleanHandlers + x.2))

/-- The table of the handlers: one of them runs, from the memory `g`, and leaves the word that chose it. -/
theorem table_same {n : Nat} {r : Stm} (quiet : ∀ {v v' : GuestMem}, r.eval S' statements (n + 1) 0 v = .ok v' → r.eval S statements (n + 1 + 2) 0 v = .ok v') :
    ∀ (hs : List ((Nat × Stm) × Nat)), (∀ x ∈ hs, x.1.1 < 256 ∧ statements[fCleanHandlers + x.2]? = some x.1.2 ∧ ∀ v, x.1.2.eval S' statements n 1 g = .ok v → x.1.2.eval S statements (n + 2) 1 g = .ok v ∧ (at_ tagAt).val v = (at_ tagAt).val g) →
      (hs.map (·.1.1)).Nodup → ∀ {v v' : GuestMem}, (v = g ∨ (at_ tagAt).val v = (at_ tagAt).val g ∧ ∀ x ∈ hs, (at_ tagAt).val g ≠ some (.ofNat x.1.1)) →
      (Stm.all (hs.map branch ++ [r])).eval S' statements (n + 1) 0 v = .ok v' → (Stm.all (hs.map branch ++ [r])).eval S statements (n + 1 + 2) 0 v = .ok v' := by
  intro hs
  induction hs with
  | nil => intro _ _ v v' _ e; exact quiet e
  | cons x hs ih =>
    intro each nd v v' at_g e
    have cut : ∀ (T : Runtime) (k : Nat) (u : GuestMem), (Stm.all ((x :: hs).map branch ++ [r])).eval T statements (k + 1) 0 u =
        ((branch x).eval T statements (k + 1) 0 u).bind fun w => (Stm.all (hs.map branch ++ [r])).eval T statements (k + 1) 0 w := fun T k u => by cases hs <;> rfl
    rw [cut] at e
    obtain ⟨u, e1, e2⟩ := Res.bind_ok e
    rw [cut S (n + 2) v]
    simp only [List.map_cons, List.nodup_cons] at nd
    have rest := fun h => ih (fun y hy => each y (List.mem_cons_of_mem _ hy)) nd.2 (v := u) (v' := v') h e2
    obtain ⟨sm, body, runs⟩ := each x List.mem_cons_self
    rcases unless_ok e1 with ⟨t, rfl⟩ | ⟨t, e1⟩
    · have : (branch x).eval S statements (n + 1 + 2) 0 u = .ok u := by
        show (match (Kit.ne (at_ tagAt) (lit x.1.1)).val u with | none => Res.no | some true => .ok u | some false => _) = _
        rw [t]
      show ((branch x).eval S statements (n + 1 + 2) 0 u).bind _ = _
      rw [this]
      exact rest (at_g.imp id fun ⟨a, b⟩ => ⟨a, fun y hy => b y (List.mem_cons_of_mem _ hy)⟩)
    · have tag : (at_ tagAt).val v = some (.ofNat x.1.1) := by
        obtain ⟨y, h1, h2⟩ := ne_false_ t
        exact h1.trans (congrArg some h2)
      rcases at_g with rfl | ⟨a, b⟩
      rotate_left
      · exact absurd (a.symm.trans tag) (b x List.mem_cons_self)
      have e1 : (if (0 : Nat) < 63 then (match statements[fCleanHandlers + x.2]? with | some b => b.eval S' statements n (0 + 1) v | none => Res.no) else .no) = .ok u := e1
      rw [ite_eq_left (by decide), body] at e1
      obtain ⟨r1, r2⟩ := runs u e1
      have : (branch x).eval S statements (n + 1 + 2) 0 v = .ok u := by
        show (match (Kit.ne (at_ tagAt) (lit x.1.1)).val v with
          | none => Res.no
          | some true => .ok v
          | some false => if (0 : Nat) < 63 then (match statements[fCleanHandlers + x.2]? with | some b => b.eval S statements (n + 2) (0 + 1) v | none => Res.no) else .no) = _
        rw [t]
        dsimp only
        rw [ite_eq_left (by decide), body]; exact r1
      show ((branch x).eval S statements (n + 1 + 2) 0 v).bind _ = _
      rw [this]
      refine rest (.inr ⟨r2, fun y hy h => nd.1 ?_⟩)
      have same := Option.some.inj (tag.symm.trans h)
      have sy := (each y (List.mem_cons_of_mem _ hy)).1
      have : x.1.1 = y.1.1 := by
        have := congrArg UInt64.toNat same
        rwa [lit_toNat (by omega), lit_toNat (by omega)] at this
      rw [this]; exact List.mem_map.2 ⟨y, hy, rfl⟩
where
  ne_false_ {a b : E} {u : GuestMem} (h : (Kit.ne a b).val u = some false) : ∃ x, a.val u = some x ∧ x = (b.val u).getD 0 := by
    obtain ⟨x, h1, h2⟩ := ne_false h
    exact ⟨x, h1, by rw [h2]; rfl⟩

/-- **The program leaves under `S` what it leaves under `S'`.** -/
theorem main_same (H : Calls S) (O : OwnersPay S) (T : Frames S) (other : ∀ name, name ≠ sysInvoke → S name = S' name) (F : Flat g₀)
    (site : ∀ {g : GuestMem} {c D l : Nat} {A L : Nat → Nat}, Began g₀ g c A L D l → Walks S' g₀ g → 3 ≤ c → ∀ {vs : List UInt64} {m m' : GuestMem}, Site S g c A L D l m vs → S' sysInvoke vs m = some (0, m') → S sysInvoke vs m = some (0, m'))
    {k : Nat} (e : main.eval S' statements k 0 g₀ = .ok g') : ∃ k', main.eval S statements k' 0 g₀ = .ok g' := by
  cases k with
  | zero => cases e
  | succ n =>
    have plain : ∀ {b : Stm} {v v' : GuestMem}, b.asksNobody = true → b.eval S' statements (n + 1) 0 v = .ok v' → b.eval S statements (n + 1 + 2) 0 v = .ok v' := fun q r => by
      rw [← quiet_same other statements _ _ _ q] at r
      exact eval_more _ _ (Nat.le_refl _) (eval_more _ _ (Nat.le_refl _) r)
    obtain ⟨n₀, g, c, A, L, D, l, B, wk, -⟩ := main_began F e
    let T₀ : Stm := .all (handlers.zipIdx.map branch ++ [need 8 (handlers.map fun (op, _) => Kit.eq (at_ tagAt) (lit op))])
    have shape : ∀ (R : Runtime) (k : Nat) (u : GuestMem), main.eval R statements (k + 1) 0 u = (accounts.eval R statements (k + 1) 0 u).bind fun u => ((must 7 (Kit.ne ixl 0)).eval R statements (k + 1) 0 u).bind fun u =>
        ((put tagAt (w1 ixd)).eval R statements (k + 1) 0 u).bind fun u => T₀.eval R statements (k + 1) 0 u := fun _ _ _ => rfl
    rw [shape] at e
    obtain ⟨u1, e1, r1⟩ := Res.bind_ok e
    obtain ⟨u2, e2, r2⟩ := Res.bind_ok r1
    obtain ⟨u3, e3, r3⟩ := Res.bind_ok r2
    obtain ⟨-, rfl⟩ := must_ok e2
    obtain ⟨c, A, L, D, l, K0, w⟩ := walked F e1
    obtain ⟨tag, vt, wt, K1⟩ := put_word (by decide) K0.flat e3
    have t0 : tagAt = heap + 1176 := rfl
    have B : Began g₀ u3 c A L D l := ⟨K1.flat, w.keeps K0.flat K1 (fun x hx => by cases List.mem_singleton.1 hx; simp only [t0, heap, input]; omega),
      K0.trans (K1.widen fun x hx => by cases List.mem_singleton.1 hx; exact ⟨_, List.mem_singleton_self _, by simp only [t0]; omega⟩)⟩
    have wk : Walks S' g₀ u3 := by
      rw [plain_table statements Vault.statements _ _ accounts (by decide +kernel)] at e1
      exact ⟨n, u2, tag, e1, vt, K1, by rw [at_val]; exact wt⟩
    refine ⟨n + 1 + 2, ?_⟩
    rw [shape S (n + 2), show accounts.eval S statements (n + 2 + 1) 0 g₀ = .ok u2 from plain (by decide +kernel) e1]
    show ((must 7 (Kit.ne ixl 0)).eval S statements (n + 2 + 1) 0 u2).bind _ = _
    rw [show (must 7 (Kit.ne ixl 0)).eval S statements (n + 2 + 1) 0 u2 = .ok u2 from plain rfl e2]
    show ((put tagAt (w1 ixd)).eval S statements (n + 2 + 1) 0 u2).bind _ = _
    rw [show (put tagAt (w1 ixd)).eval S statements (n + 2 + 1) 0 u2 = .ok u3 from plain rfl e3]
    refine table_same (S := S) (S' := S') (g := u3) (fun r => plain (by decide +kernel) r) handlers.zipIdx (fun x hx => ?_) (by decide +kernel) (.inl rfl) r3
    have mem : x.1 ∈ handlers := List.fst_mem_of_mem_zipIdx hx
    refine ⟨(by decide +kernel : ∀ x ∈ handlers, x.1 < 256) x.1 mem, ?_, fun v r => ?_⟩
    · have := handler_location x.2 x.1 (List.mem_zipIdx_iff_getElem?.1 hx)
      rwa [Nat.zero_add] at this
    · obtain ⟨a, b⟩ := handler_same H O T other B (fun few _ _ _ s h => site B wk few s h) mem r
      exact ⟨a, by rw [at_val, at_val]; exact b⟩
end

#assert_std_axioms loaders_scan handler_same table_same main_same
end SolanaLift.Vault.Clean
