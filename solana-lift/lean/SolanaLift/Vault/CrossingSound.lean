-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Checks
import SolanaLift.Vault.Crossing
import SolanaLift.Vault.SealedQueue

/-!
# What was landed, and what an entry became

`land_accepts`, `reclaim_accepts`: an account comes home to its own shell alone, which is this program's, of this account, at this vault, and away; a departure given back is the one that
the shell has the number of, and one reclaimed is of a frozen vault, has that number in its record, and no batch took it in (`PanZk.Zkvm.AccountHomes.Step.land`, `Step.reclaim`).
`turn_accepts`: what an entry of the sealed queue became is one of the four that `PanZk.Zkvm.SolanaSquaredBook.Mempool.Turn` has for it.

The comparisons are read off the memory after the handler has noted where its accounts are.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit Crossing

set_option autoImplicit false

section
variable {S : Runtime} {fs : List Stm} {n d : Nat}

/-- Where nothing was written, every expression is what it was. -/
theorem nil_val {g m : GuestMem} (K : Keeps [] g m) (F : Flat g) : ∀ e : E, e.val m = e.val g
  | .lit _ => rfl
  | .ld w a o => by
    simp only [E.val, nil_val K F a]
    cases a.val g with
    | none => rfl
    | some x => exact K.load F fun _ h => by cases h
  | .bin op a b => by simp only [E.val_bin, nil_val K F a, nil_val K F b]

theorem nil_test {g m : GuestMem} (K : Keeps [] g m) (F : Flat g) (t : Test) : t.val m = t.val g := by simp only [Test.val, nil_val K F]

/-- **Tests that write nothing hold together**, each of the memory that they were asked of. -/
theorem test_held (T : Tidy S) {s : Stm} (p : s.foot = some []) {g g' : GuestMem} (F : Flat g) (h : s.eval S fs (n + 1) d g = .ok g') {r : Nat} {t : Test} (m : must r t ∈ s.atoms) :
    t.val g = some true := by
  obtain ⟨u, u', K, e⟩ := atoms_ok T s [] p g g' F h _ m
  rw [← nil_test K F]; exact must_held e

theorem any_held (T : Tidy S) {s : Stm} (p : s.foot = some []) {g g' : GuestMem} (F : Flat g) (h : s.eval S fs (n + 1) d g = .ok g') {r : Nat} {ts : List Test} (m : need r ts ∈ s.atoms) :
    ∃ t ∈ ts, t.val g = some true := by
  obtain ⟨u, u', K, e⟩ := atoms_ok T s [] p g g' F h _ m
  obtain ⟨t, ht, e⟩ := need_held e
  exact ⟨t, ht, by rw [← nil_test K F]; exact e⟩

theorem words_held (T : Tidy S) {s : Stm} (p : s.foot = some []) {g g' : GuestMem} (F : Flat g) (h : s.eval S fs (n + 1) d g = .ok g') {r oa ob : Nat} {a b : E} (m : same r 32 a b oa ob ∈ s.atoms) :
    ∀ i, i < 4 → ∃ x, (w8 a (oa + 8 * i)).val g = some x ∧ (w8 b (ob + 8 * i)).val g = some x := by
  obtain ⟨u, u', K, e⟩ := atoms_ok T s [] p g g' F h _ m
  intro i hi
  obtain ⟨x, h1, h2⟩ := (same_words e).2 i hi
  exact ⟨x, by rw [← nil_val K F]; exact h1, by rw [← nil_val K F]; exact h2⟩

theorem table_at {i : Nat} (hi : i < 32) : (UInt64.ofNat (table + 8 * i)).toNat = table + 8 * i := lit_toNat (by simp only [show table = 12884901920 from rfl]; omega)

/-- What notes leave: each is the pointer that the table has, and all but them is as it was. -/
theorem note_ok : ∀ (l : List (Nat × Nat)), (l.map (·.1)).Nodup → (∀ x ∈ l, own ≤ x.1 ∧ x.1 + 8 ≤ own + 184 ∧ x.1 % 8 = 0 ∧ x.2 < 32) → ∀ {g g' : GuestMem}, Flat g →
    (note l).eval S fs (n + 1) d g = .ok g' → Keeps [(own, 184)] g g' ∧ (∀ x ∈ l, (at_ x.1).val g' = (acct x.2).val g) ∧
      ∀ p, p % 8 = 0 → own ≤ p → p + 8 ≤ own + 184 → p ∉ l.map (·.1) → (at_ p).val g' = (at_ p).val g
  | [], _, _, g, g', F, h => by cases h; exact ⟨.refl F, fun _ h => (by cases h), fun _ _ _ _ _ => rfl⟩
  | (x, i) :: l, nd, ok, g, g', F, h => by
    have o0 : own = 12884904192 := rfl
    have t0 : table = 12884901920 := rfl
    have cut : ∃ m, (put x (acct i)).eval S fs (n + 1) d g = .ok m ∧ (note l).eval S fs (n + 1) d m = .ok g' := by
      cases l with
      | nil => exact ⟨g', h, rfl⟩
      | cons y l => exact Res.bind_ok h
    obtain ⟨m, h1, h2⟩ := cut
    obtain ⟨b1, b2, b3, b4⟩ := ok _ List.mem_cons_self
    simp only at b1 b2 b3 b4
    have xn : (UInt64.ofNat x).toNat = x := lit_toNat (by omega)
    obtain ⟨v, e1, e2, k⟩ := put_ok F h1
    rw [show off (.ofNat 0) = 0 from by decide, UInt64.add_zero] at e2 k
    rw [xn] at k
    have K : Keeps [(own, 184)] g m := ⟨k.flat, k.rd, k.wr, fun a ha => k.byte a fun ⟨w, hw, p, q⟩ => ha ⟨_, List.mem_singleton_self _, by
      cases List.mem_singleton.1 hw; simp only at p q ⊢; omega⟩⟩
    simp only [List.map_cons, List.nodup_cons] at nd
    obtain ⟨r1, r2, r3⟩ := note_ok l nd.2 (fun y hy => ok y (List.mem_cons_of_mem _ hy)) k.flat h2
    have at_val : ∀ (q : Nat) (u : GuestMem), (at_ q).val u = u.load .b8 (.ofNat q) := fun q u => by
      show u.load .b8 (.ofNat q + off (.ofNat 0)) = _
      rw [show off (.ofNat 0) = 0 from by decide, UInt64.add_zero]
    -- The table is not among the notes.
    have tab : ∀ j, j < 32 → (acct j).val m = (acct j).val g := fun j hj => by
      show (at_ _).val m = (at_ _).val g
      rw [at_val, at_val]
      refine K.load F fun w hw => ?_
      cases List.mem_singleton.1 hw
      rw [table_at hj]; simp only [size]; omega
    refine ⟨K.trans r1, fun y hy => ?_, fun p p1 p2 p3 p4 => ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · rw [r3 x b3 b1 b2 nd.1, at_val, e2]; exact e1.symm
      · rw [r2 y hy]; exact tab _ (ok y (List.mem_cons_of_mem _ hy)).2.2.2
    · simp only [List.map_cons, List.mem_cons, not_or] at p4
      rw [r3 p p1 p2 p3 p4.2, at_val, at_val]
      refine k.load F fun w hw => ?_
      cases List.mem_singleton.1 hw
      rw [lit_toNat (show p < 2 ^ 64 by omega)]; simp only [size]; omega

/-- The shell at the pointer noted is this program's, of the account, at the vault, and away. -/
structure Away (g : GuestMem) : Prop where
  ours : ∀ i, i < 4 → ∃ x, (w8 shell (aOwner + 8 * i)).val g = some x ∧ (w8 pid (0 + 8 * i)).val g = some x
  name : (w8 shell (sf 0)).val g = some shellTag
  key : ∀ i, i < 4 → ∃ x, (w8 shell (sf sKey + 8 * i)).val g = some x ∧ (w8 key (aKey + 8 * i)).val g = some x
  vault : ∀ i, i < 4 → ∃ x, (w8 shell (sf sVault + 8 * i)).val g = some x ∧ (w8 Crossing.vault (aKey + 8 * i)).val g = some x
  phase : (w1 shell (sf sPhase)).val g = some (.ofNat pAway)

theorem away_held (T : Tidy S) {s : Stm} (p : s.foot = some []) {g g' : GuestMem} (F : Flat g) (h : s.eval S fs (n + 1) d g = .ok g') {r : Nat}
    (m1 : owned 200 shell ∈ s.atoms) (m2 : must 202 (Kit.eq (w8 shell (sf 0)) (.lit shellTag)) ∈ s.atoms) (m3 : same 203 32 shell key (sf sKey) aKey ∈ s.atoms) (m4 : ofVault ∈ s.atoms)
    (m5 : inPhase r pAway ∈ s.atoms) : Away g := by
  refine ⟨words_held T p F h m1, ?_, words_held T p F h m3, words_held T p F h m4, ?_⟩
  · obtain ⟨x, a, b⟩ := eq_held (test_held T p F h m2); cases b; exact a
  · obtain ⟨x, a, b⟩ := eq_held (test_held T p F h m5); cases b; exact a

/-- **Only its own shell takes an account home.** `g1` is the memory once the accounts are noted. A departure that is given back is the one of the shell's number, and what lands is read from an
account that landing does not write. -/
theorem land_accepts (T : Tidy S) {g g' : GuestMem} (F : Flat g) (h : land.eval S fs (n + 1) d g = .ok g') : ∃ g1,
    Keeps [(own, 184)] g g1 ∧ (∀ x ∈ landNotes, (at_ x.1).val g1 = (acct x.2).val g) ∧ Away g1 ∧
    ((w8 ixd cKind).val g1 = some (.ofNat kAccount) ∨ ((w8 ixd cKind).val g1 = some (.ofNat kBack) ∧ ∃ x, (w8 ixd cWhat).val g1 = some x ∧ (w8 shell (sf sMark)).val g1 = some x)) ∧
    ∀ a ∈ [Crossing.vault, at_ xBatch, shell], ∃ x y, (at_ xFrom).val g1 = some x ∧ a.val g1 = some y ∧ x ≠ y := by
  obtain ⟨g1, h1, h2⟩ := Res.bind_ok (show ((note landNotes).eval S fs (n + 1) d g).bind (fun g => (landTests ++ _).eval S fs (n + 1) d g) = .ok g' from h)
  obtain ⟨g2, h3, -⟩ := Res.bind_ok (show (landTests.eval S fs (n + 1) d g1).bind (fun g => _) = .ok g' from h2)
  obtain ⟨K, k1, -⟩ := note_ok landNotes (by decide) (by decide +kernel) F h1
  have p : landTests.foot = some [] := by decide +kernel
  have G := K.flat
  refine ⟨g1, K, k1, away_held T p G h3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (r := 283) (by decide +kernel), ?_, ?_⟩
  · obtain ⟨t, ht, e⟩ := any_held T p G h3 (r := 284) (ts := [Kit.eq (w8 ixd cKind) (lit kAccount), Kit.eq (w8 ixd cKind) (lit kBack)]) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · obtain ⟨x, a, b⟩ := eq_held e; cases b; exact .inl a
    · obtain ⟨x, a, b⟩ := eq_held e; cases b
      refine .inr ⟨a, ?_⟩
      obtain ⟨t, ht, e⟩ := any_held T p G h3 (r := 287) (ts := [Kit.ne (w8 ixd cKind) (lit kBack), Kit.eq (w8 ixd cWhat) (w8 shell (sf sMark))]) (by decide +kernel)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · obtain ⟨x, y, c, b, ne⟩ := ne_held e
        cases b; rw [a] at c; cases c; exact absurd rfl ne
      · exact eq_held e
  · intro a ha
    refine ne_held (test_held T p G h3 (r := 289) (t := Kit.ne (at_ xFrom) a) ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> decide +kernel

/-- **A departure is taken back once its vault is dead, by its number, and only if no batch took it in.** -/
theorem reclaim_accepts (T : Tidy S) {g g' : GuestMem} (F : Flat g) (h : reclaim.eval S fs (n + 1) d g = .ok g') : ∃ g1,
    Keeps [(own, 184)] g g1 ∧ (∀ x ∈ reclaimNotes, (at_ x.1).val g1 = (acct x.2).val g) ∧ Away g1 ∧ (w1 Crossing.vault (aData + vFrozen)).val g1 = some 1 ∧
    (w8 (at_ xRecord) (aData + dKind)).val g1 = some (.ofNat kAccount) ∧
    ∃ mark inbox, (w8 shell (sf sMark)).val g1 = some mark ∧ (w8 (at_ xRecord) (aData + dIndex)).val g1 = some mark ∧ (field Crossing.vault vInbox).val g1 = some inbox ∧ inbox ≤ mark := by
  obtain ⟨g1, h1, h2⟩ := Res.bind_ok (show ((note reclaimNotes).eval S fs (n + 1) d g).bind (fun g => (reclaimTests ++ _).eval S fs (n + 1) d g) = .ok g' from h)
  obtain ⟨g2, h3, -⟩ := Res.bind_ok (show (reclaimTests.eval S fs (n + 1) d g1).bind (fun g => _) = .ok g' from h2)
  obtain ⟨K, k1, -⟩ := note_ok reclaimNotes (by decide) (by decide +kernel) F h1
  have p : reclaimTests.foot = some [] := by decide +kernel
  have G := K.flat
  refine ⟨g1, K, k1, away_held T p G h3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (r := 322) (by decide +kernel), ?_, ?_, ?_⟩
  · obtain ⟨x, a, b⟩ := eq_held (test_held T p G h3 (r := 14) (t := Kit.eq (w1 Crossing.vault (aData + vFrozen)) 1) (by decide +kernel)); cases b; exact a
  · obtain ⟨x, a, b⟩ := eq_held (test_held T p G h3 (r := 327) (t := Kit.eq (w8 (at_ xRecord) (aData + dKind)) (lit kAccount)) (by decide +kernel)); cases b; exact a
  · obtain ⟨x, a, b⟩ := eq_held (test_held T p G h3 (r := 328) (t := Kit.eq (w8 (at_ xRecord) (aData + dIndex)) (w8 shell (sf sMark))) (by decide +kernel))
    obtain ⟨y, z, c, e, l⟩ := Test.held (test_held T p G h3 (r := 329) (t := .mk .ge (w8 shell (sf sMark)) (field Crossing.vault vInbox)) (by decide +kernel))
    have : y = x := Option.some.inj (c.symm.trans b)
    subst this
    exact ⟨y, z, b, a, e, by simpa [evalJcc64] using l⟩

/-! ## The sealed queue -/

open SealedQueue in
/-- **What an entry became is one of four.** `tag` is the outcome told and `kind` the entry's. One that was never hidden passes, and only that; a hidden one was opened in its time and on the
holders' word, or is no envelope on their word, or is over. -/
theorem turn_accepts (T : Tidy S) {g g' : GuestMem} (F : Flat g) (h : turnTests.eval S fs (n + 1) d g = .ok g') : ∃ tag kind,
    (at_ rTag).val g = some tag ∧ (w8 (at_ rRecord) (aData + dKind)).val g = some kind ∧ (tag = .ofNat tClear ↔ kind ≠ .ofNat kSealed) ∧
    (tag = .ofNat tOpened → (at_ rLate).val g = some 0 ∧ ∃ x, (at_ rSaid).val g = some x ∧ x ≠ 0) ∧
    (tag = .ofNat tNone → ∃ x, (at_ rSaid).val g = some x ∧ x ≠ 0) ∧ (tag = .ofNat tExpired → (at_ rLate).val g = some 1) := by
  have p : turnTests.foot = some [] := by decide +kernel
  let kind : E := w8 (at_ rRecord) (aData + dKind)
  -- Of two tests that one holds, as what it says.
  have two : ∀ {r : Nat} {t u : Test}, need r [t, u] ∈ turnTests.atoms → t.val g = some true ∨ u.val g = some true := fun m => by
    obtain ⟨x, hx, e⟩ := any_held T p F h m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .inl e
    · exact .inr e
  have a1 := two (r := 144) (t := Kit.ne (at_ rTag) (lit tClear)) (u := Kit.ne kind (lit kSealed)) (by decide +kernel)
  have a2 := two (r := 145) (t := Kit.eq (at_ rTag) (lit tClear)) (u := Kit.eq kind (lit kSealed)) (by decide +kernel)
  have a3 := two (r := 146) (t := Kit.ne (at_ rTag) (lit tOpened)) (u := Kit.eq (at_ rLate) 0) (by decide +kernel)
  have a4 := two (r := 147) (t := Kit.ne (at_ rTag) (lit tOpened)) (u := Kit.ne (at_ rSaid) 0) (by decide +kernel)
  have a5 := two (r := 152) (t := Kit.ne (at_ rTag) (lit tNone)) (u := Kit.ne (at_ rSaid) 0) (by decide +kernel)
  have a6 := two (r := 154) (t := Kit.ne (at_ rTag) (lit tExpired)) (u := Kit.eq (at_ rLate) 1) (by decide +kernel)
  -- The tag is not `k`, or what goes with `k` holds.
  have other : ∀ {tag : UInt64} {k : Nat} {u : Test}, (at_ rTag).val g = some tag → (Kit.ne (at_ rTag) (lit k)).val g = some true ∨ u.val g = some true → tag = .ofNat k → u.val g = some true := by
    intro tag k u ht a e
    rcases a with a | a
    · obtain ⟨x, y, h1, h2, ne⟩ := ne_held a
      cases h2; rw [ht] at h1; cases h1; exact absurd e ne
    · exact a
  have said : ∀ {u : UInt64}, (Kit.ne (at_ rSaid) (.lit u)).val g = some true → ∃ x, (at_ rSaid).val g = some x ∧ x ≠ u := fun a => by
    obtain ⟨x, y, h1, h2, ne⟩ := ne_held a; cases h2; exact ⟨x, h1, ne⟩
  have late : ∀ {u : UInt64}, (Kit.eq (at_ rLate) (.lit u)).val g = some true → (at_ rLate).val g = some u := fun a => by
    obtain ⟨x, h1, h2⟩ := eq_held a; cases h2; exact h1
  -- Both the tag and the kind are read, whichever test held.
  have tag : ∃ t, (at_ rTag).val g = some t := by
    rcases a1 with a | a
    · obtain ⟨x, _, h1, _⟩ := ne_held a; exact ⟨x, h1⟩
    · rcases a2 with b | b
      · obtain ⟨x, h1, _⟩ := eq_held b; exact ⟨x, h1⟩
      · obtain ⟨x, y, h1, h2, ne⟩ := ne_held a
        obtain ⟨z, h3, h4⟩ := eq_held b
        cases h2; cases h4; rw [h1] at h3; cases h3; exact absurd rfl ne
  obtain ⟨t, ht⟩ := tag
  have hk : ∃ k, kind.val g = some k ∧ (t = .ofNat tClear ↔ k ≠ .ofNat kSealed) := by
    by_cases c : t = .ofNat tClear
    · obtain ⟨x, y, h1, h2, ne⟩ := ne_held (other ht a1 c)
      cases h2; exact ⟨x, h1, by simp [c, ne]⟩
    · rcases a2 with b | b
      · obtain ⟨x, h1, h2⟩ := eq_held b; cases h2; rw [ht] at h1; cases h1; exact absurd rfl c
      · obtain ⟨x, h1, h2⟩ := eq_held b; cases h2; exact ⟨_, h1, by simp [c]⟩
  obtain ⟨k, hk, hkk⟩ := hk
  exact ⟨t, k, ht, hk, hkk, fun e => ⟨late (other ht a3 e), said (other ht a4 e)⟩, fun e => said (other ht a5 e), fun e => late (other ht a6 e)⟩

#assert_std_axioms land_accepts reclaim_accepts turn_accepts

end
end SolanaLift.Vault
