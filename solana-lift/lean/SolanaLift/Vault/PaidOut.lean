-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Carried

/-!
# What is owed is paid by one transaction

`anyone_reclaims`: an entry that a frozen vault never took goes back to whom it names, by one transaction that nobody has to sign for the program. It is one more step of the program's life (`Carried.one_more`), after
which the vault's books are again those of a port, and who is paid has that much more.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life
open PanZk.Zkvm.HiddenSponge (turbo)

set_option autoImplicit false

section
variable {S₀ S : Runtime} {K : List UInt8 → Nat → UInt64} {Q : Asked} {I : Dg} {Vs : Dg → Prop} {W : World} {ns : List Passed} {data : List UInt8} {h : SyscallHandler} {m : GuestMem}

/-! ## The accounts, as the handler finds them -/

/-- A new account in place `i`. -/
theorem began_new (N : Allowed W ns) (d : data.length < 2 ^ 20) (B : Begins W I ns data m) {i : Nat} {x : Dg} {s w : Bool} (hi : ns[i]? = some (Passed.new x s w)) :
    headOf W ns i = slotAt W ns i ∧ keyOf_ m (headOf W ns) i = x ∧ (W x).Like ⟨m, headOf W ns i⟩ ∧ (Acc.mk m (headOf W ns i)).hw aLamports = (W x).hw aLamports := by
  have il : i < ns.length := (List.getElem?_eq_some_iff.1 hi).1
  have e1 : headOf W ns i = slotAt W ns i := by unfold headOf; rw [hi]
  obtain ⟨F, -⟩ := input_laid (I := I) N d
  have small := B.small il
  rw [e1, show lenOf W ns i = (W x).len by unfold lenOf; rw [hi]] at small
  have sh := (input_shows (I := I) N d hi).keeps F B.kept small.1 (by omega)
  have lk := sh.like B.flat (N.full _ _ _ _ hi)
  exact ⟨e1, by unfold keyOf_; rw [e1]; exact sh.key, by rw [e1]; exact lk.1, by rw [e1]; exact lk.2⟩

/-- One that is there already. -/
theorem began_again {i j : Nat} {x : Dg} {s w : Bool} (hi : ns[i]? = some (Passed.again j)) (hj : ns[j]? = some (Passed.new x s w)) : headOf W ns i = headOf W ns j := by
  unfold headOf; rw [hi, hj]

theorem began_prog (N : Allowed W ns) (d : data.length < 2 ^ 20) (B : Begins W I ns data m) : progOf m (dataOf W ns) data.length = I := by
  obtain ⟨F, -, -, prog, -, -⟩ := input_laid (I := I) N d
  have := B.walked.low; have := B.walked.high
  have h0 : heap = 12884901888 := rfl
  have i0 : input = 17179869184 := rfl
  exact (B.kept.dg (fun y hy => by cases List.mem_singleton.1 hy; rw [lit_toNat (by omega)]; simp only; omega) (by rw [lit_toNat (by omega)]; omega)).trans prog

/-- The words of a key that is known. -/
theorem key_words {g0 : GuestMem} {c D l i : Nat} {A L : Nat → Nat} (Wm : Whole m D l) (B : Began g0 m c A L D l) (hi : i < c) {y : Nat → UInt64} (e : keyOf_ m A i = dg4 y) {j : Nat} (hj : j < 4) : wd m (A i + (aKey + 8 * j)) = some (y j) := by
  obtain ⟨x, hx⟩ := Wm.there B hi (o := aKey + 8 * j) (by have : aKey = 8 := rfl; have : aData + growth = 10328 := rfl; omega)
  rw [hx]
  have hw : wAt m (.ofNat (A i + aKey) + .ofNat (8 * j)) = x := wAt_load B.flat (by rw [ofNat_add, Nat.add_assoc]; exact hx)
  have e : dg4 (fun j => wAt m (.ofNat (A i + aKey) + .ofNat (8 * j))) = dg4 y := e
  simp only [dg4, Dg.mk.injEq, UInt64.toBitVec_inj] at e
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · rw [← hw, e.1]
  · rw [← hw, e.2.1]
  · rw [← hw, e.2.2.1]
  · rw [← hw, e.2.2.2]

/-! ## An entry goes back -/

/-- The transaction: the vault, the entry's record, whom it goes to, and who paid for the record, which may be the same account; and the instruction's number. -/
def reclaimSlots (V E to who : Dg) : List Passed := [.new V false true, .new E false true, .new to false true, open Classical in if who = to then .again 2 else .new who false true]
def reclaimData : List UInt8 := [.ofNat Life.opReclaim]

/-- A waiting entry must still have its program-owned record. Otherwise
the books put it before the inbox cursor or among the reclaimed entries. -/
theorem BooksOf.waiting_own {V E to : Dg} {P : Port} {Bs : List (List Exit)} {rent more i n : Nat}
    (bk : BooksOf S₀ K Q I W V P Bs rent more) (at_ : At S₀ Q I V .entry i E)
    (waits : P.v.inbox ≤ i) (is : P.v.deposits[i]? = some (to, n)) (fresh : i ∉ P.v.reclaimed) : (W E).own I :=
  Classical.byContradiction fun no => ((bk.recs E).unsaid at_ no).2 (List.getElem?_eq_some_iff.1 is).1
    |>.elim (fun lt => absurd waits (Nat.not_le.2 lt)) fresh

/-- **An entry of a frozen vault that no batch took goes back by one transaction of anybody's**, to whom it names: that is one more step of the program's life, the vault's books are those of a port again, and `to` has the
entry's lamports more. Of the four accounts it is asked what the chain has: that they are accounts as Solana's are (`Full`), that nobody has more than 2^62 lamports, and that neither who is paid nor who paid for the record
is a vault or a record. -/
theorem anyone_reclaims {out : Assembled} (b : build = .ok out) (names : Names S₀ Q I Vs) {Nt : Native Unit} {rs : List Past_} {clock now : Nat} (life : Life S₀ K Q I Vs out rs clock W)
    (st : Stands S₀ (WasTold K) K Q Nt I Vs rs.length clock W) (hn : rs.length < 2 ^ 36) (ht : now < 2 ^ 62) (on : clock ≤ now) (host : Host S₀ S K I h now) (Sv : Serves S) {V : Dg} (iv : IsVault (W V) I)
    {P : Port} {Bs : List (List Exit)} {rent more slot : Nat} (le : slot ≤ clock) (since : Since turbo Q Nt V slot (Settle.patient P more)) (early : Early rs.length clock P) (bk : BooksOf S₀ K Q I W V P Bs rent more)
    (froz : P.v.frozen = true) {i n : Nat} {to E who : Dg} (is : P.v.deposits[i]? = some (to, n)) (waits : P.v.inbox ≤ i) (fresh : i ∉ P.v.reclaimed)
    (at_ : At S₀ Q I V .entry i E) (kind : (W E).w dKind ≠ some (.ofNat kAccount)) {yp : Nat → UInt64} (paid : (∀ j, j < 4 → (W E).w (dPayer + 8 * j) = some (yp j)) ∧ dg4 yp = who)
    (apart : Nowhere S₀ Q I Vs to ∧ Nowhere S₀ Q I Vs who) (full : ∀ x, x = V ∨ x = E ∨ x = to ∨ x = who → Full (W x)) (few : ∀ x, x = V ∨ x = E ∨ x = to ∨ x = who → ∀ z, (W x).hw aLamports = some z → z.toNat < 2 ^ 62)
    (heard : Heard S Q (inputOf W I (reclaimSlots V E to who) reclaimData)) {vm : VmState} (En : Entry vm) (hm : vm.mem = inputOf W I (reclaimSlots V E to who) reclaimData) {k : Nat} (pays : Affords out.prog h k vm) :
    ∃ W' P' Bs' rent' y y', Life S₀ K Q I Vs out (⟨W, W', now, S, inputOf W I (reclaimSlots V E to who) reclaimData⟩ :: rs) now W' ∧ BooksOf S₀ K Q I W' V P' Bs' rent' more ∧
      (W to).hw aLamports = some y ∧ (W' to).hw aLamports = some y' ∧ y.toNat + n ≤ y'.toNat := by
  have T := host.tidy; have Y := host.system
  have hV := st.begun V iv
  have own := bk.waiting_own at_ waits is fresh
  have VE : V ≠ E := fun e => by
    have h1 := ((bk.recs E).says at_ own).1
    rw [← e] at h1
    exact names_apart .entry vaultTag_ (by simp [otherNames]) (Option.some.inj (h1.symm.trans iv.tag))
  have tV := (apart.1 V hV).1; have wV := (apart.2 V hV).1
  have tE : to ≠ E := fun e => (apart.1 V hV).2 _ _ (e ▸ at_)
  have wE : who ≠ E := fun e => (apart.2 V hV).2 _ _ (e ▸ at_)
  -- Which account is where.
  obtain ⟨last, el⟩ : ∃ last : Passed, reclaimSlots V E to who = [.new V false true, .new E false true, .new to false true, last] ∧ ((who = to ∧ last = .again 2) ∨ (who ≠ to ∧ last = .new who false true)) := by
    by_cases e : who = to
    · exact ⟨_, rfl, .inl ⟨e, ite_eq_left e⟩⟩
    · exact ⟨_, rfl, .inr ⟨e, ite_eq_right e⟩⟩
  obtain ⟨el, hl⟩ := el
  have only : ∀ {j : Nat} {x : Dg} {s w : Bool}, (reclaimSlots V E to who)[j]? = some (Passed.new x s w) → s = false ∧ (j = 0 ∧ x = V ∨ j = 1 ∧ x = E ∨ j = 2 ∧ x = to ∨ j = 3 ∧ x = who ∧ who ≠ to) := fun {j x s w} e => by
    rw [el] at e
    match j, e with
    | 0, e => cases e; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    | 1, e => cases e; exact ⟨rfl, .inr (.inl ⟨rfl, rfl⟩)⟩
    | 2, e => cases e; exact ⟨rfl, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩
    | 3, e =>
      rcases hl with ⟨-, rfl⟩ | ⟨ne, rfl⟩
      · cases e
      · cases e; exact ⟨rfl, .inr (.inr (.inr ⟨rfl, rfl, ne⟩))⟩
    | j + 4, e => simp at e
  have len : (reclaimSlots V E to who).length = 4 := by rw [el]; rfl
  have s0 : (reclaimSlots V E to who)[0]? = some (Passed.new V false true) := by rw [el]; rfl
  have s1 : (reclaimSlots V E to who)[1]? = some (Passed.new E false true) := by rw [el]; rfl
  have s2 : (reclaimSlots V E to who)[2]? = some (Passed.new to false true) := by rw [el]; rfl
  have s3 : (reclaimSlots V E to who)[3]? = some last := by rw [el]; rfl
  have N : Allowed W (reclaimSlots V E to who) := by
    refine ⟨by rw [len]; decide, fun i j x _ _ _ _ a b => ?_, fun i j e => ?_, fun i x s w e => full x ?_⟩
    · rcases (only a).2 with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha, na⟩ <;> rcases (only b).2 with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb, nb⟩ <;> first | rfl | (exfalso; subst ha; first | exact VE hb | exact VE hb.symm | exact tV hb | exact tV hb.symm | exact wV hb | exact wV hb.symm | exact tE hb | exact tE hb.symm | exact wE hb | exact wE hb.symm | exact na hb | exact nb hb.symm)
    · rw [el] at e
      match i, e with
      | 0, e | 1, e | 2, e => cases e
      | 3, e =>
        rcases hl with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · cases e; exact ⟨by decide, _, _, _, s2⟩
        · cases e
      | i + 4, e => simp at e
    · rcases (only e).2 with ⟨-, r⟩ | ⟨-, r⟩ | ⟨-, r⟩ | ⟨-, r, -⟩
      · exact .inl r
      · exact .inr (.inl r)
      · exact .inr (.inr (.inl r))
      · exact .inr (.inr (.inr r))
  have d : reclaimData.length < 2 ^ 20 := by decide
  have rE := bk.recs E
  have dv := host.derives
  -- The handler goes through, wherever it begins.
  have run : ∀ {m : GuestMem}, Begins W I (reclaimSlots V E to who) reclaimData m → Whole m (dataOf W (reclaimSlots V E to who)) reclaimData.length →
      ∃ g' y y', Thru S 1 Life.reclaim m g' ∧ Ends m g' ∧ (W to).hw aLamports = some y ∧ (Acc.mk g' (slotAt W (reclaimSlots V E to who) 2)).hw aLamports = some y' ∧ y.toNat + n ≤ y'.toNat := fun {m} B Wm => by
    have prog := began_prog N d B
    obtain ⟨p0, k0, l0, b0⟩ := began_new N d B s0
    obtain ⟨p1, k1, l1, b1⟩ := began_new N d B s1
    obtain ⟨p2, k2, l2, b2⟩ := began_new N d B s2
    -- The last of them.
    have h3 : keyOf_ m (headOf W (reclaimSlots V E to who)) 3 = who ∧ (Acc.mk m (headOf W (reclaimSlots V E to who) 3)).hw aLamports = (W who).hw aLamports := by
      rcases hl with ⟨e, rfl⟩ | ⟨-, rfl⟩
      · have q := began_again (W := W) s3 s2
        exact ⟨by unfold keyOf_ at k2 ⊢; rw [q]; exact k2.trans e.symm, by rw [q, e]; exact e ▸ b2⟩
      · obtain ⟨-, a, -, c⟩ := began_new N d B s3; exact ⟨a, c⟩
    obtain ⟨k3, b3⟩ := h3
    have B' : Began (inputOf W I (reclaimSlots V E to who) reclaimData) m 4 (headOf W (reclaimSlots V E to who)) (lenOf W (reclaimSlots V E to who)) (dataOf W (reclaimSlots V E to who)) 1 := by
      have := B; unfold Begins at this; rwa [len] at this
    obtain ⟨z, hz, -⟩ := bk.held.lamports
    obtain ⟨r1, -, held⟩ := bk.held.like (st.sound _) (began_sound B' (i := 0) (by decide)) l0 iv.len ⟨z, z, hz, b0.trans hz, Nat.le_refl _⟩
    have ri : Rec S K Q (progOf m (dataOf W (reclaimSlots V E to who)) 1) (keyOf_ m (headOf W (reclaimSlots V E to who)) 0) P Bs (keyOf_ m (headOf W (reclaimSlots V E to who)) 1) ⟨m, headOf W (reclaimSlots V E to who) 1⟩ := by
      rw [show progOf m _ 1 = I from prog, k0, k1]
      exact (rec_iff dv).2 (rE.like l1 (st.sound _).small (began_sound B' (i := 1) (by decide)).small)
    have a' : At S Q (progOf m (dataOf W (reclaimSlots V E to who)) 1) (keyOf_ m (headOf W (reclaimSlots V E to who)) 0) .entry i (keyOf_ m (headOf W (reclaimSlots V E to who)) 1) := by
      rw [show progOf m _ 1 = I from prog, k0, k1]; exact (at_iff dv).2 at_
    have own' : (Acc.mk m (headOf W (reclaimSlots V E to who) 1)).own (progOf m (dataOf W (reclaimSlots V E to who)) 1) := by rw [show progOf m _ 1 = I from prog]; exact l1.own_.2 own
    have Er : EntryRec P (W E) i := (rE.says at_ own).2
    obtain ⟨yb, n', is', hb, -⟩ := Er.back
    obtain ⟨et, en⟩ : to = dg4 yb ∧ n = n' := by have := Option.some.inj (is.symm.trans is'); exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    have sz : depositLen ≤ (W E).len := Er.size
    have dl : depositLen = 226 := rfl
    have bk4 : ∀ j, j < 4 → wd m (headOf W (reclaimSlots V E to who) 2 + (aKey + 8 * j)) = dw m (headOf W (reclaimSlots V E to who) 1) (dBack + 8 * j) := fun j hj => by
      rw [key_words (i := 2) Wm B' (by decide) (k2.trans et) hj]
      exact ((l1.data (dBack + 8 * j) (by have : dBack + 32 ≤ 226 := (by decide); omega)).trans (hb j hj)).symm
    have py4 : ∀ j, j < 4 → wd m (headOf W (reclaimSlots V E to who) 3 + (aKey + 8 * j)) = dw m (headOf W (reclaimSlots V E to who) 1) (dPayer + 8 * j) := fun j hj => by
      rw [key_words (i := 3) Wm B' (by decide) (k3.trans paid.2.symm) hj]
      exact ((l1.data (dPayer + 8 * j) (by have : dPayer + 32 ≤ 226 := (by decide); omega)).trans (paid.1 j hj)).symm
    obtain ⟨g', n2, y, y', t, En', is2, hy, hy', le_⟩ := Life.reclaim_accepted Sv T Y B' Wm (by rw [show progOf m _ 1 = I from prog]; exact IsVault.ours Wm B' (by decide) (iv.like l0)) held
      (by have := reached_kept (port_reached since); exact this) froz a' ri own' waits
      (fun e => kind ((l1.data dKind (by have : dKind + 8 ≤ 226 := (by decide); omega)).symm.trans e)) bk4 py4 (by rw [k2, k0]; exact tV) (by rw [k2, k1]; exact tE) (by rw [k3, k0]; exact wV) (by rw [k3, k1]; exact wE)
      (fun j hj x hx => by
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
        · exact few V (.inl rfl) x (b0.symm.trans hx)
        · exact few E (.inr (.inl rfl)) x (b1.symm.trans hx)
        · exact few to (.inr (.inr (.inl rfl))) x (b2.symm.trans hx)
        · exact few who (.inr (.inr (.inr rfl))) x (b3.symm.trans hx))
    rw [k2] at is2
    obtain rfl : n2 = n := congrArg Prod.snd (Option.some.inj (is2.symm.trans is))
    exact ⟨g', y, y', t, En', b2.symm.trans hy, by rw [← p2]; exact hy', le_⟩
  obtain ⟨g', m, B, Wm, t, -, c | ⟨next, still, stays, P', Bs', rent', ps, -, bk', -⟩⟩ := one_more b names life st hn ht on host N d (op := Life.opReclaim) (v := 0) (s := Life.reclaim)
    (by decide +kernel) (fun e => absurd e (by decide)) rfl (here := s0) iv (Sure.or (reclaim_sure T Y)) (fun j x w e => by cases (only e).1) heard
    (fun B _ _ _ i hi no _ _ hV' _ _ a => none_made N d (fun j x s w e z => by
      rcases (only e).2 with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl, -⟩
      · exact absurd iv.own (z.not_own names.prog)
      · exact absurd own (z.not_own names.prog)
      · exact apart.1
      · exact apart.2) B hi no hV' a)
    (fun B Wm => by obtain ⟨g', -, -, t, En', -⟩ := run B Wm; exact ⟨g', t, En'⟩) En hm pays le since early bk
  · exact c.elim
  obtain ⟨g2, y, y', t2, -, hy, hy', le_⟩ := run B Wm
  obtain ⟨u, hu⟩ := t2.ok
  obtain rfl := t.one hu
  exact ⟨_, P', Bs', rent', y, y', next, bk', hy, by rw [after_at N s2]; exact hy', le_⟩
end
#assert_std_axioms BooksOf.waiting_own anyone_reclaims
end SolanaLift.Vault
