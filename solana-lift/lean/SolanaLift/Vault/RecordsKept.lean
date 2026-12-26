-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Foot
import SolanaLift.Vault.Table

/-!
# The program's writes keep its records

`Kept v s` (`KeptWhen`: of some runs): from accounts of which the books are right (`Rec`, `Seat`), a run of the handler `s` leaves the port of its vault, account `v`, as the model says, and accounts of which the books are right for
that port; and to every account of the transaction it did one of the things that `Did` lists, which is what the books of any other vault need of it. It is asked of every account of the transaction, and of
every other that there is (`Beside`).

What it takes for granted of a run is `Setting`, and that slots are far from the largest word (`Slots`). Nothing of what a record says.

It is proved here of some instructions, in `EntriesKept`, `PaidKept`, `LeftKept` and others of the rest, and `ProgramWorld.every_handler` has them all, by cases over the program's table.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

set_option autoImplicit false

section
variable {S : Runtime} {Tx : Acc → Prop} {K : List UInt8 → Nat → UInt64} {Q : Asked} {g0 g g' : GuestMem} {c D l v : Nat} {A L : Nat → Nat} {who : Nat → Nat} {ε : Env} {P P' : Port} {Bs Bs' : List (List Exit)} {I V : Dg}

/-- The books are right of each account of the transaction, as the memory `m` has them. -/
def Right (S : Runtime) (K : List UInt8 → Nat → UInt64) (Q : Asked) (g m : GuestMem) (c : Nat) (A : Nat → Nat) (D l v : Nat) (P : Port) (Bs : List (List Exit)) : Prop :=
  ∀ i, i < c → Rec S K Q (progOf g D l) (keyOf_ g A v) P Bs (keyOf_ g A i) ⟨m, A i⟩
/-- And stay so of each that is not in it. -/
def Beside (S : Runtime) (K : List UInt8 → Nat → UInt64) (Q : Asked) (g : GuestMem) (c : Nat) (A : Nat → Nat) (D l v : Nat) (P P' : Port) (Bs Bs' : List (List Exit)) : Prop :=
  ∀ k x, (∀ i, i < c → k ≠ keyOf_ g A i) → Rec S K Q (progOf g D l) (keyOf_ g A v) P Bs k x → Rec S K Q (progOf g D l) (keyOf_ g A v) P' Bs' k x

def other_ (r : Nat) (o : Trail) : Bool := otherNames.any fun t => named r t o
/-- The record of an entry was there, and is closed. -/
def shut (r : Nat) (o : Trail) : Bool := named r (Kit.word "SSQDEPST") o && gone_ r o

/-- Such an account is at none of the addresses, whatever is written there. -/
theorem Rec.elsewhere {k : Dg} {x y : Acc} (r : Rec S K Q I V P Bs k x) (o : x.own I) {u : UInt64} (hu : u ∈ otherNames) (n : x.w 0 = some u) : Rec S K Q I V P' Bs' k y :=
  have no : ∀ {t : Kind} {m : Nat}, ¬ At S Q I V t m k := fun {t _} a => names_apart t u (by simp only [List.cons_append, List.mem_cons, List.mem_append]; exact .inr (.inl hu)) (Option.some.inj ((r.says a o).1.symm.trans n))
  ⟨fun a => absurd a no, fun a => absurd a no⟩

theorem dg4_zero : dg4 (fun _ => 0) = Dg.zero := rfl
theorem Acc.nobodys.not_own {x : Acc} (h : x.nobodys) (ne : I ≠ Dg.zero) : ¬ x.own I := fun ⟨y, a, b⟩ => by
  have e : ∀ j, j < 4 → y j = 0 := fun j hj => Option.some.inj ((a j hj).symm.trans (h j hj))
  refine ne (b.symm.trans ?_)
  simp only [dg4, e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide)]; rfl

/-- An account of another program is at none of them, whatever is written there. -/
theorem Rec.alien {k : Dg} {x y : Acc} (r : Rec S K Q I V P Bs k x) (no : ¬ x.own I) (some_ : ¬ x.nobodys) : Rec S K Q I V P' Bs' k y :=
  ⟨fun a => absurd (r.unsaid a no).1 some_, fun a => absurd (r.unsaid a no).1 some_⟩

/-- A record of an entry that is closed: nothing is said there any more, but that the entry was taken or given back (`done`). -/
theorem Rec.gone {k : Dg} {x y : Acc} (ne : I ≠ Dg.zero) (r : Rec S K Q I V P Bs k x) (o : x.own I) (n : x.w 0 = some (Kit.word "SSQDEPST")) (z : y.nobodys)
    (done : ∀ {m : Nat}, At S Q I V .entry m k → Unsaid Q P' Bs' .entry m) : Rec S K Q I V P' Bs' k y :=
  ⟨fun _ q => absurd q (z.not_own ne), fun {t m} a _ => ⟨z, by
    obtain rfl := tags_apart t .entry (Option.some.inj ((r.says a o).1.symm.trans n))
    exact done a⟩⟩

/-- An account made under a name that is of no address of the vault's is at none of them. -/
theorem Rec.strange_ {k : Dg} {x y : Acc} (made : ∀ {t : Kind} {n : Nat}, At S Q I V t n k → y.w 0 = some (Kit.word t.tag)) {u : UInt64} (hu : u ∈ strangeNames) (n : y.w 0 = some u) : Rec S K Q I V P Bs k x :=
  have no : ∀ {t : Kind} {m : Nat}, ¬ At S Q I V t m k := fun {t _} a => names_apart t u (by simp only [List.cons_append, List.mem_cons, List.mem_append]; exact .inr (.inr hu)) (Option.some.inj ((made a).symm.trans n))
  ⟨fun a => absurd a no, fun a => absurd a no⟩

/-- **A run that changes no other record.** Each account is as it was, or was another's record of this program, or was made under another name, or is one that `spec` speaks of, for which `h` has what is so of
it afterwards. What is so of the first follows by `F` from what was, of a key that is none of those. -/
theorem right_after (B : Began g0 g c A L D l) (st : Setting S Q g g' c A D l v) {Ks : List Nat} (lt : ∀ i ∈ Ks, i < c) (q : SameOf Ks A who) {o : Trail} (H : Holds ε (regionsOf Ks who) o.at_.sym g') (e0 : ε.g0 = g)
    (eb : ε.base = baseOf A D l) (ex : ε.ext = extOf L) (evs : ∀ e ∈ o.evs, e.holds S ε (regionsOf Ks who)) {v' : Nat} {spec : Nat → Trail → Bool} (t : tidy v' Ks who spec o = true) (r : Right S K Q g g c A D l v P Bs)
    (h : ∀ j ∈ Ks, who j = j → spec (j + 1) o = true → Rec S K Q (progOf g D l) (keyOf_ g A v) P' Bs' (keyOf_ g A j) ⟨g', A j⟩)
    (F : ∀ i, i < c → (∀ j ∈ Ks, who j = j → spec (j + 1) o = true → A i ≠ A j) → ∀ x, Rec S K Q (progOf g D l) (keyOf_ g A v) P Bs (keyOf_ g A i) x → Rec S K Q (progOf g D l) (keyOf_ g A v) P' Bs' (keyOf_ g A i) x) :
    Right S K Q g g' c A D l v P' Bs' := fun i hi => by
  have W := st.whole
  simp only [tidy, Bool.and_eq_true] at t
  have sm := B.small hi
  -- One of which `spec` speaks, by whatever number it is given.
  by_cases sp : ∃ j ∈ Ks, who j = j ∧ spec (j + 1) o = true ∧ A i = A j
  · obtain ⟨j, hj, wj, s, e⟩ := sp
    have := h j hj wj s
    rwa [← e, show keyOf_ g A j = keyOf_ g A i by unfold keyOf_; rw [e]] at this
  have t2 : (Ks.all fun i => who i != i || tame (regionsOf Ks who) (i + 1) o.at_.sym.cells || (familiar v' (i + 1) o || strange (i + 1) o || spec (i + 1) o)) = true := List.all_eq_true.mpr fun j hj => by
    have := List.all_eq_true.mp t.2 j hj
    simp only [plain, Bool.or_eq_true, Bool.and_eq_true] at this ⊢
    exact this.elim (fun x => x.elim (fun y => .inl (.inl y)) fun y => .inl (.inr y.1)) .inr
  rcases accounts_after B lt q H e0 eb ex t2 t.1 i hi with like | ⟨j, hj, wj, e, s⟩
  · exact F i hi (fun j hj wj s e => sp ⟨j, hj, wj, s, e⟩) _ (Rec.like like (by dsimp only; omega) (by dsimp only; omega) (r i hi))
  · have ea : (Acc.mk g (A i)) = Acc.mk g (A j) := by rw [e]
    have old : ∀ {u : UInt64}, u ∈ otherNames → named (j + 1) u o = true → Rec S K Q (progOf g D l) (keyOf_ g A v) P' Bs' (keyOf_ g A i) ⟨g', A i⟩ := fun hu n => by
      obtain ⟨own, tag⟩ := named_ok W B H e0 eb (lt j hj) n
      exact Rec.elsewhere (r i hi) (ea ▸ own) hu (ea ▸ tag)
    simp only [Bool.or_eq_true] at s
    rcases s with (s | s) | s
    · simp only [familiar, Bool.or_eq_true, Bool.and_eq_true] at s
      rcases s with s | al
      rotate_left
      · obtain ⟨a1, a2, -⟩ := alien_ok W B H (placeIn (who := who) B e0 eb (lt j hj) hj wj) al
        exact Rec.alien (r i hi) (ea ▸ a1) (ea ▸ a2)
      rcases s with ⟨⟨⟨-, n⟩, -⟩, -⟩ | ⟨n, -⟩
      · exact old (by simp [otherNames]) n
      · exact old (by simp [otherNames]) n
    · obtain ⟨no, own, u, hu, tag⟩ := strange_ok W B H (placeIn (who := who) B e0 eb (lt j hj) hj wj) (mem_regionsOf.2 (.inr (.inr (.inl rfl)))) evs s
      have ea' : (Acc.mk g' (A i)) = Acc.mk g' (A j) := by rw [e]
      exact Rec.strange_ (st.made i hi (ea ▸ no) (ea' ▸ own)) hu (ea' ▸ tag)
    · exact absurd ⟨j, hj, wj, s, e⟩ sp

/-! ## The vault's own words that a port does not have -/

/-- The number of the next batch, how many entries are resolved, and what was claimed; and that the exits are those of the batches. -/
structure Seat (more : Nat) (P : Port) (Bs : List (List Exit)) (g : GuestMem) (a : Nat) : Prop where
  seq : ∃ x, dw g a vSeq = some x ∧ x.toNat = Bs.length
  resolved : ∃ x, dw g a vResolved = some x ∧ x.toNat ≤ P.v.deposits.length
  claimed : Paid P g a
  exits : P.v.exits.length = before Bs Bs.length
  /-- How many slots an entry may wait on top of the window, for its key. -/
  keys : ∃ x, dw g a vKeys = some x ∧ x.toNat = more

/-- None of those was written; or the entry that was sent is resolved at once. -/
def sits (r : Nat) (o : Trail) : Bool := keeps o.at_.sym r [vSeq, vResolved, vClaimed, vKeys]
def sitsSent (r : Nat) (o : Trail) : Bool := keeps o.at_.sym r [vSeq, vClaimed, vKeys] &&
  (Sym.look .b8 r (aData + vResolved) o.at_.sym.cells = some (was r vResolved) || Sym.look .b8 r (aData + vResolved) o.at_.sym.cells = some (.bin .add (was r vDeposits) (.lit 1)))

theorem Seat.stays {o : Trail} {U : List Nat} (H : Holds ε U o.at_.sym g') (e0 : ε.g0 = g) {r a : Nat} (hr : r ∈ U) (hb : ε.base r = a) (s : sits r o = true) (d : P'.v.deposits = P.v.deposits) (e : P'.v.exits = P.v.exits)
    (cl : P'.v.claimed = P.v.claimed) {more : Nat} (h : Seat more P Bs g a) : Seat more P' Bs g' a := by
  have go : ∀ {o' : Nat}, o' ∈ [vSeq, vResolved, vClaimed, vKeys] → ∀ {x}, dw g a o' = some x → dw g' a o' = some x := fun m x hx => by
    have := kept_word H hr s m (x := _) (by rw [hb, e0]; exact hx)
    rwa [hb] at this
  obtain ⟨x, x1, x2⟩ := h.seq
  obtain ⟨y, y1, y2⟩ := h.resolved
  obtain ⟨z, z1, z2⟩ := h.claimed
  obtain ⟨w, w1, w2⟩ := h.keys
  exact ⟨⟨x, go (by simp) x1, x2⟩, ⟨y, go (by simp) y1, by rw [d]; exact y2⟩, ⟨z, go (by simp) z1, by rw [e, cl]; exact z2⟩, by rw [e]; exact h.exits, ⟨w, go (by simp) w1, w2⟩⟩

theorem Seat.sent {o : Trail} {U : List Nat} (H : Holds ε U o.at_.sym g') (e0 : ε.g0 = g) {r a : Nat} (hr : r ∈ U) (r1 : 1 ≤ r ∧ r ≤ 32) (hb : ε.base r = a) (s : sitsSent r o = true) {rent n now : Nat} {back : Dg}
    (hV : Held P rent g a) {more : Nat} (h : Seat more P Bs g a) : Seat more (P.sends back n now) Bs g' a := by
  simp only [sitsSent, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at s
  have go : ∀ {o' : Nat}, o' ∈ [vSeq, vClaimed, vKeys] → ∀ {x}, dw g a o' = some x → dw g' a o' = some x := fun m x hx => by
    have := kept_word H hr s.1 m (x := _) (by rw [hb, e0]; exact hx)
    rwa [hb] at this
  have rr : room r = 10328 := by unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  have old : ∀ {o' : Nat} {x : UInt64}, dw g a o' = some x → (was r o').val ε = x := fun {o' x} e => by
    show (ε.g0.load _ (.ofNat (ε.base _ + _))).getD 0 = _; rw [hb, e0, show g.load .b8 _ = _ from e]; rfl
  obtain ⟨x, x1, x2⟩ := h.seq
  obtain ⟨y, y1, y2⟩ := h.resolved
  obtain ⟨z, z1, z2⟩ := h.claimed
  obtain ⟨w, w1, w2⟩ := h.keys
  obtain ⟨m, m1, m2⟩ := hV.made
  have len : (P.sends back n now).v.deposits.length = P.v.deposits.length + 1 := by show (P.v.deposits ++ [_]).length = _; simp
  have after : ∀ {u : V}, Sym.look .b8 r (aData + vResolved) o.at_.sym.cells = some u → dw g' a vResolved = some (u.val ε) := fun hl => by
    have := H.field hr (by rw [rr]; decide) hl (y := y) (by rw [e0]; show g.load _ (.ofNat (ε.base _ + _)) = _; rw [hb]; exact y1)
    rwa [show ε.at_ _ _ = .ofNat (_ + _) from congrArg (fun a => UInt64.ofNat (a + _)) hb] at this
  refine ⟨⟨x, go (by simp) x1, x2⟩, ?_, ⟨z, go (by simp) z1, z2⟩, h.exits, ⟨w, go (by simp) w1, w2⟩⟩
  rw [len]
  rcases s.2 with s | s
  · exact ⟨_, after s, by rw [old y1]; omega⟩
  · refine ⟨_, after s, ?_⟩
    show ((was r vDeposits).val ε + 1).toNat ≤ _
    rw [old m1, UInt64.toNat_add, ← m2]
    exact Nat.mod_le _ _

/-- The place in its batch that a claim's data names. -/
def claimAt (g : GuestMem) (D : Nat) : Nat := ((g.load .b4 (.ofNat (D + cIndex))).getD 0).toNat
/-- **Two things that were hashed for this claim have one digest**: among the blocks of the tree of the batch that the instruction's data names, and of the path that it shows from the exit at the place that it
names, to one of the transaction's accounts or to whoever settled. Nothing here is open: of all the recipients that there could be some have a leaf with the digest of another's, and that would be no news. -/
def Clash (K : List UInt8 → Nat → UInt64) (g : GuestMem) (c : Nat) (A : Nat → Nat) (D v : Nat) (Bs : List (List Exit)) : Prop :=
  ∃ es to, Bs[(wAt g (.ofNat (D + cSeq))).toNat]? = some es ∧ ((∃ j, j < c ∧ to = keyOf_ g A j) ∨ to = whoever) ∧
    Collides K (keyOf_ g A v) (wAt g (.ofNat (D + cSeq))) es (sibsOf g D) (claimAt g D) (claimExit g D to)

/-- **A vault that waits longer goes on as well**: what the model allows of a window it allows of that window and the slots that key holders have. -/
theorem _root_.PanZk.Zkvm.SolanaSquared.Book.Acts.wait {M : Type} {H : Comp} {N : Native M} {vault : Dg} {now : Nat} {ps : List (Dg × Nat)} (h : Acts H Q N vault now P ps P') (more : Nat) :
    Acts H Q N vault now (Settle.patient P more) ps (Settle.patient P' more) := by
  cases h with
  | send back n live => exact .send (Settle.patient P more) back n live
  | settle i es r live on rec cov tim => exact .settle (Settle.patient P more) i es r live on rec cov fun t h => Nat.le_trans (tim t h) (by show t + P.window ≤ t + (P.window + more); omega)
  | rest ps v' m d i s => exact .rest (Settle.patient P more) ps v' m d i s

/-- **From right books a run comes to right books**, by one move of the model, for the vault as account `v`. An entry may wait `more` slots longer than the vault's window, for its key. -/
def BooksKept (H : Comp) (N : Native Unit) (vault : Dg) (S : Runtime) (T : Acc → Prop) (K : List UInt8 → Nat → UInt64) (Q : Asked) (g g' : GuestMem) (c : Nat) (A : Nat → Nat) (D l v : Nat) : Prop :=
  ∀ {P : Port} {Bs : List (List Exit)} {rent more slot now : Nat}, slot ≤ now → Tells S now → Since H Q N vault slot (Settle.patient P more) → Mine P → Slots S P → Held P rent g (A v) → Seat more P Bs g (A v) → Right S K Q g g c A D l v P Bs →
    Clash K g c A D v Bs ∨ ∃ P' Bs' ps, (P' = P ∨ Acts H Q N vault now (Settle.patient P more) ps (Settle.patient P' more)) ∧ Mine P' ∧ Held P' rent g' (A v) ∧ Seat more P' Bs' g' (A v) ∧ TagSame g g' ∧ Right S K Q g g' c A D l v P' Bs' ∧ Beside S K Q g c A D l v P P' Bs Bs' ∧
      Foot S Q T g g' c A D l v

/-- **A handler's books**, in the runs of which `W` holds. -/
def KeptWhen (W : GuestMem → Nat → (Nat → Nat) → Nat → Nat → Prop) (H : Comp) (N : Native Unit) (vault : Dg) (S : Runtime) (T : Acc → Prop) (K : List UInt8 → Nat → UInt64) (Q : Asked) (v : Nat) (s : Stm) : Prop :=
  ∀ {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}, Began g0 g c A L D l → s.eval S statements (n + 1) 1 g = .ok g' → Setting S Q g g' c A D l v → progOf g D l ≠ Dg.zero →
    (∀ i, i < c → (Acc.mk g (A i)).own (progOf g D l) → (Acc.mk g (A i)).w 0 = some Settle.checkTag → T ⟨g, A i⟩) → W g c A D l → BooksKept H N vault S T K Q g g' c A D l v
/-- **A handler's books**, in every run. -/
def Kept (H : Comp) (N : Native Unit) (vault : Dg) (S : Runtime) (T : Acc → Prop) (K : List UInt8 → Nat → UInt64) (Q : Asked) (v : Nat) (s : Stm) : Prop :=
  ∀ {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}, Began g0 g c A L D l → s.eval S statements (n + 1) 1 g = .ok g' → Setting S Q g g' c A D l v → progOf g D l ≠ Dg.zero →
    (∀ i, i < c → (Acc.mk g (A i)).own (progOf g D l) → (Acc.mk g (A i)).w 0 = some Settle.checkTag → T ⟨g, A i⟩) → BooksKept H N vault S T K Q g g' c A D l v
theorem Kept.when {H : Comp} {N : Native Unit} {vault : Dg} {s : Stm} (h : Kept H N vault S Tx K Q v s) (W : GuestMem → Nat → (Nat → Nat) → Nat → Nat → Prop) : KeptWhen W H N vault S Tx K Q v s := fun B r st nz chk _ => h B r st nz chk

/-- **A handler's books, whatever was hashed**: as `Kept`, of an instruction that no two inputs with one digest can mislead. -/
def Sure (H : Comp) (N : Native Unit) (vault : Dg) (S : Runtime) (T : Acc → Prop) (K : List UInt8 → Nat → UInt64) (Q : Asked) (v : Nat) (s : Stm) : Prop :=
  ∀ {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}, Began g0 g c A L D l → s.eval S statements (n + 1) 1 g = .ok g' → Setting S Q g g' c A D l v → progOf g D l ≠ Dg.zero →
    (∀ i, i < c → (Acc.mk g (A i)).own (progOf g D l) → (Acc.mk g (A i)).w 0 = some Settle.checkTag → T ⟨g, A i⟩) →
  ∀ {P : Port} {Bs : List (List Exit)} {rent more slot now : Nat}, slot ≤ now → Tells S now → Since H Q N vault slot (Settle.patient P more) → Mine P → Slots S P → Held P rent g (A v) → Seat more P Bs g (A v) → Right S K Q g g c A D l v P Bs →
    ∃ P' Bs' ps, (P' = P ∨ Acts H Q N vault now (Settle.patient P more) ps (Settle.patient P' more)) ∧ Mine P' ∧ Held P' rent g' (A v) ∧ Seat more P' Bs' g' (A v) ∧ TagSame g g' ∧ Right S K Q g g' c A D l v P' Bs' ∧ Beside S K Q g c A D l v P P' Bs Bs' ∧
      Foot S Q T g g' c A D l v
theorem Sure.kept {H : Comp} {N : Native Unit} {vault : Dg} {s : Stm} (h : Sure H N vault S Tx K Q v s) : Kept H N vault S Tx K Q v s := by
  intro _ _ _ _ _ _ _ _ _ b1 b2 b3 b4 b5 _ _ _ _ _ _ c1 c2 c3 c4 c5 c6 c7 c8
  exact .inr (h b1 b2 b3 b4 b5 c1 c2 c3 c4 c5 c6 c7 c8)

/-- A handler after which the port is what it was, or frozen, and which changes no record of the vault's. The accounts that `spec` names are its own to speak of: they are at no address of the vault's. -/
theorem quiet_ends {Ks : List Nat} {s : Stm} {H : Comp} {N : Native Unit} {vault : Dg} (kv : v ∈ Ks)
    (count : ∀ {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}, Began g0 g c A L D l → s.eval S statements (n + 1) 1 g = .ok g' → ∀ i ∈ Ks, i < c) {spec : (Nat → Nat) → Nat → Trail → Bool}
    (e : EndsAs S Ks s (fun who o => tidy (who v + 1) Ks who (spec who) o && sits (who v + 1) o))
    (port : ∀ {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}, Began g0 g c A L D l → s.eval S statements (n + 1) 1 g = .ok g' → ∀ {P : Port} {rent now : Nat}, Tells S now → Held P rent g (A v) →
      ∃ P' ps, (P' = P ∨ P' = ⟨{ P.v with frozen := true }, P.sent, P.window, P.gap⟩) ∧ (P' = P ∨ Acts H Q N vault now P ps P') ∧ Held P' rent g' (A v) ∧ TagSame g g')
    (own : ∀ {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat} {who : Nat → Nat} {o : Trail} {ε : Env}, Began g0 g c A L D l → s.eval S statements (n + 1) 1 g = .ok g' → Whole g D l → SameOf Ks A who →
      Holds ε (regionsOf Ks who) o.at_.sym g' → ε.g0 = g → ε.base = baseOf A D l → ∀ j ∈ Ks, who j = j → spec who (j + 1) o = true →
        (∃ u ∈ otherNames, (Acc.mk g (A j)).own (progOf g D l) ∧ (Acc.mk g (A j)).w 0 = some u) ∧ Did S Q Tx (progOf g D l) (keyOf_ g A v) (keyOf_ g A j) ⟨g, A j⟩ ⟨g', A j⟩) : Sure H N vault S Tx K Q v s := by
  intro g0 g g' c D l n A L B r st _ _ P Bs rent more slot now _ clk _ mine _ hV seat right
  obtain ⟨P', ps, which, acts, held, tag⟩ := port B r clk hV
  obtain ⟨who, o, ε, q, says, eb, ex, e0, H', -, evs⟩ := e B (count B r) r
  rw [Bool.and_eq_true] at says
  have lt := count B r
  have few := B.walked.few
  obtain ⟨f1, f2, f3⟩ := q.first v kv
  have F : ∀ {k x}, Rec S K Q (progOf g D l) (keyOf_ g A v) P Bs k x → Rec S K Q (progOf g D l) (keyOf_ g A v) P' Bs k x := fun h => by
    rcases which with rfl | rfl
    · exact h
    · exact h.froze
  have same : P'.v.deposits = P.v.deposits ∧ P'.v.exits = P.v.exits ∧ P'.v.claimed = P.v.claimed := by rcases which with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  have pv := placeIn (who := who) B e0 eb (lt _ f1) f1 f2
  refine ⟨P', Bs, ps, acts.imp id (·.wait more), ?_, held, ?_, tag, right_after B st lt q H' e0 eb ex evs says.1 right (fun j hj wj s => ?_) fun _ _ _ _ h => F h, fun _ _ _ h => F h,
    foot_after B st.whole lt q H' e0 eb ex evs kv says.1 fun j hj wj s => (own B r st.whole q H' e0 eb j hj wj s).2⟩
  · rcases which with rfl | rfl <;> exact mine
  · rw [f3] at seat ⊢
    exact seat.stays H' e0 pv.there pv.base says.2 same.1 same.2.1 same.2.2
  · obtain ⟨⟨u, hu, own_, tag_⟩, -⟩ := own B r st.whole q H' e0 eb j hj wj s
    exact Rec.elsewhere (right j (lt j hj)) own_ hu tag_

/-- As `quiet_ends`, by a run through every shape of the accounts. -/
theorem quiet_kept (T : Tidy' S) (Y : SystemDoes S) {Ks : List Nat} (nd : Ks.Nodup) {J : (Nat → Nat) → List Join} {s : Stm} {k : Nat} {H : Comp} {N : Native Unit} {vault : Dg} (kv : v ∈ Ks)
    (count : ∀ {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}, Began g0 g c A L D l → s.eval S statements (n + 1) 1 g = .ok g' → ∀ i ∈ Ks, i < c) {spec : (Nat → Nat) → Nat → Trail → Bool}
    (e : sweepsOf Ks J s k (fun who o => tidy (who v + 1) Ks who (spec who) o && sits (who v + 1) o) = true)
    (port : ∀ {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}, Began g0 g c A L D l → s.eval S statements (n + 1) 1 g = .ok g' → ∀ {P : Port} {rent now : Nat}, Tells S now → Held P rent g (A v) →
      ∃ P' ps, (P' = P ∨ P' = ⟨{ P.v with frozen := true }, P.sent, P.window, P.gap⟩) ∧ (P' = P ∨ Acts H Q N vault now P ps P') ∧ Held P' rent g' (A v) ∧ TagSame g g')
    (own : ∀ {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat} {who : Nat → Nat} {o : Trail} {ε : Env}, Began g0 g c A L D l → s.eval S statements (n + 1) 1 g = .ok g' → Whole g D l → SameOf Ks A who →
      Holds ε (regionsOf Ks who) o.at_.sym g' → ε.g0 = g → ε.base = baseOf A D l → ∀ j ∈ Ks, who j = j → spec who (j + 1) o = true →
        (∃ u ∈ otherNames, (Acc.mk g (A j)).own (progOf g D l) ∧ (Acc.mk g (A j)).w 0 = some u) ∧ Did S Q Tx (progOf g D l) (keyOf_ g A v) (keyOf_ g A j) ⟨g, A j⟩ ⟨g', A j⟩) : Sure H N vault S Tx K Q v s :=
  quiet_ends kv count (endsAs_of T Y nd e) port own

/-- **A handler that writes nothing that a port or a record is read from** leaves all books as they are: each account that it writes is as it was, or another record of this program's, or another program's. -/
theorem still_ends {Ks : List Nat} {s : Stm} {H : Comp} {N : Native Unit} {vault : Dg} (kv : v ∈ Ks) (few : ∀ i ∈ Ks, i < 32)
    (count : ∀ {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}, Began g0 g c A L D l → s.eval S statements (n + 1) 1 g = .ok g' → ∀ i ∈ Ks, i < c)
    (e : EndsAs S Ks s (fun who o => tidy (who v + 1) Ks who (fun _ _ => false) o && sits (who v + 1) o && untouches o.at_ (who v + 1))) : Kept H N vault S Tx K Q v s :=
  Sure.kept <| quiet_ends (spec := fun _ _ _ => false) kv count
    (fun B lt r => by
      obtain ⟨who, o, ε, q, says, rest⟩ := e B lt r
      rw [Bool.and_eq_true] at says
      exact ⟨who, o, ε, q, says.1, rest⟩)
    (fun B r _ _ _ _ hV => by
      obtain ⟨who, o, ε, q, says, eb, -, e0, H', -, -⟩ := e B (count B r) r
      rw [Bool.and_eq_true] at says
      obtain ⟨f1, f2, f3⟩ := q.first v kv
      rw [f3] at hV ⊢
      have h := untouched H' eb e0 (i := who v) (few _ f1) (mem_regionsOf.2 (.inl rfl)) (mem_regionsOf.2 (.inr (.inr (.inr ⟨who v, f1, f2, rfl⟩)))) says.2 hV
      exact ⟨_, [], .inl rfl, .inl rfl, h.1, h.2⟩)
    (fun _ _ _ _ _ _ _ _ _ _ s => by cases s)

/-- Only the vault is tracked. The sweep must account for every write without
an exception for an auxiliary account. -/
theorem quiet_vault (T : Tidy' S) (Y : SystemDoes S) {J : List Join} {s : Stm} {k : Nat} {H : Comp} {N : Native Unit} {vault : Dg}
    (count : ∀ {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}, Began g0 g c A L D l → s.eval S statements (n + 1) 1 g = .ok g' → 0 < c)
    (e : sweepsOf [0] (fun _ => J) s k (fun who o => tidy (who 0 + 1) [0] who (fun _ _ => false) o && sits (who 0 + 1) o) = true)
    (port : ∀ {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}, Began g0 g c A L D l → s.eval S statements (n + 1) 1 g = .ok g' → ∀ {P : Port} {rent now : Nat}, Tells S now → Held P rent g (A 0) →
      ∃ P' ps, (P' = P ∨ P' = ⟨{ P.v with frozen := true }, P.sent, P.window, P.gap⟩) ∧ (P' = P ∨ Acts H Q N vault now P ps P') ∧ Held P' rent g' (A 0) ∧ TagSame g g') : Sure H N vault S Tx K Q 0 s :=
  quiet_kept T Y (Ks := [0]) (J := fun _ => J) (spec := fun _ _ _ => false) (by decide) (by decide)
    (fun B r i hi => by cases List.mem_singleton.mp hi; exact count B r) e port
    (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)

section
open Settle
variable {H : Comp} {N : Native Unit} {vault : Dg}

/-- The check that a call writes: in the place of account 2, and still one. -/
def checkOwn (who : Nat → Nat) (r : Nat) (o : Trail) : Bool := r == who 2 + 1 && named r checkTag o && headKept r o

theorem check_own {Ks : List Nat} (k2 : 2 ∈ Ks) (lt : ∀ i ∈ Ks, i < c) (B : Began g0 g c A L D l) (W : Whole g D l) (q : SameOf Ks A who) {o : Trail} (H : Holds ε (regionsOf Ks who) o.at_.sym g') (e0 : ε.g0 = g)
    (eb : ε.base = baseOf A D l) (tells : Tx ⟨g, A 2⟩ → Tx ⟨g', A 2⟩) {j : Nat} (hj : j ∈ Ks) (wj : who j = j) (s : checkOwn who (j + 1) o = true) :
    (∃ u ∈ otherNames, (Acc.mk g (A j)).own (progOf g D l) ∧ (Acc.mk g (A j)).w 0 = some u) ∧ Did S Q Tx (progOf g D l) (keyOf_ g A v) (keyOf_ g A j) ⟨g, A j⟩ ⟨g', A j⟩ := by
  simp only [checkOwn, Bool.and_eq_true] at s
  obtain ⟨⟨e, n⟩, k⟩ := s
  obtain rfl : j = who 2 := by have := eq_of_beq e; omega
  obtain ⟨own, tag⟩ := named_ok W B H e0 eb (lt _ hj) n
  obtain ⟨own', tag'⟩ := headKept_ok W B H (placeIn (who := who) B e0 eb (lt _ hj) hj wj) k own tag
  rw [(q.first 2 k2).2.2] at tells
  exact ⟨⟨_, by simp [otherNames], own, tag⟩, .kept _ own tag (.other (by simp [otherNames]) others_apart.1.symm) (fun _ t _ => tells t) (.inr ⟨own', tag', fun e => absurd e.symm others_apart.1, unkind (by simp [otherNames])⟩)⟩

theorem hand_off_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S Tx K Q 0 Life.handOff :=
  Sure.kept <| quiet_vault T Y (J := handOffJ) (k := 2000) (fun B r => by rw [count_is (N := 2) (by decide +kernel) B r]; decide) (by decide +kernel) fun B r _ _ _ _ hV =>
    have h := hand_off_leaves T Y B r hV
    ⟨_, [], .inl rfl, .inl rfl, h.1, h.2⟩
theorem check_settle_kept (T : Tidy' S) (Y : SystemDoes S)
    (tells : ∀ {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}, Began g0 g c A L D l → Settle.checkSettle.eval S statements (n + 1) 1 g = .ok g' → Tx ⟨g, A 2⟩ → Tx ⟨g', A 2⟩) : Kept H N vault S Tx K Q 1 Settle.checkSettle :=
  Sure.kept <| quiet_kept T Y (Ks := [0, 1, 2]) (J := fun _ => checkSettleJ) (k := 2000) (spec := checkOwn)
    (own := fun B r W q H e0 eb _ hj wj s => check_own (by decide) (fun i hi => Nat.lt_of_lt_of_le ((by decide : ∀ i ∈ [0, 1, 2], i < 3) i hi) (check_settle_three B r)) B W q H e0 eb (tells B r) hj wj s) (by decide) (by decide) (fun B r i hi => Nat.lt_of_lt_of_le ((by decide : ∀ i ∈ [0, 1, 2], i < 3) i hi) (check_settle_three B r)) (by decide +kernel) fun B r _ _ _ _ hV =>
    have h := check_settle_leaves T Y B r hV
    ⟨_, [], .inl rfl, .inl rfl, h.1, h.2⟩
theorem flows_kept (T : Tidy' S) (Y : SystemDoes S)
    (tells : ∀ {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}, Began g0 g c A L D l → Settle.flows.eval S statements (n + 1) 1 g = .ok g' → Tx ⟨g, A 2⟩ → Tx ⟨g', A 2⟩) : Kept H N vault S Tx K Q 1 Settle.flows :=
  Sure.kept <| quiet_kept T Y (Ks := [0, 1, 2]) (J := fun who => flowsJ (who 2 + 1)) (k := 2000) (spec := checkOwn)
    (own := fun B r W q H e0 eb _ hj wj s => check_own (by decide) (by rw [count_is (N := 3) (by decide +kernel) B r]; decide) B W q H e0 eb (tells B r) hj wj s) (by decide) (by decide) (fun B r => by rw [count_is (N := 3) (by decide +kernel) B r]; decide) (by decide +kernel) fun B r _ _ _ _ hV =>
    have h := flows_leaves T Y B r hV
    ⟨_, [], .inl rfl, .inl rfl, h.1, h.2⟩
theorem freeze_sure (T : Tidy' S) (Y : SystemDoes S) : Sure H N vault S Tx K Q 0 Life.freeze :=
  quiet_vault T Y (J := []) (k := 2000) (fun B r => by rw [count_is (N := 1) (by decide +kernel) B r]; decide) (by decide +kernel) fun B r _ _ _ clk hV => by
    obtain ⟨-, t, told, acts, held, -, kept⟩ := Life.freeze_acts (H := H) (Q := Q) (N := N) (vault := vault) T B r hV
    obtain rfl := clk t told
    exact ⟨_, _, .inr rfl, .inr acts, held, kept⟩
theorem freeze_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S Tx K Q 0 Life.freeze := Sure.kept (freeze_sure T Y)

/-! ## An entry that is closed -/

/-- The record in place `r` was found at the address of its own number, under the vault in place `v`. -/
def entryAt (v r : Nat) (o : Trail) : Bool := o.at_.log.any fun c => findsAt c "SSQDEPST" v r (aData + dIndex) 8 &&
  (List.range 4).all fun j => ([⟨.eq, .old .b8 r (aKey + 8 * j), .new (c.given + j), true⟩] : List Fact) ∈ o.at_.sym.facts

/-- So it is at the address of the entry whose number it has. -/
theorem entryAt_ok (T : Tidy' S) (W : Whole g D l) (B : Began g0 g c A L D l) {U : List Nat} {o : Trail} (H : Holds ε U o.at_.sym g') (e0 : ε.g0 = g) (eb : ε.base = baseOf A D l) (h0 : 0 ∈ U)
    (log : ∀ x ∈ o.at_.log, x.holds S ε U) {v j : Nat} (hv : v < c) (hj : j < c) (h : entryAt (v + 1) (j + 1) o = true) {x : UInt64} (hx : (Acc.mk g (A j)).w dIndex = some x) :
    At S Q (progOf g D l) (keyOf_ g A v) .entry x.toNat (keyOf_ g A j) := by
  have few := B.walked.few
  obtain ⟨cl, hc, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  have sv := B.small hv; have sj := B.small hj
  have ap := B.walked.low
  have R : Roomy 32768 ε.g0 := by rw [e0]; obtain ⟨y, hy⟩ := W.heap; exact roomy_of B.flat (o := 32760) (by decide) hy
  have bs : ∀ {i}, i < c → ε.base (i + 1) = A i := fun {i} hi => by rw [eb]; exact base_acct (by omega)
  have bp : ε.base rProg = D + l := by rw [eb]; rfl
  have d := derived_then T (log cl hc) h0 R (by decide) h.1 (by rw [bs hv]; omega) (by rw [bs hj]; omega) (by rw [bp]; omega) (by decide)
  refine ⟨by have := x.toNat_lt; simpa [Kind.has] using this, ?_⟩
  have at1 : ∀ {i p}, i < c → ε.at_ (i + 1) p = .ofNat (A i + p) := fun {i p} hi => congrArg (fun a => UInt64.ofNat (a + p)) (bs hi)
  have at2 : ε.at_ rProg 0 = .ofNat (D + l) := congrArg (fun a => UInt64.ofNat (a + 0)) bp
  rw [at1 hv, at1 hj, at2, e0, bytes_word, wAt_load B.flat (v := x) hx] at d
  have key : dg4 (fun j => ε.gave (cl.given + j)) = keyOf_ g A j := by
    refine (dgOf_load B.flat fun k hk => ?_).symm
    have f := H.fact (h.2 k hk)
    obtain ⟨y, hy⟩ := W.there B hj (o := aKey + 8 * k) (by have : aKey = 8 := rfl; have : aData + growth = 10328 := rfl; omega)
    simp only [Fact.holds, evalJcc64, beq_iff_eq, V.val, at1 hj, e0] at f
    rw [show g.load .b8 (.ofNat (A j + (aKey + 8 * k))) = some y from hy] at f
    rw [← UInt64.ofNat_add, Nat.add_assoc]
    exact hy.trans (congrArg some f)
  rw [key] at d
  show Derived S _ [tagB "SSQDEPST", _, leB 8 (.ofNat x.toNat)] _
  rw [UInt64.ofNat_toNat]; exact d

theorem EntryRec.is_ {x : Acc} {i : Nat} (r : EntryRec P x i) : IsEntry P x.g x.a i := by
  obtain ⟨y, n, a, b, d⟩ := r.back
  exact ⟨⟨y, n, a, b, d⟩, r.fresh⟩

/-- The one record that is closed is account 1's. -/
def shutOne (who : Nat → Nat) (r : Nat) (o : Trail) : Bool := r == who 1 + 1 && shut r o
def shutSays (Ks : List Nat) (who : Nat → Nat) (o : Trail) : Bool := tidy (who 0 + 1) Ks who (shutOne who) o && shut (who 1 + 1) o && entryAt (who 0 + 1) (who 1 + 1) o && sits (who 0 + 1) o
/-- What a closed record leaves: nothing is said of its account. -/
theorem shut_rec (W : Whole g D l) (B : Began g0 g c A L D l) {U : List Nat} {o : Trail} (H : Holds ε U o.at_.sym g') (e0 : ε.g0 = g) (eb : ε.base = baseOf A D l) (nz : progOf g D l ≠ Dg.zero)
    {j : Nat} (hj : j < c) (hU : j + 1 ∈ U) (s : shut (j + 1) o = true) {k : Dg} (r : Rec S K Q (progOf g D l) V P Bs k ⟨g, A j⟩)
    (done : ∀ {m : Nat}, At S Q (progOf g D l) V .entry m k → Unsaid Q P' Bs' .entry m) : Rec S K Q (progOf g D l) V P' Bs' k ⟨g', A j⟩ := by
  simp only [shut, Bool.and_eq_true] at s
  obtain ⟨own, tag⟩ := named_ok W B H e0 eb hj s.1
  exact Rec.gone nz r own tag (gone_ok W B H e0 eb hj hU s.2) done
theorem shut_did (W : Whole g D l) (B : Began g0 g c A L D l) {U : List Nat} {o : Trail} (H : Holds ε U o.at_.sym g') (e0 : ε.g0 = g) (eb : ε.base = baseOf A D l) {j n : Nat} (hj : j < c) (hU : j + 1 ∈ U)
    (s : shut (j + 1) o = true) {k : Dg} (a : At S Q (progOf g D l) V .entry n k) : Did S Q Tx (progOf g D l) V k ⟨g, A j⟩ ⟨g', A j⟩ := by
  simp only [shut, Bool.and_eq_true] at s
  obtain ⟨own, tag⟩ := named_ok W B H e0 eb hj s.1
  have ne := fun u h => names_apart .entry u h
  exact .kept _ own tag (.kind a) (fun e => absurd e (ne _ (by simp [otherNames]))) (.inl ⟨ne _ (by simp [otherNames]), gone_ok W B H e0 eb hj hU s.2⟩)

section
variable {H : Comp} {N : Native Unit} {vault : Dg}

/-- **A handler that gives an entry back**, whatever accounts it is given twice. -/
theorem returned_kept (T : Tidy' S) (Y : SystemDoes S) {Ks : List Nat} (nd : Ks.Nodup) (k0 : 0 ∈ Ks) (k1 : 1 ∈ Ks) {s : Stm} {k : Nat}
    (count : ∀ {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}, Began g0 g c A L D l → s.eval S statements (n + 1) 1 g = .ok g' → ∀ i ∈ Ks, i < c)
    (e : sweepsOf Ks (fun _ => []) s k (fun who o => backSays (who 0 + 1) (who 1 + 1) o && shutSays Ks who o) = true) : Sure H N vault S Tx K Q 0 s := by
  intro g0 g g' c D l n A L B r st nz _ P Bs rent more slot now _ _ since mine _ hV seat right
  have lt := count B r
  obtain ⟨who, o, ε, q, says, eb, ex, e0, H', log, evs⟩ := sweepsOf_ok T Y B nd lt e r
  simp only [shutSays, Bool.and_eq_true] at says
  obtain ⟨back, ⟨⟨t, sh⟩, at_⟩, si⟩ := says
  have few := B.walked.few
  obtain ⟨f1, f2, f3⟩ := q.first 0 k0
  obtain ⟨h1, h2, h3⟩ := q.first 1 k1
  have c0 := lt _ f1; have c1 := lt _ h1
  have u0 := mem_regionsOf.2 (.inr (.inr (.inr ⟨who 0, f1, f2, rfl⟩))); have u1 := mem_regionsOf.2 (.inr (.inr (.inr ⟨who 1, h1, h2, rfl⟩)))
  have z0 : 0 ∈ regionsOf Ks who := mem_regionsOf.2 (.inl rfl)
  have rec1 := right _ c1
  have sh' := sh
  simp only [shut, Bool.and_eq_true] at sh'
  obtain ⟨own, tag⟩ := named_ok st.whole B H' e0 eb c1 sh'.1
  obtain ⟨x, hx⟩ := st.whole.there B c1 (o := aData + dIndex) (by decide)
  have kv : keyOf_ g A (who 0) = keyOf_ g A 0 := by unfold keyOf_; rw [← f3]
  have a := entryAt_ok (Q := Q) T st.whole B H' e0 eb z0 log c0 c1 at_ hx
  rw [kv] at a
  have entry : EntryRec P ⟨g, A (who 1)⟩ x.toNat := (rec1.says a own).2
  have kv1 : ∀ {j}, shutOne who (j + 1) o = true → j = who 1 := fun s => by simp only [shutOne, Bool.and_eq_true] at s; have := eq_of_beq s.1; omega
  rw [f3] at hV seat ⊢
  obtain ⟨i, to, m, acts, held, kept, y, hy, ei⟩ := back_port (H := H) (Q := Q) (N := N) (vault := vault) (now := now) H' e0 z0 u0 (by omega) (by rw [eb]; exact base_acct (by omega)) (by rw [eb]; exact base_acct (by omega)) (I := D + l) (by rw [eb]; rfl) back hV
    (by have := reached_kept (port_reached since); exact this) (fun _ i hi => by cases (show some x = some i from hx.symm.trans hi); exact entry.is_) ⟨x, hx⟩
  cases (show some x = some y from hx.symm.trans hy)
  subst ei
  have p0 := placeIn (who := who) B e0 eb c0 f1 f2
  refine ⟨_, Bs, [(to, m)], ?_, ?_, held, ?_, kept, right_after B st lt q H' e0 eb ex evs t right (fun j hj wj s => ?_)
    (fun i hi ne y r => r.reclaimed fun a' => ne _ h1 h2 (by simp only [shutOne, sh, beq_self_eq_true, Bool.and_true]) (st.keys _ _ hi c1 (st.addresses.one a' a))), fun k y ne r => r.reclaimed fun a' => ne _ c1 (st.addresses.one a' a),
    foot_after B st.whole lt q H' e0 eb ex evs k0 t fun j hj wj s => ?_⟩
  · exact .inr (acts.wait more)
  · exact mine
  · refine Seat.stays (P := P) H' e0 p0.there p0.base si ?_ ?_ ?_ seat <;> rfl
  · obtain rfl := kv1 s
    exact shut_rec st.whole B H' e0 eb nz c1 u1 sh (right _ c1) fun a' _ => .inr (by obtain ⟨-, rfl⟩ := st.addresses.two a a'; exact List.mem_cons_self)
  · obtain rfl := kv1 s
    exact shut_did st.whole B H' e0 eb c1 u1 sh a

theorem crossing_reclaim_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S Tx K Q 0 Crossing.reclaim :=
  Sure.kept <| returned_kept T Y (Ks := [0, 1, 2, 3, 4]) (k := 4000) (by decide) (by decide) (by decide) (fun B r => by rw [count_five T B r]; decide) (by decide +kernel)
theorem reclaim_sure (T : Tidy' S) (Y : SystemDoes S) : Sure H N vault S Tx K Q 0 Life.reclaim :=
  returned_kept T Y (Ks := [0, 1, 2, 3]) (k := 4000) (by decide) (by decide) (by decide) (fun B r => by rw [count_is (N := 4) (by decide +kernel) B r]; decide) (by decide +kernel)
theorem reclaim_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S Tx K Q 0 Life.reclaim := Sure.kept (reclaim_sure T Y)

/-- The record of an entry that a batch took goes, and the vault is as it was. -/
theorem deposit_close_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S Tx K Q 0 Life.depositClose := by
  intro g0 g g' c D l n A L B r st nz _ P Bs rent more slot now _ _ _ mine _ hV seat right
  have lt : ∀ i ∈ [0, 1, 2], i < c := by rw [count_is (N := 3) (by decide +kernel) B r]; decide
  obtain ⟨who, o, ε, q, says, eb, ex, e0, H', log, evs⟩ := sweepsOf_ok T Y B (K := [0, 1, 2]) (J := fun _ => []) (n := 4000) (ok := fun who o => decide ([⟨.lt, was (who 1 + 1) dIndex, was (who 0 + 1) vInbox, true⟩] ∈ o.at_.sym.facts) && untouches o.at_ (who 0 + 1) && shutSays [0, 1, 2] who o) (by decide) lt (by decide +kernel) r
  simp only [shutSays, Bool.and_eq_true] at says
  obtain ⟨⟨tk, un⟩, ⟨⟨t, sh⟩, at_⟩, si⟩ := says
  have few := B.walked.few
  obtain ⟨f1, f2, f3⟩ := q.first 0 (by decide)
  obtain ⟨h1, h2, h3⟩ := q.first 1 (by decide)
  have c0 := lt _ f1; have c1 := lt _ h1
  have p0 := placeIn (who := who) B e0 eb c0 f1 f2; have p1 := placeIn (who := who) B e0 eb c1 h1 h2
  obtain ⟨x, hx⟩ := st.whole.there B c1 (o := aData + dIndex) (by decide)
  have a := entryAt_ok (Q := Q) T st.whole B H' e0 eb (mem_regionsOf.2 (.inl rfl)) log c0 c1 at_ hx
  rw [show keyOf_ g A (who 0) = keyOf_ g A 0 by unfold keyOf_; rw [← f3]] at a
  have kv1 : ∀ {j}, shutOne who (j + 1) o = true → j = who 1 := fun s => by simp only [shutOne, Bool.and_eq_true] at s; have := eq_of_beq s.1; omega
  rw [f3] at hV seat ⊢
  obtain ⟨held, kept⟩ := untouched H' eb e0 (i := who 0) (by omega) (mem_regionsOf.2 (.inl rfl)) p0.there un hV
  refine .inr ⟨P, Bs, [], .inl rfl, mine, held, Seat.stays (P := P) H' e0 p0.there p0.base si rfl rfl rfl seat, kept, right_after B st lt q H' e0 eb ex evs t right (fun j hj wj s => ?_) (fun _ _ _ _ r => r), fun _ _ _ r => r,
    foot_after B st.whole lt q H' e0 eb ex evs (by decide) t fun j hj wj s => ?_⟩
  · obtain rfl := kv1 s
    refine shut_rec st.whole B H' e0 eb nz c1 p1.there sh (right _ c1) fun a' _ => .inl ?_
    -- The program asked that a batch took it.
    obtain ⟨-, rfl⟩ := st.addresses.two a a'
    obtain ⟨y, hy, ey⟩ := hV.inbox
    have f := H'.fact (of_decide_eq_true tk)
    have w1 : (was (who 1 + 1) dIndex).val ε = x := Option.some.inj ((p1.old st.whole B (o := aData + dIndex) (by decide)).symm.trans hx)
    have w0 : (was (who 0 + 1) vInbox).val ε = y := Option.some.inj ((p0.old st.whole B (o := aData + vInbox) (by decide)).symm.trans hy)
    simp only [Fact.holds, evalJcc64, decide_eq_true_eq] at f
    rw [w1, w0, UInt64.lt_iff_toNat_lt, ey] at f
    exact f
  · obtain rfl := kv1 s
    exact shut_did st.whole B H' e0 eb c1 p1.there sh a

end

#assert_std_axioms quiet_vault right_after quiet_kept hand_off_kept check_settle_kept flows_kept freeze_kept returned_kept crossing_reclaim_kept reclaim_kept deposit_close_kept
end
end
end SolanaLift.Vault
