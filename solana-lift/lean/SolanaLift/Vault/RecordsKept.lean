-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Accounts
import SolanaLift.Vault.World

/-!
# The program's writes keep its records

`Kept op i s`: from accounts of which the books are right (`Rec`), a run of the handler `s` leaves the port as the model says, and accounts of which the books are right for that port. It is asked of every
account of the transaction and of every other that there is.

What it takes for granted of a run is `Setting`: that the runtime laid its input out whole, that no two accounts have one key, that a vault's addresses are as many as their numbers (`Addresses`), and that
an account made at one of them was made under its name. Nothing of what a record says.

`unkept` is the list, computed from the program's table, of the instructions for which that is not proved.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

set_option autoImplicit false

/-- What the runtime does for a run from `g` to `g'`; the vault is account `v`. -/
structure Setting (S : Runtime) (g g' : GuestMem) (c : Nat) (A : Nat → Nat) (D l v : Nat) : Prop where
  whole : Whole g D l
  keys : ∀ i j, i < c → j < c → keyOf_ g A i = keyOf_ g A j → A i = A j
  addresses : Addresses S (progOf g D l) (keyOf_ g A v)
  /-- An account made at one of the vault's addresses has the name that the address is of: no other name and seeds have that address. -/
  made : ∀ i, i < c → (Acc.mk g (A i)).nobodys → (Acc.mk g' (A i)).own (progOf g D l) → ∀ {t : Kind} {n : Nat}, At S (progOf g D l) (keyOf_ g A v) t n (keyOf_ g A i) → (Acc.mk g' (A i)).w 0 = some (Kit.word t.tag)

section
variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {Q : Asked} {g0 g g' : GuestMem} {c D l v : Nat} {A L : Nat → Nat} {who : Nat → Nat} {ε : Env} {P P' : Port} {Bs Bs' : List (List Exit)} {I V : Dg}

/-- The books are right of each account of the transaction, as the memory `m` has them. -/
def Right (S : Runtime) (K : List UInt8 → Nat → UInt64) (Q : Asked) (g m : GuestMem) (c : Nat) (A : Nat → Nat) (D l v : Nat) (P : Port) (Bs : List (List Exit)) : Prop :=
  ∀ i, i < c → Rec S K Q (progOf g D l) (keyOf_ g A v) P Bs (keyOf_ g A i) ⟨m, A i⟩
/-- And stay so of each that is not in it. -/
def Beside (S : Runtime) (K : List UInt8 → Nat → UInt64) (Q : Asked) (g : GuestMem) (c : Nat) (A : Nat → Nat) (D l v : Nat) (P P' : Port) (Bs Bs' : List (List Exit)) : Prop :=
  ∀ k x, (∀ i, i < c → k ≠ keyOf_ g A i) → Rec S K Q (progOf g D l) (keyOf_ g A v) P Bs k x → Rec S K Q (progOf g D l) (keyOf_ g A v) P' Bs' k x

/-- The names of this program's records that are at none of a vault's numbered addresses. -/
def otherNames : List UInt64 := [Kit.word "SSQVAULT", Settle.checkTag, shellTag]
def other_ (r : Nat) (o : Trail) : Bool := otherNames.any fun t => named r t o
/-- The record of an entry was there, and is closed. -/
def shut (r : Nat) (o : Trail) : Bool := named r (Kit.word "SSQDEPST") o && gone_ r o

def kinds : List Kind := [.entry, .batch, .places, .went]
theorem kinds_all (t : Kind) : t ∈ kinds := by cases t <;> simp [kinds]
theorem names_check : (kinds.all fun t => otherNames.all fun u => Kit.word t.tag != u) = true := by decide +kernel
theorem tags_check : (kinds.all fun t => kinds.all fun u => decide (t = u) || Kit.word t.tag != Kit.word u.tag) = true := by decide +kernel
theorem names_apart (t : Kind) (u : UInt64) (h : u ∈ otherNames) : Kit.word t.tag ≠ u := bne_iff_ne.1 (List.all_eq_true.mp (List.all_eq_true.mp names_check t (kinds_all t)) u h)
theorem tags_apart (t u : Kind) (e : Kit.word t.tag = Kit.word u.tag) : t = u := by
  rcases Bool.or_eq_true_iff.1 (List.all_eq_true.mp (List.all_eq_true.mp tags_check t (kinds_all t)) u (kinds_all u)) with h | h
  · exact of_decide_eq_true h
  · exact absurd e (bne_iff_ne.1 h)

/-- Such an account is at none of the addresses, whatever is written there. -/
theorem Rec.elsewhere {k : Dg} {x y : Acc} (r : Rec S K Q I V P Bs k x) (o : x.own I) {u : UInt64} (hu : u ∈ otherNames) (n : x.w 0 = some u) : Rec S K Q I V P' Bs' k y :=
  have no : ∀ {t : Kind} {m : Nat}, ¬ At S I V t m k := fun {t _} a => names_apart t u hu (Option.some.inj ((r.says a o).1.symm.trans n))
  ⟨fun a => absurd a no, fun a => absurd a no⟩

theorem dg4_zero : dg4 (fun _ => 0) = Dg.zero := rfl
theorem Acc.nobodys.not_own {x : Acc} (h : x.nobodys) (ne : I ≠ Dg.zero) : ¬ x.own I := fun ⟨y, a, b⟩ => by
  have e : ∀ j, j < 4 → y j = 0 := fun j hj => Option.some.inj ((a j hj).symm.trans (h j hj))
  refine ne (b.symm.trans ?_)
  simp only [dg4, e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide)]; rfl

/-- A record of an entry that is closed: nothing is said there any more. -/
theorem Rec.gone {k : Dg} {x y : Acc} (ad : Addresses S I V) (ne : I ≠ Dg.zero) (r : Rec S K Q I V P Bs k x) (o : x.own I) (n : x.w 0 = some (Kit.word "SSQDEPST")) (z : y.nobodys) : Rec S K Q I V P' Bs' k y :=
  ⟨fun _ q => absurd q (z.not_own ne), fun {t m} a _ => ⟨z, by
    obtain rfl := tags_apart t .entry (Option.some.inj ((r.says a o).1.symm.trans n))
    trivial⟩⟩

/-- What is asked of each state that a handler comes to, of the accounts that it writes. -/
def tidy (Ks : List Nat) (who : Nat → Nat) (spec : Nat → Trail → Bool) (o : Trail) : Bool :=
  housed (regionsOf Ks who) o.at_.sym.cells && Ks.all fun i => who i != i || tame (regionsOf Ks who) (i + 1) o.at_.sym.cells || other_ (i + 1) o || spec (i + 1) o

/-- **A run that changes no other record.** Each account is as it was, or was another's record of this program, or is one that `spec` speaks of, for which `h` has what is so of it afterwards. What is so
of the first follows by `F` from what was, of a key that is none of those. -/
theorem right_after (B : Began g0 g c A L D l) (W : Whole g D l) {Ks : List Nat} (lt : ∀ i ∈ Ks, i < c) (q : SameOf Ks A who) {o : Trail} (H : Holds ε (regionsOf Ks who) o.at_.sym g') (e0 : ε.g0 = g)
    (eb : ε.base = baseOf A D l) (ex : ε.ext = extOf L) {spec : Nat → Trail → Bool} (t : tidy Ks who spec o = true) (r : Right S K Q g g c A D l v P Bs)
    (h : ∀ j ∈ Ks, who j = j → spec (j + 1) o = true → Rec S K Q (progOf g D l) (keyOf_ g A v) P' Bs' (keyOf_ g A j) ⟨g', A j⟩)
    (F : ∀ i, i < c → (∀ j ∈ Ks, who j = j → spec (j + 1) o = true → A i ≠ A j) → ∀ x, Rec S K Q (progOf g D l) (keyOf_ g A v) P Bs (keyOf_ g A i) x → Rec S K Q (progOf g D l) (keyOf_ g A v) P' Bs' (keyOf_ g A i) x) :
    Right S K Q g g' c A D l v P' Bs' := fun i hi => by
  simp only [tidy, Bool.and_eq_true] at t
  have sm := B.small hi
  -- One of which `spec` speaks, by whatever number it is given.
  by_cases sp : ∃ j ∈ Ks, who j = j ∧ spec (j + 1) o = true ∧ A i = A j
  · obtain ⟨j, hj, wj, s, e⟩ := sp
    have := h j hj wj s
    rwa [← e, show keyOf_ g A j = keyOf_ g A i by unfold keyOf_; rw [e]] at this
  have t2 : (Ks.all fun i => who i != i || tame (regionsOf Ks who) (i + 1) o.at_.sym.cells || (other_ (i + 1) o || spec (i + 1) o)) = true := by simpa only [Bool.or_assoc] using t.2
  rcases accounts_after B lt q H e0 eb ex (spec := fun i => other_ (i + 1) o || spec (i + 1) o) t2 t.1 i hi with like | ⟨j, hj, wj, e, s⟩
  · exact F i hi (fun j hj wj s e => sp ⟨j, hj, wj, s, e⟩) _ (Rec.like like (by dsimp only; omega) (by dsimp only; omega) (r i hi))
  · rcases Bool.or_eq_true_iff.1 s with s | s
    · obtain ⟨u, hu, n⟩ := List.any_eq_true.1 s
      obtain ⟨own, tag⟩ := named_ok W B H e0 eb (lt j hj) n
      have : (Acc.mk g (A i)) = Acc.mk g (A j) := by rw [e]
      exact Rec.elsewhere (r i hi) (this ▸ own) hu (this ▸ tag)
    · exact absurd ⟨j, hj, wj, s, e⟩ sp

/-- **A handler's books**, for the vault as account `v`. -/
def Kept (H : Comp) (N : Native Unit) (vault : Dg) (S : Runtime) (K : List UInt8 → Nat → UInt64) (Q : Asked) (v : Nat) (s : Stm) : Prop :=
  ∀ {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}, Began g0 g c A L D l → s.eval S statements (n + 1) 1 g = .ok g' → Setting S g g' c A D l v → progOf g D l ≠ Dg.zero →
    ∀ {P : Port} {Bs : List (List Exit)} {rent slot now : Nat}, slot ≤ now → Tells S now → Since H Q N vault slot P → Mine P → Held P rent g (A v) → Right S K Q g g c A D l v P Bs →
      ∃ P' Bs' ps, (P' = P ∨ Acts H Q N vault now P ps P') ∧ Mine P' ∧ Held P' rent g' (A v) ∧ TagSame g g' ∧ Right S K Q g g' c A D l v P' Bs' ∧ Beside S K Q g c A D l v P P' Bs Bs'

/-- A handler after which the port is what it was, or frozen, and which changes no record of the vault's. -/
theorem quiet_kept (T : Tidy' S) (Y : SystemDoes S) {Ks : List Nat} (nd : Ks.Nodup) {J : (Nat → Nat) → List Join} {s : Stm} {k : Nat} {H : Comp} {N : Native Unit} {vault : Dg}
    (count : ∀ {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}, Began g0 g c A L D l → s.eval S statements (n + 1) 1 g = .ok g' → ∀ i ∈ Ks, i < c)
    (e : sweepsOf Ks J s k (fun who o => tidy Ks who (fun _ _ => false) o) = true)
    (port : ∀ {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}, Began g0 g c A L D l → s.eval S statements (n + 1) 1 g = .ok g' → ∀ {P : Port} {rent now : Nat}, Tells S now → Held P rent g (A v) →
      ∃ P' ps, (P' = P ∨ P' = ⟨{ P.v with frozen := true }, P.sent, P.window, P.gap⟩) ∧ (P' = P ∨ Acts H Q N vault now P ps P') ∧ Held P' rent g' (A v) ∧ TagSame g g') : Kept H N vault S K Q v s := by
  intro g0 g g' c D l n A L B r st _ P Bs rent slot now _ clk _ mine hV right
  obtain ⟨P', ps, which, acts, held, tag⟩ := port B r clk hV
  obtain ⟨who, o, ε, q, says, eb, ex, e0, H', -, -⟩ := sweepsOf_ok T Y B nd (count B r) e r
  have F : ∀ {k x}, Rec S K Q (progOf g D l) (keyOf_ g A v) P Bs k x → Rec S K Q (progOf g D l) (keyOf_ g A v) P' Bs k x := fun h => by
    rcases which with rfl | rfl
    · exact h
    · exact h.froze
  refine ⟨P', Bs, ps, acts, ?_, held, tag, right_after B st.whole (count B r) q H' e0 eb ex says right (fun _ _ _ s => by cases s) fun _ _ _ _ h => F h, fun _ _ _ h => F h⟩
  rcases which with rfl | rfl
  · exact mine
  · exact mine

section
open Settle
variable {H : Comp} {N : Native Unit} {vault : Dg}

theorem hand_off_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S K Q 0 Life.handOff :=
  quiet_kept T Y (Ks := [0]) (J := fun _ => handOffJ) (k := 2000) (by decide) (fun B r => by rw [count_is (N := 2) (by decide +kernel) B r]; decide) (by decide +kernel) fun B r _ _ _ _ hV =>
    have h := hand_off_leaves T Y B r hV
    ⟨_, [], .inl rfl, .inl rfl, h.1, h.2⟩
theorem check_settle_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S K Q 1 Settle.checkSettle :=
  quiet_kept T Y (Ks := [0, 1, 2]) (J := fun _ => checkSettleJ) (k := 2000) (by decide) (fun B r i hi => Nat.lt_of_lt_of_le ((by decide : ∀ i ∈ [0, 1, 2], i < 3) i hi) (check_settle_three B r)) (by decide +kernel) fun B r _ _ _ _ hV =>
    have h := check_settle_leaves T Y B r hV
    ⟨_, [], .inl rfl, .inl rfl, h.1, h.2⟩
theorem flows_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S K Q 1 Settle.flows :=
  quiet_kept T Y (Ks := [0, 1, 2]) (J := fun who => flowsJ (who 2 + 1)) (k := 2000) (by decide) (fun B r => by rw [count_is (N := 3) (by decide +kernel) B r]; decide) (by decide +kernel) fun B r _ _ _ _ hV =>
    have h := flows_leaves T Y B r hV
    ⟨_, [], .inl rfl, .inl rfl, h.1, h.2⟩
theorem freeze_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S K Q 0 Life.freeze :=
  quiet_kept T Y (Ks := [0]) (J := fun _ => []) (k := 2000) (by decide) (fun B r => by rw [count_is (N := 1) (by decide +kernel) B r]; decide) (by decide +kernel) fun B r _ _ _ clk hV => by
    obtain ⟨-, t, told, acts, held, -, kept⟩ := Life.freeze_acts (H := H) (Q := Q) (N := N) (vault := vault) T B r hV
    obtain rfl := clk t told
    exact ⟨_, _, .inr rfl, .inr acts, held, kept⟩
/-! ## An entry that is closed -/

/-- The record in place `r` was found at the address of its own number, under the vault in place `v`. -/
def entryAt (v r : Nat) (o : Trail) : Bool := o.at_.log.any fun c => findsAt c "SSQDEPST" v r (aData + dIndex) 8 &&
  (List.range 4).all fun j => ([⟨.eq, .old .b8 r (aKey + 8 * j), .new (c.given + j), true⟩] : List Fact) ∈ o.at_.sym.facts

/-- So it is at the address of the entry whose number it has. -/
theorem entryAt_ok (T : Tidy' S) (W : Whole g D l) (B : Began g0 g c A L D l) {U : List Nat} {o : Trail} (H : Holds ε U o.at_.sym g') (e0 : ε.g0 = g) (eb : ε.base = baseOf A D l) (h0 : 0 ∈ U)
    (log : ∀ x ∈ o.at_.log, x.holds S ε U) {v j : Nat} (hv : v < c) (hj : j < c) (h : entryAt (v + 1) (j + 1) o = true) {x : UInt64} (hx : (Acc.mk g (A j)).w dIndex = some x) :
    At S (progOf g D l) (keyOf_ g A v) .entry x.toNat (keyOf_ g A j) := by
  have few := B.walked.few
  obtain ⟨cl, hc, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  have sv := B.small hv; have sj := B.small hj
  have ap := B.walked.low
  have R : Roomy 32768 ε.g0 := by rw [e0]; obtain ⟨y, hy⟩ := W.heap; exact roomy_of B.flat (o := 32760) (by decide) hy
  have bs : ∀ {i}, i < c → ε.base (i + 1) = A i := fun {i} hi => by rw [eb]; exact base_acct (by omega)
  have bp : ε.base rProg = D + l := by rw [eb]; rfl
  have d := derived_then T (log cl hc) h0 R (by decide) h.1 (by rw [bs hv]; omega) (by rw [bs hj]; omega) (by rw [bp]; omega) (by decide)
  refine ⟨by have := x.toNat_lt; simpa [Kind.bound, Kind.bytes] using this, ?_⟩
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

def shutSays (Ks : List Nat) (who : Nat → Nat) (o : Trail) : Bool := tidy Ks who shut o && shut (who 1 + 1) o && entryAt (who 0 + 1) (who 1 + 1) o
/-- What a closed record leaves: nothing is said of its account. -/
theorem shut_rec (W : Whole g D l) (B : Began g0 g c A L D l) {U : List Nat} {o : Trail} (H : Holds ε U o.at_.sym g') (e0 : ε.g0 = g) (eb : ε.base = baseOf A D l) (ad : Addresses S (progOf g D l) V) (nz : progOf g D l ≠ Dg.zero)
    {j : Nat} (hj : j < c) (hU : j + 1 ∈ U) (s : shut (j + 1) o = true) {k : Dg} (r : Rec S K Q (progOf g D l) V P Bs k ⟨g, A j⟩) : Rec S K Q (progOf g D l) V P' Bs' k ⟨g', A j⟩ := by
  simp only [shut, Bool.and_eq_true] at s
  obtain ⟨own, tag⟩ := named_ok W B H e0 eb hj s.1
  exact Rec.gone ad nz r own tag (gone_ok W B H e0 eb hj hU s.2)

section
variable {H : Comp} {N : Native Unit} {vault : Dg}

/-- **A handler that gives an entry back**, whatever accounts it is given twice. -/
theorem returned_kept (T : Tidy' S) (Y : SystemDoes S) {Ks : List Nat} (nd : Ks.Nodup) (k0 : 0 ∈ Ks) (k1 : 1 ∈ Ks) {s : Stm} {k : Nat}
    (count : ∀ {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}, Began g0 g c A L D l → s.eval S statements (n + 1) 1 g = .ok g' → ∀ i ∈ Ks, i < c)
    (e : sweepsOf Ks (fun _ => []) s k (fun who o => backSays (who 0 + 1) (who 1 + 1) o && shutSays Ks who o) = true) : Kept H N vault S K Q 0 s := by
  intro g0 g g' c D l n A L B r st nz P Bs rent slot now _ _ since mine hV right
  have lt := count B r
  obtain ⟨who, o, ε, q, says, eb, ex, e0, H', log, -⟩ := sweepsOf_ok T Y B nd lt e r
  simp only [shutSays, Bool.and_eq_true] at says
  obtain ⟨back, ⟨t, sh⟩, at_⟩ := says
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
  have a := entryAt_ok T st.whole B H' e0 eb z0 log c0 c1 at_ hx
  rw [kv] at a
  have entry : EntryRec P ⟨g, A (who 1)⟩ x.toNat := (rec1.says a own).2
  rw [f3] at hV ⊢
  obtain ⟨i, to, m, acts, held, kept, y, hy, ei⟩ := back_port (H := H) (Q := Q) (N := N) (vault := vault) (now := now) H' e0 z0 u0 (by omega) (by rw [eb]; exact base_acct (by omega)) (by rw [eb]; exact base_acct (by omega)) (I := D + l) (by rw [eb]; rfl) back hV
    (reached_kept (port_reached since)) (fun _ i hi => by cases (show some x = some i from hx.symm.trans hi); exact entry.is_) ⟨x, hx⟩
  cases (show some x = some y from hx.symm.trans hy)
  subst ei
  refine ⟨_, Bs, _, .inr acts, mine, held, kept, right_after B st.whole lt q H' e0 eb ex t right (fun j hj wj s => shut_rec st.whole B H' e0 eb st.addresses nz (lt j hj) (mem_regionsOf.2 (.inr (.inr (.inr ⟨j, hj, wj, rfl⟩)))) s (right j (lt j hj)))
    (fun i hi ne y r => r.reclaimed fun a' => ne _ h1 h2 sh (st.keys _ _ hi c1 (st.addresses.one a' a))), fun k y ne r => r.reclaimed fun a' => ne _ c1 (st.addresses.one a' a)⟩

theorem crossing_reclaim_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S K Q 0 Crossing.reclaim :=
  returned_kept T Y (Ks := [0, 1, 2, 3, 4]) (k := 4000) (by decide) (by decide) (by decide) (fun B r => by rw [count_five T B r]; decide) (by decide +kernel)

end

/-! ## What is left -/

/-- The instructions whose books are proved. -/
def booked : List Nat := [Life.opHandOff, Settle.opCheckSettle, Settle.opFlows, Life.opFreeze, Crossing.opReclaim]
/-- Those that have a vault and whose books are not: of these `Fit` still takes for granted what the records say. -/
def unkept : List Nat := (onVault.map (·.1)).filter fun op => !booked.contains op
example : unkept = [Life.opDeposit, Settle.opSettle, Life.opClaim, Life.opReclaim, Life.opEscape, Life.opDepositClose, Life.opPost, OrderFill.opFill, OrderFill.opExpire, SealedQueue.opSeal, SealedQueue.opResolve,
  Crossing.opTake, Crossing.opSeal, Crossing.opLand, Crossing.opEscape] := by decide

#assert_std_axioms right_after quiet_kept hand_off_kept check_settle_kept flows_kept freeze_kept returned_kept crossing_reclaim_kept
end
end
end SolanaLift.Vault
