-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.HomeWaysDeep

/-!
# The books after an account of the last state was paid

A frozen vault pays the accounts of its last state in two ways: a Solana account at its own address (`Life.escape`), and one that had crossed, in its shell (`Crossing.escape`). Each makes the
record that the account was paid, at an address of the account's own, where nobody was.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.SolanaSquared (Book.dgOf)

set_option autoImplicit false

section
variable {S : Runtime} {Tx : Acc → Prop} {K : List UInt8 → Nat → UInt64} {Q : Asked} {g0 g m g' : GuestMem} {c D l : Nat} {A L : Nat → Nat} {who : Nat → Nat} {ε : Env} {U : List Nat} {P : Port} {Bs : List (List Exit)}

/-! ## Accounts that are not one -/

theorem apart_one {r i j n d : Nat} {m m' : GuestMem} (t : ∀ i, i < c → wd m (table + 8 * i) = some (.ofNat (A i))) (l1 : i < c) (l2 : j < c) (h : (must r (Kit.ne (acct i) (acct j))).eval S statements (n + 1) d m = .ok m') :
    m' = m ∧ A i ≠ A j := by
  obtain ⟨h1, e⟩ := must_ok h
  obtain ⟨x, y, a, b, k⟩ := ne_held h1
  rw [show acct i = at_ (table + 8 * i) from rfl, at_val, t i l1] at a
  rw [show acct j = at_ (table + 8 * j) from rfl, at_val, t j l2] at b
  cases a; cases b
  exact ⟨e, fun ae => k (by rw [ae])⟩

/-- **A run through `apart`** changes nothing, and each two of those accounts are two. The table of the accounts is still what the walk left. -/
theorem apart_ran {r : Nat} : ∀ {ps : List (Nat × Nat)} {n d : Nat} {m m' : GuestMem}, (∀ i, i < c → wd m (table + 8 * i) = some (.ofNat (A i))) → (∀ x ∈ ps, x.1 < c ∧ x.2 < c) → ps ≠ [] →
    (apart r ps).eval S statements (n + 1) d m = .ok m' → m' = m ∧ ∀ x ∈ ps, A x.1 ≠ A x.2
  | [], _, _, _, _, _, _, ne, _ => absurd rfl ne
  | [(i, j)], n, d, m, m', t, lt, _, h => by
    obtain ⟨l1, l2⟩ := lt _ (List.mem_singleton_self _)
    obtain ⟨e, k⟩ := apart_one t l1 l2 (show (must r (Kit.ne (acct i) (acct j))).eval S statements (n + 1) d m = .ok m' from h)
    exact ⟨e, fun x hx => by cases List.mem_singleton.1 hx; exact k⟩
  | (i, j) :: q :: ps, n, d, m, m', t, lt, _, h => by
    obtain ⟨u, h1, h2⟩ := all_ok (show (Stm.all (must r (Kit.ne (acct i) (acct j)) :: (must r (Kit.ne (acct q.1) (acct q.2))) :: ps.map fun (i, j) => must r (Kit.ne (acct i) (acct j)))).eval S statements (n + 1) d m = .ok m' from h)
    obtain ⟨l1, l2⟩ := lt _ List.mem_cons_self
    obtain ⟨rfl, k1⟩ := apart_one t l1 l2 h1
    obtain ⟨e, k2⟩ := apart_ran (ps := q :: ps) t (fun x hx => lt x (List.mem_cons_of_mem _ hx)) (by simp) h2
    refine ⟨e, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact k1
    · exact k2 x hx

/-! ## The record of places -/

section
variable {o : Trail} (W : Whole g D l) (B : Began g0 g c A L D l) (H : Holds ε U o.at_.sym g') {j : Nat} (p : Place ε U g A D l c j)
include W B H p

theorem madeLong_ok (evs : ∀ e ∈ o.evs, e.holds S ε U) {n : Nat} (hn : n < 2 ^ 64) (h : madeLong (j + 1) n o = true) : (Acc.mk g' (A j)).len = n := by
  obtain ⟨e, he, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨act, k⟩ := h
  obtain ⟨ge, me, He, does, gave⟩ := evs e he
  split at act
  · rename_i q t ks sz ea
    simp only [Bool.and_eq_true, decide_eq_true_eq] at act
    obtain ⟨⟨rfl, rfl⟩, nts⟩ := act
    rw [ea] at does
    have cr : Created S (ε.base q) (ε.base (j + 1)) (ε.base rProg) ks sz ge me := does
    rw [p.base] at cr
    have w := p.word W B H (o := aLen) (by decide) k
    have gv : ε.gave (e.given + 2) = .ofNat sz := by
      rw [gave 2 (j + 1) aLen (by rw [nts]; rfl), p.at_, show me.load .b8 _ = _ from cr.now.len]; rfl
    show ((wd g' (A j + aLen)).getD 0).toNat = sz
    rw [w]; show (ε.gave (e.given + 2)).toNat = sz
    rw [gv, lit_toNat hn]
  · cases act

theorem ownX_own (h : ownX (j + 1) o = true) : (Acc.mk g (A j)).own (progOf g D l) := (own_iff W B p.lt).2 fun _ hk _ hx _ hy =>
  ownX_ok H p.base p.prog h hk (by rw [p.start]; exact hx) (by rw [p.start]; exact hy)

/-- **A record at the address of its number**, made or kept: this program's, under its name, with its length; and what was done to its account. `len`: so long it was if it was there. -/
theorem recAt_ok (hP : rProg ∈ U) (evs : ∀ e ∈ o.evs, e.holds S ε U) {V : Dg} {t : Kind} {k n : Nat} (hn : n < 2 ^ 64) (a : At S Q (progOf g D l) V t k (keyOf_ g A j)) (r : Rec S K Q (progOf g D l) V P Bs (keyOf_ g A j) ⟨g, A j⟩)
    (len : (Acc.mk g (A j)).own (progOf g D l) → (Acc.mk g (A j)).len = n) (h : recAt (j + 1) (Kit.word t.tag) n o = true) :
    (Acc.mk g' (A j)).own (progOf g D l) ∧ (Acc.mk g' (A j)).w 0 = some (Kit.word t.tag) ∧ (Acc.mk g' (A j)).len = n ∧ Did S Q Tx (progOf g D l) V (keyOf_ g A j) ⟨g, A j⟩ ⟨g', A j⟩ := by
  have ne := fun u h => names_apart t u h
  simp only [recAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨lg, fd⟩, tg⟩ | ⟨⟨⟨x, hk⟩, lk⟩, lm⟩
  · obtain ⟨no, own⟩ := made_own W B H p hP evs (fundedBy_own fd)
    have tag := p.word W B H (o := aData + 0) (by decide) tg
    exact ⟨own, tag, madeLong_ok W B H p evs hn lg, .made _ no own tag (.kind a) (ne _ (by simp [otherNames])) fun _ _ => fundedBy_ok W B H p evs fd⟩
  · have own := ownX_own W B H p x
    have tag := (r.says a own).1
    obtain ⟨own', tag'⟩ := headKept_ok W B H p hk own tag
    exact ⟨own', tag', (lenKept_ok W B H p lk).trans (len own), .kept _ own tag (.kind a) (fun e => absurd e (ne _ (by simp [otherNames]))) (.inr ⟨own', tag', fun e => absurd e (ne _ (by simp [otherNames])), fun _ _ => lamKept_ok W B H p lm⟩)⟩
end

/-! ## A Solana account of the last state -/

/-- The one record that is changed is account 2's. -/
def placeOne (who : Nat → Nat) (r : Nat) (_ : Trail) : Bool := r == who 2 + 1
/-- No two of the accounts are one but, it may be, who pays and who is paid. -/
def selfOnly (who : Nat → Nat) : Bool := who 0 = 0 && who 1 = 1 && who 2 = 2 && (who 3 = 3 || who 3 = 0)
def leftSays (who : Nat → Nat) (o : Trail) : Bool := selfOnly who && tidy (who 1 + 1) [0, 1, 2, 3] who (placeOne who) o && sits (who 1 + 1) o && recAt (who 2 + 1) (Kit.word "SSQESCAP") 8 o

theorem escape_sure (T : Tidy' S) (Y : SystemDoes S) {N : Native Unit} {vault : Dg} (nb : ¬ Broken turbo Q) : Sure turbo N vault S Tx K Q 1 Life.escape := by
  intro g0 g g' c D l n A L B run st nz _ P Bs rent more slot now _ _ since mine _ hV seat right
  have c5 : c = 5 := count_first (N := 5) B (by decide) run
  subst c5
  have lt : ∀ i ∈ [0, 1, 2, 3], i < 5 := by decide
  obtain ⟨who, o, ε, q, says, eb, ex, e0, H', -, evs⟩ := sweepsOf_ok T Y B (K := [0, 1, 2, 3]) (J := fun _ => accountJ) (n := 4000) (ok := leftSays) (by decide) lt (by decide +kernel) run
  simp only [leftSays, selfOnly, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at says
  obtain ⟨⟨⟨⟨⟨⟨w0, w1⟩, w2⟩, w3⟩, t⟩, si⟩, ra⟩ := says
  rw [w1] at si t
  rw [w2] at ra
  -- Account 4 is none of the others.
  have four : ∀ i, i < 4 → A i ≠ A 4 := fun i hi => by
    have r0 := (Runs.one run).list
    obtain ⟨n1, d1, m1, e1, r1⟩ := Runs.cons (b := must 600 (Kit.eq (at_ countAt) 5)) (k := Life.escape.list.drop 1) r0
    rw [(must_ok e1).2] at r1
    obtain ⟨n2, d2, m2, e2, -⟩ := Runs.cons (b := must 601 (Kit.le (lit (2 + openingLen)) ixl) ++ apart 613 [(0, 1), (0, 2), (1, 2), (0, 4), (1, 4), (2, 4), (3, 4)]) (k := Life.escape.list.drop 2) r1
    obtain ⟨u, e3, e4⟩ := Res.bind_ok e2
    rw [(must_ok (n := n2) (d := d2) e3).2] at e4
    have := (apart_ran (n := n2) (d := d2) B.walked.walk.table (by decide) (by simp) e4).2 (i, 4) (by rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> simp)
    exact this
  have ap := q.apart
  have same : ∃ w : Nat → Nat, (w = id ∨ w = selfToo) ∧ Same 5 A w := by
    have n01 := ap 0 (by decide) 1 (by decide) w0 w1 (by decide)
    have n02 := ap 0 (by decide) 2 (by decide) w0 w2 (by decide)
    have n12 := ap 1 (by decide) 2 (by decide) w1 w2 (by decide)
    have f0 := four 0 (by decide); have f1 := four 1 (by decide); have f2 := four 2 (by decide); have f3 := four 3 (by decide)
    rcases w3 with w3 | w3
    · have n03 := ap 0 (by decide) 3 (by decide) w0 w3 (by decide)
      have n13 := ap 1 (by decide) 3 (by decide) w1 w3 (by decide)
      have n23 := ap 2 (by decide) 3 (by decide) w2 w3 (by decide)
      refine ⟨id, .inl rfl, ⟨fun i hi => ⟨Nat.le_refl _, rfl, rfl⟩, fun i j hi hj _ _ ne => ?_⟩⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;> rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;> omega
    · have e3 := (q.first 3 (by decide)).2.2
      rw [w3] at e3
      refine ⟨selfToo, .inr rfl, ⟨fun i hi => ?_, fun i j hi hj ei ej ne => ?_⟩⟩
      · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, rfl, rfl⟩
        · exact ⟨by decide, rfl, rfl⟩
        · exact ⟨by decide, rfl, rfl⟩
        · exact ⟨by decide, rfl, e3⟩
        · exact ⟨by decide, rfl, rfl⟩
      · have i3 : i ≠ 3 := by rintro rfl; cases ei
        have j3 : j ≠ 3 := by rintro rfl; cases ej
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4) with rfl | rfl | rfl | rfl <;> rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 4) with rfl | rfl | rfl | rfl <;> omega
  obtain ⟨w, hw, sm⟩ := same
  have W := B.walked
  have cc : (2 : Nat) < 5 := by decide
  have s1 := B.small (i := 1) (by decide); have s2 := B.small (i := 2) cc
  have ad := st.addresses
  have rec2 := right 2 cc
  obtain ⟨xi, i1, i2⟩ := hV.inbox
  have dlow := W.low
  have i0 : input = 17179869184 := rfl
  have hQ : ∀ b ∈ openBlocks g (D + 2) P.v.inbox, Q b.1 b.2 := by have := st.asked (D + 2) (A 1 + (aData + vInbox)) xi (by omega) (by omega) (by omega) i1; rw [i2] at this; exact this
  have a_ : Derived S (progOf g D l) [tagB "SSQESCAP", dgB (keyOf_ g A 1), dgB (Book.dgOf (slotOf (dgAt4 g (.ofNat (D + 98)))))] (keyOf_ g A 2) → At S Q (progOf g D l) (keyOf_ g A 1) .places (slotOf (dgAt4 g (.ofNat (D + 98)))) (keyOf_ g A 2) := fun d =>
    ⟨⟨slotOf_lt _, by rw [dgOf_slotOf]; exact key_asked hQ⟩, d⟩
  obtain ⟨-, x, ⟨froz, -, plain_, der, -, -⟩, acts, held, ⟨paid, -⟩, tag, -, -⟩ := escape_acts (Q := Q) (N := N) (vault := vault) (now := now) T Y B run hw sm hV (by have := reached_kept (port_reached since); exact this) rfl hQ
    (fun d => ⟨fun own => ((rec2.says (a_ d) ((own_iff st.whole B cc).2 own)).2).2.2, fun no => (rec2.unsaid (a_ d) (Acc.nobodys.not_own (x := ⟨g, A 2⟩) no nz)).2⟩) nb
  have a := a_ der
  have p1 := placeIn (who := who) B e0 eb (by decide : 1 < 5) (by decide : 1 ∈ [0, 1, 2, 3]) w1
  have p2 := placeIn (who := who) B e0 eb cc (by decide : 2 ∈ [0, 1, 2, 3]) w2
  obtain ⟨own', tag', len', did⟩ := recAt_ok (Tx := Tx) st.whole B H' p2 (mem_regionsOf.2 (.inr (.inr (.inl rfl)))) evs (n := 8) (by decide) a rec2 (fun own => (rec2.says a own).2.2.1) ra
  have new : Rec S K Q (progOf g D l) (keyOf_ g A 1) (leftPort P (slotOf (dgAt4 g (.ofNat (D + 98)))) x) Bs (keyOf_ g A 2) ⟨g', A 2⟩ :=
    ⟨fun {t n} a' _ => by obtain ⟨rfl, rfl⟩ := ad.two a a'; exact ⟨tag', froz, len', paid⟩, fun _ no => absurd own' no⟩
  have is2 : ∀ {j : Nat}, placeOne who (j + 1) o = true → j = 2 := fun s => by have := eq_of_beq s; omega
  refine ⟨_, Bs, _, .inr (acts.wait more), ⟨mine.1, fun e he => ?_⟩, held, Seat.stays (P := P) (P' := leftPort P _ x) H' e0 p1.there p1.base si rfl rfl rfl seat, tag,
    right_after B st lt q H' e0 eb ex evs t right (fun j hj wj s => ?_) (fun i hi ne y r => r.escaped_ plain_ fun a' => ne 2 (by decide) w2 (by simp only [placeOne, w2, beq_self_eq_true]) (st.keys _ _ hi cc (ad.one a' a))),
    fun k y ne r => r.escaped_ plain_ fun a' => ne 2 cc (ad.one a' a), foot_after B st.whole lt q H' e0 eb ex evs (by decide : 1 ∈ [0, 1, 2, 3]) (by rw [w1]; exact t) fun j hj wj s => ?_⟩
  · obtain ⟨p, hp, ep, there⟩ := mine.2 e he
    exact ⟨p, hp, ep, List.mem_cons_of_mem _ there⟩
  · obtain rfl := is2 s
    exact new
  · obtain rfl := is2 s
    exact did
theorem escape_kept (T : Tidy' S) (Y : SystemDoes S) {N : Native Unit} {vault : Dg} (nb : ¬ Broken turbo Q) : Kept turbo N vault S Tx K Q 1 Life.escape := Sure.kept (escape_sure T Y nb)

/-! ## An account that comes home -/

/-- Statements that write no more than `W`. -/
def footIn (W : List (Nat × Nat)) (ss : List Stm) : Bool := ss.all fun s => match s.foot with | some l => l.all (W.contains ·) | none => false
theorem footIn_ok {W : List (Nat × Nat)} {ss : List Stm} (h : footIn W ss = true) : ∀ s ∈ ss, ∃ V, s.foot = some V ∧ ∀ v ∈ V, ∃ w ∈ W, w.1 ≤ v.1 ∧ v.1 + v.2 ≤ w.1 + w.2 := fun s hs => by
  have k := List.all_eq_true.mp h s hs
  split at k
  · rename_i l hl
    exact ⟨l, hl, fun v hv => ⟨v, List.contains_iff_mem.1 (List.all_eq_true.mp k v hv), Nat.le_refl _, Nat.le_refl _⟩⟩
  · cases k

def headW : List (Nat × Nat) := [(xLander, 8), (xVault, 8), (xRecord, 8), (xKey, 8), (xShell, 8), (xFrom, 8)]
def apart5 : List (Nat × Nat) := [(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
def apart7 : List (Nat × Nat) := [(0, 7), (1, 7), (2, 7), (3, 7), (4, 7)]
def apart8 : List (Nat × Nat) := [(0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (7, 8)]

/-- `lt countAt k` of a memory that has the count. -/
theorem many (h : wd m countAt = some (.ofNat c)) (few : c ≤ 32) {k : Nat} (hk : k ≤ 32) (le : k ≤ c) {b : Bool} (t : (Kit.lt (at_ countAt) (lit k)).val m = some b) : b = false := by
  simp only [Kit.lt, Test.val, at_val, h, Option.bind_some, Option.map_eq_some_iff] at t
  obtain ⟨y, hy, rfl⟩ := t
  cases hy
  have : ¬ UInt64.ofNat c < UInt64.ofNat k := by rw [UInt64.lt_iff_toNat_lt, lit_toNat (by omega), lit_toNat (by omega)]; omega
  simp only [evalJcc64, this, decide_false]

theorem homeKs_mem {i : Nat} (h : i ∈ homeKs c) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ (i = 7 ∧ 8 ≤ c) ∨ (i = 8 ∧ 9 ≤ c) := by
  unfold homeKs at h
  split at h <;> split at h <;> simp only [List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at h <;> omega
/-- The pairs that are told apart are all but that of the first and the fourth. -/
theorem pairs_apart (k5 : ∀ x ∈ apart5, A x.1 ≠ A x.2) (k7 : c < 8 ∨ (8 ≤ c ∧ ∀ x ∈ apart7, A x.1 ≠ A x.2)) (k8 : c < 9 ∨ (9 ≤ c ∧ ∀ x ∈ apart8, A x.1 ≠ A x.2)) :
    ∀ i ∈ homeKs c, ∀ j ∈ homeKs c, i ≠ j → ¬ (i = 0 ∧ j = 3) → ¬ (i = 3 ∧ j = 0) → A i ≠ A j := fun i hi j hj ne n1 n2 => by
  have up : ∀ {i j : Nat}, i ∈ homeKs c → j ∈ homeKs c → i < j → ¬ (i = 0 ∧ j = 3) → A i ≠ A j := fun {i j} hi hj lt n => by
    have pick : ((i, j) ∈ apart5) ∨ (8 ≤ c ∧ (i, j) ∈ apart7) ∨ (9 ≤ c ∧ (i, j) ∈ apart8) := by
      rcases homeKs_mem hi with rfl | rfl | rfl | rfl | rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases homeKs_mem hj with rfl | rfl | rfl | rfl | rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        first
          | exact absurd lt (by decide)
          | exact absurd ⟨rfl, rfl⟩ n
          | exact .inl (by decide)
          | exact .inr (.inl ⟨by assumption, by decide⟩)
          | exact .inr (.inr ⟨by assumption, by decide⟩)
    rcases pick with h | ⟨h8, h⟩ | ⟨h9, h⟩
    · exact k5 _ h
    · exact (k7.resolve_left (by omega)).2 _ h
    · exact (k8.resolve_left (by omega)).2 _ h
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · exact up hi hj h n1
  · exact fun e => up hj hi h (fun q => n2 ⟨q.2, q.1⟩) e.symm

/-- **No two of the accounts that are written are one** but, it may be, who carries the account and the account: the program refuses each other pair. -/
theorem home_apart (T : Tidy' S) (B : Began g0 g c A L D l) {n d : Nat} (run : Crossing.escape.eval S statements (n + 1) d g = .ok g') (c7 : 7 ≤ c) : ∃ who, (who = id ∨ who = keyToo) ∧ SameOf (homeKs c) A who := by
  have few := B.walked.few
  obtain ⟨m, r1, r2⟩ := Runs.cut (a := Crossing.escape.list.take 9) (b := Crossing.escape.list.drop 9) (Runs.one run).list
  obtain ⟨n1, d1, m1, e1, -⟩ := Runs.cons (b := fromApart 373 [vault, at_ xRecord, shell] ++ (apart 374 apart5 ++ (.unless (Kit.lt (at_ countAt) (lit 8)) (apart 374 apart7) ++ .unless (Kit.lt (at_ countAt) (lit 9)) (apart 374 apart8)))) (k := Crossing.escape.list.drop 10) r2
  obtain ⟨m2, h1, e1⟩ := Res.bind_ok e1
  have K1 := runs_foot T.tidy (W := headW) (footIn_ok (by decide +kernel)) B.flat r1
  have K := K1.trans ((runs_foot T.tidy (W := []) (ss := [fromApart 373 [vault, at_ xRecord, shell]]) (footIn_ok (by decide +kernel)) K1.flat (Runs.one (n := n1 + 1) (d := d1) h1)).mono fun w h => by cases h)
  have low : ∀ {p : Nat}, p + 8 ≤ own → wd m2 p = wd g p := fun {p} h => K.wd B.flat (by have : own = 12884904192 := rfl; omega) fun w hw => by
    have := (show ∀ w ∈ headW, own ≤ w.1 by decide) w hw
    left; omega
  have ct : table = 12884901920 := rfl
  have co : own = 12884904192 := rfl
  have tab : ∀ i, i < c → wd m2 (table + 8 * i) = some (.ofNat (A i)) := fun i hi => (low (by omega)).trans (B.walked.walk.table i hi)
  have cnt : wd m2 countAt = some (.ofNat c) := (low (by decide)).trans B.walked.count
  obtain ⟨m3, h2, e2⟩ := Res.bind_ok e1
  obtain ⟨e3, k5⟩ := apart_ran (n := n1) (d := d1) tab (fun x hx => by have := (show ∀ x ∈ apart5, x.1 < 5 ∧ x.2 < 5 by decide) x hx; omega) (by decide) h2
  rw [e3] at e2
  obtain ⟨m4, h3, h4⟩ := Res.bind_ok e2
  have k7 : c < 8 ∨ (8 ≤ c ∧ m4 = m2 ∧ ∀ x ∈ apart7, A x.1 ≠ A x.2) := by
    by_cases c8 : c < 8
    · exact .inl c8
    · rcases unless_ok (n := n1) (d := d1) h3 with ⟨t, -⟩ | ⟨-, e⟩
      · exact absurd (many cnt few (by decide) (by omega) t) (by decide)
      · obtain ⟨a, b⟩ := apart_ran (n := n1) (d := d1) tab (fun x hx => by have := (show ∀ x ∈ apart7, x.1 < 8 ∧ x.2 < 8 by decide) x hx; omega) (by decide) e
        exact .inr ⟨by omega, a, b⟩
  have k8 : c < 9 ∨ (9 ≤ c ∧ ∀ x ∈ apart8, A x.1 ≠ A x.2) := by
    by_cases c9 : c < 9
    · exact .inl c9
    · have e4 := (k7.resolve_left (by omega)).2.1
      rw [e4] at h4
      rcases unless_ok (n := n1) (d := d1) h4 with ⟨t, -⟩ | ⟨-, e⟩
      · exact absurd (many cnt few (by decide) (by omega) t) (by decide)
      · exact .inr ⟨by omega, (apart_ran (n := n1) (d := d1) tab (fun x hx => by have := (show ∀ x ∈ apart8, x.1 < 9 ∧ x.2 < 9 by decide) x hx; omega) (by decide) e).2⟩
  have k7 : c < 8 ∨ (8 ≤ c ∧ ∀ x ∈ apart7, A x.1 ≠ A x.2) := k7.imp id fun h => ⟨h.1, h.2.2⟩
  have dis := pairs_apart k5 k7 k8
  have f0 : 0 ∈ homeKs c := homeKs_five (by decide)
  have f3 : 3 ∈ homeKs c := homeKs_five (by decide)
  by_cases e : A 3 = A 0
  · refine ⟨keyToo, .inr rfl, fun i hi => ?_, fun i hi j hj ei ej ne => dis i hi j hj ne (fun h => ?_) fun h => ?_⟩
    · by_cases h : i = 3
      · subst h; exact ⟨f0, rfl, e⟩
      · have : keyToo i = i := by simp [keyToo, h]
        rw [this, this]; exact ⟨hi, rfl, rfl⟩
    · rw [h.2] at ej; cases ej
    · rw [h.1] at ei; cases ei
  · refine ⟨id, .inl rfl, fun i hi => ⟨hi, rfl, rfl⟩, fun i hi j hj _ _ ne => ?_⟩
    by_cases h : i = 0 ∧ j = 3
    · obtain ⟨rfl, rfl⟩ := h; exact fun q => e q.symm
    · by_cases h' : i = 3 ∧ j = 0
      · obtain ⟨rfl, rfl⟩ := h'; exact e
      · exact dis i hi j hj ne h h'

theorem ports_check : (kinds.all fun t => Kit.word t.tag != portsTag) = true := by decide +kernel
theorem ports_apart (t : Kind) : Kit.word t.tag ≠ portsTag := bne_iff_ne.1 (List.all_eq_true.mp ports_check t (kinds_all t))
theorem ports_other : portsTag ≠ vaultTag_ ∧ portsTag ≠ Settle.checkTag := by decide +kernel

/-- Such a record is at no address of the vault's records, and it was this program's under its name, or nobody's. -/
theorem portAt_ok (W : Whole g D l) (B : Began g0 g c A L D l) {o : Trail} (H : Holds ε U o.at_.sym g') {j : Nat} (p : Place ε U g A D l c j) (hP : rProg ∈ U) (evs : ∀ e ∈ o.evs, e.holds S ε U) {V : Dg} (r : Rec S K Q (progOf g D l) V P Bs (keyOf_ g A j) ⟨g, A j⟩)
    (made : (Acc.mk g (A j)).nobodys → (Acc.mk g' (A j)).own (progOf g D l) → ∀ {t : Kind} {n : Nat}, At S Q (progOf g D l) V t n (keyOf_ g A j) → (Acc.mk g' (A j)).w 0 = some (Kit.word t.tag)) (h : portAt (j + 1) o = true) :
    (∀ {t : Kind} {n : Nat}, ¬ At S Q (progOf g D l) V t n (keyOf_ g A j)) ∧ Did S Q Tx (progOf g D l) V (keyOf_ g A j) ⟨g, A j⟩ ⟨g', A j⟩ := by
  have here : AtName S Q (progOf g D l) V (keyOf_ g A j) portsTag := ⟨fun e => absurd e ports_other.1, fun t e => absurd e.symm (ports_apart t), by decide +kernel⟩
  simp only [portAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨e, tg⟩ | ⟨⟨x, tg⟩, hk⟩
  · obtain ⟨no, own⟩ := made_own W B H p hP evs e
    have tag : (Acc.mk g' (A j)).w 0 = some portsTag := p.word W B H (o := aData + 0) (by decide) tg
    exact ⟨fun {t _} a => ports_apart t (Option.some.inj ((made no own a).symm.trans tag)), .made _ no own tag here ports_other.2 fun t e => absurd e.symm (ports_apart t)⟩
  · have own := ownX_own W B H p x
    have tag : (Acc.mk g (A j)).w 0 = some portsTag := by
      have f := H.fact tg
      simp only [Fact.holds, evalJcc64, beq_iff_eq] at f
      exact (p.old W B (o := aData + 0) (by decide)).trans (congrArg some f)
    obtain ⟨own', tag'⟩ := headKept_ok W B H p hk own tag
    exact ⟨fun {t _} a => ports_apart t (Option.some.inj ((r.says a own).1.symm.trans tag)), .kept _ own tag here (fun e => absurd e ports_other.2) (.inr ⟨own', tag', fun e => absurd e ports_other.1, fun t e => absurd e.symm (ports_apart t)⟩)⟩

theorem owned_own (W : Whole g D l) (B : Began g0 g c A L D l) {i : Nat} (hi : i < c) (h : OwnedAt g (A i) (D + l)) : (Acc.mk g (A i)).own (progOf g D l) := (own_iff W B hi).2 fun j hj x hx y hy => by
  obtain ⟨z, h1, h2⟩ := h j hj
  exact Option.some.inj (hx.symm.trans (h1.trans (h2.symm.trans hy)))

/-- With a complete input the four owner words are readable. The symbolic
test for an existing record therefore characterizes ownership in both directions. -/
theorem owned_iff_own (W : Whole g D l) (B : Began g0 g c A L D l) {i : Nat} (hi : i < c) :
    OwnedAt g (A i) (D + l) ↔ (Acc.mk g (A i)).own (progOf g D l) := by
  refine ⟨owned_own W B hi, fun own j hj => ?_⟩
  have big : aOwner + 32 ≤ aData + growth := by decide
  obtain ⟨x, hx⟩ := W.there B hi (o := aOwner + 8 * j) (by omega)
  obtain ⟨y, hy⟩ := W.prog B hj
  have eq := (own_iff W B hi).1 own j hj x hx y hy
  exact ⟨x, hx, by rw [eq]; exact hy⟩

theorem home_kept (T : Tidy' S) (Y : SystemDoes S) {N : Native Unit} {vault : Dg} (nb : ¬ Broken turbo Q) : Kept turbo N vault S Tx K Q 1 Crossing.escape := by
  intro g0 g g' c D l n A L B run st nz _ P Bs rent more slot now _ _ since mine _ hV seat right
  have c7 := home_count B run
  have few := B.walked.few
  have ad := st.addresses
  have c1 : 1 < c := by omega
  have c2 : 2 < c := by omega
  have rec2 := right 2 c2
  obtain ⟨xi, i1, i2⟩ := hV.inbox
  have s1 := B.small c1
  have cd : aData = 88 := rfl
  have cg : growth = 10240 := rfl
  have fit : HomeFit Q S P g c A D l := ⟨st.whole, home_apart T B run c7, fun o ib h1 h2 h => by
      rcases h with rfl | ⟨p, y, h3, h4, rfl⟩
      · rw [← i2]; exact st.asked o (A 1 + (aData + vInbox)) xi h1 h2 (by omega) i1
      · exact st.asked o p y h1 h2 h3 h4,
    fun i hi qi d => by
      have a : At S Q (progOf g D l) (keyOf_ g A 1) .places i (keyOf_ g A 2) := ⟨⟨hi, qi⟩, d⟩
      exact ⟨fun own => (rec2.says a ((owned_iff_own st.whole B c2).1 own)).2.2.2, fun no => (rec2.unsaid a (Acc.nobodys.not_own (x := ⟨g, A 2⟩) no nz)).2⟩,
    fun c8 i hi qi d => by
      have a : At S Q (progOf g D l) (keyOf_ g A 1) .went i (keyOf_ g A 7) := ⟨⟨hi, qi⟩, d⟩
      exact ⟨fun own => ((right 7 (by omega)).says a ((owned_iff_own st.whole B (by omega)).1 own)).2.2.is, fun no => ((right 7 (by omega)).unsaid a (Acc.nobodys.not_own (x := ⟨g, A 7⟩) no nz)).2⟩⟩
  obtain ⟨x, ds, sh, acts, held, tag, shown, hm⟩ := home_acts (Q := Q) (N := N) (vault := vault) (now := now) T Y B run c7 hV (by have := reached_kept (port_reached since); exact this) fit mine.2 nb
  obtain ⟨who, hw, q⟩ := fit.apart
  obtain ⟨dp, d2, dc, text, way⟩ := hm.way
  -- The run once more, with all its accounts.
  have mem : ∀ i ∈ wayKs dp, i ∈ homeKs c := fun i hi => by
    rcases (by omega : dp = 0 ∨ dp = 1 ∨ dp = 2) with rfl | rfl | rfl
    · exact homeKs_five hi
    · have : i ∈ [0, 1, 2, 3, 4] ∨ i = 7 := by simpa [wayKs, or_assoc] using hi
      rcases this with h | rfl; exact homeKs_five h; exact homeKs_7 (by omega)
    · have : i ∈ [0, 1, 2, 3, 4] ∨ i = 7 ∨ i = 8 := by simpa [wayKs, or_assoc] using hi
      rcases this with h | rfl | rfl; exact homeKs_five h; exact homeKs_7 (by omega); exact homeKs_8 (by omega)
  have q' : SameOf (wayKs dp) A who := q.sub mem fun i hi => ⟨rfl, by
    have : ∀ d, d < 3 → ∀ i ∈ wayKs d, id i ∈ wayKs d ∧ keyToo i ∈ wayKs d := by decide
    rcases hw with rfl | rfl; exact (this dp (by omega) i hi).1; exact (this dp (by omega) i hi).2⟩
  have lt : ∀ i ∈ wayKs dp, i < c := fun i hi => by
    have : ∀ d, d < 3 → ∀ i ∈ wayKs d, i < d + 7 := by decide
    have := this dp (by omega) i hi; omega
  have runs : wayRuns dp who = true := by
    rcases (by omega : dp = 0 ∨ dp = 1 ∨ dp = 2) with rfl | rfl | rfl <;> rcases hw with rfl | rfl
    · exact way_0
    · exact way_0'
    · exact way_1
    · exact way_1'
    · exact way_2
    · exact way_2'
  unfold wayRuns wayTo at runs
  split at runs
  case h_2 => cases runs
  rename_i outs ho
  obtain ⟨o, om, ε, eb, ex, e0, H', -, evs⟩ := sweepOf_ran T Y B lt q' ho text
  have says := List.all_eq_true.mp runs o om
  rw [not_absurd H', Bool.false_or] at says
  simp only [wayKeeps, wayMarks, Bool.and_eq_true] at says
  obtain ⟨⟨t, si⟩, ⟨ra, ra7⟩, ra8⟩ := says
  have wi : ∀ i, i ≠ 3 → who i = i := fun i h => by rcases hw with rfl | rfl <;> simp [keyToo, h]
  have five : ∀ {i}, i < 5 → i ∈ wayKs dp := fun {i} h => List.mem_append_left _ (List.mem_append_left _ ((by decide : ∀ i, i < 5 → i ∈ [0, 1, 2, 3, 4]) i h))
  have zp : rProg ∈ regionsOf (wayKs dp) who := mem_regionsOf.2 (.inr (.inr (.inl rfl)))
  have p1 := placeIn (who := who) B e0 eb c1 (five (by decide)) (wi 1 (by decide))
  have p2 := placeIn (who := who) B e0 eb c2 (five (by decide)) (wi 2 (by decide))
  -- The record that it was paid.
  have a2 : At S Q (progOf g D l) (keyOf_ g A 1) .places (slotOf (homeKey g A)) (keyOf_ g A 2) := ⟨⟨slotOf_lt _, hm.asked⟩, hm.place⟩
  obtain ⟨own2, tag2, len2, did2⟩ := recAt_ok (Tx := Tx) st.whole B H' p2 zp evs (n := 8) (by decide) a2 rec2 (fun own => (rec2.says a2 own).2.2.1) ra
  have is : ∀ {j : Nat}, wayOf dp (j + 1) = true → j = 2 ∨ (1 ≤ dp ∧ j = 7) ∨ (2 ≤ dp ∧ j = 8) := fun {j} s => by
    simp only [wayOf, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at s; omega
  -- That of the first instance.
  have first : 1 ≤ dp → ∃ i, At S Q (progOf g D l) (keyOf_ g A 1) .went i (keyOf_ g A 7) ∧ KeyAt Q P.v.root i ∧ (∀ e ∈ ds, e.1 = slotOf (homeKey g A) ∨ e.1 = i) ∧
      Rec S K Q (progOf g D l) (keyOf_ g A 1) (homePort P ds sh x) Bs (keyOf_ g A 7) ⟨g', A 7⟩ ∧ Did S Q Tx (progOf g D l) (keyOf_ g A 1) (keyOf_ g A 7) ⟨g, A 7⟩ ⟨g', A 7⟩ := fun h1 => by
    rcases way with ⟨z, -⟩ | ⟨-, i, hi, qi, key, der, wis, each⟩
    · omega
    have c8 : 7 < c := by omega
    have a7 : At S Q (progOf g D l) (keyOf_ g A 1) .went i (keyOf_ g A 7) := ⟨⟨hi, qi⟩, der⟩
    have p7 := placeIn (who := who) (Ks := wayKs dp) B e0 eb c8 (List.mem_append_left _ (List.mem_append_right _ (by simp [h1]))) (wi 7 (by decide))
    obtain ⟨own7, tag7, len7, did7⟩ := recAt_ok (Tx := Tx) st.whole B H' p7 zp evs (n := 64) (by decide) a7 (right 7 c8) (fun own => ((right 7 c8).says a7 own).2.2.size) ((Bool.or_eq_true_iff.1 ra7).resolve_left (by simp; omega))
    exact ⟨i, a7, key, each, ⟨fun {t n} a' _ => by obtain ⟨rfl, rfl⟩ := ad.two a7 a'; exact ⟨tag7, hm.frozen, len7, wis, key⟩, fun _ no => absurd own7 no⟩, did7⟩
  -- And that of the second.
  have second : 2 ≤ dp → (∀ {t : Kind} {n : Nat}, ¬ At S Q (progOf g D l) (keyOf_ g A 1) t n (keyOf_ g A 8)) ∧ Did S Q Tx (progOf g D l) (keyOf_ g A 1) (keyOf_ g A 8) ⟨g, A 8⟩ ⟨g', A 8⟩ := fun h2 => by
    have c9 : 8 < c := by omega
    have p8 := placeIn (who := who) (Ks := wayKs dp) B e0 eb c9 (List.mem_append_right _ (by simp [h2])) (wi 8 (by decide))
    exact portAt_ok st.whole B H' p8 zp evs (right 8 c9) (st.made 8 c9) ((Bool.or_eq_true_iff.1 ra8).resolve_left (by simp; omega))
  -- What is said of the other accounts.
  have stay : ∀ {k : Dg} {y : Acc}, k ≠ keyOf_ g A 2 → (1 ≤ dp → k ≠ keyOf_ g A 7) → Rec S K Q (progOf g D l) (keyOf_ g A 1) P Bs k y → Rec S K Q (progOf g D l) (keyOf_ g A 1) (homePort P ds sh x) Bs k y := fun {k y} n2 n7 r => by
    refine r.homed hm.plain (fun e he => ?_) fun a' => n2 (ad.one a' a2)
    rcases way with ⟨-, each⟩ | ⟨h1, -⟩
    · exact .inl (each e he)
    · obtain ⟨i, a7, key, each, -⟩ := first h1
      rcases each e he with e' | e'
      · exact .inl e'
      · exact .inr ⟨e' ▸ key, fun a' => n7 h1 (ad.one a' (e' ▸ a7))⟩
  have w7 : 1 ≤ dp → 7 ∈ wayKs dp := fun h => List.mem_append_left _ (List.mem_append_right _ (by simp [h]))
  refine .inr ⟨_, Bs, _, .inr (acts.wait more), ⟨mine.1, shown⟩, held, Seat.stays (P := P) (P' := homePort P ds sh x) H' e0 p1.there p1.base si rfl rfl rfl seat, tag,
    right_after B st lt q' H' e0 eb ex evs t right (fun j hj wj s => ?_) (fun i hi ne y r => stay (fun e => ne 2 (five (by decide)) (wi 2 (by decide)) rfl (st.keys _ _ hi c2 e)) (fun h1 e => ne 7 (w7 h1) (wi 7 (by decide)) (by simp [wayOf, h1]) (st.keys _ _ hi (by omega) e)) r),
    fun k y ne r => stay (ne 2 c2) (fun _ => ne 7 (by omega)) r, foot_after B st.whole lt q' H' e0 eb ex evs (v := 1) (five (by decide)) (by rw [wi 1 (by decide)]; exact t) fun j hj wj s => ?_⟩
  · rcases is s with rfl | ⟨h1, rfl⟩ | ⟨h2, rfl⟩
    · exact ⟨fun {t n} a' _ => by obtain ⟨rfl, rfl⟩ := ad.two a2 a'; exact ⟨tag2, hm.frozen, len2, hm.paid⟩, fun _ no => absurd own2 no⟩
    · obtain ⟨i, -, -, -, r, -⟩ := first h1; exact r
    · exact ⟨fun a' => absurd a' (second h2).1, fun a' => absurd a' (second h2).1⟩
  · rcases is s with rfl | ⟨h1, rfl⟩ | ⟨h2, rfl⟩
    · exact did2
    · obtain ⟨i, -, -, -, -, d⟩ := first h1; exact d
    · exact (second h2).2

#assert_std_axioms owned_iff_own apart_ran recAt_ok escape_kept home_apart portAt_ok home_kept
end
end SolanaLift.Vault
