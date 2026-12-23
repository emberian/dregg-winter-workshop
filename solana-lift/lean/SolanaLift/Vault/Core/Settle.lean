-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Core.Pays
import SolanaLift.Vault.Core.Record

/-!
# A settlement

`settle_acts`: an accepted settlement is the model's, the exits it pays being those of the statement that the last proof's check left, and the record it makes is theirs.
`Said` is what that statement says of the vault: from its root, of its ledger, with no claim left open, taking the entries the vault has and paying the exits that came along.
-/

namespace SolanaLift.Vault.Core
open Trjitt.Sbpf SolanaLift.Asm PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.HiddenSponge

set_option autoImplicit false

variable {M : Type} {H : Comp} {Q : Asked} {N : Native M} {name : Dg}

theorem dig_dgF {q : Pic} {y : Dg} (hy : Dig q y) (h9 : q.r9 = ha 0) {c : Nat → Pic → Res Pic} {r : Pic} {i : Nat} (hi : i + 3 < 2 ^ 28)
    (h : (Act.all [four fun k => same (h k) (w (i + k))]).on c q = .ok r) : r = q ∧ dgF q.inp i = y := by
  parts [hy 0 (by omega), hy 1 (by omega), hy 2 (by omega), hy 3 (by omega)] at h
  try simp only [and_assoc] at h
  split_ands h
  subst h
  refine ⟨rfl, ?_⟩
  have e0 : q.inp i = dgWord y 0 := by assumption
  have e1 : q.inp (i + 1) = dgWord y 1 := by assumption
  have e2 : q.inp (i + 2) = dgWord y 2 := by assumption
  have e3 : q.inp (i + 3) = dgWord y 3 := by assumption
  unfold dgF; rw [e0, e1, e2, e3]; exact dgOf_dgWord y

/-- The entries taken are those whose digest the statement has. -/
theorem settle_takes {p q : Pic} {k : Nat} (h6 : p.r6 = ia k) (h9 : p.r9 = ha 0) (hk : k < 2 ^ 28) (le : (p.inp 37).toNat ≤ (p.inp (k + 2)).toNat)
    (h : (Act.all settleTakes).on callsOn p = .ok q) :
    q.inp = p.inp ∧ q.size = p.size ∧ q.r6 = p.r6 ∧ q.r9 = p.r9 ∧
      dgF p.inp 6574 = chain turbo (inBlocks ((List.range' (p.inp 37).toNat ((p.inp (k + 2)).toNat - (p.inp 37).toNat)).map (crossIn p.inp))) := by
  obtain ⟨tl, hl⟩ : ∃ tl, tl = [four fun k => same (Core.h k) (st (24 + k))] := ⟨_, rfl⟩
  unfold settleTakes at h
  rw [← hl] at h
  places at h
  parts [] at h
  try simp only [and_assoc] at h
  split_ands h
  obtain ⟨r, h1, h⟩ := h
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le)] at h1
  have T := fun a b d => takes_ok _ (i := (p.inp 37).toNat) (y := Dg.zero) a b d h1
  obtain ⟨al, dg⟩ := T rfl h9 fun j hj => by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    all_goals (try far [])
    all_goals rfl
  subst hl
  obtain ⟨rfl, e⟩ := dig_dgF (i := 6574) dg (al.r9.trans h9) (by decide) h
  rw [al.inp] at e
  exact ⟨al.inp, al.size, al.r6, al.r9, e⟩

/-- The exits paid are those whose digest the statement has. -/
theorem settle_pays {p q : Pic} {k : Nat} (h6 : p.r6 = ia k) (h9 : p.r9 = ha 0) (hk : k < 2 ^ 27) (after : 7814 ≤ k) (most : (p.inp (k + 3)).toNat ≤ 64)
    (h : (Act.all settlePays).on callsOn p = .ok q) :
    Paid p q (k + 4) 4729 (p.inp (k + 3)).toNat 0 Dg.zero ∧ dgF q.inp 6578 = chain turbo (outBlocks (exitsOf p.inp (k + 4) (p.inp (k + 3)).toNat)) := by
  obtain ⟨tl, hl⟩ : ∃ tl, tl = [four fun k => same (Core.h k) (st (28 + k))] := ⟨_, rfl⟩
  unfold settlePays at h
  rw [← hl] at h
  places at h
  parts [] at h
  try simp only [and_assoc] at h
  split_ands h
  obtain ⟨r, h1, h⟩ := h
  have e4 : Imm.val .add (ia k) 32 = ia (k + 4) := ia_plus (j := 4) (by decide)
  have T := fun a b d e f g i j l => pays_ok _ (a := k + 4) (b := 4729) (s := 0) (y := Dg.zero) a b d e f g i j l h1
  have P := T (by show Imm.val .add p.r6 32 = _; rw [h6]; exact e4) h9 (by show k + 4 + 10 * (p.inp (k + 3)).toNat < _; omega) (by show 4729 + 8 * (p.inp (k + 3)).toNat ≤ _; omega) (by omega)
    (by far []; rfl) (by far []; rfl) (by decide) fun j hj => by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      all_goals (try far [])
      all_goals rfl
  subst hl
  obtain ⟨rfl, e⟩ := dig_dgF (i := 6578) P.dig (P.r9.trans h9) (by decide) h
  exact ⟨⟨P.size, P.r6, P.r9, P.sum, P.dig, P.rest, P.noted⟩, e⟩

/-- What the statement of the last proof's check says of the vault, whose words are `g`'s, and of the exits that came along at `a`. -/
structure Said (g : Nat → UInt64) (k : Nat) : Prop where
  /-- The check is whole, of the circuit and by the program the vault names. -/
  whole : g 6533 = 2
  circuit : dgF g 6534 = dgF g (v 16)
  checker : dgF g (owner C) = dgF g (v 12)
  /-- A run from the start that ended well. -/
  entry : g 6550 = 0 ∧ g 6551 = 0 ∧ g 6552 = 0 ∧ g 6553 = .ofNat (2 ^ 32) ∧ g 6560 = 0
  pre : dgF g 6554 = dgF g (v 4)
  ledger : dgF g 6565 = dgF g (v 8)
  claims : dgF g 6570 = Dg.zero
  deposits : dgF g 6574 = chain turbo (inBlocks ((List.range' (g (v 25)).toNat ((g (k + 2)).toNat - (g (v 25)).toNat)).map (crossIn g)))
  exits : dgF g 6578 = chain turbo (outBlocks (exitsOf g (k + 4) (g (k + 3)).toNat))

/-- The comparisons before the loops. -/
theorem settle_first {p q : Pic} {k : Nat} (h6 : p.r6 = ia k) (hk : k < 2 ^ 27)
    (h : (Act.all (settleChecks ++ (settleAccounts ++ settleStatement))).on callsOn p = .ok q) :
    q.inp = p.inp ∧ q.size = p.size ∧ q.r6 = p.r6 ∧ q.r9 = p.r9 ∧ (p.inp (k + 3)).toNat ≤ 64 ∧ p.inp 13 = 0 ∧ ClockAt p.inp A1 ∧ (p.inp 3416).toNat < 2 ^ 62 ∧
      (p.inp 37).toNat ≤ (p.inp (k + 2)).toNat ∧ (p.inp (k + 2)).toNat ≤ (p.inp 36).toNat ∧
      (p.inp (k + 2) = p.inp 36 ∨ (p.inp 3416).toNat ≤ (p.inp (76 + 16 * ((p.inp (k + 2)).toNat % 128) + 13) + p.inp 32).toNat) ∧
      p.inp 6533 = 2 ∧ dgF p.inp 6534 = dgF p.inp (v 16) ∧ dgF p.inp (owner C) = dgF p.inp (v 12) ∧
      (p.inp 6550 = 0 ∧ p.inp 6551 = 0 ∧ p.inp 6552 = 0 ∧ p.inp 6553 = .ofNat (2 ^ 32) ∧ p.inp 6560 = 0) ∧
      dgF p.inp 6554 = dgF p.inp (v 4) ∧ dgF p.inp 6565 = dgF p.inp (v 8) ∧ dgF p.inp 6570 = Dg.zero := by
  simp only [on_append] at h
  obtain ⟨r, h1, s, h2, h⟩ := h
  have r1 : r.inp = p.inp ∧ r.size = p.size ∧ r.r6 = p.r6 ∧ r.r9 = p.r9 ∧ (p.inp (k + 3)).toNat ≤ 64 := by
    unfold settleChecks settleShape settleOwners at h1
    places at h1
    parts [] at h1
    try simp only [and_assoc] at h1
    split_ands h1
    subst h1
    exact ⟨rfl, rfl, rfl, rfl, by assumption⟩
  obtain ⟨a1, a2, a3, a4, most⟩ := r1
  unfold settleAccounts isClock sameW at h2
  places at h2
  parts [] at h2
  try simp only [and_assoc] at h2
  split_ands h2
  subst h2
  unfold settleStatement st at h
  places at h
  have hr6 : r.r6 = ia k := a3.trans h6
  parts [] at h
  try simp only [and_assoc] at h
  split_ands h
  rw [on_unless] at h
  parts [ex_and_eq] at h
  try simp only [and_assoc] at h
  split_ands h
  have two : ∀ i, i ≤ 62 → (UInt64.ofNat (2 ^ i)).toNat = 2 ^ i := fun i hi => by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have fin : q.inp = r.inp ∧ q.size = r.size ∧ q.r6 = r.r6 ∧ q.r9 = r.r9 ∧
      (r.inp (k + 2) = r.inp 36 ∨ (r.inp 3416).toNat ≤ (r.inp (76 + 16 * ((r.inp (k + 2)).toNat % 128) + 13) + r.inp 32).toNat) := by
    rcases h with ⟨hc, h⟩ | ⟨-, h⟩
    · subst h; exact ⟨rfl, rfl, rfl, rfl, .inl (by simpa [evalJcc64] using hc)⟩
    · try simp only [and_assoc] at h
      split_ands h
      subst h; exact ⟨rfl, rfl, rfl, rfl, .inr (by assumption)⟩
  obtain ⟨f1, f2, f3, f4, late⟩ := fin
  clear h
  rw [← a1]
  have q4 : ∀ {a b : Nat}, r.inp a = r.inp b → r.inp (a + 1) = r.inp (b + 1) → r.inp (a + 2) = r.inp (b + 2) → r.inp (a + 3) = r.inp (b + 3) → dgF r.inp a = dgF r.inp b :=
    fun h0 h1 h2 h3 => dgF_inj.2 ⟨h0, h1, h2, h3⟩
  refine ⟨f1, f2.trans a2, f3.trans a3, f4.trans a4, by rw [a1]; exact most, Eq.symm ‹UInt64.ofNat 0 = r.inp 13›, clockAt (by assumption) (by assumption) (by assumption) (by assumption),
    by rw [← two 62 (by decide)]; assumption, by assumption, by assumption, late, Eq.symm ‹UInt64.ofNat 2 = r.inp 6533›, ?_, ?_,
    ⟨Eq.symm ‹_ = r.inp 6550›, Eq.symm ‹_ = r.inp 6551›, Eq.symm ‹_ = r.inp 6552›, Eq.symm ‹_ = r.inp 6553›, Eq.symm ‹_ = r.inp 6560›⟩, ?_, ?_, ?_⟩
  · places; exact Eq.symm (q4 (by assumption) (by assumption) (by assumption) (by assumption))
  · places; exact Eq.symm (q4 (by assumption) (by assumption) (by assumption) (by assumption))
  · places; exact Eq.symm (q4 (by assumption) (by assumption) (by assumption) (by assumption))
  · places; exact Eq.symm (q4 (by assumption) (by assumption) (by assumption) (by assumption))
  · unfold dgF
    rw [← ‹_ = r.inp 6570›, ← ‹_ = r.inp 6571›, ← ‹_ = r.inp 6572›, ← ‹_ = r.inp 6573›]; rfl

/-- The lamports of the first entries, `e` of them, as the vault's words have them. -/
def upTo (g : Nat → UInt64) (e : UInt64) : UInt64 := if e = g 37 then g 39 else g (76 + 16 * ((e - 1).toNat % 128) + 14)

/-- The sums and the writes. -/
theorem settle_last {p q : Pic} {k : Nat} {s : UInt64} (h6 : p.r6 = ia k) (h9 : p.r9 = ha 0) (hk : k < 2 ^ 27) (after : 7814 ≤ k) (h65 : p.heap 65 = some s)
    (h : (Act.all (settleSums ++ settleWrites)).on callsOn p = .ok q) :
    (p.inp 41 + s + p.inp 44).toNat ≤ (upTo p.inp (p.inp (k + 2))).toNat ∧ q.inp 39 = upTo p.inp (p.inp (k + 2)) ∧ q.inp 41 = p.inp 41 + s ∧ q.inp 37 = p.inp (k + 2) ∧
      q.inp 35 = p.inp 3416 ∧ (∀ i, i < 4 → q.inp (16 + i) = p.inp (6561 + i)) ∧ q.inp 4713 = .ofNat tagRecord ∧ (∀ i, i < 4 → q.inp (4714 + i) = p.inp (2 + i)) ∧
      q.inp 4719 = p.inp (k + 3) ∧ q.inp 4720 = p.inp (k + 3) ∧
      ∀ i, (i < 4713 ∨ 4729 ≤ i) → i ≠ 39 → i ≠ 41 → i ≠ 37 → i ≠ 35 → i ≠ 40 → (i < 16 ∨ 20 ≤ i) → q.inp i = p.inp i := by
  simp only [on_append] at h
  obtain ⟨r, h1, h⟩ := h
  have r1 : ∃ g, r = { p with inp := g, r7 := r.r7 } ∧ g 39 = upTo p.inp (p.inp (k + 2)) ∧ g 41 = p.inp 41 + s ∧ (∀ i, i ≠ 39 → i ≠ 41 → g i = p.inp i) ∧
      (p.inp 41 + s + p.inp 44).toNat ≤ (upTo p.inp (p.inp (k + 2))).toNat := by
    unfold settleSums at h1
    places at h1
    rw [on_unless] at h1
    parts [ex_and_eq, h65] at h1
    try simp only [and_assoc] at h1
    split_ands h1
    unfold upTo
    rcases h1 with ⟨hc, h1⟩ | ⟨hc, h1⟩
    · have hc : p.inp (k + 2) = p.inp 37 := by simpa [evalJcc64] using hc
      rw [ite_eq_left hc]
      try simp only [and_assoc] at h1
      split_ands h1
      subst h1
      exact ⟨_, rfl, by far [], by far [], fun i a b => by far [], by assumption⟩
    · have hc : ¬ p.inp (k + 2) = p.inp 37 := by simpa [evalJcc64] using hc
      rw [ite_eq_right hc]
      try simp only [and_assoc] at h1
      split_ands h1
      subst h1
      exact ⟨_, rfl, by far []; rfl, by far [], fun i a b => by far [], by assumption⟩
  obtain ⟨g, hr, g39, g41, rest, cover⟩ := r1
  have hr6 : r.r6 = ia k := by rw [hr]; exact h6
  have hri : r.inp = g := by rw [hr]
  clear h1
  unfold settleWrites opener st at h
  places at h
  parts [] at h
  try simp only [and_assoc] at h
  split_ands h
  subst h
  rw [hri]
  refine ⟨cover, ?_, ?_, ?_, ?_, fun i hi => ?_, ?_, fun i hi => ?_, ?_, ?_, fun i a b d e f l m => ?_⟩
  · far []; exact g39
  · far []; exact g41
  · far []; exact rest _ (by omega) (by omega)
  · far []; exact rest _ (by omega) (by omega)
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> far [Nat.reduceAdd] <;> exact rest _ (by omega) (by omega)
  · far []
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> far [Nat.reduceAdd] <;> exact rest _ (by omega) (by omega)
  · far []; exact rest _ (by omega) (by omega)
  · far []; exact rest _ (by omega) (by omega)
  · far []; exact rest _ (by omega) (by omega)

theorem unpaid_all {claimed : List Nat} {base : Nat} (h : ∀ j ∈ claimed, j < base) : ∀ c, unpaid claimed base c = c
  | 0 => rfl
  | c + 1 => by
    have : base + c ∉ claimed := fun m => by have := h _ m; omega
    simp only [unpaid, unpaid_all h c, this, ite_false]

theorem Holds.settle {P : Port} {L L' : UInt64} {f g : Nat → UInt64} (h : Holds P L f) (l : L' = L) {e : Nat} {es : List (Dg × Nat)} {root : Dg} {now : Nat}
    (lo : P.v.inbox ≤ e) (g25 : (g 25).toNat = e) (g27 : (g 27).toNat = amt (P.v.deposits.take e)) (g29 : (g 29).toNat = amt (P.v.exits ++ es))
    (g23 : (g 23).toNat = now) (n62 : now < 2 ^ 62) (gr : dgF g 4 = root)
    (same : ∀ i, i < 2112 → i ≠ 27 → i ≠ 29 → i ≠ 25 → i ≠ 23 → i ≠ 28 → (i < 4 ∨ 8 ≤ i) → g i = f i) :
    Holds ⟨{ P.v with inbox := e, exits := P.v.exits ++ es, root := root, settledAt := now }, P.sent, P.window, P.gap⟩ L' g := by
  subst l
  have few := h.few
  have low : ∀ i, i < 64 → i ≠ 27 → i ≠ 29 → i ≠ 25 → i ≠ 23 → i ≠ 28 → (i < 4 ∨ 8 ≤ i) → g i = f i := fun i hi => same i (by omega)
  refine ⟨?_, ?_, ?_, ?_, gr, ?_, ?_, ?_, ?_, g23, by rw [g23]; exact n62, ?_, g25, ?_, ?_, g27, g29, ?_, by show P.v.deposits.length ≤ e + queue; omega, h.gap, fun i to m u a hd hs => ?_⟩
  · rw [low 0] <;> first | exact h.tag | decide
  · rw [low 1] <;> first | exact h.frozen | decide
  · rw [low 3] <;> first | exact h.held | decide
  · rw [low 2, low 3] <;> first | exact h.rent | decide
  · rw [low 20] <;> first | exact h.window | decide
  · rw [low 21] <;> first | exact h.lease | decide
  · rw [low 22] <;> first | exact h.wind | decide
  · rw [low 20, low 21, low 22] <;> first | exact h.bounds | decide
  · rw [low 24] <;> first | exact h.made | decide
  · rw [low 26] <;> first | exact h.sum | decide
  · rw [low 26] <;> first | exact h.sum62 | decide
  · rw [low 32] <;> first | exact h.left | decide
  · have a : e ≤ i := a
    refine (h.waits i to m u (by omega) hd hs).congr (fun k hk => ?_) rfl .rfl
    have := ent_range i; unfold vaultWords queue at this
    exact same _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem amt_payees (o : Dg) (l : List Crossing) : amt (l.map fun x => (payee o x.to, x.n.toNat)) = total l := by
  unfold amt total; rw [List.map_map]; rfl

/-- **An accepted settlement is the model's**: the statement of the check is of this vault (`Said`), it pays the exits that came along and no other, nothing older than the
window is left behind, and the new record is of those exits. -/
theorem settle_acts {p q : Pic} {k : Nat} (h6 : p.r6 = ia k) (h9 : p.r9 = ha 0) (hk : k < 2 ^ 27) (after : 7814 ≤ k) (h : settleF.on callsOn p = .ok q) {P : Port}
    {clock : Nat} (since : Since H Q N name clock P) (hP : Holds P (p.inp (lamports V)) (vw p.inp)) :
    ClockAt p.inp A1 ∧ Said p.inp k ∧ ∃ P', Acts H Q N name (p.inp (dat A1)).toNat P [] P' ∧ Holds P' (q.inp (lamports V)) (vw q.inp) ∧
      P'.v.root = dgF p.inp 6561 ∧ P'.v.inbox = (p.inp (k + 2)).toNat ∧
      P'.v.exits = P.v.exits ++ (exitsOf p.inp (k + 4) (p.inp (k + 3)).toNat).map (fun x => (payee (dgF p.inp 6546) x.to, x.n.toNat)) ∧
      Records P' (fun i => p.inp (key V + i)) P.v.exits.length fun i => q.inp (dat R + i) := by
  unfold settleF at h
  rw [← List.append_assoc, ← List.append_assoc, List.append_assoc settleChecks, on_append] at h
  obtain ⟨r, h1, h⟩ := h
  rw [on_append] at h
  obtain ⟨s, h2, h⟩ := h
  rw [on_append] at h
  obtain ⟨t, h3, h⟩ := h
  obtain ⟨a1, -, a3, a4, most, live0, clk, now62, lo, hi, late, w1, w2, w3, w4, w5, w6, w7⟩ := settle_first h6 hk h1
  obtain ⟨b1, -, b3, b4, dep⟩ := settle_takes (a3.trans h6) (a4.trans h9) (by omega) (by rw [a1]; exact lo) h2
  have s1 : s.inp = p.inp := b1.trans a1
  have s6 : s.r6 = ia k := b3.trans (a3.trans h6)
  have s9 : s.r9 = ha 0 := b4.trans (a4.trans h9)
  obtain ⟨pd, ex⟩ := settle_pays s6 s9 hk after (by rw [s1]; exact most) h3
  rw [a1] at dep
  rw [s1] at ex pd
  have away : ∀ i, i < 4729 ∨ 4729 + 8 * (p.inp (k + 3)).toNat ≤ i → t.inp i = p.inp i := fun i hi => (pd.rest i hi).trans (by rw [s1])
  obtain ⟨u, h65, us, u2⟩ := pd.sum
  rw [dgF_congr (g := p.inp) (j := 6578) fun j hj => away _ (by omega)] at ex
  rw [s1] at us
  obtain ⟨cover, q39, q41, q37, q35, q16, qtag, qkey, q19, q20, qrest⟩ := settle_last (pd.r6.trans s6) (pd.r9.trans s9) hk after h65 h
  have live : P.v.frozen = false := hP.live live0
  have kept := reached_kept (port_reached since)
  have timed := since_timed since
  obtain ⟨norec, noesc⟩ := kept.live live
  have left0 : P.v.left = 0 := by unfold Vault.left; rw [noesc]; rfl
  have e25 : (p.inp 37).toNat = P.v.inbox := hP.inbox
  have e24 : (p.inp 36).toNat = P.v.deposits.length := hP.made
  have e29 : (p.inp 41).toNat = amt P.v.exits := hP.exits
  have e27 : (p.inp 39).toNat = amt (P.v.deposits.take P.v.inbox) := hP.taken
  have e32 : (p.inp 44).toNat = 0 := hP.left.trans left0
  have e20 : (p.inp 32).toNat = P.window := hP.window
  have cov : amt P.v.exits + P.v.left ≤ amt (P.v.deposits.take P.v.inbox) := kept.covered
  have all : amt P.v.deposits < 2 ^ 62 := by rw [← hP.sum]; exact hP.sum62
  have split_ := amt_take_drop P.v.deposits P.v.inbox
  -- an entry that waits, by its words
  have entry : ∀ i, P.v.inbox ≤ i → i < P.v.deposits.length → ∃ to m a, P.v.deposits[i]? = some (to, m) ∧ P.sent[i]? = some a ∧
      (p.inp (76 + 16 * (i % 128) + 13)).toNat = a ∧ (p.inp (76 + 16 * (i % 128) + 14)).toNat = amt (P.v.deposits.take (i + 1)) := fun i a b => by
    obtain ⟨⟨to, m⟩, is⟩ : ∃ e, P.v.deposits[i]? = some e := ⟨_, List.getElem?_eq_getElem b⟩
    obtain ⟨a', as⟩ : ∃ a, P.sent[i]? = some a := ⟨_, List.getElem?_eq_getElem (by rw [timed.all]; exact b)⟩
    have E := hP.waits i to m a' a is as
    have pl : ∀ j, v (ent i + j) = 76 + 16 * (i % 128) + j := fun j => by unfold ent; places; omega
    have h1 := E.slot; have h2 := E.sum
    unfold vw at h1 h2
    rw [pl] at h1 h2
    exact ⟨to, m, a', is, as, h1, h2⟩
  have up : (upTo p.inp (p.inp (k + 2))).toNat = amt (P.v.deposits.take (p.inp (k + 2)).toNat) := by
    unfold upTo
    by_cases c : p.inp (k + 2) = p.inp 37
    · rw [ite_eq_left c, e27, c, e25]
    · rw [ite_eq_right c]
      have ne : (p.inp (k + 2)).toNat ≠ (p.inp 37).toNat := fun e => c (UInt64.toNat_inj.mp e)
      have one : (p.inp (k + 2) - 1).toNat = (p.inp (k + 2)).toNat - 1 :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega))
      obtain ⟨_, _, _, _, _, _, h2⟩ := entry ((p.inp (k + 2)).toNat - 1) (by omega) (by omega)
      rw [one, h2, show (p.inp (k + 2)).toNat - 1 + 1 = (p.inp (k + 2)).toNat by omega]
  have upt : upTo t.inp (t.inp (k + 2)) = upTo p.inp (p.inp (k + 2)) := by
    rw [away (k + 2) (by omega)]; unfold upTo
    rw [away 37 (by omega), away 39 (by omega), away _ (by omega)]
  rw [upt] at cover q39
  rw [away 41 (by omega)] at cover q41
  rw [away 44 (by omega)] at cover
  rw [away _ (by omega)] at q37 q35 q19 q20
  have u61 : (p.inp 41 + u).toNat = amt P.v.exits + u.toNat := by rw [UInt64.toNat_add, e29]; omega
  have cover' : amt P.v.exits + u.toNat ≤ amt (P.v.deposits.take (p.inp (k + 2)).toNat) := by
    rw [UInt64.toNat_add, u61, e32, up] at cover; omega
  have pays : amt ((exitsOf p.inp (k + 4) (p.inp (k + 3)).toNat).map fun x => (payee (dgF p.inp 6546) x.to, x.n.toNat)) = u.toNat := by
    rw [amt_payees, us]; simp
  have low : ∀ i, i < 2124 → i ≠ 39 → i ≠ 41 → i ≠ 37 → i ≠ 35 → i ≠ 40 → (i < 16 ∨ 20 ≤ i) → q.inp i = p.inp i := fun i hi a b d e f l =>
    (qrest i (by omega) a b d e f l).trans (away i (by omega))
  refine ⟨clk, ⟨w1, w2, w3, w4, w5, w6, w7, dep, ex⟩, _,
    .settle P (p.inp (k + 2)).toNat ((exitsOf p.inp (k + 4) (p.inp (k + 3)).toNat).map fun x => (payee (dgF p.inp 6546) x.to, x.n.toNat)) (dgF p.inp 6561) live (by omega) (by omega)
      (by rw [amt_append, pays]; exact cover') (fun a ha' => ?_), ?_, rfl, rfl, rfl, ⟨qtag, fun i hi => ?_, ?_, ?_, fun i hi => ?_⟩⟩
  · -- the first entry left behind
    show (p.inp 3416).toNat ≤ _
    rcases late with c | c
    · have := (List.getElem?_eq_some_iff.1 ha').1
      rw [c, timed.all] at this; omega
    · have lt := (List.getElem?_eq_some_iff.1 ha').1
      rw [timed.all] at lt
      obtain ⟨_, _, a', _, has, h1, -⟩ := entry (p.inp (k + 2)).toNat (by omega) lt
      rw [has] at ha'
      cases ha'
      rw [UInt64.toNat_add, h1, e20] at c
      omega
  · refine hP.settle ?_ (by omega) (congrArg UInt64.toNat q37) ((congrArg UInt64.toNat q39).trans up) ?_ (congrArg UInt64.toNat q35) now62 ?_ fun i hi a b d e f l => ?_
    · exact low 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [amt_append, pays, ← u61]; exact congrArg UInt64.toNat q41
    · refine dgF_congr fun i hi => ?_
      show q.inp (12 + (4 + i)) = _
      rw [show 12 + (4 + i) = 16 + i by omega]
      exact (q16 i hi).trans (away _ (by omega))
    · unfold vw; places
      exact low _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · places
    rw [show 4713 + (1 + i) = 4714 + i by omega]
    exact (qkey i hi).trans (away _ (by omega))
  · show (q.inp 4719).toNat ≤ 64
    rw [q19]; exact most
  · show (q.inp 4720).toNat = unpaid P.v.claimed _ (q.inp 4719).toNat
    rw [unpaid_all kept.exits, q19, q20]
  · have hi : i < (p.inp (k + 3)).toNat := by rw [← q19]; exact hi
    have nt := pd.noted i hi
    have same : ∀ j, j < 8 → q.inp (4713 + (16 + 8 * i + j)) = t.inp (4729 + 8 * i + j) := fun j hj => by
      rw [show 4713 + (16 + 8 * i + j) = 4729 + 8 * i + j by omega]
      exact qrest _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    constructor
    · show (P.v.exits ++ _)[P.v.exits.length + i]? = _
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map]
      unfold exitsOf
      rw [List.getElem?_map, List.getElem?_range hi]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      have e1 := nt.who; have e2 := nt.much
      rw [s1] at e1 e2
      constructor
      · rw [show dgF (fun i => q.inp (dat R + i)) (16 + 8 * i) = dgF t.inp (4729 + 8 * i) from dgF_congr fun j hj => same j (by omega), e1]; rfl
      · show _ = (q.inp (4713 + (16 + 8 * i + 4))).toNat
        rw [same 4 (by omega), e2]; rfl
    · show q.inp (4713 + (16 + 8 * i + 5)) = if P.v.exits.length + i ∈ P.v.claimed then 0 else 1
      rw [same 5 (by omega), nt.due, ite_eq_right fun m => by have := kept.exits _ m; omega]

#assert_std_axioms settle_acts

end SolanaLift.Vault.Core
