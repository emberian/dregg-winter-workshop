-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Core.Takes

/-!
# The exits a settlement pays

`pays_ok`: the loop over the exits that come with a settlement leaves their digest, the ledger's own (`outBlocks` under `turbo`), their sum, and the record of them. An
exit to `settler` is recorded as one to who opened the check.
-/

namespace SolanaLift.Vault.Core
open Trjitt.Sbpf SolanaLift.Asm PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.HiddenSponge

set_option autoImplicit false

/-- The exit at word `a` of the input. -/
def crossOut (g : Nat → UInt64) (a : Nat) : Crossing := ⟨dgF g a, (g (a + 4)).toBitVec, (g (a + 5)).toBitVec, dgF g (a + 6)⟩

def settlerDg : Dg := dgF (fun i => .ofNat (settler.getD i 0)) 0

/-- Who has an exit to `d`: `o` opened the check. -/
def payee (o d : Dg) : Dg := if d = settlerDg then o else d

theorem ia_plus {m : Nat} {i : Int32} {j : Nat} (h : sext32To64 i = .ofNat (8 * j)) : Imm.val .add (ia m) i = ia (m + j) := by
  show ia m + sext32To64 i = _
  rw [h]; unfold ia; rw [← UInt64.ofNat_add]; congr 1; omega

theorem ia_plus' (m j : Nat) : ia m + UInt64.ofNat (8 * j) = ia (m + j) := by unfold ia; rw [← UInt64.ofNat_add]; congr 1; omega

/-- The first half: the digest and the sum. -/
theorem pay_digest {p q : Pic} {a b : Nat} {s : UInt64} {y : Dg} (h7 : p.r7 = ia a) (h9 : p.r9 = ha 0) (ha_ : a < 2 ^ 28) (h64 : p.heap 64 = some (ia b)) (h65 : p.heap 65 = some s)
    (hy : Dig p y) (h : (Act.all payDigest).on callsOn p = .ok q) :
    q.inp = p.inp ∧ q.size = p.size ∧ q.r6 = p.r6 ∧ q.r7 = p.r7 ∧ q.r8 = p.r8 ∧ q.r9 = p.r9 ∧ q.heap 64 = some (ia b) ∧ q.heap 65 = some (s + p.inp (a + 4)) ∧
      Dig q (chainFrom turbo y ((crossOut p.inp a).blocks 2#64)) ∧ (p.inp (a + 4)).toNat < 2 ^ 60 ∧ (s + p.inp (a + 4)).toNat < 2 ^ 61 ∧
      (p.inp (a + 5) = 0 ∨ p.inp (a + 5) = 3) := by
  obtain ⟨inp, size, heap, r6, r7, r8, r9⟩ := p
  obtain ⟨y0, y1, y2, y3⟩ := (⟨hy 0 (by omega), hy 1 (by omega), hy 2 (by omega), hy 3 (by omega)⟩ : _ ∧ _ ∧ _ ∧ _)
  simp only at h7 h9 h64 h65 y0 y1 y2 y3
  subst h7
  unfold payDigest at h
  rw [on_unless] at h
  parts [y0, y1, y2, y3, h64, h65, reduceIte, Nat.reduceEqDiff, show (1 = 0) = False by simp, show (2 = 0) = False by simp, show (3 = 0) = False by simp, show (2 = 1) = False by simp,
    show (3 = 1) = False by simp, show (3 = 2) = False by simp] at h
  have two : ∀ i, i ≤ 62 → (UInt64.ofNat (2 ^ i)).toNat = 2 ^ i := fun i hi => by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  rw [two 60 (by decide), two 61 (by decide)] at h
  obtain ⟨-, h⟩ := h
  rcases h with ⟨hk, h⟩ | ⟨-, h⟩
  all_goals try simp only [and_assoc] at h
  all_goals split_ands h
  all_goals subst h
  all_goals
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, by simp only [put1_eq], fun j hj => ?_, by assumption, by assumption, ?_⟩
    · simp (disch := omega) only [put1_ne, hashed_high]; exact h64
    · simp (disch := omega) only [put1_ne, hashed_low]; rfl
  · exact .inl (by simpa [evalJcc64] using hk)
  · exact .inr (Eq.symm ‹UInt64.ofNat 3 = inp (a + 5)›)

theorem dgF_inj {f g : Nat → UInt64} {i j : Nat} : dgF f i = dgF g j ↔ f i = g j ∧ f (i + 1) = g (j + 1) ∧ f (i + 2) = g (j + 2) ∧ f (i + 3) = g (j + 3) := by
  simp only [dgF, dgOf, Dg.mk.injEq, UInt64.toBitVec_inj]

/-- What the record says of the exit at `a`, at `b`. -/
structure Noted (inp g : Nat → UInt64) (a b : Nat) : Prop where
  who : dgF g b = payee (dgF inp 6546) (dgF inp a)
  much : g (b + 4) = inp (a + 4)
  due : g (b + 5) = 1

/-- The second half: the record. -/
theorem pay_record {p q : Pic} {a b : Nat} {s : UInt64} (h7 : p.r7 = ia a) (h9 : p.r9 = ha 0) (ha_ : a < 2 ^ 28) (hb : b + 8 ≤ 6000) (hab : 7000 ≤ a)
    (h64 : p.heap 64 = some (ia b)) (h65 : p.heap 65 = some s) {y : Dg} (hy : Dig p y) (h : (Act.all payRecord).on callsOn p = .ok q) :
    q.size = p.size ∧ q.r6 = p.r6 ∧ q.r7 = ia (a + 10) ∧ q.r8 = p.r8 ∧ q.r9 = p.r9 ∧ q.heap 64 = some (ia (b + 8)) ∧ q.heap 65 = some s ∧ Dig q y ∧
      (∀ i, i < b ∨ b + 8 ≤ i → q.inp i = p.inp i) ∧ Noted p.inp q.inp a b := by
  obtain ⟨inp, size, heap, r6, r7, r8, r9⟩ := p
  simp only at h7 h9 h64 h65
  subst h7
  have e64 : ia b + UInt64.ofNat 64 = ia (b + 8) := ia_plus' b 8
  have e80 : Imm.val .add (ia a) 80 = ia (a + 10) := ia_plus (j := 10) (by decide)
  -- whichever way the words of `who` came
  have done : ∀ g : Nat → UInt64, (∀ i, i < b ∨ b + 4 ≤ i → g i = inp i) → dgF g b = payee (dgF inp 6546) (dgF inp a) →
      (Act.all [putR 4 (e7 4), putR 5 (n 1), putH 64 (plus (Core.h 64) (n 64)), .set 7 (.imm .add (.reg 7) 80)]).on callsOn ⟨g, size, heap, r6, ia a, r8, r9⟩ = .ok q →
      q.size = size ∧ q.r6 = r6 ∧ q.r7 = ia (a + 10) ∧ q.r8 = r8 ∧ q.r9 = r9 ∧ q.heap 64 = some (ia (b + 8)) ∧ q.heap 65 = some s ∧ Dig q y ∧
        (∀ i, i < b ∨ b + 8 ≤ i → q.inp i = inp i) ∧ Noted inp q.inp a b := fun g hg hw h => by
    parts [h64, e64, e80] at h
    try simp only [and_assoc] at h
    split_ands h
    subst h
    refine ⟨rfl, rfl, rfl, rfl, rfl, by simp only [put1_eq], ?_, fun j hj => ?_, fun i hi => ?_, ?_, ?_, ?_⟩
    · simp (disch := decide) only [put1_ne]; exact h65
    · simp (disch := omega) only [put1_ne]; exact hy j hj
    · far []; exact hg i (by omega)
    · refine (dgF_congr fun j hj => ?_).trans hw
      far []
    · far []; exact hg _ (by omega)
    · far []; rfl
  unfold payRecord toSettler at h
  parts [h64] at h
  try simp only [and_assoc] at h
  split_ands h
  have say : dgF inp a = settlerDg ↔ inp a = .ofNat (settler.getD 0 0) ∧ inp (a + 1) = .ofNat (settler.getD 1 0) ∧ inp (a + 2) = .ofNat (settler.getD 2 0) ∧ inp (a + 3) = .ofNat (settler.getD 3 0) := dgF_inj
  have other : ¬ dgF inp a = settlerDg → dgF (put1 (put1 (put1 (put1 inp b (inp a)) (b + 1) (inp (a + 1))) (b + 2) (inp (a + 2))) (b + 3) (inp (a + 3))) b = payee (dgF inp 6546) (dgF inp a) := fun hn => by
    unfold payee; rw [ite_eq_right hn]
    unfold dgF; far []
  have kept : ∀ i, i < b ∨ b + 4 ≤ i → put1 (put1 (put1 (put1 inp b (inp a)) (b + 1) (inp (a + 1))) (b + 2) (inp (a + 2))) (b + 3) (inp (a + 3)) i = inp i := fun i hi => by far []
  rw [on_unless] at h
  simp (disch := first | rfl | omega) only [e7_ok, n_ok, ex_and_eq, exists_eq_left', cmp_ne, put1_ne, Nat.add_zero] at h
  try simp only [and_assoc] at h
  split_ands h
  rcases h with ⟨h0, h⟩ | ⟨h0, h⟩
  · exact done _ kept (other fun e => h0 (say.1 e).1) h
  have h0 : inp a = .ofNat (settler.getD 0 0) := by simpa [evalJcc64] using h0
  rw [on_unless] at h
  simp (disch := first | rfl | omega) only [e7_ok, n_ok, ex_and_eq, exists_eq_left', cmp_ne, put1_ne] at h
  try simp only [and_assoc] at h
  split_ands h
  rcases h with ⟨h1, h⟩ | ⟨h1, h⟩
  · exact done _ kept (other fun e => h1 (say.1 e).2.1) h
  have h1 : inp (a + 1) = .ofNat (settler.getD 1 0) := by simpa [evalJcc64] using h1
  rw [on_unless] at h
  simp (disch := first | rfl | omega) only [e7_ok, n_ok, ex_and_eq, exists_eq_left', cmp_ne, put1_ne] at h
  try simp only [and_assoc] at h
  split_ands h
  rcases h with ⟨h2, h⟩ | ⟨h2, h⟩
  · exact done _ kept (other fun e => h2 (say.1 e).2.2.1) h
  have h2 : inp (a + 2) = .ofNat (settler.getD 2 0) := by simpa [evalJcc64] using h2
  rw [on_unless] at h
  simp (disch := first | rfl | omega) only [e7_ok, n_ok, ex_and_eq, exists_eq_left', cmp_ne, put1_ne] at h
  try simp only [and_assoc] at h
  split_ands h
  rcases h with ⟨h3, h⟩ | ⟨h3, h⟩
  · exact done _ kept (other fun e => h3 (say.1 e).2.2.2) h
  have h3 : inp (a + 3) = .ofNat (settler.getD 3 0) := by simpa [evalJcc64] using h3
  obtain ⟨tl, hl⟩ : ∃ tl, tl = [putR 4 (e7 4), putR 5 (n 1), putH 64 (plus (Core.h 64) (n 64)), .set 7 (.imm .add (.reg 7) 80)] := ⟨_, rfl⟩
  rw [← hl, on_four] at h
  unfold opener at h
  places at h
  simp (disch := first | assumption | rfl | omega) only [on_putR, w_ok, ex_and_eq, put1_ne, Nat.add_zero] at h
  try simp only [and_assoc] at h
  split_ands h
  subst hl
  refine done _ (fun i hi => ?_) ?_ h
  · far []
  · unfold payee; rw [ite_eq_left (say.2 ⟨h0, h1, h2, h3⟩)]
    unfold dgF; far []

/-- The exits that come with a settlement, from word `a` on. -/
def exitsOf (g : Nat → UInt64) (a m : Nat) : List Crossing := (List.range m).map fun j => crossOut g (a + 10 * j)
def total (l : List Crossing) : Nat := (l.map fun x => x.n.toNat).sum

theorem exitsOf_succ (g : Nat → UInt64) (a m : Nat) : exitsOf g a (m + 1) = crossOut g a :: exitsOf g (a + 10) m := by
  unfold exitsOf
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  show crossOut g (a + 10 * (j + 1)) = crossOut g (a + 10 + 10 * j)
  congr 1; omega

theorem exitsOf_congr {g g' : Nat → UInt64} {a m : Nat} (h : ∀ i, a ≤ i → g i = g' i) : exitsOf g a m = exitsOf g' a m := by
  unfold exitsOf
  apply List.map_congr_left
  intro j _
  unfold crossOut
  rw [h _ (by omega), h _ (by omega), dgF_congr fun k _ => h _ (by omega), dgF_congr fun k _ => h _ (by omega)]

structure Paid (p q : Pic) (a b m : Nat) (s : UInt64) (y : Dg) : Prop where
  size : q.size = p.size
  r6 : q.r6 = p.r6
  r9 : q.r9 = p.r9
  sum : ∃ s', q.heap 65 = some s' ∧ s'.toNat = s.toNat + total (exitsOf p.inp a m) ∧ s'.toNat < 2 ^ 61
  dig : Dig q (chainFrom turbo y (outBlocks (exitsOf p.inp a m)))
  rest : ∀ i, i < b ∨ b + 8 * m ≤ i → q.inp i = p.inp i
  noted : ∀ j, j < m → Noted p.inp q.inp (a + 10 * j) (b + 8 * j)

/-- **The exits of a batch, as the statement has them, and the record of them.** -/
theorem pays_ok : ∀ (m : Nat) {p q : Pic} {a b : Nat} {s : UInt64} {y : Dg}, p.r7 = ia a → p.r9 = ha 0 → a + 10 * m < 2 ^ 28 → b + 8 * m ≤ 6000 → 7000 ≤ a →
    p.heap 64 = some (ia b) → p.heap 65 = some s → s.toNat < 2 ^ 61 → Dig p y → timesOn (payOne.on callsOn) 8 m p = .ok q → Paid p q a b m s y
  | 0, p, q, a, b, s, y, _, _, _, _, _, _, h65, hs, hy, h => by
    cases h
    exact ⟨rfl, rfl, rfl, ⟨s, h65, rfl, hs⟩, hy, fun _ _ => rfl, fun j hj => by omega⟩
  | m + 1, p, q, a, b, s, y, h7, h9, ha_, hb, hab, h64, h65, hs, hy, h => by
    simp only [timesOn, bind_ok_iff] at h
    obtain ⟨r, h1, u, -, h⟩ := h
    unfold payOne at h1
    rw [on_append] at h1
    obtain ⟨t, h1, h2⟩ := h1
    obtain ⟨d1, d2, d3, d4, -, d6, d7, d8, d9, d10, d11, -⟩ := pay_digest h7 h9 (by omega) h64 h65 hy h1
    obtain ⟨e1, e2, e3, -, e5, e6, e7, e8, e9, e10⟩ := pay_record (d4.trans h7) (d6.trans h9) (by omega) (by omega) hab d7 d8 d9 h2
    rw [set8] at h
    rw [d1] at e9 e10
    have P := pays_ok m (p := { r with r8 := u - 1 }) (a := a + 10) (b := b + 8) e3 (e5.trans (d6.trans h9)) (by omega) (by omega) (by omega) e6 e7 d11 e8 h
    have args : exitsOf r.inp (a + 10) m = exitsOf p.inp (a + 10) m := exitsOf_congr fun i hi => e9 i (by omega)
    obtain ⟨s', k1, k2, k3⟩ := P.sum
    have s1 : (s + p.inp (a + 4)).toNat = s.toNat + (p.inp (a + 4)).toNat := by rw [UInt64.toNat_add]; omega
    refine ⟨P.size.trans (e1.trans d2), P.r6.trans (e2.trans d3), P.r9.trans (e5.trans d6), ⟨s', k1, ?_, k3⟩, ?_, fun i hi => ?_, fun j hj => ?_⟩
    · rw [k2, s1, exitsOf_succ]
      show _ = s.toNat + ((p.inp (a + 4)).toNat + total _)
      rw [show exitsOf ({ r with r8 := u - 1 } : Pic).inp (a + 10) m = exitsOf p.inp (a + 10) m from args]; omega
    · have := P.dig
      rw [show exitsOf ({ r with r8 := u - 1 } : Pic).inp (a + 10) m = exitsOf p.inp (a + 10) m from args] at this
      rw [exitsOf_succ, outBlocks, List.flatMap_cons, chainFrom_append]
      exact this
    · exact (P.rest i (by omega)).trans (e9 i (by omega))
    · cases j with
      | zero =>
        have keep : ∀ i, i < b + 8 → q.inp i = r.inp i := fun i hi => P.rest i (.inl hi)
        exact ⟨(dgF_congr fun k hk => keep _ (by omega)).trans e10.who, (keep _ (by omega)).trans e10.much, (keep _ (by omega)).trans e10.due⟩
      | succ j =>
        have n := P.noted j (by omega)
        have same : ∀ i, 6000 ≤ i → r.inp i = p.inp i := fun i hi => e9 i (by omega)
        refine ⟨?_, ?_, ?_⟩
        · rw [show b + 8 * (j + 1) = b + 8 + 8 * j by omega, n.who]
          show payee (dgF r.inp 6546) (dgF r.inp (a + 10 + 10 * j)) = _
          rw [show a + 10 * (j + 1) = a + 10 + 10 * j by omega, dgF_congr (f := r.inp) (g := p.inp) fun k hk => same _ (by omega),
            dgF_congr (f := r.inp) (g := p.inp) (i := a + 10 + 10 * j) fun k hk => same _ (by omega)]
        · rw [show b + 8 * (j + 1) + 4 = b + 8 + 8 * j + 4 by omega, n.much, show a + 10 * (j + 1) + 4 = a + 10 + 10 * j + 4 by omega]
          exact same _ (by omega)
        · rw [show b + 8 * (j + 1) + 5 = b + 8 + 8 * j + 5 by omega]; exact n.due

#assert_std_axioms pays_ok

end SolanaLift.Vault.Core
