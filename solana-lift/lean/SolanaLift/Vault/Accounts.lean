-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Records
import SolanaLift.Vault.Shapes
import SolanaLift.Vault.Bystanders

/-!
# What a run leaves of the accounts that it was given

A handler is run on symbols with the accounts that it writes (`sweepsOf`). `accounts_after`: every account that the transaction names is as it was but for its lamports (`Acc.Like`), or it is one of those
of which the last state says more. That is asked of the state by a check that is decided (`tame`).

What more there is to say of an account is one of four things. It was another record of this program's (`named`), so not one at a vault's address (`Rec.elsewhere`). It was the record of an entry or a batch,
and is nobody's now (`Rec.gone`). It was made. Or it was changed, which is for its own handler to say.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

set_option autoImplicit false

/-- The write stays in its region, and if that is `r`, in the account's lamports. -/
def Cell.tame (U : List Nat) (r : Nat) : Cell → Bool
  | .word w q o _ => U.contains q && decide (o + size w ≤ room q) && (q != r || decide (aLamports ≤ o ∧ o + size w ≤ aLen))
  | .gone q o n => U.contains q && decide (o + n ≤ room q) && (q != r || decide (aLamports ≤ o ∧ o + n ≤ aLen))
  | .tail q o => U.contains q && decide (o ≤ room q) && q != r

def tame (U : List Nat) (r : Nat) (cs : List Cell) : Bool := cs.all (·.tame U r)
/-- Each write stays in its region. -/
def housed (U : List Nat) (cs : List Cell) : Bool := tame U 99 cs

section
variable {S : Runtime} {g0 g g' : GuestMem} {c D l : Nat} {A L : Nat → Nat} {who : Nat → Nat} {ε : Env} {U : List Nat}

theorem like_of {W : List (Nat × Nat)} {g m : GuestMem} (K : Keeps W g m) (F : Flat g) {a : Nat} (small : a + aData + (Acc.mk g a).len < 2 ^ 63) (o1 : Off W (a + aOwner) 32)
    (o2 : Off W (a + aLen) (8 + (Acc.mk g a).len)) : (Acc.mk g a).Like (Acc.mk m a) := by
  have ao : aOwner = 40 := rfl
  have al : aLen = 80 := rfl
  have ad : aData = 88 := rfl
  have ld : ∀ {p}, p < 2 ^ 64 → Off W p 8 → wd m p = wd g p := fun hp o => K.wd F hp o
  refine ⟨fun j hj => ld (p := a + (aOwner + 8 * j)) (by omega) fun w hw => ?_, ld (p := a + aLen) (by omega) fun w hw => ?_, fun o ho => ld (p := a + (aData + o)) (by omega) fun w hw => ?_, fun o ho => K.byte _ fun ⟨w, hw, h1, h2⟩ => ?_⟩
  · have := o1 w hw; omega
  · have := o2 w hw; omega
  · have := o2 w hw; omega
  · have := o2 w hw
    dsimp only at h1 h2
    rw [lit_toNat (by omega)] at h1 h2; omega

theorem Began.len_is (B : Began g0 g c A L D l) {i : Nat} (hi : i < c) : (Acc.mk g (A i)).len = L i := by
  have := B.walked.few; have := B.walked.walk.most i hi
  simp only [maxLen] at this
  show ((wd g (A i + aLen)).getD 0).toNat = L i
  rw [show wd g (A i + aLen) = some (.ofNat (L i)) from B.walked.walk.len i hi, Option.getD_some, lit_toNat (by omega)]

theorem Began.small (B : Began g0 g c A L D l) {i : Nat} (hi : i < c) : input ≤ A i ∧ A i + aData + L i + growth ≤ D ∧ D + l < 2 ^ 40 := by
  have := B.walked.walk.low i hi; have t := B.walked.walk.top i hi; have := B.walked.high; have := B.walked.low
  simp only [span] at t; omega

/-- **An account that such writes leave alone is as it was.** -/
theorem tame_like (B : Began g0 g c A L D l) {o : Trail} (H : Holds ε U o.at_.sym g') (e0 : ε.g0 = g) {i r : Nat} (hi : i < c) (hr : r ∉ U ∨ ε.base r = A i)
    (apart : ∀ q ∈ U, q ≠ r → ε.base q + ε.ext q ≤ A i ∨ A i + aData + L i + growth ≤ ε.base q) (h : tame U r o.at_.sym.cells = true) : (Acc.mk g (A i)).Like (Acc.mk g' (A i)) := by
  have s := B.small hi
  have ln := B.len_is hi
  have K := H.frame
  rw [e0] at K
  have ao : aOwner = 40 := rfl
  have al : aLen = 80 := rfl
  have am : aLamports = 72 := rfl
  have ad : aData = 88 := rfl
  have gr : growth = 10240 := rfl
  have off : ∀ w ∈ o.at_.sym.cells.map (·.range ε.base ε.ext), (A i + aData + L i + growth ≤ w.1 ∨ w.1 + w.2 ≤ A i) ∨ A i + aLamports ≤ w.1 ∧ w.1 + w.2 ≤ A i + aLen := fun w hw => by
    obtain ⟨cl, hc, rfl⟩ := List.mem_map.1 hw
    have ok := List.all_eq_true.mp h cl hc
    have far : ∀ {q p n : Nat}, U.contains q = true → p + n ≤ ε.ext q → q ≠ r → (A i + aData + L i + growth ≤ ε.base q + p ∨ ε.base q + p + n ≤ A i) := fun {q p n} hq hp ne => by
      have := apart q (List.contains_iff_mem.1 hq) ne; omega
    have wide_ : ∀ {q}, U.contains q = true → room q ≤ ε.ext q := fun hq => H.lay.wide _ (List.contains_iff_mem.1 hq)
    have own : ∀ {q}, U.contains q = true → q = r → ε.base q = A i := fun {q} hq e => by
      rcases hr with n | b
      · exact absurd (e ▸ List.contains_iff_mem.1 hq) n
      · rw [e]; exact b
    cases cl with
    | word w q p v =>
      simp only [Cell.tame, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at ok
      obtain ⟨⟨hq, hp⟩, k⟩ := ok
      have := wide_ hq
      by_cases e : q = r
      · have b := own hq e
        have := k.resolve_left (fun n => n e)
        exact .inr (by simp only [Cell.range]; omega)
      · exact .inl (by have := far (p := p) (n := size w) hq (by omega) e; simpa [Cell.range] using this)
    | gone q p n =>
      simp only [Cell.tame, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at ok
      obtain ⟨⟨hq, hp⟩, k⟩ := ok
      have := wide_ hq
      by_cases e : q = r
      · have b := own hq e
        have := k.resolve_left (fun n => n e)
        exact .inr (by simp only [Cell.range]; omega)
      · exact .inl (by have := far (p := p) (n := n) hq (by omega) e; simpa [Cell.range] using this)
    | tail q p =>
      simp only [Cell.tame, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at ok
      have := wide_ ok.1.1
      exact .inl (by have := far (p := p) (n := ε.ext q - p) ok.1.1 (by omega) ok.2; simpa [Cell.range] using this)
  refine like_of K B.flat (by rw [ln]; omega) (fun w hw => ?_) fun w hw => ?_
  · have := off w hw; omega
  · have := off w hw; rw [ln]; omega

/-- **What a run leaves of all the accounts of its transaction.** The handler was run with the accounts `K`; `spec` is what is to be known of one of them whose data it may have written. -/
theorem accounts_after (B : Began g0 g c A L D l) {K : List Nat} (lt : ∀ i ∈ K, i < c) (q : SameOf K A who) {o : Trail} (H : Holds ε (regionsOf K who) o.at_.sym g') (e0 : ε.g0 = g) (eb : ε.base = baseOf A D l)
    (ex : ε.ext = extOf L) {spec : Nat → Bool} (h : (K.all fun i => who i != i || tame (regionsOf K who) (i + 1) o.at_.sym.cells || spec i) = true) (hh : housed (regionsOf K who) o.at_.sym.cells = true) :
    ∀ i, i < c → (Acc.mk g (A i)).Like (Acc.mk g' (A i)) ∨ ∃ j ∈ K, who j = j ∧ A i = A j ∧ spec j = true := by
  intro i hi
  have few := B.walked.few
  have rd : rData = 33 := rfl
  have rp : rProg = 34 := rfl
  have s := B.small hi
  have h0 : heap + 32768 ≤ input := by decide
  have sp : ∀ n, span n = aData + n + growth := fun _ => rfl
  -- Every region but that of the account itself is apart from it.
  have far : ∀ q' ∈ regionsOf K who, (∀ j ∈ K, who j = j → q' = j + 1 → A j ≠ A i) → ε.base q' + ε.ext q' ≤ A i ∨ A i + aData + L i + growth ≤ ε.base q' := fun q' hq' ne => by
    rw [eb, ex]
    rcases mem_regionsOf.1 hq' with rfl | rfl | rfl | ⟨j, hj, wj, rfl⟩
    · left; show heap + 32768 ≤ A i; omega
    · right; show _ ≤ D; omega
    · right; show _ ≤ D + l; omega
    · have := lt j hj
      rw [base_acct (by omega)]
      have e : extOf L (j + 1) = span (L j) := by unfold extOf; rw [ite_eq_right (by omega)]; rfl
      rw [e]
      rcases B.walked.walk.apart i j hi this with x | x | x
      · exact absurd x.1.symm (ne j hj wj rfl)
      · right; rw [sp] at x; omega
      · left; exact x
  by_cases hk : ∃ j ∈ K, A i = A j
  · obtain ⟨j', hj', e'⟩ := hk
    obtain ⟨f1, f2, f3⟩ := q.first j' hj'
    have cj := lt _ f1
    have e : A i = A (who j') := e'.trans f3
    have := List.all_eq_true.mp h _ f1
    simp only [Bool.or_eq_true, bne_iff_ne, f2, ne_eq, not_true, false_or] at this
    rcases this with t | t
    · refine .inl (tame_like B H e0 hi (r := who j' + 1) (.inr (by rw [eb, base_acct (by omega), e])) (fun q' hq' ne => far q' hq' fun j hj wj ej => ?_) t)
      intro ae
      by_cases x : j = who j'
      · exact ne (by rw [ej, x])
      · exact q.apart j hj _ f1 wj f2 x (ae.trans e)
    · exact .inr ⟨_, f1, f2, e, t⟩
  · exact .inl (tame_like B H e0 hi (r := 99) (.inl fun m => by
      rcases mem_regionsOf.1 m with h | h | h | ⟨j, hj, -, h⟩
      · omega
      · omega
      · omega
      · have := lt j hj; omega) (fun q' hq' _ => far q' hq' fun j hj _ _ ae => hk ⟨j, hj, ae.symm⟩) hh)

/-! ## What more there is to say -/

/-- The state knows that the account in place `r` was this program's, under the name `t`. -/
def named (r : Nat) (t : UInt64) (o : Trail) : Bool :=
  (List.range 4).all (fun j => ([⟨.eq, .old .b8 r (aOwner + 8 * j), .old .b8 rProg (8 * j), true⟩] : List Fact) ∈ o.at_.sym.facts) && ([⟨.eq, .old .b8 r (aData + 0), .lit t, true⟩] : List Fact) ∈ o.at_.sym.facts
/-- It is nobody's now. -/
def gone_ (r : Nat) (o : Trail) : Bool := (List.range 4).all fun j => Sym.look .b8 r (aOwner + 8 * j) o.at_.sym.cells = some (.lit 0)

/-- What can be read of an account that was given: its header, and as much data as an account may grow by. -/
theorem Whole.there (W : Whole g D l) (B : Began g0 g c A L D l) {i : Nat} (hi : i < c) {o : Nat} (ho : o + 8 ≤ aData + growth) : ∃ x, wd g (A i + o) = some x := by
  obtain ⟨y, hy⟩ := W.input
  have := B.small hi
  exact load_below B.flat (q := D + l + 24) hy (by omega) (w := .b8) (by simp only [size]; omega) (.inl (by omega))

theorem Whole.prog (W : Whole g D l) (B : Began g0 g c A L D l) {j : Nat} (hj : j < 4) : ∃ x, wd g (D + l + 8 * j) = some x := by
  obtain ⟨y, hy⟩ := W.input
  have := B.walked.high; have := B.walked.low
  exact load_below B.flat (q := D + l + 24) hy (by omega) (w := .b8) (by simp only [size]; omega) (.inl (by omega))

/-- The program that runs. -/
abbrev progOf (g : GuestMem) (D l : Nat) : Dg := dgOf g (.ofNat (D + l))
abbrev keyOf_ (g : GuestMem) (A : Nat → Nat) (i : Nat) : Dg := dgOf g (.ofNat (A i + aKey))

/-- Whether the program owns an account can be told of each. -/
theorem own_iff (W : Whole g D l) (B : Began g0 g c A L D l) {i : Nat} (hi : i < c) :
    (Acc.mk g (A i)).own (progOf g D l) ↔ ∀ j, j < 4 → ∀ x, wd g (A i + (aOwner + 8 * j)) = some x → ∀ y, wd g (D + l + 8 * j) = some y → x = y := by
  have big : aOwner + 32 ≤ aData + growth := by decide
  have hp : ∀ j, ∃ x, j < 4 → wd g (D + l + 8 * j) = some x := fun j => by
    by_cases h : j < 4
    · obtain ⟨x, hx⟩ := W.prog B h; exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun q => absurd q h⟩
  have ho : ∀ j, ∃ x, j < 4 → wd g (A i + (aOwner + 8 * j)) = some x := fun j => by
    by_cases h : j < 4
    · obtain ⟨x, hx⟩ := W.there B hi (o := aOwner + 8 * j) (by omega); exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun q => absurd q h⟩
  obtain ⟨p, hp⟩ := Classical.axiomOfChoice hp
  obtain ⟨o, ho⟩ := Classical.axiomOfChoice ho
  have small := B.walked.high
  have ip : progOf g D l = dg4 p := dgOf_load B.flat fun j hj => by
    rw [← UInt64.ofNat_add]; exact hp j hj
  rw [ip]
  constructor
  · rintro ⟨y, h1, h2⟩ j hj x hx z hz
    have e1 := (h1 j hj).symm.trans hx
    have e2 := (hp j hj).symm.trans hz
    cases e1; cases e2
    simp only [dg4, Dg.mk.injEq] at h2
    obtain ⟨a0, a1, a2, a3⟩ := h2
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> apply UInt64.toBitVec_inj.1 <;> assumption
  · intro h
    refine ⟨o, fun j hj => ho j hj, ?_⟩
    have e : ∀ j, j < 4 → o j = p j := fun j hj => h j hj _ (ho j hj) _ (hp j hj)
    simp only [dg4, e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide)]

theorem named_ok (W : Whole g D l) (B : Began g0 g c A L D l) {o : Trail} (H : Holds ε U o.at_.sym g') (e0 : ε.g0 = g) (eb : ε.base = baseOf A D l) {j : Nat} (hj : j < c) {t : UInt64} (h : named (j + 1) t o = true) :
    (Acc.mk g (A j)).own (progOf g D l) ∧ (Acc.mk g (A j)).w 0 = some t := by
  have few := B.walked.few
  simp only [named, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  have bj : ∀ p, ε.at_ (j + 1) p = .ofNat (A j + p) := fun p => by unfold Env.at_; rw [eb, base_acct (by omega)]
  have bp : ∀ p, ε.at_ rProg p = .ofNat (D + l + p) := fun p => by unfold Env.at_; rw [eb]; rfl
  refine ⟨(own_iff W B hj).2 fun k hk x hx y hy => ?_, ?_⟩
  · have f := H.fact (h.1 k hk)
    simp only [Fact.holds, evalJcc64, beq_iff_eq, V.val, e0, bj, bp] at f
    rw [show g.load .b8 (.ofNat (A j + (aOwner + 8 * k))) = some x from hx, show g.load .b8 (.ofNat (D + l + 8 * k)) = some y from hy] at f
    exact f
  · have f := H.fact h.2
    simp only [Fact.holds, evalJcc64, beq_iff_eq, V.val, e0, bj] at f
    obtain ⟨x, hx⟩ := W.there B hj (o := aData + 0) (by decide)
    rw [show g.load .b8 (.ofNat (A j + (aData + 0))) = some x from hx] at f
    exact hx.trans (congrArg some f)

theorem gone_ok (W : Whole g D l) (B : Began g0 g c A L D l) {o : Trail} (H : Holds ε U o.at_.sym g') (e0 : ε.g0 = g) (eb : ε.base = baseOf A D l) {j : Nat} (hj : j < c) (hU : j + 1 ∈ U) (h : gone_ (j + 1) o = true) :
    (Acc.mk g' (A j)).nobodys := fun k hk => by
  have few := B.walked.few
  have bj : ∀ p, ε.at_ (j + 1) p = .ofNat (A j + p) := fun p => by unfold Env.at_; rw [eb, base_acct (by omega)]
  have big : aOwner + 32 ≤ aData + growth := by decide
  have rm : room (j + 1) = aData + growth := by unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  obtain ⟨x, hx⟩ := W.there B hj (o := aOwner + 8 * k) (by omega)
  have := H.field (w := .b8) (o := aOwner + 8 * k) hU (by rw [rm]; simp only [size]; omega) (of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.2 hk))) (y := x) (by rw [e0, bj]; exact hx)
  rw [bj] at this; exact this

end
#assert_std_axioms like_of tame_like accounts_after own_iff named_ok gone_ok
end SolanaLift.Vault
