-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Core.Whole

/-!
# What gets lamports out is accepted

The other direction for the instructions that end a vault or pay from it. Where the accounts are the ones an instruction asks for (`Before`) and the model's own conditions hold, the program
accepts: a freeze when the slots are over (`freeze_accepts`), an entry no batch took and nobody has had back (`reclaim_accepts`), an exit that is not claimed (`claim_accepts`). With
`run_accepts` the run then ends with success if it has the units.
-/

namespace SolanaLift.Vault.Core
open Trjitt.Sbpf SolanaLift.Asm PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {p : Pic}

/-- A list of acts that is to be `ok`, taken apart from the front. -/
macro "goes" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (disch := first | assumption | rfl | omega) only [on_seq, on_four, on_nil, on_need, on_same, on_putW, on_bump, on_set7, on_all, on_put7,
    w_ok, n_ok, plus_ok, minus_ok, imm_ok, x_ok, e7_ok, reg7_ok, entryAt_ok, put1_ne, put1_eq, ex_and_eq, ex_and_eq2, ex_and_eq3, exists_eq_left',
    cmp_lt, cmp_le, cmp_gt, cmp_ge, cmp_ne, Nat.add_zero, Nat.reduceAdd, Nat.reduceMul, List.cons_append, List.nil_append, and_true, $ls,*])

/-- What is left of an act's acceptance: facts of the input, one by one. -/
macro "settle_goal" : tactic =>
  `(tactic| (simp only [Nat.add_zero, Nat.reduceAdd, ← Nat.add_assoc] at *
             first | apply Exists.intro | skip
             repeat' apply And.intro
             all_goals first | assumption | (symm; assumption) | rfl | omega))

/-- An instruction with `a` accounts, the vault first, and `m` words of data at `k`, at the end of the input. -/
structure Before (p : Pic) (k a m : Nat) : Prop where
  data : p.r6 = ia k
  short : k < 2 ^ 26
  after : 2124 ≤ k
  size : k + m + 5 ≤ p.size
  count : p.inp 0 = .ofNat a
  words : p.inp k = .ofNat (8 * m)
  vault : p.inp (dataLen V) = .ofNat (8 * vaultWords)
  mine : ∀ i, i < 4 → p.inp (owner V + i) = p.inp (k + (1 + m + i))

theorem four_all {f g : Nat → UInt64} (h : ∀ i, i < 4 → f i = g i) : f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 ∧ f 3 = g 3 := ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩

/-- **When the slots are over, whoever brings a new node freezes the vault.** -/
theorem freeze_accepts {k : Nat} (B : Before p k 3 1) (far_ : 5994 ≤ k) {P : Port} (hP : Holds P (p.inp (lamports V)) (vw p.inp)) (live : P.v.frozen = false)
    (clock : ClockAt p.inp A1) (cl : p.inp (dataLen A1) = 40) (slot : (p.inp (dat A1)).toNat < 2 ^ 62) (late : P.v.settledAt + P.v.lease + P.v.wind < (p.inp (dat A1)).toNat)
    (nl : p.inp (dataLen (A1 + room 5)) = .ofNat (8 * nodeWords)) (new : p.inp (dat (A1 + room 5)) = 0) (nm : ∀ i, i < 4 → p.inp (owner (A1 + room 5) + i) = p.inp (k + (1 + 1 + i))) :
    ∃ q, freezeF.on callsOn p = .ok q := by
  obtain ⟨h6, hk, ha', sz, c, wl, vl, mi⟩ := B
  obtain ⟨m0, m1, m2, m3⟩ := four_all mi
  obtain ⟨n0, n1, n2, n3⟩ := four_all nm
  obtain ⟨c0, c1, c2, c3⟩ := four_all clock
  have tag := hP.tag
  have fr := hP.frozen
  rw [live] at fr
  have e1 := hP.settled; have e2 := hP.lease; have e3 := hP.wind; have e4 := hP.early; have b := hP.bounds
  unfold vw at tag fr e1 e2 e3 e4 b
  places at tag fr e1 e2 e3 e4 b m0 m1 m2 m3 n0 n1 n2 n3 c0 c1 c2 c3 cl slot late nl new vl
  have over : (p.inp 35 + p.inp 33 + p.inp 34).toNat < (p.inp 3416).toNat := by rw [UInt64.toNat_add, UInt64.toNat_add]; omega
  unfold freezeF shape vaultIs mine sameX isClock
  places
  goes []
  settle_goal

/-- **An entry no batch took, which nobody has had back, goes back.** -/
theorem reclaim_accepts {k : Nat} (B : Before p k 2 2) (far_ : 4697 ≤ k) {P : Port} {clock : Nat} {M : Type} {H : Comp} {Q : Asked} {N : Native M} {name : Dg} (since : Since H Q N name clock P)
    (hP : Holds P (p.inp (lamports V)) (vw p.inp)) (ended : P.v.frozen = true) {i m : Nat} {to : Dg} (hi : i = (p.inp (k + 2)).toNat) (lo : P.v.inbox ≤ i)
    (is : P.v.deposits[i]? = some (to, m)) (due : i ∉ P.v.reclaimed) (rich : m ≤ P.v.lamports) (who : dgF p.inp (key A1) = to) : ∃ q, reclaimF.on callsOn p = .ok q := by
  obtain ⟨h6, hk, ha', sz, c, wl, vl, mi⟩ := B
  obtain ⟨m0, m1, m2, m3⟩ := four_all mi
  have lt := (List.getElem?_eq_some_iff.1 is).1
  obtain ⟨t, ts⟩ : ∃ t, P.sent[i]? = some t := ⟨_, List.getElem?_eq_getElem (by rw [(since_timed since).all]; exact lt)⟩
  have E := hP.waits i to m t lo is ts
  have d := E.due; have am := E.amount; have bk := E.back
  rw [ite_eq_right due] at d
  rw [← who] at bk
  obtain ⟨b0, b1, b2, b3⟩ := dgF_inj.1 bk
  have tag := hP.tag
  have fr := hP.frozen
  rw [ended] at fr
  have e1 := hP.made; have e2 := hP.inbox; have e3 := hP.held
  unfold vw at tag fr e1 e2 e3 d am b0 b1 b2 b3
  have at_ : ∀ j, v (ent i + j) = 76 + 16 * (i % 128) + j := fun j => by unfold ent; places; omega
  simp only [Nat.add_assoc] at b0 b1 b2 b3
  rw [at_] at d am b0 b1 b2 b3
  subst hi
  places at tag fr e1 e2 e3 m0 m1 m2 m3 vl b0 b1 b2 b3
  have lo' : (p.inp 37).toNat ≤ (p.inp (k + 2)).toNat := by omega
  have hi' : (p.inp (k + 2)).toNat < (p.inp 36).toNat := by omega
  have en : (p.inp (76 + 16 * ((p.inp (k + 2)).toNat % 128) + 12)).toNat ≤ (p.inp 15).toNat := by omega
  unfold reclaimF pay shape vaultIs mine sameX
  places
  goes []
  settle_goal

/-- **An exit that is not claimed goes to whom it is for.** -/
theorem claim_accepts {k : Nat} (B : Before p k 3 2) (far_ : 6517 ≤ k) {P : Port} (hP : Holds P (p.inp (lamports V)) (vw p.inp)) {base : Nat}
    (hR : Records P (fun i => p.inp (key V + i)) base (rw1 p.inp)) (rl : p.inp (dataLen A1) = .ofNat (8 * recordWords)) (rm : ∀ i, i < 4 → p.inp (owner A1 + i) = p.inp (k + (1 + 2 + i)))
    {i m : Nat} {to : Dg} (hi : i = (p.inp (k + 2)).toNat) (few : i < (p.inp (dat A1 + 6)).toNat) (is : P.v.exits[base + i]? = some (to, m)) (due : base + i ∉ P.v.claimed)
    (rich : m ≤ P.v.lamports) (who : dgF p.inp (key (A1 + room recordWords)) = to) : ∃ q, claimF.on callsOn p = .ok q := by
  obtain ⟨h6, hk, ha', sz, c, wl, vl, mi⟩ := B
  obtain ⟨m0, m1, m2, m3⟩ := four_all mi
  obtain ⟨n0, n1, n2, n3⟩ := four_all rm
  obtain ⟨ex, du⟩ := hR.exits i few
  rw [is] at ex
  obtain ⟨w1, am⟩ := Prod.mk.inj (Option.some.inj ex)
  rw [ite_eq_right due] at du
  rw [← who] at w1
  obtain ⟨b0, b1, b2, b3⟩ := dgF_inj.1 w1
  have tag := hP.tag; have rt := hR.tag; have most := hR.most
  obtain ⟨v0, v1, v2, v3⟩ := four_all hR.vault
  have e3 := hP.held
  subst hi
  unfold rw1 at rt most v0 v1 v2 v3 b0 b1 b2 b3 du am
  unfold vw at tag e3
  places at tag rt most v0 v1 v2 v3 b0 b1 b2 b3 du am e3 m0 m1 m2 m3 n0 n1 n2 n3 vl rl few
  have most : (p.inp 3422).toNat ≤ 64 := most
  have ad := exit_addr (i := p.inp (k + 2)) (by omega)
  have fix : ∀ j, 3416 + (16 + 8 * (p.inp (k + 2)).toNat + j) = 3432 + 8 * (p.inp (k + 2)).toNat + j := fun j => by omega
  have fix0 : 3416 + (16 + 8 * (p.inp (k + 2)).toNat) = 3432 + 8 * (p.inp (k + 2)).toNat := by omega
  rw [fix] at du am b1 b2 b3
  rw [fix0] at b0
  have en : (p.inp (3432 + 8 * (p.inp (k + 2)).toNat + 4)).toNat ≤ (p.inp 15).toNat := by omega
  have checks : (Act.all claimChecks).on callsOn p = .ok p := by
    unfold claimChecks shape mine sameX sameW
    places
    goes []
    simp only [Nat.add_zero, Nat.reduceAdd, ← Nat.add_assoc] at *
    repeat' apply And.intro
    all_goals first | assumption | (symm; assumption) | rfl | omega
  have pays : ∃ q, (Act.all claimPays).on callsOn p = .ok q := by
    unfold claimPays pay
    places
    goes [ad]
    settle_goal
  obtain ⟨q, pays⟩ := pays
  exact ⟨q, on_append.2 ⟨p, checks, pays⟩⟩

#assert_std_axioms freeze_accepts reclaim_accepts claim_accepts

end SolanaLift.Vault.Core
