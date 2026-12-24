-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Posted

/-!
# An account that no batch took comes home

The deposit that an account left by goes back when the vault is frozen, as any entry does: `back_port` reads the model's `reclaim` off the last state of a run, whatever else the handler did, and
`crossing_reclaim_acts` is that of the account's.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Life Crossing

set_option autoImplicit false

/-- The vault, region `r`, gave back what the record in region `q` says: it is frozen, the record is this program's, and no batch took the entry. -/
def backSays (r q : Nat) (o : Trail) : Bool :=
  let l (p : Nat) (v : V) : Bool := Sym.look .b8 r p o.at_.sym.cells = some v
  let a := was q dAmount
  keeps o.at_.sym r (fields.erase vReclaimed) && l (aData + vReclaimed) (.bin .add (was r vReclaimed) a) && l aLamports (.bin .sub (lam r) a) &&
  Sym.look .b1 r (aData + vFrozen) o.at_.sym.cells = some (.old .b1 r (aData + vFrozen)) && Sym.look .b8 0 (tagAt - heap) o.at_.sym.cells = some (.old .b8 0 (tagAt - heap)) &&
  [⟨.eq, .old .b1 r (aData + vFrozen), .lit 1, true⟩, ⟨.le, a, .bin .sub most (was r vReclaimed), true⟩, ⟨.le, a, lam r, true⟩].all (fun f : Fact => [f] ∈ o.at_.sym.facts) &&
  (decide (([⟨.le, was r vInbox, was q dIndex, true⟩] : List Fact) ∈ o.at_.sym.facts) || o.at_.sym.facts.any fun f => match f with
    | [⟨.eq, x, m, true⟩] => x = was q dIndex && [⟨.ge, m, was r vInbox, true⟩] ∈ o.at_.sym.facts
    | _ => false) &&
  (List.range 4).all fun j => [⟨.eq, .old .b8 q (aOwner + 8 * j), .old .b8 rProg (8 * j), true⟩] ∈ o.at_.sym.facts

section
variable {M : Type} {H : Comp} {Q : Asked} {N : Native M} {vault : Dg} {S : Runtime} {ε : Env} {U : List Nat} {g g' : GuestMem}

theorem back_port {o : Trail} (K : Holds ε U o.at_.sym g') (e0 : ε.g0 = g) (h0 : 0 ∈ U) {r q a b I : Nat} (hr : r ∈ U) (r1 : 1 ≤ r ∧ r ≤ 32) (hb : ε.base r = a) (hq : ε.base q = b) (hI : ε.base rProg = I)
    (says : backSays r q o = true) {P : Port} {rent now : Nat} (hV : Held P rent g a) (kp : Kept' P.v)
    (hrec : (∀ j, j < 4 → ∀ x, wd g (b + (aOwner + 8 * j)) = some x → ∀ y, wd g (I + 8 * j) = some y → x = y) → ∀ i, dw g b dIndex = some i → IsEntry P g b i.toNat) (there : ∃ i, dw g b dIndex = some i) :
    ∃ i to m, Acts H Q N vault now P [(to, m)] ⟨{ P.v with reclaimed := i :: P.v.reclaimed, lamports := P.v.lamports - m }, P.sent, P.window, P.gap⟩ ∧
      Held ⟨{ P.v with reclaimed := i :: P.v.reclaimed, lamports := P.v.lamports - m }, P.sent, P.window, P.gap⟩ rent g' a ∧ TagSame g g' ∧ ∃ x, dw g b dIndex = some x ∧ x.toNat = i := by
  simp only [backSays, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true, List.all_eq_true, List.mem_range, List.any_eq_true, Bool.or_eq_true] at says
  obtain ⟨⟨⟨⟨⟨⟨⟨kf, lr⟩, ll⟩, lf⟩, lt⟩, f1, f3, f4⟩, f2⟩, fk⟩ := says
  have rr : room r = 10328 := by unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  have old : ∀ {w : MemWidth} {r o a : Nat} {x : UInt64}, ε.base r = a → g.load w (.ofNat (a + o)) = some x → (V.old w r o).val ε = x := fun hb e => by
    show (ε.g0.load _ (.ofNat (ε.base _ + _))).getD 0 = _; rw [hb, e0, e]; rfl
  have after : ∀ {w : MemWidth} {o' : Nat} {v : V} {y : UInt64}, o' + size w ≤ 10328 → Sym.look w r o' o.at_.sym.cells = some v → g.load w (.ofNat (a + o')) = some y → g'.load w (.ofNat (a + o')) = some (v.val ε) := fun ho hl e => by
    have := K.field hr (by rw [rr]; exact ho) hl (y := _) (by rw [e0]; show g.load _ (.ofNat (ε.base _ + _)) = _; rw [hb]; exact e)
    rwa [show ε.at_ _ _ = .ofNat (_ + _) from congrArg (fun a => UInt64.ofNat (a + _)) hb] at this
  obtain ⟨i, hi⟩ := there
  have E := hrec (fun j hj x hx y hy => by
    have := K.fact (fk j hj)
    simp only [Fact.holds, evalJcc64, beq_iff_eq] at this
    rwa [old hq hx, show (V.old .b8 rProg (8 * j)).val ε = y from old hI hy] at this) i hi
  obtain ⟨xb, m, is, -, ya, ha, na⟩ := E.is
  have vi : (was q dIndex).val ε = i := old hq hi
  have va : (was q dAmount).val ε = ya := old hq ha
  obtain ⟨ib, i1, i2⟩ := hV.inbox
  obtain ⟨rc, r1', r2⟩ := hV.reclaimed
  obtain ⟨lv, v1, v2⟩ := hV.lamports
  have g1 := K.fact f1; have g3 := K.fact f3
  have vl : (was r vInbox).val ε = ib := old hb i1
  have vr : (was r vReclaimed).val ε = rc := old hb r1'
  have big : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have := rc.toNat_lt; have := ya.toNat_lt
  have lo : P.v.inbox ≤ i.toNat := by
    rcases f2 with hf | ⟨f, hf, k⟩
    · have a2 := K.fact hf
      simp only [Fact.holds, evalJcc64, decide_eq_true_eq] at a2
      rw [vi, vl, UInt64.le_iff_toNat_le] at a2; omega
    split at k
    · rename_i x mk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at k
      obtain ⟨rfl, hg⟩ := k
      have a1 := K.fact hf; have a2 := K.fact hg
      simp only [Fact.holds, evalJcc64, beq_iff_eq, decide_eq_true_eq] at a1 a2
      rw [← a1, vi, vl] at a2
      have a2 : ib ≤ i := a2
      rw [UInt64.le_iff_toNat_le] at a2; omega
    · cases k
  simp only [Fact.holds, evalJcc64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at g3
  rw [va, show (V.bin .sub most (was r vReclaimed)).val ε = 0xffffffffffffffff - rc by show _ - V.val ε _ = _; rw [vr]; rfl, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big] at g3
  have froz : P.v.frozen = true := by
    have z := hV.frozen
    simp only [Fact.holds, evalJcc64, beq_iff_eq] at g1
    rw [old hb z] at g1
    cases y : P.v.frozen with
    | true => rfl
    | false => rw [y] at g1; exact absurd (show (0 : UInt64) = 1 from g1) (by decide)
  have ric := rich kp is lo E.fresh
  have gb := (gave_back is lo E.fresh).1
  refine ⟨i.toNat, dg4 xb, m, .rest P _ _ (.reclaim P.v i.toNat _ m froz lo is E.fresh ric) rfl rfl rfl, ?_, fun t h => tag_kept K h0 lt (by rw [e0]; exact h), i, hi, rfl⟩
  have kw : ∀ o ∈ fields.erase vReclaimed, ∀ x, dw g a o = some x → dw g' a o = some x := fun o ho x e => by
    have := kept_word K hr kf ho (x := x) (by rw [hb, e0]; exact e)
    rwa [hb] at this
  have go : ∀ {o : Nat}, o ∈ fields.erase vReclaimed → ∀ {p : UInt64 → Prop}, (∃ x, dw g a o = some x ∧ p x) → ∃ x, dw g' a o = some x ∧ p x := fun ho _ ⟨x, e, q⟩ => ⟨x, kw _ ho x e, q⟩
  refine ⟨?_, go (by decide) hV.made, go (by decide) hV.sum, go (by decide) hV.inbox, go (by decide) hV.taken, go (by decide) hV.exited, ⟨_, after (by decide) lr r1', ?_⟩,
    go (by decide) hV.escaped, go (by decide) hV.settled, go (by decide) hV.lease, go (by decide) hV.wind, go (by decide) hV.window, go (by decide) hV.gap, go (by decide) hV.next, ?_, ⟨_, after (by decide) ll v1, ?_⟩⟩
  · have z := hV.frozen
    exact (after (by decide) lf z).trans (congrArg some (old hb z))
  · show ((was r vReclaimed).val ε + (was q dAmount).val ε).toNat = _
    rw [vr, va, UInt64.toNat_add]
    show _ = gaveBack { P.v with reclaimed := i.toNat :: P.v.reclaimed }
    rw [gb]; omega
  · obtain ⟨x, hx, e⟩ := hV.root
    have : ∀ i, i < 4 → vState + 8 * i ∈ fields.erase vReclaimed := by decide
    exact ⟨x, fun i hi => kw _ (this i hi) _ (hx i hi), e⟩
  · show ((lam r).val ε - (was q dAmount).val ε).toNat = rent + (P.v.lamports - m)
    rw [show (lam r).val ε = lv from old hb v1, va, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega
end

theorem crossing_reclaim_runs : sweepsOf [0, 1, 2, 3, 4] (fun _ => []) Crossing.reclaim 4000 (fun who o => backSays (who 0 + 1) (who 1 + 1) o) = true := by decide +kernel

section
variable {M : Type} {H : Comp} {Q : Asked} {N : Native M} {vault : Dg} {S : Runtime} {g0 g g' : GuestMem} {c D l n d : Nat} {A L : Nat → Nat}

/-- **An account that no batch took is given back as the model says**, whatever accounts are given. `hrec`: a record of this program is the port's, as `reclaim_acts` has it. -/
theorem crossing_reclaim_acts (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (r : Crossing.reclaim.eval S statements (n + 1) d g = .ok g') (c5 : c = 5) {P : Port} {rent now : Nat} (hV : Held P rent g (A 0))
    (kp : Kept' P.v) (hrec : (∀ j, j < 4 → ∀ x, wd g (A 1 + (aOwner + 8 * j)) = some x → ∀ y, wd g (D + l + 8 * j) = some y → x = y) → ∀ i, dw g (A 1) dIndex = some i → IsEntry P g (A 1) i.toNat)
    (there : ∃ i, dw g (A 1) dIndex = some i) :
    ∃ i to m, Acts H Q N vault now P [(to, m)] ⟨{ P.v with reclaimed := i :: P.v.reclaimed, lamports := P.v.lamports - m }, P.sent, P.window, P.gap⟩ ∧
      Held ⟨{ P.v with reclaimed := i :: P.v.reclaimed, lamports := P.v.lamports - m }, P.sent, P.window, P.gap⟩ rent g' (A 0) ∧ TagSame g g' ∧ ∃ x, dw g (A 1) dIndex = some x ∧ x.toNat = i := by
  subst c5
  obtain ⟨who, o, ε, q, says, eb, -, e0, K, -, -⟩ := sweepsOf_ok T Y B (K := [0, 1, 2, 3, 4]) (by decide) (by decide) crossing_reclaim_runs r
  have lt : ∀ i ∈ [0, 1, 2, 3, 4], i < 5 := by decide
  obtain ⟨f1, f2, f3⟩ := q.first 0 (by decide)
  obtain ⟨h1, h2, h3⟩ := q.first 1 (by decide)
  have := lt _ f1; have := lt _ h1
  rw [f3] at hV ⊢; rw [h3] at hrec there ⊢
  exact back_port K e0 (mem_regionsOf.2 (.inl rfl)) (mem_regionsOf.2 (.inr (.inr (.inr ⟨who 0, f1, f2, rfl⟩)))) (by omega) (by rw [eb]; exact base_acct (by omega)) (by rw [eb]; exact base_acct (by omega))
    (by rw [eb]; rfl) says hV kp hrec there
end

#assert_std_axioms back_port crossing_reclaim_runs crossing_reclaim_acts
end SolanaLift.Vault
