-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.ClosedRules

/-! # The lane of an ordered transfer meets its contract -/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Permutation} {sponge : SpongeRel}

theorem lane_word {n l l₁ l₂ : Word} (hn : n.toNat < lim) (hl : l.toNat < lim) (h₁ : l₁ = l - feeW) (h₂ : l₂ = l₁ - n) (h : l₂.toNat < lim) :
    n.toNat + feeW.toNat ≤ l.toNat := by
  subst h₁ h₂
  have hn := lt_lim hn; have hl := lt_lim hl; have h := lt_lim h
  have f : feeW.toNat = 5000 := rfl
  rw [BitVec.toNat_sub, BitVec.toNat_sub, f] at h
  omega

set_option maxHeartbeats 4000000 in
/-- **A lane of a transfer meets its contract.** -/
theorem sent_region (hs : IsComp H Q sponge) (hp : IsPerm P sponge) :
    RegionSatisfiesContract closedStepBook sponge (closedContracts H Q P) sentSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have ha : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have ht : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hh : (V 10, V 11, V 12) = hereAt cs := by rw [hereAt, ← hvc 8 (by decide), ← hvc 9 (by decide), ← hvc 10 (by decide)]
  have hi : DW.v V (dwAt 13) = dgAt cs 11 := Dg.ext (hvc 11 (by decide)) (hvc 12 (by decide)) (hvc 13 (by decide)) (hvc 14 (by decide))
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ sentProg (fun _ _ _ => cs.length = 15 ∧ Rest H Q P (dgAt cs 11) (hereAt cs) (dgAt cs 0) (dgAt cs 4))
  rw [← ha, ← ht, ← hh, ← hi]
  unfold sentProg
  dsimp only
  bstep p hp0
  bstep zero h0
  bstep one h1
  bfrag readD_bwp (by wlt) with src i1
  bstep p₁ i2
  bfrag readD_bwp (by wlt) with dst i3
  bstep p₂ i4
  bfrag readD_bwp (by wlt) with life i5
  rename_i hlife
  have ⟨_, _, _, _⟩ := hlife
  bstep u1 l0
  bstep u2 l1
  bstep u3 l2
  bstep p₃ i6
  bstep x i7
  bstep p₄ i8
  bstep y i9
  bstep p₅ i10
  bstep w i11
  bstep fee h2
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, a1⟩; have a1 := a1 rfl
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, a2⟩; have a2 := a2 rfl
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, a3⟩; have a3 := a3 rfl
  bstep l₁ h3
  bstep l₂ h4
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, a4⟩; have a4 := a4 rfl
  bstep m₂ h5
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, a5⟩; have a5 := a5 rfl
  bstep th h6
  bstep m₀ h7
  bstep u8 h8
  refine SemBWP.step (apartM_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, n1⟩; have n1 := n1 rfl
  refine SemBWP.step (apartM_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, n2⟩; have n2 := n2 rfl
  bstep b0 k0
  bstep b1 k1
  bstep b2 k2
  bstep b3 k3
  refine SemBWP.step (apartM_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, n3⟩; have n3 := n3 rfl
  let s : Sent := ⟨src.v V, dst.v V, life.v V, V x.1.id, V x.2.id, V y.1.id, decide (V y.2.id ≠ 0#64), V w.1.id⟩
  refine SemBWP.step (saltM_bwp hp (by dlt) (by dlt) (by dlt) (by wlt) (by wlt) h0 s.l s.m s.there s.slot) ?_
  intro salt _ _ _ ⟨_, _, hsalt⟩
  change salt.v V = s.salt P at hsalt
  bfrag hashD_bwp hs (by dlt) (by dlt) with s₁ hs1
  bfrag chainM_bwp hs _ (by dlt) (by dall) with tx htx
  bstep e0 j0
  bstep e1 j1
  bstep e2 j2
  bstep e3 j3
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  have ve : DW.v V ⟨e0, e1, e2, e3⟩ = emptyData := by simp only [DW.v, j0, j1, j2, j3]
  bfrag walletM_bwp hs (by dlt) (by dlt) (by dlt) (by wlt) (by wlt) vz ve h1 with a w1
  bfrag walletM_bwp hs (by dlt) (by dlt) (by dlt) (by wlt) (by wlt) vz ve h1 with a' w2
  bfrag walletM_bwp hs (by dlt) (by dlt) (by dlt) (by wlt) (by wlt) vz ve h1 with d w3
  bfrag walletM_bwp hs (by dlt) (by dlt) (by dlt) (by wlt) (by wlt) vz ve h1 with d' w4
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with d₀ w5
  bfrag chainM_bwp hs _ (by dlt) (by dall) with u w6
  bfrag chainM_bwp hs _ (by dlt) (by dall) with v w7
  bstep ten t10
  bstep six t6
  bstep nine t9
  bfrag chainM_bwp hs _ (by dlt) (by dall) with ev w8
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc' w9
  bstep q hq
  refine (nextM_bwp (by wlt) (by dlt) (by dlt) ⟨by wlt, by wlt, by wlt⟩ (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, _, rest⟩
  have rest := rest rfl
  refine ⟨hcs, ?_⟩
  dsimp only at rest
  rw [w9.1] at rest
  -- The words are those of the transfer `s`.
  simp only [List.map_cons, List.map_nil, vz, hs1.1, hsalt] at htx
  have etx : tx.v V = (Order.lamports s).tx H P := htx.1
  have el : V l₂.id = s.l - feeW - s.n := by rw [h4, h3, h2]
  have em : V m₂.id = s.m + s.n := h5
  have there : d₀.v V = leafOf H s.dst (if s.there then some (wallet s.m) else none) := by
    rw [w5, h6, maskOf_getLsbD_zero, w3.1, vz]
    show (if s.there = true then _ else _) = _
    cases s.there <;> rfl
  rw [el] at w2; rw [em] at w4
  simp only [List.map_cons, List.map_nil, vz, w1.1, w2.1] at w6
  simp only [List.map_cons, List.map_nil, vz, there, w4.1] at w7
  have c10 : DW.v V ⟨ten, zero, zero, zero⟩ = posted := by simp only [DW.v, t10, h0, posted]
  have c6 : DW.v V ⟨six, zero, zero, zero⟩ = ⟨6#64, 0#64, 0#64, 0#64⟩ := by simp only [DW.v, t6, h0]
  have c9 : DW.v V ⟨nine, fee, w.1, zero⟩ = evEnd feeW s.slot := by simp only [DW.v, t9, h2, h0, evEnd]; rfl
  simp only [List.map_cons, List.map_nil, vz, etx, c10, c6, c9, w6.1, w7.1] at w8
  have blocks : evBlocks H ((Order.lamports s).tx H P) s.slot feeW s.items = [(Order.lamports s).tx H P, posted, ⟨6#64, 0#64, 0#64, 0#64⟩,
      chain H [leafOf H s.src (some (wallet s.l)), leafOf H s.src (some (wallet (s.l - feeW - s.n)))], ⟨6#64, 0#64, 0#64, 0#64⟩,
      chain H [leafOf H s.dst (if s.there then some (wallet s.m) else none), leafOf H s.dst (some (wallet (s.m + s.n)))], evEnd feeW s.slot] := rfl
  have claim : ev.v V = (Order.lamports s).claim H P := by
    show _ = chain H (evBlocks H ((Order.lamports s).tx H P) s.slot feeW s.items)
    rw [blocks]; exact w8.1
  have q9 := w9.2
  rw [claim] at rest q9
  refine Rest.cons (.order (.lamports s) ?_ ?_ ?_) q9 rest
  · have cover := lane_word a1 a2 (by rw [h3, h2]) h4 a4
    have n₁ := lt_lim a1; have n₃ := lt_lim a3
    refine ⟨cover, a2, a3, ?_, fun t => ?_, n1, by rw [← vz]; exact n2, ?_⟩
    · have := a5; rw [h5, BitVec.toNat_add] at this
      show (V y.1.id).toNat + (V x.1.id).toNat < lim
      rwa [Nat.mod_eq_of_lt (by omega)] at this
    · have t : decide (V y.2.id ≠ 0#64) = false := t
      rw [h7, h6, maskOf_getLsbD_zero, t] at h8
      exact h8.symm.trans h0
    · have : DW.v V ⟨b0, b1, b2, b3⟩ = bridgeKey := by simp only [DW.v, k0, k1, k2, k3]
      rw [← this]; exact n3
  · simp only [Order.here, s, DW.v, l0, l1, l2]
  · refine ⟨by show Q (s.salt P) Dg.zero; rw [← hsalt, ← vz]; exact hs1.2, htx.2, ?_, by
      show ChainIn H Q Dg.zero (evBlocks H ((Order.lamports s).tx H P) s.slot feeW s.items)
      rw [blocks]; exact w8.2⟩
    intro i hi
    simp only [Order.items, Sent.items, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · trivial
    · exact ⟨w6.2, w2.2, fun a e => by obtain rfl := Option.some.inj e; exact w1.2⟩
    · refine ⟨w7.2, w4.2, fun a e => ?_⟩
      split at e
      · obtain rfl := Option.some.inj e; exact w3.2
      · cases e

#assert_std_axioms sent_region

end PanZk.Zkvm.SolanaSquared.Book
