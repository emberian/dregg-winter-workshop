-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.ClimbContract
import PanZk.Zkvm.WalletBook.HashNode
import PanZk.Zkvm.WalletBook.ReleaseContract
import PanZk.Zkvm.WalletBook.Rules
import PanZk.Zkvm.WalletBook.SpongeD

/-!
# Guardian schedule paths

Each active descent in the verifier hashes one ordered pair and carries its hash
into the next call. Its left child must double as its own sibling when the level
has odd width and the path ends at the unpaired node.
-/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book (Dg Word DW dwAt dgAt sameD_bwp muxD_bwp)
open PanZk.Bushel.GuardedWallet (word climb keccakNum keccakNum_lt nodeBytes)
open PanZk.Bushel.PqQuorumWallet (dgN dgN_inj)

set_option autoImplicit false
set_option maxRecDepth 4096

/-- Split before rounding up, so the width calculation works even at the largest word. -/
private theorem halfWidth {w low : Word} (hlow : low.toNat = w.toNat % 2) :
    ((w >>> 1) + low).toNat = (w.toNat + 1) / 2 := by
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hlow]
  have := w.isLt
  omega

private theorem join_eq {h i : Nat} {l r o : Dg} (hh : h < word)
    (hl : l = if i % 2 = 1 then o else dgN h)
    (hr : r = if i % 2 = 1 then dgN h else o) :
    nodeBytes (dgNat l) (dgNat r) = PanZk.Bushel.GuardedWallet.join i h (dgNat o) := by
  rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
  · simp [PanZk.Bushel.GuardedWallet.join, hl, hr, h0, dgNat_dgN hh]
  · simp [PanZk.Bushel.GuardedWallet.join, hl, hr, h1, dgNat_dgN hh]

set_option maxHeartbeats 5000000 in
theorem climb_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (h₁ : K 1 = spongeC) (h₂₁ : K 21 = climbC) :
    RegionSatisfiesContract book sponge K climbSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₂₁]
  unfold climbProg
  mstep p hp
  mstep width hw
  mstep i hi
  mstep zero h0
  mstep one h1
  mstep more hmore
  mstep top htop
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, heq⟩
  mstep kc hkc
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (digestAt_bwp (by widx)).step ?_
  intro o _ _ _ ⟨_, bo, _⟩
  mstep odd ho
  mstep even he
  mstep w₁ hw₁
  mstep end_ hend
  mstep unpaired hu
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, hdup⟩
  refine (muxD_bwp (by widx) (by dlt) (by dlt)).step ?_
  intro l _ _ _ ⟨_, ⟨_, _, _, _⟩, hl⟩
  refine (muxD_bwp (by widx) (by dlt) (by dlt)).step ?_
  intro r _ _ _ ⟨_, ⟨_, _, _, _⟩, hr⟩
  mstep t₀ ht₀
  mstep t₁ ht₁
  mstep a₁ ha₁
  mstep m₁ hm₁
  refine (bwp_acrossW 32 (by widx) (by widx)).step ?_
  intro m₂ _ _ _ ⟨_, _, hm₂⟩
  refine (bwp_acrossW 32 (by widx) (by widx)).step ?_
  intro m₃ _ _ _ ⟨_, _, hm₃⟩
  refine (bwp_acrossW 32 (by widx) (by widx)).step ?_
  intro m₄ _ _ _ ⟨_, _, hm₄⟩
  refine (bwp_acrossW 32 (by widx) (by widx)).step ?_
  intro m₅ _ _ _ ⟨_, _, hm₅⟩
  refine (bwp_acrossW 32 (by widx) (by widx)).step ?_
  intro m₆ _ _ _ ⟨_, _, hm₆⟩
  refine (bwp_acrossW 32 (by widx) (by widx)).step ?_
  intro m₇ _ _ _ ⟨_, _, hm₇⟩
  refine (bwp_acrossW 32 (by widx) (by widx)).step ?_
  intro m₈ _ _ _ ⟨_, _, hm₈⟩
  mstep b₉ hb₉
  mstep c₉ hc₉
  mstep m₉ hm₉
  mstep stop hstop
  mstep ks hks
  mstep out hout
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hw
    rcases hw with ((((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | rfl | rfl | rfl <;> widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallS, _⟩
  refine (readSpongeD_bwp (by widx)).step ?_
  intro up _ _ _ ⟨_, ⟨_, _, _, _⟩, hup⟩
  mstep p' hp'
  mstep half hhalf
  refine (bwp_lowW (k := 1) (by decide) (by widx)).step ?_
  intro low _ _ _ ⟨_, _, hlow⟩
  mstep width' hw'
  mstep i' hi'
  refine (bwp_callNextW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [DW.wires, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | (rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl <;> wlt)).weaken ?_
  intro _ _ _ _ ⟨_, _, hcallC, _⟩
  refine (SemBWP.of_semWP (wp_muxW (by widx) (by widx) (by widx))).weaken ?_
  intro _ _ _ _ _ h root hh hb hcurr hroot
  have eh : DW.v V (dwAt 3) = dgAt cs 1 :=
    Dg.ext (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide)) (hvc 4 (by decide))
  have er : DW.v V (dwAt 7) = dgAt cs 5 :=
    Dg.ext (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide)) (hvc 8 (by decide))
  rw [hcurr] at eh
  rw [hroot] at er
  have ew := hw.trans e1
  have ei := hi.trans (hvc 0 (by decide))
  rw [h1, ew, show (1#64).toNat = 1 by rfl] at hmore
  by_cases last : a1.toNat ≤ 1
  · have ht : (V top.id).getLsbD 0 = true := by
      rw [htop, hmore, maskOf_not_eq, maskOf_getLsbD_zero, decide_eq_false (Nat.not_lt.2 last)]
      rfl
    have hsame := dgN_inj hh hb (eh.symm.trans ((heq (by simp [ht])).trans er))
    exact ⟨[], fun _ he => absurd he List.not_mem_nil, by simp [climb, last, hsame]⟩
  have many : 1 < a1.toNat := Nat.lt_of_not_le last
  have active : (true && (V more.id).getLsbD 0) = true := by
    rw [hmore, maskOf_getLsbD_zero, decide_eq_true many]; rfl
  have parity : (V odd.id).getLsbD 0 = decide ((V i.id).toNat % 2 = 1) := by
    rw [ho, maskOf_getLsbD_zero, ← BitVec.testBit_toNat, Nat.testBit_zero]
  have paired : (V i.id).toNat % 2 = 0 → a1.toNat ≤ (V i.id).toNat + 1 → dgNat (o.v V) = h := by
    intro evenIndex finalIndex
    have hwsub : (V w₁.id).toNat ≤ (V i.id).toNat := by
      rw [hw₁, h1, ew, BitVec.toNat_sub]
      have := a1.isLt
      simp only [BitVec.toNat_ofNat]
      omega
    have hd := hdup (by
      rw [active, hu, BitVec.getLsbD_and, he, BitVec.getLsbD_not, parity, hend, maskOf_getLsbD_zero,
        decide_eq_true hwsub, evenIndex]
      rfl)
    rw [hd, eh, dgNat_dgN hh]
  simp only [parity, decide_eq_true_eq, eh] at hl hr
  have hj := join_eq hh hl hr
  have hs := hcallS active rfl
  rw [hks, show cSponge.toNat = 1 by rfl, h₁, h0, h1] at hs
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_replicate,
    ht₀, hm₁, ha₁, ht₁, hm₂, hm₃, hm₄, hm₅, hm₆, hm₇, hm₈, hm₉, hb₉, hc₉, hstop, h0] at hs
  have node := spongeC_node (o := V out.id) (l.v V) (r.v V) hs
  rw [hj] at node
  have hc := hcallC active rfl
  rw [hkc, show cClimb.toNat = 21 by rfl, h₂₁] at hc
  have hnext := hc _ root (keccakNum_lt _) hb ((hup active).trans node.symm) er
  obtain ⟨os, hos, climb'⟩ := hnext
  change climb keccakNum os (V i'.id).toNat (V width'.id).toNat _ = some root at climb'
  rw [hi', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hw', hhalf, show (1 : UInt8).toNat = 1 by rfl, halfWidth hlow, ew] at climb'
  rw [← ei]
  refine ⟨dgNat (o.v V) :: os, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact dgNat_lt _
    · exact hos _ hx
  · rw [climb, if_neg ?_]
    · exact climb'
    · exact fun hn => hn.elim last fun ⟨ev, fin, ne⟩ => ne (paired ev fin)

#assert_std_axioms climb_region

end PanZk.Zkvm.WalletBook
