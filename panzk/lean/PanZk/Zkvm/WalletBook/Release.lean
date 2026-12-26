-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.SpongeD
import PanZk.Zkvm.WalletBook.ReleaseContract
import PanZk.Zkvm.WalletBook.ClimbContract
import PanZk.Zkvm.WalletBook.HashLeaf

/-!
# Opening a guardian's schedule (region 20)

The first sponge call hashes eight words of seed. The next binds this digest
and the key hash to the guardian and the lane. The path check starts from that
second digest and must end at the root carried by the caller.
-/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book (Dg DW Word w64 dwAt readD_bwp)
open PanZk.Bushel.PqSmartWallet (GuardianRec Release le)
open PanZk.Bushel.GuardedWallet (GuardianFits releaseOk keccakNum keccakNum_lt leafBytes eventOf)
open PanZk.Bushel.PqQuorumWallet (dgN pq)

set_option autoImplicit false

private def spongeDigest (mem : Heap) (o : Word) : Dg :=
  ⟨wd mem o 0, wd mem o 1, wd mem o 2, wd mem o 3⟩

/-- Rebuild the seed and the untruncated key hash from the words checked in
the two sponge calls. The climb supplies the bounded siblings for the release. -/
private theorem release_from_calls
    (mem : Heap) (g : GuardianRec) (lane i : Word) (seed : List Word) (key : Dg)
    (o₁ o₂ path ret₁ ret₂ ret₃ : Word) :
    GuardianFits g → i.toNat < (w64 g.count).toNat → seed.length = 8 →
    spongeC mem 0#64 1#64 (seedWords seed ++ [0#64, 0#64, o₁]) ret₁ →
    spongeC mem 0#64 1#64
      (leafWords ⟨w64 g.member, w64 g.chainId, w64 g.epoch, w64 g.count⟩ lane
        (spongeDigest mem o₁) key ++ [0#64, 0#64, o₂]) ret₂ →
    climbC mem path (w64 g.count)
      (i :: ((spongeDigest mem o₂).words ++ (dgN g.root).words)) ret₃ →
    ∃ r : Release, releaseOk pq.H g lane.toNat r = true := by
  intro fit hi len hs ht hc
  let bs := seed.flatMap fun w => le 8 w.toNat
  have eh : spongeDigest mem o₁ = dgN (keccakNum bs) := seed_hash len hs
  rw [eh, ← dgN_dgNat key] at ht
  let tag := leafBytes g.member (eventOf g lane.toNat) (keccakNum bs) (dgNat key)
  have et : spongeDigest mem o₂ = dgN (keccakNum tag) := leaf_hash fit ht
  obtain ⟨path, bounded, climbed⟩ := hc (keccakNum tag) g.root (keccakNum_lt tag)
    fit.2.2.2.2 et rfl
  have width : (w64 g.count).toNat = g.count :=
    Nat.mod_eq_of_lt (Nat.lt_trans fit.2.2.2.1 (by decide : 256 ^ 4 < 2 ^ 64))
  rw [width] at hi climbed
  refine ⟨⟨g.member, bs, dgNat key, i.toNat, path⟩, ?_⟩
  rw [releaseOk, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  exact ⟨⟨rfl, ⟨Nat.zero_lt_succ _, fit.2.1, fit.2.2.1, lane.isLt, Nat.zero_lt_succ _⟩, seed_bytes_length len,
    dgNat_lt key, hi, bounded⟩, climbed⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Region 20 accepts only releases verified by the wallet for this guardian
and the supplied lane, assuming the sponge and climb contracts. -/
theorem release_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (h₁ : K 1 = spongeC) (h₂₀ : K 20 = releaseC) (h₂₁ : K 21 = climbC) :
    RegionSatisfiesContract book sponge K releaseSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₂₀]
  unfold releaseProg
  simp only [dwAt]
  mstep p hp
  mstep lane hlane
  mstep zero h0
  mstep one h1
  mstep stop hstop
  mstep ks hks
  refine (bwp_cellsW (by widx) 4 0 (Nat.le_refl _)).step ?_
  intro seed _ _ _ ⟨_, bs, ls, _⟩
  mstep o₁ ho₁
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hw
    rcases hw with (((((hw | rfl) | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | rfl | rfl | rfl)
    · exact Nat.lt_of_lt_of_le (bs w hw) (by omega)
    all_goals widx)).step ?_
  intro ret₁ _ _ _ ⟨_, _, call₁, _⟩
  refine (readSpongeD_bwp (by widx)).step ?_
  intro h _ _ _ ⟨_, ⟨bha, bhb, bhc, bhd⟩, hh⟩
  rw [digestAt, sem_bind_assoc]
  mstep keyAddr hkeyAddr
  refine (readD_bwp (by widx)).step ?_
  intro key _ _ _ ⟨_, ⟨bka, bkb, bkc, bkd⟩, _⟩
  mstep q hq
  mstep pos hpos
  mstep _lt hlt
  mstep w₀ hw₀
  mstep w₁ hw₁
  mstep m₂ hm₂
  mstep c₂ hc₂
  mstep w₂ hw₂
  mstep w₃ hw₃
  mstep c₄ hc₄
  mstep m₄ hm₄
  mstep w₄ hw₄
  refine (bwp_acrossW 16 (by widx) (by widx)).step ?_
  intro w₅ _ _ _ ⟨_, _, hw₅⟩
  refine (bwp_acrossW 16 (by widx) (by widx)).step ?_
  intro w₆ _ _ _ ⟨_, _, hw₆⟩
  mstep l₇ hl₇
  mstep s₇ hs₇
  mstep w₇ hw₇
  refine (bwp_acrossW 48 (by widx) (by widx)).step ?_
  intro w₈ _ _ _ ⟨_, _, hw₈⟩
  refine (bwp_acrossW 48 (by widx) (by widx)).step ?_
  intro w₉ _ _ _ ⟨_, _, hw₉⟩
  refine (bwp_acrossW 48 (by widx) (by widx)).step ?_
  intro w₁₀ _ _ _ ⟨_, _, hw₁₀⟩
  refine (bwp_acrossW 48 (by widx) (by widx)).step ?_
  intro w₁₁ _ _ _ ⟨_, _, hw₁₁⟩
  refine (bwp_acrossW 48 (by widx) (by widx)).step ?_
  intro w₁₂ _ _ _ ⟨_, _, hw₁₂⟩
  refine (bwp_acrossW 48 (by widx) (by widx)).step ?_
  intro w₁₃ _ _ _ ⟨_, _, hw₁₃⟩
  refine (bwp_acrossW 48 (by widx) (by widx)).step ?_
  intro w₁₄ _ _ _ ⟨_, _, hw₁₄⟩
  mstep k₁₅ hk₁₅
  mstep c₁₅ hc₁₅
  mstep w₁₅ hw₁₅
  mstep o₂ ho₂
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hw
    rcases hw with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl) | ⟨_, rfl⟩) | rfl | rfl | rfl <;> widx)).step ?_
  intro ret₂ _ _ _ ⟨_, _, call₂, _⟩
  refine (readSpongeD_bwp (by widx)).step ?_
  intro leaf _ _ _ ⟨_, ⟨bla, blb, blc, bld⟩, hleaf⟩
  mstep kc hkc
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [DW.wires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | (rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl <;> widx)).step ?_
  intro ret₃ _ _ _ ⟨_, _, call₃, _⟩
  refine .pure fun _ _ _ => ?_
  intro g fit he
  subst cs
  have eg : (dwAt 2).v V =
      ⟨w64 g.member, w64 g.chainId, w64 g.epoch, w64 g.count⟩ :=
    Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have er : (dwAt 6).v V = dgN g.root :=
    Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have ec : V 5 = w64 g.count := congrArg Dg.d eg
  have hseed := call₁ rfl rfl
  have htag := call₂ rfl rfl
  have hpath := call₃ rfl rfl
  rw [hks, show cSponge.toNat = 1 by rfl, h₁, h0, h1] at hseed htag
  rw [hkc, show cClimb.toNat = 21 by rfl, h₂₁] at hpath
  refine release_from_calls mem g a1 (V pos.1.id) (vs V seed) (key.v V) (V o₁.id) (V o₂.id) (V pos.2.id)
    (V ret₁.id) (V ret₂.id) (V ret₃.id) fit ?_ ?_ ?_ ?_ ?_
  · rw [← ec]
    exact hlt
  · rw [vs_length, ls]
  · simpa only [seedWords, vs, List.map_append, List.map_cons, List.map_nil, List.map_replicate,
      h1, h0, hstop] using hseed
  · have ehs : h.v V = spongeDigest mem (V o₁.id) := hh rfl
    rw [← ehs, ← eg, ← e1, ← hlane]
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_replicate, hstop, h0,
      hw₀, hw₁, hw₂, hm₂, hc₂, hw₃, hw₄, hc₄, hm₄, hw₅, hw₆, hw₇, hl₇, hs₇,
      hw₈, hw₉, hw₁₀, hw₁₁, hw₁₂, hw₁₃, hw₁₄, hw₁₅, hk₁₅, hc₁₅] at htag
    exact htag
  · have els : leaf.v V = spongeDigest mem (V o₂.id) := hleaf rfl
    rw [← els, ← er, ← ec]
    exact hpath

#assert_std_axioms release_region

end PanZk.Zkvm.WalletBook
