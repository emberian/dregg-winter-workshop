-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredLaunchpadLeg
import PanZk.Zkvm.SolanaSquaredBook.Rules

/-!
# Custody checks in a successful launchpad activation

The statement reads the transaction witness straight from the heap. It covers
the opcode, the creator's signing account and both asset sums, including the
unreleased grant. The sums are natural numbers. It does not assume a price,
a hash interpretation, a well-formed witness, or a balance equation.
-/
namespace PanZk.Zkvm.SolanaSquared.LaunchpadLeg
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState PanZk.Zkvm.SolanaSquared.Book
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

def inventory (v p : Dg) : Nat × Nat :=
  (v.a.toNat + p.a.toNat, v.b.toNat + v.c.toNat + p.b.toNat)

def tapeAt (mem : Heap) (i : Nat) := recAt mem (BitVec.ofNat 64 (2*i))

def Custody (mem : Heap) : Prop :=
  let op := (tapeAt mem 3).c
  op.toNat < 6 ∧
  (op = 3#64 → tapeAt mem 14 = tapeAt mem 7) ∧
  (op = 2#64 ∨ op = 3#64 →
    inventory (tapeAt mem 9) (tapeAt mem 15) = inventory (tapeAt mem 10) (tapeAt mem 16))

variable {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

theorem block_bwp (i : Nat) :
    SemBWP mem sponge C V g true n es (block i)
      (fun o m _ => n ≤ m ∧ o.Lt m ∧ o.v V = tapeAt mem i) := by
  unfold block
  bstep addr ha
  refine (readD_bwp (by wlt)).weaken ?_
  intro _ _ _ _ ⟨_, h, hr⟩
  exact ⟨by omega, h, by rw [hr rfl, ha]; rfl⟩

theorem totals_bwp {v p : DW} (hv : v.Lt n) (hp : p.Lt n) :
    SemBWP mem sponge C V g true n es (totalsM v p)
      (fun o m _ => n ≤ m ∧ o.Lt m ∧
        ((o.v V).a.toNat, (o.v V).b.toNat) = inventory (v.v V) (p.v V)) := by
  obtain ⟨_,_,_,_⟩ := hv
  obtain ⟨_,_,_,_⟩ := hp
  unfold totalsM
  refine (amountM_bwp (by wlt)).step ?_
  intro _ _ _ _ ⟨_,h1⟩
  refine (amountM_bwp (by wlt)).step ?_
  intro _ _ _ _ ⟨_,h2⟩
  refine (amountM_bwp (by wlt)).step ?_
  intro _ _ _ _ ⟨_,h3⟩
  refine (amountM_bwp (by wlt)).step ?_
  intro _ _ _ _ ⟨_,h4⟩
  refine (amountM_bwp (by wlt)).step ?_
  intro _ _ _ _ ⟨_,h5⟩
  bstep cash hc
  bstep amount ha
  bstep goods hg
  refine .pure fun _ _ _ => ⟨by omega, by dlt, ?_⟩
  have h1 := h1 rfl
  have h2 := h2 rfl
  have h3 := h3 rfl
  have h4 := h4 rfl
  have h5 := h5 rfl
  unfold lim at h1 h2 h3 h4 h5
  simp only [inventory, DW.v, hc, hg, ha, BitVec.toNat_add]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

def contracts : BookContracts book := fun _ mem _ _ _ _ => Custody mem

theorem entry_custody (sponge : SpongeRel) :
    RegionSatisfiesContract book sponge contracts
      (SemM.regionC 0 "ssq_launchpad" 1 8 entryM) := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es e0 e1 hvc
  unfold entryM
  refine (block_bwp 3).step ?_
  intro place _ _ _ ⟨_,hp,hplace⟩
  bfrag block_bwp 7 with creator hc
  bfrag block_bwp 14 with signer hs
  have hopBound := hp.c
  bstep five hf
  bstep ok hop
  bstep three ht
  bstep release hr
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with chosen hm
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,hauth⟩
  bfrag block_bwp 9 with old ho
  bfrag block_bwp 10 with fresh hn
  bfrag block_bwp 15 with a ha
  bfrag block_bwp 16 with b hb
  bfrag totals_bwp (by dlt) (by dlt) with pre hpre
  bfrag totals_bwp (by dlt) (by dlt) with post hpost
  bstep two hw
  bstep row hrow
  bstep change hch
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with sums he
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,hsums⟩
  refine ⟨fun _ _ _ _ _ _ => ?_⟩
  change Custody mem
  have hpc := congrArg Dg.c hplace
  change V place.c.id = _ at hpc
  rw [hpc,hf] at hop
  rw [hpc,ht] at hr
  rw [hpc,hw] at hrow
  refine ⟨hop, fun h => ?_, fun h => ?_⟩
  · have e := hauth rfl
    rw [hm,hr,h] at e
    rw [← hs, ← hc]
    exact e
  · have e := hsums rfl
    rw [he,hch,hrow,hr] at e
    have eq : pre.v V = post.v V := by
      rcases h with h|h <;> rw [h] at e <;> exact e
    rw [← ho, ← ha, ← hn, ← hb, ← hpre, ← hpost, eq]

/-- Applies to every successful activation of the emitted single-region book. -/
theorem launchpad_sound {rec : SRec} (run : BookSem book mem sponge rec)
    (ok : rec.status = 0#64) : Custody mem := by
  have one : ∀ src ∈ book.srcs, src = SemM.regionC 0 "ssq_launchpad" 1 8 entryM :=
    fun _ h => List.mem_singleton.mp h
  have ids : ∀ src ∈ book.srcs, src.regionId < 2^64 := by
    intro src h
    rw [one src h, (semRegionC_no_slots 0 "ssq_launchpad" 1 8 entryM).1]
    decide
  exact prove_sembook_all_records book ids sponge contracts
    (by intro src h; rw [one src h]; exact entry_custody sponge) mem rec run ok

#assert_std_axioms block_bwp totals_bwp entry_custody launchpad_sound
end PanZk.Zkvm.SolanaSquared.LaunchpadLeg
