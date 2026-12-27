-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryQuorumCert1024.Regions
import PanZk.Zkvm.MlDsaBook.Sponge
import Dsig.Tooth

/-!
# Rules of the certificate's pieces, and the contract of its range region

* `bwp_fold56W`: `fold56W` makes `fold56N x = x mod 2^56 + (x / 2^56) (2^35 - 2^30 - 1)` of a word `x`;
  `fold56N_mod`: that is `x` modulo `q`; `fold56N_lt`: it is below `2^56 + 2^43`.
* `bwp_zeroModW`: when `zeroModW`'s mask is set, the word is `0` or `q`.
* `bwp_belowL`, `rangeC`, `range_region`: region `23` satisfies its contract, every one of the
  `8 · arg1` words from `arg0` on is below the carried bound.

`rangeC_zero` and `rangeC_canonical` are the two uses the certificate makes of region `23`: with the
bound `1` the words are `0` (the sixteen blocks the sponge squeezes over), and with the bound `q` they
are canonical (`b̂`).
-/

namespace PanZk.Zkvm.QuorumCertBook

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.SolanaSquared.Book (Word w64)
open PanZk.Zkvm.MlDsaBook (vs wd wd_shift cellsW loopW bwp_cellsW bwp_loopW below_nil lanes_left
  low_bits shl_nat)

set_option autoImplicit false

/-! ## Reduction -/

/-- What `fold56W` makes of a number. -/
def fold56N (x : Nat) : Nat := x % 72057594037927936 + x / 72057594037927936 * 33285996543

theorem fold56N_mod (x : Nat) : fold56N x % 72057560751931393 = x % 72057560751931393 := by
  unfold fold56N; omega

/-- A word comes below `2^56 + 2^43`, which is below `2 q`. -/
theorem fold56N_lt {x : Nat} (h : x < 18446744073709551616) : fold56N x < 72066390130950144 := by
  unfold fold56N; omega

/-- What is below `2 q` and `0` modulo `q` is `0` or `q`. -/
theorem zero_or_q {r : Nat} (h : r < 144115121503862786) (h0 : r % 72057560751931393 = 0) :
    r = 0 ∨ r = 72057560751931393 := by omega

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask}
  {gVal : Bool} {n : Nat} {es : ESt}

theorem bwp_fold56W {x : W .u64} (hx : x.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (fold56W x) (fun o n' _ => n < n' ∧ o.id < n' ∧
      (V o.id).toNat = fold56N (V x.id).toNat) := by
  unfold fold56W
  refine (SemBWP.of_semWP (wp_shrW hx)).step ?_
  intro hi n₁ _ _ ⟨l₁, hi₁, _, hhi⟩
  refine (SemBWP.of_semWP (wp_shlW hi₁)).step ?_
  intro up n₂ _ _ ⟨l₂, up₁, _, hup⟩
  refine (SemBWP.of_semWP (wp_xorW (by omega) up₁)).step ?_
  intro lo n₃ _ _ ⟨l₃, lo₁, _, hlo⟩
  refine (SemBWP.of_semWP (wp_shlW (by omega))).step ?_
  intro a n₄ _ _ ⟨l₄, a₁, _, ha⟩
  refine (SemBWP.of_semWP (wp_shlW (by omega))).step ?_
  intro b n₅ _ _ ⟨l₅, b₁, _, hb⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro s n₆ _ _ ⟨l₆, s₁, _, hs⟩
  refine (SemBWP.of_semWP (wp_subW s₁ (by omega))).step ?_
  intro t n₇ _ _ ⟨l₇, t₁, _, ht⟩
  refine (SemBWP.of_semWP (wp_subW t₁ (by omega))).weaken ?_
  intro o n₈ _ _ ⟨l₈, o₁, _, ho⟩
  refine ⟨by omega, o₁, ?_⟩
  have lx := (V x.id).isLt
  have ehi : (V hi.id).toNat = (V x.id).toNat / 72057594037927936 := by
    rw [hhi, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have elo : (V lo.id).toNat = (V x.id).toNat % 72057594037927936 := by
    rw [hlo, hup, hhi]; exact low_bits (V x.id) 56
  have ea : (V a.id).toNat = (V x.id).toNat / 72057594037927936 * 34359738368 := by
    rw [ha]
    refine (shl_nat (V hi.id) 35 18446744073709551616 ?_ (Nat.le_refl _)).trans (by rw [ehi])
    rw [ehi]; show (V x.id).toNat / 72057594037927936 * 34359738368 < _; omega
  have eb : (V b.id).toNat = (V x.id).toNat / 72057594037927936 * 1073741824 := by
    rw [hb]
    refine (shl_nat (V hi.id) 30 18446744073709551616 ?_ (Nat.le_refl _)).trans (by rw [ehi])
    rw [ehi]; show (V x.id).toNat / 72057594037927936 * 1073741824 < _; omega
  have esum : (V s.id).toNat =
      (V x.id).toNat % 72057594037927936 + (V x.id).toNat / 72057594037927936 * 34359738368 := by
    rw [hs, BitVec.toNat_add, elo, ea]; exact Nat.mod_eq_of_lt (by omega)
  have et : (V t.id).toNat =
      (V x.id).toNat % 72057594037927936 + (V x.id).toNat / 72057594037927936 * 34359738368 -
        (V x.id).toNat / 72057594037927936 * 1073741824 := by
    rw [ht, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, esum, eb]; omega), esum, eb]
  rw [ho, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, et, ehi]; omega), et, ehi, fold56N]
  omega

theorem bwp_zeroModW {zero qc r : W .u64} (hz : zero.id < n) (hq : qc.id < n) (hr : r.id < n)
    (ez : V zero.id = 0#64) (eqc : V qc.id = qcW) :
    SemBWP mem sponge CallOk V g gVal n es (zeroModW zero qc r) (fun o n' _ => n < n' ∧ o.id < n' ∧
      ((V o.id).getLsbD 0 = true → V r.id = 0#64 ∨ V r.id = qcW)) := by
  unfold zeroModW
  refine (SemBWP.of_semWP (wp_eqW hr hz)).step ?_
  intro a n₁ _ _ ⟨l₁, a₁, _, ha⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
  intro b n₂ _ _ ⟨l₂, b₁, _, hb⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) b₁)).weaken ?_
  intro o n₃ _ _ ⟨l₃, o₁, _, ho⟩
  refine ⟨by omega, o₁, fun h => ?_⟩
  rw [ho, BitVec.getLsbD_or, ha, hb, maskOf_getLsbD_zero, maskOf_getLsbD_zero, ez, eqc] at h
  rcases Bool.or_eq_true_iff.mp h with h' | h'
  · exact Or.inl (of_decide_eq_true h')
  · exact Or.inr (of_decide_eq_true h')

end

/-! ## Region 23: `range` -/

theorem bwp_belowL {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {bound : W .u64} :
    ∀ (l : List (W .u64)) {n : Nat} {es : ESt}, bound.id < n → Below l n →
      SemBWP mem sponge CallOk V g true n es (belowL bound l) (fun _ n' _ =>
        n ≤ n' ∧ ∀ i, i < l.length → ((vs V l).getD i 0#64).toNat < (V bound.id).toNat)
  | [], n, es, _, _ =>
    .pure fun _ _ _ => ⟨Nat.le_refl _, fun i hi => absurd hi (by simp)⟩
  | x :: l, n, es, hb, hbx => by
    unfold belowL
    have hx : x.id < n := hbx x List.mem_cons_self
    mstep uLt hlt
    refine (bwp_belowL l (by omega)
      (fun w hw => Nat.lt_of_lt_of_le (hbx w (List.mem_cons_of_mem _ hw)) (by omega))).weaken ?_
    intro _ n' _ _ ⟨hge, hrest⟩
    refine ⟨by omega, fun i hi => ?_⟩
    match i with
    | 0 =>
      show (V x.id).toNat < (V bound.id).toNat
      exact hlt
    | i + 1 =>
      exact hrest i (by simpa using hi)

/-- Every one of the `8 · arg1` words from `arg0` on is below the carried bound. -/
def rangeC : RegionContract := fun mem p n cs _ =>
  n ≠ 0#64 → ∀ k, k < 8 * n.toNat → (wd mem p k).toNat < (cs.getD 0 0#64).toNat

theorem range_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (h₂₃ : K 23 = rangeC) : RegionSatisfiesContract book sponge K rangeSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs _ V es₁ e0 e1 hvc
  rw [h₂₃]
  unfold rangeProg
  mstep p hp
  mstep n hn
  mstep bound hbound
  mstep zero h0
  mstep one h1
  refine (bwp_cellsW (by widx) 4 0 (Nat.le_refl _)).step ?_
  intro c _ _ _ ⟨_, bc, lc, hc⟩
  refine (bwp_belowL c (by widx) bc).step ?_
  intro _ _ _ _ ⟨_, hrg⟩
  mstep p' hp'
  mstep n' hn'
  mstep more hmore
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx)
    (fun u hu => by rw [List.mem_singleton.1 hu]; widx) rfl).weaken ?_
  intro _ _ _ _ ⟨_, hnext⟩ nz
  have ep : V p.id = a0 := hp.trans e0
  have en : V n.id = a1 := hn.trans e1
  have eb : V bound.id = cs.getD 0 0#64 := hbound.trans (hvc 0 (by decide))
  have en' : V n'.id = a1 - 1#64 := by rw [hn', en, h1]
  obtain ⟨hl, hz_iff⟩ := lanes_left nz en'
  intro k hk
  by_cases h8 : k < 8
  · have hk8 := hrg k (by omega)
    rw [hc k h8, ep, eb] at hk8
    simpa only [↓reduceIte, Nat.mul_zero, Nat.zero_add] using hk8
  · have hne0 : V n'.id ≠ 0#64 := by
      intro hz; have := hz_iff.1 hz; omega
    have hmT : (V more.id).getLsbD 0 = true := by
      rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact hne0
    obtain ⟨_, _, hcall⟩ := hnext hmT
    have hrec := hcall rfl
    have hr23 : (cRange).toNat = 23 := rfl
    rw [hr23, h₂₃] at hrec
    dsimp only at hrec
    have h2 : (wd mem (V p'.id) (k - 8)).toNat < (V bound.id).toNat := hrec hne0 (k - 8) (by omega)
    rw [hp', ep, show (4#64 : Word) = w64 4 from rfl, wd_shift, eb,
      show 2 * 4 + (k - 8) = k by omega] at h2
    exact h2

/-- With the bound `1` the words are `0`. -/
theorem rangeC_zero {mem : Heap} {p n : Word} {ret : Word} (h : rangeC mem p n [1#64] ret)
    (hn : n ≠ 0#64) : ∀ k, k < 8 * n.toNat → wd mem p k = 0#64 := by
  intro k hk
  have h1 : (wd mem p k).toNat < (1#64 : Word).toNat := h hn k hk
  have h1' : (wd mem p k).toNat < 1 := h1
  exact BitVec.eq_of_toNat_eq (Nat.lt_one_iff.mp h1')

/-- With the bound `q` the words are canonical. -/
theorem rangeC_canonical {mem : Heap} {p n : Word} {ret : Word} (h : rangeC mem p n [qcW] ret)
    (hn : n ≠ 0#64) : ∀ k, k < 8 * n.toNat → (wd mem p k).toNat < 72057560751931393 :=
  fun k hk => h hn k hk

/-- The contract is inhabited: a memory of zeros, eight words, the bound `1`. -/
theorem rangeC_witness : rangeC (fun _ => (0#64, 0#64)) 0#64 1#64 [1#64] 0#64 := by
  intro _ k _
  have e : wd (fun _ => (0#64, 0#64)) 0#64 k = 0#64 := by
    unfold wd
    split <;> rfl
  show (wd (fun _ => (0#64, 0#64)) 0#64 k).toNat < (1#64 : Word).toNat
  rw [e]
  decide

/-- And it refuses: a memory of ones is not below the bound `1`. -/
#tooth tooth_range_refuses : ¬ rangeC (fun _ => (1#64, 1#64)) 0#64 1#64 [1#64] 0#64 :=
  fun h => absurd (h (by decide) 0 (by decide)) (by decide)

end PanZk.Zkvm.QuorumCertBook

#assert_std_axioms PanZk.Zkvm.QuorumCertBook.range_region PanZk.Zkvm.QuorumCertBook.bwp_fold56W
  PanZk.Zkvm.QuorumCertBook.bwp_zeroModW PanZk.Zkvm.QuorumCertBook.fold56N_mod
  PanZk.Zkvm.QuorumCertBook.fold56N_lt PanZk.Zkvm.QuorumCertBook.rangeC_zero
  PanZk.Zkvm.QuorumCertBook.rangeC_canonical PanZk.Zkvm.QuorumCertBook.rangeC_witness
  PanZk.Zkvm.QuorumCertBook.tooth_range_refuses
