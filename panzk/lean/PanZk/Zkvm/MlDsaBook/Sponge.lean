-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MlDsaBook.Rules
import PanZk.Zkvm.SolanaSquaredBook.Rules

/-! # The sponge's region: permutations of SHAKE, one after another -/

namespace PanZk.Zkvm.MlDsaBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.SolanaSquared.Book (Word w64)
open Dsig.Compiler.SlabKeccak (keccakF keccakFRounds_congr)

set_option autoImplicit false

/-- Word `j` of the block `k`: 17 words of the array at `p`, from its first word or its second; or no block at all. -/
def blockAt (mem : Heap) (p : Word) (half has : Bool) (k j : Nat) : Word := if has && decide (j < 17) then wd mem p ((if half then 1 else 0) + 17 * k + j) else 0#64

/-- `n` permutations from the state `st`: the states, and the first 21 words of each after the first at `o`, eleven cells apart. -/
def SpongeRuns (mem : Heap) (n : Nat) (st : Nat → Word) (p : Word) (half has : Bool) (o : Word) : Prop :=
  ∃ s : Nat → Nat → Word, (∀ i, i < 25 → s 0 i = st i) ∧
    ∀ k, k < n → (∀ i, i < 25 → s (k + 1) i = keccakF (fun j => s k j ^^^ blockAt mem p half has k j) i) ∧ ∀ i, i < 21 → wd mem (o + w64 (11 * k)) i = s (k + 1) i

theorem blockAt_next (mem : Heap) (p : Word) (half has : Bool) (k j : Nat) :
    blockAt mem (p + w64 (8 + if half then 1 else 0)) (!half) has k j = blockAt mem p half has (k + 1) j := by
  unfold blockAt
  rw [wd_shift]
  cases half <;> simp only [Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false] <;> congr 2 <;> omega

theorem SpongeRuns.cons {mem : Heap} {n : Nat} {st y : Nat → Word} {p o : Word} {half has : Bool} (hy : ∀ i, i < 25 → y i = keccakF (fun j => st j ^^^ blockAt mem p half has 0 j) i)
    (ho : ∀ i, i < 21 → wd mem o i = y i) (rest : n = 0 ∨ SpongeRuns mem n y (p + w64 (8 + if half then 1 else 0)) (!half) has (o + 11#64)) : SpongeRuns mem (n + 1) st p half has o := by
  have first : SpongeRuns mem 1 st p half has o := by
    refine ⟨fun k => if k = 0 then st else y, fun i _ => rfl, fun k hk => ?_⟩
    obtain rfl : k = 0 := by omega
    exact ⟨fun i hi => hy i hi, fun i hi => by rw [show o + w64 (11 * 0) = o by simp [w64]]; exact ho i hi⟩
  rcases rest with rfl | ⟨s, h0, hs⟩
  · exact first
  refine ⟨fun k => if k = 0 then st else s (k - 1), fun i _ => rfl, fun k hk => ?_⟩
  match k with
  | 0 =>
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · show s 0 i = _
      rw [h0 i hi, hy i hi]; rfl
    · rw [show o + w64 (11 * 0) = o by simp [w64], ho i hi]
      exact (h0 i (by omega)).symm
  | k + 1 =>
    obtain ⟨a, b⟩ := hs k (by omega)
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · show s (k + 1) i = keccakF (fun j => s k j ^^^ blockAt mem p half has (k + 1) j) i
      rw [a i hi]
      simp only [blockAt_next]
    · show _ = s (k + 1) i
      rw [← b i hi, show 11 * (k + 1) = 11 + 11 * k by omega, w64_add, ← BitVec.add_assoc]
      rfl

def spongeC : RegionContract := fun mem p n cs _ => n ≠ 0#64 →
  SpongeRuns mem n.toNat (fun i => cs.getD i 0#64) p ((cs.getD 25 0#64).getLsbD 0) ((cs.getD 26 0#64).getLsbD 0) (cs.getD 27 0#64)

/-- One less of a number of lanes that is not `0`. -/
theorem lanes_left {n n' : Word} (h : n ≠ 0#64) (e : n' = n - 1#64) : n.toNat = n'.toNat + 1 ∧ (n' = 0#64 ↔ n'.toNat = 0) := by
  have : n.toNat ≠ 0 := fun z => h (BitVec.eq_of_toNat_eq (by simpa using z))
  have := n.isLt
  subst e
  refine ⟨by rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega, fun z => by rw [z]; rfl, fun z => BitVec.eq_of_toNat_eq (by simpa using z)⟩

theorem below_carried {i m n : Nat} (h : 2 + i + m ≤ n) : Below (carried i m) n := fun w hw => by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw
  have := List.mem_range.1 hj
  show 2 + i + j < n; omega

theorem vs_carried {V : Nat → Word} {i m j : Nat} (h : j < m) : (vs V (carried i m)).getD j 0#64 = V (2 + i + j) := by
  unfold vs carried
  rw [List.map_map]; exact getD_range m _ h

theorem getD_append_l {l r : List Word} {i : Nat} (h : i < l.length) : (l ++ r).getD i 0#64 = l.getD i 0#64 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_r {l r : List Word} {i : Nat} (h : l.length ≤ i) : (l ++ r).getD i 0#64 = r.getD (i - l.length) 0#64 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem vs_append (V : Nat → Word) (l r : List (W .u64)) : vs V (l ++ r) = vs V l ++ vs V r := List.map_append

theorem sponge_regionAt {book : SemBook} {sponge : SpongeRel} (hp : IsPerm sponge) (K : BookContracts book)
    {id : Nat} (fits : id < 2^64) (name : String) (h₁ : K id = spongeC) :
    RegionSatisfiesContract book sponge K (spongeSrcAt id name) := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₁]
  unfold spongeProgAt
  mstep p hp0
  mstep n hn
  mstep half hh
  mstep has hs
  mstep o ho
  mstep zero h0
  mstep one h1
  refine bwp_withGuard_bind (by widx) fun g' _ _ _ _ => ?_
  refine (bwp_cellsW (by widx) 9 0 (Nat.le_refl _)).weaken ?_
  intro m _ _ _ ⟨_, bm, lm, hm⟩
  refine (bwp_fromW (by widx) m 17 (Nat.le_refl _) bm (by omega)).step ?_
  intro w _ _ _ ⟨_, bw, lw, hw⟩
  refine (bwp_xorL w (carried 0 25) bw (below_carried (by omega)) (by simp [lw, carried])).step ?_
  intro x _ _ _ ⟨_, bx, lx, hx⟩
  refine (bwp_keccakW hp bx).step ?_
  intro y _ _ _ ⟨_, by_, ly, hy⟩
  refine (bwp_cellsW (by widx) 11 0 (Nat.le_refl _)).step ?_
  intro out _ _ _ ⟨_, bout, lout, hout⟩
  refine (bwp_sameL rfl (out.take 21) y (fun w hw => bout w (List.mem_of_mem_take hw)) (Below.mono' by_ (by omega))).step ?_
  intro _ _ _ _ ⟨_, same⟩
  mstep up hup
  mstep p₁ hp₁
  mstep p' hp'
  mstep half' hh'
  mstep o' ho'
  mstep n' hn'
  mstep more hmore
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx) ?_ rfl).weaken ?_
  · intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · exact Nat.lt_of_lt_of_le (by_ w hw) (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> widx
  intro ret _ _ _ ⟨_, hnext⟩ nz
  have ep : V p.id = a0 := hp0.trans e0
  have en : V n.id = a1 := hn.trans e1
  have eh : V half.id = cs.getD 25 0#64 := hh.trans (hvc 25 (by decide))
  have es : V has.id = cs.getD 26 0#64 := hs.trans (hvc 26 (by decide))
  have eo : V o.id = cs.getD 27 0#64 := ho.trans (hvc 27 (by decide))
  have en' : V n'.id = a1 - 1#64 := by rw [hn', en, h1]
  obtain ⟨hl, hz_iff⟩ := lanes_left nz en'
  rw [hl]
  refine SpongeRuns.cons (y := fun i => (vs V y).getD i 0#64) ?_ ?_ ?_
  · intro i hi
    rw [hy i hi]
    refine keccakFRounds_congr (fun j hj => ?_) 24 i hi
    rw [hx j, vs_carried hj, hvc j (by omega), BitVec.xor_comm]
    congr 1
    unfold blockAt
    by_cases h17 : j < 17
    · rw [hw j h17, hm _ (by cases (V half.id).getLsbD 0 <;> simp <;> omega), ep, eh, es]
      simp only [Bool.true_and, h17, decide_true, Bool.and_true, Nat.mul_zero, Nat.zero_add]
      cases (cs.getD 26 0#64).getLsbD 0
      · rfl
      · simp only [↓reduceIte]; congr 1; omega
    · have hlenW : (vs V w).length = 17 := by rw [vs_length, lw]
      have hge : (vs V w).length ≤ j := by omega
      have hnone : (vs V w).getD j 0#64 = 0#64 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      rw [hnone]
      simp [h17]
  · intro i hi
    have hs' := same i (by simp [lout]; omega) (by rw [ly]; omega)
    have htake : (vs V (out.take 21)).getD i 0#64 = (vs V out).getD i 0#64 := by
      simp [vs, List.map_take, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
    rw [htake, hout i (by omega), eo] at hs'
    simpa only [↓reduceIte, Nat.mul_zero, Nat.zero_add] using hs'
  · by_cases h0' : V n'.id = 0#64
    · exact .inl (hz_iff.1 h0')
    · right
      have hmT : (V more.id).getLsbD 0 = true := by
        rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact h0'
      obtain ⟨_, _, hcall⟩ := hnext hmT
      have hsr := hcall rfl
      have hr1 : (BitVec.ofNat 64 id).toNat = id := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
      rw [hr1, h₁] at hsr
      have hsr := hsr h0'
      have hp'eq : V p'.id = a0 + w64 (8 + if (cs.getD 25 0#64).getLsbD 0 then 1 else 0) := by
        rw [hp', hp₁, hup, ep, eh, h0, h1]
        cases (cs.getD 25 0#64).getLsbD 0 <;> simp [w64, BitVec.add_assoc]
      have ho'eq : V o'.id = cs.getD 27 0#64 + 11#64 := by rw [ho', eo]
      have hhalf' : (vs V (y ++ [⟨half'.id⟩, ⟨has.id⟩, o'])).getD 25 0#64 = V half'.id := by
        rw [vs_append, getD_append_r (by rw [vs_length, ly]; omega)]; simp [ly, vs]
      have hhas' : (vs V (y ++ [⟨half'.id⟩, ⟨has.id⟩, o'])).getD 26 0#64 = V has.id := by
        rw [vs_append, getD_append_r (by rw [vs_length, ly]; omega)]; simp [ly, vs]
      have ho'' : (vs V (y ++ [⟨half'.id⟩, ⟨has.id⟩, o'])).getD 27 0#64 = V o'.id := by
        rw [vs_append, getD_append_r (by rw [vs_length, ly]; omega)]; simp [ly, vs]
      rw [hp'eq, hhalf', hhas', ho'', ho'eq, es, hh', eh, BitVec.getLsbD_not] at hsr
      simp only [show (0 : Nat) < 64 by decide, decide_true, Bool.true_and] at hsr
      obtain ⟨s, hs0, hsk⟩ := hsr
      refine ⟨s, fun i hi => ?_, hsk⟩
      rw [hs0 i hi]
      dsimp only
      rw [vs_append, getD_append_l (by rw [vs_length, ly]; exact hi)]

theorem sponge_region {book : SemBook} {sponge : SpongeRel} (hp : IsPerm sponge) (K : BookContracts book) (h₁ : K 1 = spongeC) : RegionSatisfiesContract book sponge K spongeSrc := by
  exact sponge_regionAt hp K (id := 1) (by decide) "mldsa_sponge" h₁

#assert_std_axioms sponge_regionAt blockAt_next SpongeRuns.cons lanes_left sponge_region

end PanZk.Zkvm.MlDsaBook
