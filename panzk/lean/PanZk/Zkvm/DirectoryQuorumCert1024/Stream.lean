-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryQuorumCert1024.Roots
import PanZk.Zkvm.DirectoryEditChild.Preimage

/-!
# The matrix's streams: regions 26 and 31

* Region `26` (`expandSrc`): for each of the `arg1` polynomials that are left, sixteen permutations of
  the sponge from the seed's one block (`seedState`), over blocks of zeros, squeezed 176 cells apart
  (`expandC`). The polynomial `(r, s)` after `k` more is `rsAt r s k`; its index word is
  `s ^^^ (r <<< 8)`.
* Region `31` (`blockSrc`): the seventeen words of each block that is left are, at 56 bits, the
  matrix's words where they lie, and those are below `q` (`blockC`).

Region `17` is the edit child's (`DirectoryEditChild.ts12SpongeSrc`, contract `ts12SpongeC P`), called as
it is.
-/

namespace PanZk.Zkvm.QuorumCertBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.SolanaSquared.Book (Word w64 Permutation)
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild (Ts12SpongeRuns ts12SpongeC)
open PanZk.Zkvm.MlDsaBook (vs wd wd_shift w64_add lanes_left bwp_loopW bwp_cellsW bwp_fromW bwp_lowW
  below_carried vs_take carried cellsW fromW loopW)

set_option autoImplicit false

/-! ## Bounds of lists of wires -/

theorem ids_append {n : Nat} {l r : List (W .u64)} (hl : ∀ w ∈ l, w.id < n)
    (hr : ∀ w ∈ r, w.id < n) : ∀ w ∈ l ++ r, w.id < n :=
  fun w hw => (List.mem_append.1 hw).elim (hl w) (hr w)

theorem ids_replicate {n k : Nat} {x : W .u64} (hx : x.id < n) :
    ∀ w ∈ List.replicate k x, w.id < n :=
  fun w hw => by rw [List.eq_of_mem_replicate hw]; exact hx

theorem ids_one {n : Nat} {x : W .u64} (hx : x.id < n) : ∀ w ∈ [x], w.id < n :=
  fun w hw => by rw [List.mem_singleton.1 hw]; exact hx

theorem ids_two {n : Nat} {x y : W .u64} (hx : x.id < n) (hy : y.id < n) :
    ∀ w ∈ [x, y], w.id < n :=
  ids_append (l := [x]) (r := [y]) (ids_one hx) (ids_one hy)

theorem ids_three {n : Nat} {x y z : W .u64} (hx : x.id < n) (hy : y.id < n) (hz : z.id < n) :
    ∀ w ∈ [x, y, z], w.id < n :=
  ids_append (l := [x]) (r := [y, z]) (ids_one hx) (ids_two hy hz)

/-! ## Region 26: a polynomial's stream -/

/-- The sponge's state before the first permutation of the stream of a polynomial: the tag, the seed,
the index word, the padding of a block of seven words. -/
def seedState (r0 r1 r2 r3 idx : Word) : List Word :=
  [tagA0, tagA1, r0, r1, r2, r3, idx, 0x1F#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
    0x8000000000000000#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]

/-- The row and the column after this one: eleven columns a row. -/
def nextRS (r s : Word) : Word × Word :=
  if s + 1#64 = 11#64 then (r + 1#64, 0#64) else (r, s + 1#64)

/-- The row and the column `k` polynomials on. -/
def rsAt (r s : Word) : Nat → Word × Word
  | 0 => (r, s)
  | k + 1 => rsAt (nextRS r s).1 (nextRS r s).2 k

/-- From the first polynomial, the `k`th is the row `k / 11` and the column `k mod 11`. -/
theorem rsAt_zero : ∀ k, k < 121 → rsAt 0#64 0#64 k = (w64 (k / 11), w64 (k % 11)) := by
  decide +kernel

/-- The index word of the row `r` and the column `s`, as `Concrete.xofA` has it. -/
theorem idx_word : ∀ r, r < 11 → ∀ s, s < 11 →
    w64 s ^^^ (w64 r <<< 8) = w64 (s + 256 * r) := by decide

def expandC (P : Permutation) : RegionContract := fun mem o n cs _ =>
  n ≠ 0#64 → ∀ k, k < n.toNat →
    Ts12SpongeRuns P mem 16
      (seedState (cs.getD 0 0#64) (cs.getD 1 0#64) (cs.getD 2 0#64) (cs.getD 3 0#64)
        ((rsAt (cs.getD 5 0#64) (cs.getD 6 0#64) k).2 ^^^
          ((rsAt (cs.getD 5 0#64) (cs.getD 6 0#64) k).1 <<< 8)))
      (cs.getD 4 0#64) false (o + w64 (176 * k))

theorem expand_region {book : SemBook} {sponge : SpongeRel} {P : Permutation}
    (K : BookContracts book) (h₁₇ : K 17 = ts12SpongeC P) (h₂₆ : K 26 = expandC P) :
    RegionSatisfiesContract book sponge K expandSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₂₆]
  unfold expandProg
  mstep o ho
  mstep n hn
  mstep zb hzb
  mstep r hr
  mstep s hs
  mstep zero h0
  mstep one h1
  mstep t₀ ht₀
  mstep t₁ ht₁
  mstep pad hpad
  mstep stop hstop
  mstep r₈ hr₈
  mstep idx hidx
  mstep c16 hc16
  mstep ks hks
  refine (bwp_callW (by widx) (by widx) (by widx)
    (ids_append (ids_append (ids_append (ids_append (ids_append (ids_append
      (ids_two (by widx) (by widx)) (below_carried (by omega)))
      (ids_two (by widx) (by widx))) (ids_replicate (by widx))) (ids_one (by widx)))
      (ids_replicate (by widx))) (ids_two (by widx) (by widx)))).step ?_
  intro _ _ _ _ ⟨_, _, hcallS, _⟩
  mstep s₁ hs₁
  mstep width hwidth
  mstep wrap hwrap
  mstep s' hs'
  mstep r₁ hr₁
  mstep r' hr'
  mstep o' ho'
  mstep n' hn'
  mstep more hmore
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx)
    (ids_append (below_carried (by omega)) (ids_three (by widx) (by widx) (by widx))) rfl).weaken ?_
  intro _ _ _ _ ⟨_, hnext⟩ nz
  have eo : V o.id = a0 := ho.trans e0
  have en : V n.id = a1 := hn.trans e1
  have e2 : V 2 = cs.getD 0 0#64 := hvc 0 (by decide)
  have e3 : V 3 = cs.getD 1 0#64 := hvc 1 (by decide)
  have e4 : V 4 = cs.getD 2 0#64 := hvc 2 (by decide)
  have e5 : V 5 = cs.getD 3 0#64 := hvc 3 (by decide)
  have ezb : V zb.id = cs.getD 4 0#64 := hzb.trans (hvc 4 (by decide))
  have er : V r.id = cs.getD 5 0#64 := hr.trans (hvc 5 (by decide))
  have es : V s.id = cs.getD 6 0#64 := hs.trans (hvc 6 (by decide))
  have en' : V n'.id = a1 - 1#64 := by rw [hn', en, h1]
  obtain ⟨hl, hz_iff⟩ := lanes_left nz en'
  intro k hk
  match k with
  | 0 =>
    have hcs := hcallS rfl rfl
    have hr17 : (cTs12).toNat = 17 := rfl
    rw [hks, hr17, h₁₇] at hcs
    have hrun : Ts12SpongeRuns P mem 16
        [V t₀.id, V t₁.id, V 2, V 3, V 4, V 5, V idx.id, V pad.id, V zero.id, V zero.id, V zero.id,
          V zero.id, V zero.id, V zero.id, V zero.id, V zero.id, V stop.id, V zero.id, V zero.id,
          V zero.id, V zero.id, V zero.id, V zero.id, V zero.id, V zero.id]
        (V zb.id) ((V zero.id).getLsbD 0) (V o.id) := by
      have h := hcs (by rw [hc16]; exact (by decide : 16#64 ≠ 0#64))
      rw [hc16] at h
      exact h
    rw [ht₀, ht₁, e2, e3, e4, e5, hidx, hr₈, es, er, hpad, h0, hstop, ezb, eo] at hrun
    rw [Nat.mul_zero, show a0 + w64 0 = a0 by simp [w64]]
    exact hrun
  | k + 1 =>
    have hne0 : V n'.id ≠ 0#64 := by
      intro hz0; have := hz_iff.1 hz0; omega
    have hmT : (V more.id).getLsbD 0 = true := by
      rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact hne0
    obtain ⟨_, _, hcall⟩ := hnext hmT
    have hrec := hcall rfl
    have hr26 : (cExpand).toNat = 26 := rfl
    rw [hr26, h₂₆] at hrec
    dsimp only at hrec
    have hres : Ts12SpongeRuns P mem 16
        (seedState (V 2) (V 3) (V 4) (V 5)
          ((rsAt (V r'.id) (V s'.id) k).2 ^^^ ((rsAt (V r'.id) (V s'.id) k).1 <<< 8)))
        (V zb.id) false (V o'.id + w64 (176 * k)) := hrec hne0 k (by omega)
    have hwrapB : (V wrap.id).getLsbD 0 = decide (cs.getD 6 0#64 + 1#64 = 11#64) := by
      rw [hwrap, maskOf_getLsbD_zero, hs₁, es, h1, hwidth]
    have hs'V : V s'.id = (nextRS (cs.getD 5 0#64) (cs.getD 6 0#64)).2 := by
      unfold nextRS
      by_cases hw : cs.getD 6 0#64 + 1#64 = 11#64
      · rw [ite_eq_left hw]
        show V s'.id = 0#64
        rw [hs', hwrapB, decide_eq_true hw, ite_eq_left rfl, h0]
      · rw [ite_eq_right hw]
        show V s'.id = cs.getD 6 0#64 + 1#64
        rw [hs', hwrapB, decide_eq_false hw, ite_eq_right Bool.false_ne_true, hs₁, es, h1]
    have hr'V : V r'.id = (nextRS (cs.getD 5 0#64) (cs.getD 6 0#64)).1 := by
      unfold nextRS
      by_cases hw : cs.getD 6 0#64 + 1#64 = 11#64
      · rw [ite_eq_left hw]
        show V r'.id = cs.getD 5 0#64 + 1#64
        rw [hr', hwrapB, decide_eq_true hw, ite_eq_left rfl, hr₁, er, h1]
      · rw [ite_eq_right hw]
        show V r'.id = cs.getD 5 0#64
        rw [hr', hwrapB, decide_eq_false hw, ite_eq_right Bool.false_ne_true, er]
    rw [e2, e3, e4, e5, hr'V, hs'V, ezb, ho', eo, show (176#64 : Word) = w64 176 from rfl,
      BitVec.add_assoc, ← w64_add, show 176 + 176 * k = 176 * (k + 1) by omega] at hres
    exact hres

/-! ## Region 31: a block of a stream -/

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask}

theorem bwp_candL {qc : W .u64} :
    ∀ (ss xs : List (W .u64)) {n : Nat} {es : ESt}, qc.id < n → Below ss n → Below xs n →
      SemBWP mem sponge CallOk V g true n es (candL qc ss xs) (fun _ n' _ =>
        n ≤ n' ∧ ∀ i, i < ss.length → i < xs.length →
          ((vs V xs).getD i 0#64).toNat = ((vs V ss).getD i 0#64).toNat % 2 ^ 56 ∧
          ((vs V xs).getD i 0#64).toNat < (V qc.id).toNat)
  | [], _, _, _, _, _, _ => by
    unfold candL
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, fun i h => absurd h (by simp)⟩
  | _ :: _, [], _, _, _, _, _ => by
    unfold candL
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, fun i _ h => absurd h (by simp)⟩
  | s :: ss, x :: xs, n, es, hq, hs, hx => by
    unfold candL
    have hs0 : s.id < n := hs s List.mem_cons_self
    have hx0 : x.id < n := hx x List.mem_cons_self
    refine (bwp_lowW (k := 56) (by decide) hs0).step ?_
    intro lo n₁ _ _ ⟨l₁, lo₁, hlo⟩
    refine (SemBWP.of_semWP (wp_requireEqW (by omega) lo₁)).step ?_
    intro _ n₂ _ _ ⟨l₂, _, heq⟩
    refine (SemBWP.of_semWP (wp_requireLtW (a := x) (b := qc) (by omega) (by omega))).step ?_
    intro _ n₃ _ _ ⟨l₃, _, hlt⟩
    refine (bwp_candL ss xs (by omega)
      (fun w m => Nat.lt_of_lt_of_le (hs w (List.mem_cons_of_mem _ m)) (by omega))
      (fun w m => Nat.lt_of_lt_of_le (hx w (List.mem_cons_of_mem _ m)) (by omega))).weaken ?_
    intro _ n₄ _ _ ⟨l₄, hr⟩
    refine ⟨by omega, fun i hi hj => ?_⟩
    match i with
    | 0 =>
      refine ⟨?_, hlt rfl⟩
      show (V x.id).toNat = (V s.id).toNat % 2 ^ 56
      rw [heq rfl, hlo]
    | i + 1 => exact hr i (by simpa using hi) (by simpa using hj)

end

def blockC : RegionContract := fun mem o n cs _ =>
  n ≠ 0#64 → ∀ t, t < n.toNat → ∀ i, i < 17 →
    (wd mem (cs.getD 0 0#64)
        ((if (cs.getD 1 0#64).getLsbD 0 = true then 1 else 0) + 17 * t + i)).toNat =
      (wd mem (o + w64 (11 * t)) i).toNat % 2 ^ 56 ∧
    (wd mem (cs.getD 0 0#64)
        ((if (cs.getD 1 0#64).getLsbD 0 = true then 1 else 0) + 17 * t + i)).toNat <
      72057560751931393

theorem block_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (h₃₁ : K 31 = blockC) : RegionSatisfiesContract book sponge K blockSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₃₁]
  unfold blockProg
  mstep o ho
  mstep n hn
  mstep a ha
  mstep half hhalf
  mstep zero h0
  mstep one h1
  mstep qc hqc
  refine (bwp_cellsW (by widx) 9 0 (Nat.le_refl _)).step ?_
  intro out _ _ _ ⟨_, bout, lout, hout⟩
  refine (bwp_cellsW (by widx) 9 0 (Nat.le_refl _)).step ?_
  intro m _ _ _ ⟨_, bm, lm, hm⟩
  refine (bwp_fromW (by widx) m 17 (Nat.le_refl _) bm (by omega)).step ?_
  intro w _ _ _ ⟨_, bw, lw, hw⟩
  refine (bwp_candL (out.take 17) w (by widx)
    (fun u hu => Nat.lt_of_lt_of_le (bout u (List.mem_of_mem_take hu)) (by omega)) bw).step ?_
  intro _ _ _ _ ⟨_, hcand⟩
  mstep up hup
  mstep a₁ ha₁
  mstep a' ha'
  mstep half' hhalf'
  mstep o' ho'
  mstep n' hn'
  mstep more hmore
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx)
    (ids_two (by widx) (by widx)) rfl).weaken ?_
  intro _ _ _ _ ⟨_, hnext⟩ nz
  have eo : V o.id = a0 := ho.trans e0
  have en : V n.id = a1 := hn.trans e1
  have ea : V a.id = cs.getD 0 0#64 := ha.trans (hvc 0 (by decide))
  have ehalf : V half.id = cs.getD 1 0#64 := hhalf.trans (hvc 1 (by decide))
  have en' : V n'.id = a1 - 1#64 := by rw [hn', en, h1]
  obtain ⟨hl, hz_iff⟩ := lanes_left nz en'
  intro t ht i hi
  match t with
  | 0 =>
    have hc := hcand i (by rw [List.length_take, lout]; omega) (by rw [lw]; exact hi)
    have hidx : i + (if (V half.id).getLsbD 0 = true then 1 else 0) < 2 * 9 := by
      split <;> omega
    have e1' := (hw i hi).trans (hm _ hidx)
    rw [ite_eq_left rfl, ea, ehalf,
      show 2 * 0 + (i + if (cs.getD 1 0#64).getLsbD 0 = true then 1 else 0) =
        (if (cs.getD 1 0#64).getLsbD 0 = true then 1 else 0) + 17 * 0 + i by omega] at e1'
    have e2' : (vs V (out.take 17)).getD i 0#64 = wd mem a0 i := by
      rw [vs_take, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi,
        ← List.getD_eq_getElem?_getD, hout i (by omega), ite_eq_left rfl, eo, Nat.mul_zero, Nat.zero_add]
    rw [e1', e2', hqc] at hc
    have e3' : a0 + w64 (11 * 0) = a0 := by simp [w64]
    rw [e3']
    exact hc
  | t + 1 =>
    have hne0 : V n'.id ≠ 0#64 := by
      intro hz0; have := hz_iff.1 hz0; omega
    have hmT : (V more.id).getLsbD 0 = true := by
      rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact hne0
    obtain ⟨_, _, hcall⟩ := hnext hmT
    have hrec := hcall rfl
    have hr31 : (cBlock).toNat = 31 := rfl
    rw [hr31, h₃₁] at hrec
    dsimp only at hrec
    have hres : (wd mem (V a'.id)
          ((if (V half'.id).getLsbD 0 = true then 1 else 0) + 17 * t + i)).toNat =
          (wd mem (V o'.id + w64 (11 * t)) i).toNat % 2 ^ 56 ∧
        (wd mem (V a'.id)
          ((if (V half'.id).getLsbD 0 = true then 1 else 0) + 17 * t + i)).toNat <
          72057560751931393 := hrec hne0 t (by omega) i hi
    have ho'V : V o'.id + w64 (11 * t) = a0 + w64 (11 * (t + 1)) := by
      rw [ho', eo, show (11#64 : Word) = w64 11 from rfl, BitVec.add_assoc, ← w64_add,
        show 11 + 11 * t = 11 * (t + 1) by omega]
    rw [ho'V] at hres
    by_cases hB : (cs.getD 1 0#64).getLsbD 0 = true
    · have ha'V : V a'.id = cs.getD 0 0#64 + w64 9 := by
        rw [ha', ha₁, ea, hup, ehalf, ite_eq_left hB, h1, BitVec.add_assoc,
          show (8#64 : Word) + 1#64 = w64 9 from rfl]
      have hh' : (V half'.id).getLsbD 0 = false := by
        rw [hhalf', BitVec.getLsbD_not, ehalf, hB] <;> decide
      rw [ha'V, hh', ite_eq_right Bool.false_ne_true, wd_shift,
        show 2 * 9 + (0 + 17 * t + i) = 1 + 17 * (t + 1) + i by omega] at hres
      rw [ite_eq_left hB]
      exact hres
    · have hBf : (cs.getD 1 0#64).getLsbD 0 = false := Bool.eq_false_iff.mpr hB
      have ha'V : V a'.id = cs.getD 0 0#64 + w64 8 := by
        rw [ha', ha₁, ea, hup, ehalf, ite_eq_right hB, h0, BitVec.add_zero,
          show (8#64 : Word) = w64 8 from rfl]
      have hh' : (V half'.id).getLsbD 0 = true := by
        rw [hhalf', BitVec.getLsbD_not, ehalf, hBf] <;> decide
      rw [ha'V, hh', ite_eq_left rfl, wd_shift,
        show 2 * 8 + (1 + 17 * t + i) = 0 + 17 * (t + 1) + i by omega] at hres
      rw [ite_eq_right hB]
      exact hres

/-! ## The premises, inhabited; and what the contracts refuse -/

/-- A matrix of zeros over a stream of zeros has its seventeen candidates. -/
theorem blockC_witness : blockC (fun _ => (0#64, 0#64)) 0#64 1#64 [0#64, 0#64] 0#64 := by
  intro _ t _ i _
  have e : ∀ p k, wd (fun _ => (0#64, 0#64)) p k = 0#64 := by
    intro p k
    unfold wd
    split <;> rfl
  rw [e, e]
  exact ⟨by decide, by decide⟩

/-- A candidate at `q` is refused: the stream's word `q` is not a matrix's word. -/
#tooth tooth_block_refuses_q :
    ¬ blockC (fun _ => (72057560751931393#64, 72057560751931393#64)) 0#64 1#64 [0#64, 0#64] 0#64 :=
  fun h => absurd (h (by decide) 0 (by decide) 0 (by decide)).2 (by decide)

end PanZk.Zkvm.QuorumCertBook

#assert_std_axioms PanZk.Zkvm.QuorumCertBook.expand_region PanZk.Zkvm.QuorumCertBook.block_region
  PanZk.Zkvm.QuorumCertBook.bwp_candL PanZk.Zkvm.QuorumCertBook.rsAt_zero
  PanZk.Zkvm.QuorumCertBook.idx_word PanZk.Zkvm.QuorumCertBook.blockC_witness
  PanZk.Zkvm.QuorumCertBook.tooth_block_refuses_q
