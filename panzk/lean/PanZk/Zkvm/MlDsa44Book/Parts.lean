-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MlDsa44Book.Program
import PanZk.Zkvm.MlDsaBook.Row

/-!
# Soundness of the seven specialized ML-DSA-44 SemVM regions (`4, 5, 9, 13, 14, 15`)

Proves `RegionSatisfiesContract` for `range44Src`, `ntts44Src`, `expand44Src`,
`hint44Src`, `mult44Src`, and `row44Src`. Regions `1, 2, 3, 6, 7, 8, 10, 11, 12`
are reused verbatim from `PanZk.Zkvm.MlDsaBook` with their existing proofs.
-/

namespace PanZk.Zkvm.MlDsa44Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.ProofFission.Book (valN Below)
open PanZk.Zkvm.SolanaSquared.Book (Word w64)
open PanZk.Zkvm.MlDsaBook
open Dsig.Emit.MlDsa (q dBits Poly tab tab_getD ntt invNtt sumRange rejNttPoly shakePad)

set_option autoImplicit false

/-! ## Region 5 (`range44Src`) and Region 4 (`ntts44Src`) -/

private theorem bwp_range44L {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {least room : W .u64} (l : List (W .u64)) {n : Nat} {es : ESt}
    (hl : least.id < n) (hr : room.id < n) (bl : Below l n)
    (eL : V least.id = 8249424#64) (eR : V room.id = 261987#64) :
    SemBWP mem sponge CallOk V g true n es (rangeProg.rangeL least room l) (fun _ n' _ =>
      n ≤ n' ∧ ∀ i, i < l.length →
        8249424 ≤ ((vs V l).getD i 0#64).toNat ∧ ((vs V l).getD i 0#64).toNat < 8511411) := by
  induction l generalizing n es with
  | nil => exact .pure fun _ _ _ => ⟨Nat.le_refl n, fun _ hi => absurd hi (by simp)⟩
  | cons x xs ih =>
    unfold rangeProg.rangeL
    have hx : x.id < n := bl x List.mem_cons_self
    have bxs : Below xs n := fun w hw => bl w (List.mem_cons_of_mem _ hw)
    mstep d hd
    refine (SemBWP.of_semWP (wp_requireLtW (by widx) (by widx))).step ?_
    intro _ _ _ _ ⟨_, _, hlt⟩
    refine (ih (by omega) (by omega) (Below.mono' bxs (by omega))).weaken ?_
    intro _ _ _ _ ⟨_, hrest⟩
    refine ⟨by omega, fun i hi => ?_⟩
    have hdx : 8249424 ≤ (V x.id).toNat ∧ (V x.id).toNat < 8511411 := by
      have h1 := hlt rfl
      rw [hd, eL, eR] at h1
      have hsub := BitVec.toNat_sub (V x.id) 8249424#64
      have hlt64 := (V x.id).isLt
      have hltR : (261987#64 : Word).toNat = 261987 := rfl
      have hltL : (8249424#64 : Word).toNat = 8249424 := rfl
      rw [hltR] at h1
      rw [hltL] at hsub
      by_cases hge : 8249424 ≤ (V x.id).toNat
      · have : (V x.id - 8249424#64).toNat = (V x.id).toNat - 8249424 := by
          rw [hsub]; omega
        omega
      · have : (V x.id - 8249424#64).toNat = 2 ^ 64 + (V x.id).toNat - 8249424 := by
          rw [hsub]; omega
        omega
    cases i with
    | zero => exact hdx
    | succ i => exact hrest i (by simpa using hi)

def range44C : RegionContract := fun mem p n _ _ =>
  n ≠ 0#64 → ∀ k, k < 8 * n.toNat → 8249424 ≤ (wd mem p k).toNat ∧ (wd mem p k).toNat < 8511411

theorem range44_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book) (h₅ : K 5 = range44C) :
    RegionSatisfiesContract book sponge K range44Src := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs _ V es₁ e0 e1 _
  rw [h₅]
  unfold rangeProg
  mstep p hp
  mstep n hn
  mstep zero h0
  mstep one h1
  mstep least hleast
  mstep room hroom
  refine (bwp_cellsW (by widx) 4 0 (Nat.le_refl _)).step ?_
  intro c _ _ _ ⟨_, bc, lc, hc⟩
  refine (bwp_range44L c (by widx) (by widx) bc hleast hroom).step ?_
  intro _ _ _ _ ⟨_, hrg⟩
  mstep p' hp'
  mstep n' hn'
  mstep more hmore
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx) below_nil rfl).weaken ?_
  intro _ _ _ _ ⟨_, hnext⟩ nz
  have ep : V p.id = a0 := hp.trans e0
  have en : V n.id = a1 := hn.trans e1
  have en' : V n'.id = a1 - 1#64 := by rw [hn', en, h1]
  obtain ⟨hl, hz_iff⟩ := lanes_left nz en'
  intro k hk
  by_cases h8 : k < 8
  · have h1 := hrg k (by omega)
    rw [hc k h8, ep] at h1
    simpa only [↓reduceIte, Nat.mul_zero, Nat.zero_add] using h1
  · have hne0 : V n'.id ≠ 0#64 := by
      intro hz; have := hz_iff.1 hz; omega
    have hmT : (V more.id).getLsbD 0 = true := by
      rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact hne0
    obtain ⟨_, _, hcall⟩ := hnext hmT
    have hrec := hcall rfl
    have hr5 : (cRange).toNat = 5 := rfl
    rw [hr5, h₅] at hrec
    dsimp only at hrec
    have h2 := hrec hne0 (k - 8) (by omega)
    rw [hp', ep, show (4#64 : Word) = w64 4 from rfl, wd_shift] at h2
    simpa only [show 2 * 4 + (k - 8) = k by omega] using h2

theorem range44C_poly {mem : Heap} {p : Word} (h : range44C mem p 32#64 [] 0#64) :
    ∀ j, j < 256 → 8249424 ≤ (polyVal mem p j).toNat ∧ (polyVal mem p j).toNat < 8511411 := by
  have hall := h (by decide)
  have h32 : (32#64 : Word).toNat = 32 := rfl
  rw [h32] at hall
  intro j hj
  by_cases h128 : j < 128
  · rw [polyVal_wd_lo mem p h128]; exact hall (2 * j) (by omega)
  · have hsub : j - 128 < 128 := by omega
    rw [show j = (j - 128) + 128 by omega, polyVal_wd_hi mem p hsub]
    exact hall (2 * (j - 128) + 1) (by omega)

def ntts44C : RegionContract := fun mem p n cs _ =>
  n ≠ 0#64 → RootsOk mem (cs.getD 0 0#64) →
    ∀ k, k < n.toNat →
      NttDone mem (p + w64 (1152 * k)) ∧
      (9 < n.toNat - k → ∀ j, j < 256 →
        8249424 ≤ (polyVal mem (p + w64 (1152 * k)) j).toNat ∧
        (polyVal mem (p + w64 (1152 * k)) j).toNat < 8511411)

theorem ntts44_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (h₃ : K 3 = nttC) (h₄ : K 4 = ntts44C) (h₅ : K 5 = range44C) :
    RegionSatisfiesContract book sponge K ntts44Src := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₄]
  unfold nttsProg
  mstep p hp
  mstep n hn
  mstep z hz
  mstep zero h0
  mstep one h1
  mstep c9 hc9
  mstep ofZ hofZ
  mstep r32 hr32
  mstep kr hkr
  refine bwp_withGuard_bind (by widx) fun g' _ _ _ _ => ?_
  refine (bwp_callW (by widx) (by widx) (by widx) below_nil).weaken ?_
  intro _ _ _ _ ⟨_, _, hcallR, _⟩
  mstep o ho
  mstep kn hkn
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallN, _⟩
  mstep p' hp'
  mstep n' hn'
  mstep more hmore
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; widx) rfl).weaken ?_
  intro _ _ _ _ ⟨_, hnext⟩ nz hRoots
  have ep : V p.id = a0 := hp.trans e0
  have en : V n.id = a1 := hn.trans e1
  have ez : V z.id = cs.getD 0 0#64 := hz.trans (hvc 0 (by decide))
  have en' : V n'.id = a1 - 1#64 := by rw [hn', en, h1]
  obtain ⟨hl, hz_iff⟩ := lanes_left nz en'
  intro k hk
  match k with
  | 0 =>
    rw [Nat.mul_zero, show a0 + w64 0 = a0 by simp [w64], Nat.sub_zero]
    constructor
    · have hcn := hcallN rfl rfl
      have hr3 : (cNtt).toNat = 3 := rfl
      rw [hkn, hr3, h₃, ep, ho, ep] at hcn
      simp only [List.map_cons, List.map_nil, ez, h0, h1] at hcn
      exact ntt_sound_of_nttC hRoots hcn
    · intro h9
      have hofT : (V ofZ.id).getLsbD 0 = true := by
        rw [hofZ, hc9, en, maskOf_getLsbD_zero, decide_eq_true_eq]
        exact h9
      have hcr := hcallR (by simp [hofT]) rfl
      have hr5 : (cRange).toNat = 5 := rfl
      rw [hkr, hr5, h₅, ep, hr32] at hcr
      exact range44C_poly hcr
  | k + 1 =>
    have hne0 : V n'.id ≠ 0#64 := by
      intro hz0; have := hz_iff.1 hz0; omega
    have hmT : (V more.id).getLsbD 0 = true := by
      rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact hne0
    obtain ⟨_, _, hcall⟩ := hnext hmT
    have hrec := hcall rfl
    have hr4 : (cNtts).toNat = 4 := rfl
    rw [hr4, h₄] at hrec
    dsimp only at hrec
    have hres := hrec hne0 (by simpa [vs, ez] using hRoots) k (by omega)
    rw [hp', ep, show (1152#64 : Word) = w64 1152 from rfl, BitVec.add_assoc, ← w64_add,
      show 1152 + 1152 * k = 1152 * (k + 1) by omega] at hres
    refine ⟨hres.1, fun h9 => hres.2 (by omega)⟩

/-! ## Region 9 (`expand44Src`) -/

def expand44C : RegionContract := fun mem _o a cs _ =>
  0 < (cs.getD 6 0#64).toNat → (cs.getD 5 0#64).toNat < 4 →
  4 * (cs.getD 4 0#64).toNat + (cs.getD 5 0#64).toNat + (cs.getD 6 0#64).toNat ≤ 16 →
    ∀ k, k < (cs.getD 6 0#64).toNat →
      let rho := (List.range 32).map fun i => wordByte (cs.getD (i / 8) 0#64) (i % 8)
      let idx := 4 * (cs.getD 4 0#64).toNat + (cs.getD 5 0#64).toNat + k
      ∃ poly, rejNttPoly rho (idx / 4) (idx % 4) = some poly ∧
        ∀ j, j < 256 → (polyVal mem (a + w64 (128 * k)) j).toNat = poly.getD j 0

set_option maxHeartbeats 800000 in
theorem expand44_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (h₁ : K 1 = spongeC) (h₉ : K 9 = expand44C) (h₁₀ : K 10 = blockC) :
    RegionSatisfiesContract book sponge K expand44Src := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₉]
  unfold expandProg
  mstep o ho
  mstep a ha
  mstep r hr
  mstep s hs
  mstep n hn
  mstep zero h0
  mstep one h1
  mstep pad hpad
  mstep r8 hr8
  mstep x hx
  mstep w hw
  mstep stop hstop
  mstep six hsix
  mstep ks hks
  refine (bwp_callW (by widx) (by widx) (by widx) (fun u hu => by
    simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hu
    rcases hu with (((((hu | rfl) | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | rfl | rfl | rfl)
    · exact Nat.lt_of_lt_of_le (below_carried (i := 0) (m := 4) (n := 6) (by decide) u hu) (by omega)
    all_goals widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallS, _⟩
  mstep kb hkb
  refine (bwp_callW (by widx) (by widx) (by widx) (fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallB, _⟩
  mstep s₁ hs₁
  mstep four hfour
  mstep wrap hwrap
  mstep s' hs'
  mstep r₁ hr₁
  mstep r' hr'
  mstep o' ho'
  mstep a' ha'
  mstep n' hn'
  mstep more hmore
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx) (fun u hu => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with hu | rfl | rfl | rfl
    · exact Nat.lt_of_lt_of_le (below_carried (i := 0) (m := 4) (n := 6) (by decide) u hu) (by omega)
    all_goals widx) rfl).weaken ?_
  intro _ _ _ _ ⟨_, hnext⟩ hnPos hsLt hbound
  have eo : V o.id = a0 := ho.trans e0
  have ea : V a.id = a1 := ha.trans e1
  have er : V r.id = cs.getD 4 0#64 := hr.trans (hvc 4 (by decide))
  have es' : V s.id = cs.getD 5 0#64 := hs.trans (hvc 5 (by decide))
  have en : V n.id = cs.getD 6 0#64 := hn.trans (hvc 6 (by decide))
  have enNe : cs.getD 6 0#64 ≠ 0#64 := by
    intro hz; rw [hz] at hnPos; exact absurd hnPos (by decide)
  have en' : V n'.id = cs.getD 6 0#64 - 1#64 := by rw [hn', en, h1]
  obtain ⟨hl, hz_iff⟩ := lanes_left enNe en'
  let rho := (List.range 32).map fun i => wordByte (cs.getD (i / 8) 0#64) (i % 8)
  intro k hk
  match k with
  | 0 =>
    dsimp only
    rw [Nat.add_zero, Nat.mul_zero, show a1 + w64 0 = a1 by simp [w64]]
    have hrdiv : (4 * (cs.getD 4 0#64).toNat + (cs.getD 5 0#64).toNat) / 4 = (cs.getD 4 0#64).toNat := by omega
    have hrmod : (4 * (cs.getD 4 0#64).toNat + (cs.getD 5 0#64).toNat) % 4 = (cs.getD 5 0#64).toNat := by omega
    rw [hrdiv, hrmod]
    have hcsS := hcallS rfl rfl
    have hr1 : (cSponge).toNat = 1 := rfl
    rw [hks, hr1, h₁, h0, hsix] at hcsS
    dsimp only at hcsS
    have hrun := hcsS (by decide)
    have hcarry : ∀ i, i < 28 →
        (vs V (carried 0 4 ++ [w] ++ List.replicate 15 zero ++ [stop] ++ List.replicate 4 zero ++ [zero, zero, o])).getD i 0#64 =
          if i < 4 then cs.getD i 0#64
          else if i = 4 then V w.id
          else if i = 20 then 0x8000000000000000#64
          else if i = 27 then a0
          else 0#64 := by
      intro i hi
      have hlist : vs V (carried 0 4 ++ [w] ++ List.replicate 15 zero ++ [stop] ++ List.replicate 4 zero ++ [zero, zero, o]) =
          [cs.getD 0 0#64, cs.getD 1 0#64, cs.getD 2 0#64, cs.getD 3 0#64, V w.id] ++
          List.replicate 15 0#64 ++ [0x8000000000000000#64] ++ List.replicate 4 0#64 ++ [0#64, 0#64, a0] := by
        simp only [vs, carried, List.map_append, List.map_cons, List.map_nil, List.map_replicate,
          List.range_succ, List.range_zero, List.nil_append, List.cons_append,
          hvc 0 (by decide), hvc 1 (by decide), hvc 2 (by decide), hvc 3 (by decide), h0, hstop, eo]
      rw [hlist]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
             i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨
             i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hrun' : SpongeRuns mem 6
        (fun i => if i < 4 then cs.getD i 0#64 else if i = 4 then V w.id else if i = 20 then 0x8000000000000000#64 else 0#64)
        0#64 false false a0 := by
      have h25 := hcarry 25 (by decide)
      have h26 := hcarry 26 (by decide)
      have h27 := hcarry 27 (by decide)
      simp only [show ¬ (25 < 4) by decide, show (25 : Nat) ≠ 4 by decide, show (25 : Nat) ≠ 20 by decide,
        show (25 : Nat) ≠ 27 by decide, show ¬ (26 < 4) by decide, show (26 : Nat) ≠ 4 by decide,
        show (26 : Nat) ≠ 20 by decide, show (26 : Nat) ≠ 27 by decide, show ¬ (27 < 4) by decide,
        show (27 : Nat) ≠ 4 by decide, show (27 : Nat) ≠ 20 by decide, ite_true, ite_false] at h25 h26 h27
      change SpongeRuns mem 6 _ 0#64 (((vs V _).getD 25 0#64).getLsbD 0) (((vs V _).getD 26 0#64).getLsbD 0) ((vs V _).getD 27 0#64) at hrun
      rw [h25, h26, h27] at hrun
      obtain ⟨st, hst0, hstk⟩ := hrun
      refine ⟨st, fun i hi => (hst0 i hi).trans ?_, hstk⟩
      change (vs V _).getD i 0#64 = _
      rw [hcarry i (by omega)]
      simp only [show i ≠ 27 by omega, ite_false]
    have hrhoLen : rho.length = 32 := by simp [rho]
    have hmsg : (rho ++ [UInt8.ofNat (cs.getD 5 0#64).toNat, UInt8.ofNat (cs.getD 4 0#64).toNat]).length = 34 := by
      simp [hrhoLen]
    have hpadEq : ∀ i, i < 200 →
        (if i < 168 then (shakePad 168 (rho ++ [UInt8.ofNat (cs.getD 5 0#64).toNat, UInt8.ofNat (cs.getD 4 0#64).toNat])).getD i 0 else 0) =
          wordByte (if i / 8 < 4 then cs.getD (i / 8) 0#64 else if i / 8 = 4 then V w.id else if i / 8 = 20 then 0x8000000000000000#64 else 0#64) (i % 8) := by
      intro i hi
      have hpadDef : shakePad 168 (rho ++ [UInt8.ofNat (cs.getD 5 0#64).toNat, UInt8.ofNat (cs.getD 4 0#64).toNat]) =
          rho ++ [UInt8.ofNat (cs.getD 5 0#64).toNat, UInt8.ofNat (cs.getD 4 0#64).toNat, 0x1F] ++
          List.replicate 132 0 ++ [0x80] := by
        unfold shakePad; rw [hmsg]; simp [List.append_assoc]
      rw [hpadDef]
      by_cases h32 : i < 32
      · simp only [show i < 168 by omega, ite_true, show i / 8 < 4 by omega]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hrhoLen]; omega),
          List.getElem?_append_left (by simp [hrhoLen]; omega), List.getElem?_append_left (by simp [hrhoLen]; omega)]
        simp [rho, h32]
      · by_cases h40 : i < 40
        · simp only [show i < 168 by omega, ite_true, show i / 8 = 4 by omega, show ¬ (4 < 4) by decide, ite_false]
          have hwVal : (V w.id).toNat = (cs.getD 5 0#64).toNat + 256 * (cs.getD 4 0#64).toNat + 0x1F0000 := by
            have hrLt4 : (cs.getD 4 0#64).toNat < 4 := by omega
            have hsLt4 : (cs.getD 5 0#64).toNat < 4 := hsLt
            rw [hw, hx, hr8, hpad, er, es', show (8 : UInt8).toNat = 8 from rfl]
            have h1 : (cs.getD 4 0#64 <<< 8) = w64 (256 * (cs.getD 4 0#64).toNat) :=
              BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, w64, BitVec.toNat_ofNat]; omega)
            have h2 : cs.getD 5 0#64 = w64 (cs.getD 5 0#64).toNat :=
              BitVec.eq_of_toNat_eq (by rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
            rw [h1, h2]
            have : (cs.getD 4 0#64).toNat = 0 ∨ (cs.getD 4 0#64).toNat = 1 ∨
                   (cs.getD 4 0#64).toNat = 2 ∨ (cs.getD 4 0#64).toNat = 3 := by omega
            have : (cs.getD 5 0#64).toNat = 0 ∨ (cs.getD 5 0#64).toNat = 1 ∨
                   (cs.getD 5 0#64).toNat = 2 ∨ (cs.getD 5 0#64).toNat = 3 := by omega
            rcases ‹(cs.getD 4 0#64).toNat = 0 ∨ _› with h4' | h4' | h4' | h4' <;>
              rcases ‹(cs.getD 5 0#64).toNat = 0 ∨ _› with h5' | h5' | h5' | h5' <;>
              (rw [h4', h5']; decide)
          have hrLt4 : (cs.getD 4 0#64).toNat < 4 := by omega
          have hiCases : i = 32 ∨ i = 33 ∨ i = 34 ∨ (35 ≤ i ∧ i < 40) := by omega
          rcases hiCases with rfl | rfl | rfl | ⟨hi35, hi40⟩
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hrhoLen]),
              List.getElem?_append_left (by simp [hrhoLen]), List.getElem?_append_right (by simp [hrhoLen])]
            simp only [hrhoLen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, wordByte, hwVal,
              Nat.shiftRight_eq_div_pow]
            apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat', show 2 ^ (8 * (32 % 8)) = 1 by decide]; omega
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hrhoLen]),
              List.getElem?_append_left (by simp [hrhoLen]), List.getElem?_append_right (by simp [hrhoLen])]
            simp only [hrhoLen, show 33 - 32 = 1 by decide, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD_some, wordByte, hwVal, Nat.shiftRight_eq_div_pow]
            apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat', show 2 ^ (8 * (33 % 8)) = 256 by decide]; omega
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hrhoLen]),
              List.getElem?_append_left (by simp [hrhoLen]), List.getElem?_append_right (by simp [hrhoLen])]
            simp only [hrhoLen, show 34 - 32 = 2 by decide, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD_some, wordByte, hwVal, Nat.shiftRight_eq_div_pow]
            apply UInt8.toNat_inj.mp
            simp only [UInt8.toNat_ofNat', show (0x1F : UInt8).toNat = 31 from rfl, show 2 ^ (8 * (34 % 8)) = 65536 by decide]
            omega
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hrhoLen]; omega),
              List.getElem?_append_right (by simp [hrhoLen]; omega)]
            simp only [List.length_append, hrhoLen, List.length_cons, List.length_nil]
            rw [List.getElem?_replicate, ite_eq_left (by omega)]
            simp only [Option.getD_some, wordByte, hwVal, Nat.shiftRight_eq_div_pow]
            have hpow : 16777216 ≤ 2 ^ (8 * (i % 8)) :=
              Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 24 ≤ 8 * (i % 8))
            have hdiv0 : ((cs.getD 5 0#64).toNat + 256 * (cs.getD 4 0#64).toNat + 0x1F0000) / 2 ^ (8 * (i % 8)) = 0 :=
              Nat.div_eq_of_lt (by omega)
            rw [hdiv0]; rfl
        · by_cases h167 : i < 167
          · simp only [show i < 168 by omega, ite_true, show ¬ (i / 8 < 4) by omega,
              show i / 8 ≠ 4 by omega, ite_false]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hrhoLen]; omega),
              List.getElem?_append_right (by simp [hrhoLen]; omega)]
            simp only [List.length_append, hrhoLen, List.length_cons, List.length_nil]
            rw [List.getElem?_replicate, ite_eq_left (by omega)]
            simp only [Option.getD_some]
            by_cases h20 : i / 8 = 20
            · simp only [h20, ite_true]
              have : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 := by omega
              rcases this with h' | h' | h' | h' | h' | h' | h' <;> (rw [h']; decide)
            · simp only [h20, ite_false, wordByte_zero]
          · by_cases heq167 : i = 167
            · subst heq167
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hrhoLen])]
              simp [hrhoLen, wordByte]
            · simp only [show ¬ (i < 168) by omega, show ¬ (i / 8 < 4) by omega,
                show i / 8 ≠ 4 by omega, show i / 8 ≠ 20 by omega, ite_false, wordByte_zero]
    have hstream := spongeRuns_oneBlock_squeeze (.inr rfl) hrun'
      (rho ++ [UInt8.ofNat (cs.getD 5 0#64).toNat, UInt8.ofNat (cs.getD 4 0#64).toNat])
      (by omega) hpadEq
    have hcb := hcallB rfl rfl
    have hr10 : (cBlock).toNat = 10 := rfl
    rw [hkb, hr10, h₁₀, eo, hsix] at hcb
    simp only [List.map_cons, List.map_nil, ea, h0] at hcb
    exact blockC_to_rejNttPoly hcb hstream
  | k + 1 =>
    have hne0 : V n'.id ≠ 0#64 := by
      intro hz0; have := hz_iff.1 hz0; omega
    have hmT : (V more.id).getLsbD 0 = true := by
      rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact hne0
    obtain ⟨_, _, hcall⟩ := hnext hmT
    have hrec := hcall rfl
    have hr9 : (cExpand).toNat = 9 := rfl
    rw [hr9, h₉] at hrec
    dsimp only at hrec
    have hs1N : (V s₁.id).toNat = (cs.getD 5 0#64).toNat + 1 := by
      rw [hs₁, es', h1, BitVec.toNat_add]
      have : (1#64 : Word).toNat = 1 := rfl
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hwrapB : (V wrap.id).getLsbD 0 = decide ((cs.getD 5 0#64).toNat = 3) := by
      rw [hwrap, hfour, maskOf_getLsbD_zero]
      by_cases h3 : (cs.getD 5 0#64).toNat = 3
      · simp only [h3, decide_true, decide_eq_true_eq]
        exact BitVec.eq_of_toNat_eq (by rw [hs1N, h3]; rfl)
      · simp only [h3, decide_false, decide_eq_false_iff_not]
        intro heq
        have := congrArg BitVec.toNat heq
        rw [hs1N] at this; exact h3 (by have : (4#64 : Word).toNat = 4 := rfl; omega)
    have hs'N : (V s'.id).toNat = if (cs.getD 5 0#64).toNat = 3 then 0 else (cs.getD 5 0#64).toNat + 1 := by
      rw [hs', hwrapB, h0]
      by_cases h3 : (cs.getD 5 0#64).toNat = 3
      · rw [decide_eq_true h3, ite_eq_left rfl, ite_eq_left h3]; rfl
      · rw [decide_eq_false h3, ite_eq_right (by decide), ite_eq_right h3, hs1N]
    have hr1N : (V r₁.id).toNat = (cs.getD 4 0#64).toNat + 1 := by
      rw [hr₁, er, h1, BitVec.toNat_add]
      have : (1#64 : Word).toNat = 1 := rfl
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hr'N : (V r'.id).toNat = if (cs.getD 5 0#64).toNat = 3 then (cs.getD 4 0#64).toNat + 1 else (cs.getD 4 0#64).toNat := by
      rw [hr', hwrapB, er]
      by_cases h3 : (cs.getD 5 0#64).toNat = 3
      · rw [decide_eq_true h3, ite_eq_left rfl, ite_eq_left h3, hr1N]
      · rw [decide_eq_false h3, ite_eq_right (by decide), ite_eq_right h3]
    have hcsNext : ∀ i, i < 7 →
        (vs V (carried 0 4 ++ [r', s', n'])).getD i 0#64 =
          if i < 4 then cs.getD i 0#64 else if i = 4 then V r'.id else if i = 5 then V s'.id else V n'.id := by
      intro i hi
      have hlist : vs V (carried 0 4 ++ [r', s', n']) =
          [cs.getD 0 0#64, cs.getD 1 0#64, cs.getD 2 0#64, cs.getD 3 0#64, V r'.id, V s'.id, V n'.id] := by
        simp only [vs, carried, List.map_cons, List.map_nil, List.range_succ,
          List.range_zero, List.nil_append, List.cons_append,
          hvc 0 (by decide), hvc 1 (by decide), hvc 2 (by decide), hvc 3 (by decide)]
      rw [hlist]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have h4Next : 4 * (V r'.id).toNat + (V s'.id).toNat = 4 * (cs.getD 4 0#64).toNat + (cs.getD 5 0#64).toNat + 1 := by
      rw [hr'N, hs'N]; split <;> omega
    have hres := hrec
      (by rw [hcsNext 6 (by decide)]; simp only [show ¬(6 < 4) by decide, show (6:Nat) ≠ 4 by decide, show (6:Nat) ≠ 5 by decide, ite_false]; omega)
      (by rw [hcsNext 5 (by decide)]; simp only [show ¬(5 < 4) by decide, show (5:Nat) ≠ 4 by decide, ite_true, ite_false, hs'N]; split <;> omega)
      (by rw [hcsNext 4 (by decide), hcsNext 5 (by decide), hcsNext 6 (by decide)]
          simp only [show ¬(4 < 4) by decide, show ¬(5 < 4) by decide, show ¬(6 < 4) by decide,
            show (5:Nat) ≠ 4 by decide, show (6:Nat) ≠ 4 by decide, show (6:Nat) ≠ 5 by decide, ite_true, ite_false]
          omega)
      k (by rw [hcsNext 6 (by decide)]; simp only [show ¬(6 < 4) by decide, show (6:Nat) ≠ 4 by decide, show (6:Nat) ≠ 5 by decide, ite_false]; omega)
    have hrhoEq : (List.range 32).map (fun i => wordByte ((vs V (carried 0 4 ++ [r', s', n'])).getD (i / 8) 0#64) (i % 8)) = rho := by
      apply List.map_congr_left; intro i hi
      have hi32 : i < 32 := List.mem_range.1 hi
      rw [hcsNext (i / 8) (by omega), ite_eq_left (by omega)]
    have hidxEq : 4 * ((vs V (carried 0 4 ++ [r', s', n'])).getD 4 0#64).toNat +
        ((vs V (carried 0 4 ++ [r', s', n'])).getD 5 0#64).toNat + k =
        4 * (cs.getD 4 0#64).toNat + (cs.getD 5 0#64).toNat + (k + 1) := by
      rw [hcsNext 4 (by decide), hcsNext 5 (by decide)]
      simp only [show ¬(4 < 4) by decide, show ¬(5 < 4) by decide, show (5:Nat) ≠ 4 by decide, ite_true, ite_false]
      omega
    rw [hrhoEq, hidxEq, ha', ea, show (128#64 : Word) = w64 128 from rfl, BitVec.add_assoc, ← w64_add,
      show 128 + 128 * k = 128 * (k + 1) by omega] at hres
    exact hres

#assert_std_axioms range44_region ntts44_region expand44_region

end PanZk.Zkvm.MlDsa44Book
