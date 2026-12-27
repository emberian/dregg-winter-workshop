-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MlDsaBook.Sponge
import Dsig.Emit.MlDsa.NttMul

/-!
# Roots, `z` range, and forward NTT regions of `MlDsaBook`

Region contracts and `SemBookWP` soundness proofs for:
* Region `2` (`zetaSrc`): the 256 NTT roots of unity (`RootsOk mem z`);
* Region `5` (`rangeSrc`): `|z| < gamma1 - beta` for the signature response `z`;
* Region `3` (`nttSrc`): 8-layer in-place-rotated Cooley–Tukey NTT (`ntt_sound_of_nttC`);
* Region `4` (`nttsSrc`): all 18 polynomial NTTs and range checks on the first 5 (`z`).
-/

namespace PanZk.Zkvm.MlDsaBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.SolanaSquared.Book (Word w64)
open Dsig.Emit.MlDsa (q zeta nttStep nttLayer nttUpTo ntt tab tab_getD nttStep_lo nttStep_hi
  nttStep_congr nttUpTo_lt)

set_option autoImplicit false

/-! ## Polynomial cell layout (`polyVal`) -/

/-- Coefficient `j < 256` of a polynomial stored across 128 cells from `base`:
cell `base + i` holds `(coeff i, coeff (i + 128))`. -/
def polyVal (mem : Heap) (base : Word) (j : Nat) : Word :=
  if j < 128 then (mem (base + w64 j)).1 else (mem (base + w64 (j - 128))).2

theorem polyVal_lo (mem : Heap) (base : Word) {j : Nat} (hj : j < 128) :
    polyVal mem base j = (mem (base + w64 j)).1 := by
  simp [polyVal, hj]

theorem polyVal_hi (mem : Heap) (base : Word) {j : Nat} (hj : j < 128) :
    polyVal mem base (j + 128) = (mem (base + w64 j)).2 := by
  simp [polyVal, show ¬ (j + 128 < 128) by omega, Nat.add_sub_cancel]

theorem polyVal_wd_lo (mem : Heap) (base : Word) {j : Nat} (hj : j < 128) :
    polyVal mem base j = wd mem base (2 * j) := by
  rw [polyVal_lo mem base hj]
  simp [wd, show 2 * j % 2 = 0 by omega, show 2 * j / 2 = j by omega]

theorem polyVal_wd_hi (mem : Heap) (base : Word) {j : Nat} (hj : j < 128) :
    polyVal mem base (j + 128) = wd mem base (2 * j + 1) := by
  rw [polyVal_hi mem base hj]
  simp [wd, show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 1) / 2 = j by omega]

/-! ## Region 2: `zeta` (the 256 NTT roots of unity) -/

/-- The multiplier `1753 ^ (2 ^ (7 - k)) mod q` applied at stride `h = 2 ^ k`. -/
def factorNat : Nat → Nat
  | 0 => 4808194
  | 1 => 3765607
  | 2 => 5178923
  | 3 => 7778734
  | 4 => 5010068
  | 5 => 3602218
  | 6 => 3073009
  | _ => 1753

theorem factorNat_lt (k : Nat) : factorNat k < q := by
  unfold factorNat q
  split <;> decide

/-- Multiplying `zeta r` by `factorNat k` gives `zeta (r + 2 ^ k) mod q` for `r < 2 ^ k`. -/
theorem zeta_factor : ∀ k, k < 8 → ∀ r, r < 2 ^ k →
    zeta (r + 2 ^ k) = factorNat k * zeta r % q := by decide

/-- What `factorW h l acc` evaluates to. -/
def factorEval (h : Word) : List (Nat × Word) → Word → Word
  | [], acc => acc
  | (k, c) :: l, acc => factorEval h l (if (h >>> k).getLsbD 0 then c else acc)

theorem bwp_factorW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {gVal : Bool} {h : W .u64} :
    ∀ (l : List (Nat × Word)) {acc : W .u64} {n : Nat} {es : ESt},
      h.id < n → acc.id < n → (∀ p ∈ l, p.1 < 64) →
      SemBWP mem sponge CallOk V g gVal n es (factorW h l acc) (fun o n' _ =>
        n ≤ n' ∧ o.id < n' ∧ V o.id = factorEval (V h.id) l (V acc.id))
  | [], acc, n, es, _, hacc, _ =>
    .pure fun _ _ _ => ⟨Nat.le_refl _, hacc, rfl⟩
  | (k, c) :: l, acc, n, es, hh, hacc, hl => by
    unfold factorW
    mstep s hs
    mstep m hm
    mstep x hx
    mstep acc' hacc'
    refine (bwp_factorW l (by omega) (by omega) (fun p hp => hl p (List.mem_cons_of_mem _ hp))).weaken ?_
    intro o n' _ _ ⟨hle, ho, hval⟩
    refine ⟨by omega, ho, ?_⟩
    rw [hval]
    have hk : k < 64 := hl (k, c) List.mem_cons_self
    have heq : V acc'.id = if (V h.id >>> k).getLsbD 0 then c else V acc.id := by
      rw [hacc', hm, hs, hx, ofNat8 (by omega), maskOf_getLsbD_zero]
    rw [heq]
    rfl

theorem factorEval_pow2 : ∀ k, k < 8 → factorEval (w64 (2 ^ k)) factors 0#64 = w64 (factorNat k) := by
  decide

/-- Every root `m < 256` at `z` is below `2 ^ 24 + 2 ^ 14` and congruent to `zeta m` mod `q`. -/
def RootsOk (mem : Heap) (z : Word) : Prop :=
  ∀ m, m < 256 → (polyVal mem z m).toNat < 16793600 ∧ (polyVal mem z m).toNat % q = zeta m

/-- Inductive postcondition of `zetaProg` from stride `h = 2 ^ k` and offset `r < 2 ^ k` down to `(0, 0)`. -/
def ZetaChain (mem : Heap) (z : Word) (k r : Nat) : Prop :=
  ∀ k' r', ((k' = k ∧ r ≤ r') ∨ k' < k) → r' < 2 ^ k' →
    (polyVal mem z r').toNat < 16793600 →
    (polyVal mem z (r' + 2 ^ k')).toNat < 16793600 ∧
    (polyVal mem z (r' + 2 ^ k')).toNat % q = factorNat k' * (polyVal mem z r').toNat % q

def zetaC : RegionContract := fun mem z r cs _ =>
  ∀ k, k < 8 → cs.getD 0 0#64 = w64 (2 ^ k) → r.toNat < 2 ^ k → ZetaChain mem z k r.toNat

theorem zeta_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book) (h₂ : K 2 = zetaC) :
    RegionSatisfiesContract book sponge K zetaSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₂]
  unfold zetaProg
  mstep z hz
  mstep r hr
  mstep h hh
  mstep zero h0
  mstep one h1
  mstep top htop
  mstep first hfirst
  mstep a ha
  mstep c hc
  refine (bwp_factorW factors (by widx) (by widx) (by decide)).step ?_
  intro g _ _ _ ⟨_, bg, hg⟩
  refine (bwp_mulRedW (by widx) h0 (by widx) (by widx)).step ?_
  intro t _ _ _ ⟨_, bt, ht⟩
  mstep later hlater
  mstep b hb
  refine bwp_withGuard_bind (by widx) fun g' _ _ _ _ => ?_
  refine (bwp_consReadW (by widx)).weaken ?_
  intro d _ _ _ ⟨_, bd1, bd2, hd, _⟩
  mstep x hx
  mstep uReq hreq
  mstep r₁ hr₁
  mstep wrap hwrap
  mstep r' hr'
  mstep h₁ hh₁
  mstep h' hh'
  mstep more hmore
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; widx) rfl).weaken ?_
  intro ret _ _ _ ⟨_, hnext⟩
  intro k hk hhk hrlt
  have ez : V z.id = a0 := hz.trans e0
  have er : V r.id = a1 := hr.trans e1
  have eh : V h.id = w64 (2 ^ k) := (hh.trans (hvc 0 (by decide))).trans hhk
  have hpow : 2 ^ k ≤ 128 := show 2 ^ k ≤ 2 ^ 7 from Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  have erW : a1 = w64 a1.toNat := BitVec.eq_of_toNat_eq (by rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt a1.isLt])
  dsimp only [W.toConsPtr] at hc
  have hc1 : V c.1.id = polyVal mem a0 a1.toNat := by
    rw [hc.1, ha, ez, er]; conv => lhs; rw [erW]
    exact (polyVal_lo mem a0 (by omega)).symm
  have eg : V g.id = w64 (factorNat k) := by
    rw [hg, eh, h0, factorEval_pow2 k hk]
  have egN : (V g.id).toNat = factorNat k := by
    have hlt := factorNat_lt k
    rw [eg, w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold q at hlt; omega)]
  have hfirstB : (V first.id).getLsbD 0 = decide (k = 7) := by
    rw [hfirst, eh, htop, maskOf_getLsbD_zero]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hxEq : V x.id = polyVal mem a0 (a1.toNat + 2 ^ k) := by
    rw [hx, hfirstB]
    by_cases h7 : k = 7
    · subst h7
      simp only [decide_true, ite_true, hc.2, ha, ez, er]
      conv => lhs; rw [erW]
      exact (polyVal_hi mem a0 (by omega)).symm
    · simp only [h7, decide_false, Bool.false_eq_true, ite_false]
      have hlT : (V later.id).getLsbD 0 = true := by
        rw [hlater, hfirst, eh, htop, maskOf_not_eq, maskOf_getLsbD_zero]
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hd1 := (hd (by simp [hlT])).1
      dsimp only [W.toConsPtr] at hd1
      rw [hd1, hb, ha, ez, er, eh]; conv => lhs; rw [erW, BitVec.add_assoc, ← w64_add]
      have hlt128 : a1.toNat + 2 ^ k < 128 := by
        have : 2 ^ k ≤ 64 := show 2 ^ k ≤ 2 ^ 6 from Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
        omega
      exact (polyVal_lo mem a0 hlt128).symm
  have hcur : (polyVal mem a0 a1.toNat).toNat < 16793600 →
      (polyVal mem a0 (a1.toNat + 2 ^ k)).toNat < 16793600 ∧
      (polyVal mem a0 (a1.toNat + 2 ^ k)).toNat % q = factorNat k * (polyVal mem a0 a1.toNat).toNat % q := by
    intro hsmall
    rw [← hxEq, hreq]
    have hflt := factorNat_lt k
    have hres := ht (by rw [egN]; unfold q at hflt; omega)
      (by rw [egN, hc1]; unfold q at hflt; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega : factorNat k ≤ 8380417) (by omega : (polyVal mem a0 a1.toNat).toNat ≤ 16793600)) (by decide))
    rw [egN, hc1] at hres
    exact hres
  have er1N : (V r₁.id).toNat = a1.toNat + 1 := by
    rw [hr₁, er, h1, BitVec.toNat_add]
    have : (1#64 : Word).toNat = 1 := rfl
    rw [this, Nat.mod_eq_of_lt (by omega)]
  have hwrapB : (V wrap.id).getLsbD 0 = decide (a1.toNat + 1 = 2 ^ k) := by
    rw [hwrap, maskOf_getLsbD_zero]
    have ehw : (V h.id).toNat = 2 ^ k := by
      rw [eh, w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    by_cases hw : a1.toNat + 1 = 2 ^ k
    · simp only [hw, decide_true, decide_eq_true_eq]
      exact BitVec.eq_of_toNat_eq (by rw [er1N, ehw, hw])
    · simp only [hw, decide_false, decide_eq_false_iff_not]
      intro heq
      exact hw (by rw [← er1N, heq, ehw])
  intro k' r'' hord hr''lt hsmall
  by_cases hsame : k' = k ∧ r'' = a1.toNat
  · rcases hsame with ⟨rfl, rfl⟩
    exact hcur hsmall
  · by_cases hw : a1.toNat + 1 = 2 ^ k
    · have hk'lt : k' < k := by
        rcases hord with ⟨rfl, hle⟩ | hlt
        · omega
        · exact hlt
      have hkpos : 0 < k := by omega
      have hh'eq : V h'.id = w64 (2 ^ (k - 1)) := by
        rw [hh', hwrapB, decide_eq_true hw]; simp only [ite_true, hh₁, eh]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, w64, w64, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.shiftRight_eq_div_pow, show (1 : UInt8).toNat = 1 from rfl, Nat.pow_one,
          Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show k - 1 ≤ 7 by omega); omega)]
        conv => lhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]
        exact Nat.mul_div_cancel _ (by decide)
      have hne0 : V h'.id ≠ 0#64 := by
        intro hz
        have := congrArg BitVec.toNat (hh'eq.symm.trans hz)
        rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show k - 1 ≤ 7 by omega); omega)] at this
        have hpos : 0 < 2 ^ (k - 1) := Nat.two_pow_pos _
        have : (0#64 : Word).toNat = 0 := rfl
        omega
      have hmT : (V more.id).getLsbD 0 = true := by
        rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact hne0
      obtain ⟨_, _, hcall⟩ := hnext hmT
      have hrec := hcall rfl
      have hr2 : (cZeta).toNat = 2 := rfl
      rw [hr2, h₂] at hrec
      dsimp only at hrec
      have hr'0 : V r'.id = 0#64 := by rw [hr', hwrapB, decide_eq_true hw]; simp [h0]
      have hch := hrec (k - 1) (by omega) (by simpa [vs] using hh'eq)
        (by rw [hr'0]; exact Nat.two_pow_pos _)
      rw [ez] at hch
      refine hch k' r'' ?_ hr''lt hsmall
      by_cases he : k' = k - 1
      · exact .inl ⟨he, by rw [hr'0]; exact Nat.zero_le _⟩
      · exact .inr (by omega)
    · have hh'eq : V h'.id = w64 (2 ^ k) := by
        rw [hh', hwrapB, decide_eq_false hw]; simp [eh]
      have hne0 : V h'.id ≠ 0#64 := by
        intro hz
        have := congrArg BitVec.toNat (hh'eq.symm.trans hz)
        rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        have hpos : 0 < 2 ^ k := Nat.two_pow_pos _
        have : (0#64 : Word).toNat = 0 := rfl
        omega
      have hmT : (V more.id).getLsbD 0 = true := by
        rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact hne0
      obtain ⟨_, _, hcall⟩ := hnext hmT
      have hrec := hcall rfl
      have hr2 : (cZeta).toNat = 2 := rfl
      rw [hr2, h₂] at hrec
      dsimp only at hrec
      have hr'eq : V r'.id = V r₁.id := by rw [hr', hwrapB, decide_eq_false hw]; simp
      have hch := hrec k hk (by simpa [vs] using hh'eq) (by rw [hr'eq, er1N]; omega)
      rw [ez, hr'eq, er1N] at hch
      refine hch k' r'' ?_ hr''lt hsmall
      rcases hord with ⟨rfl, hle⟩ | hlt
      · exact .inl ⟨rfl, by omega⟩
      · exact .inr hlt

/-- From `(mem z).1 = 1` and `zetaC mem z 0 [128]`, all 256 roots at `z` satisfy `RootsOk mem z`. -/
theorem rootsOk_of_zetaC {mem : Heap} {z : Word} (h0 : (mem z).1 = 1#64)
    (hzeta : zetaC mem z 0#64 [128#64] 0#64) : RootsOk mem z := by
  have hchain : ZetaChain mem z 7 0 := hzeta 7 (by decide) rfl (by decide)
  intro m hm
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hz : m = 0
    · subst hz
      have hp0 : polyVal mem z 0 = 1#64 := by
        rw [polyVal_lo mem z (by decide), show w64 0 = 0#64 from rfl, BitVec.add_zero, h0]
      rw [hp0]
      exact ⟨by decide, by decide⟩
    · have hex : ∃ k, k < 8 ∧ 2 ^ k ≤ m ∧ m < 2 ^ (k + 1) := by
        by_cases h1 : m < 2; · exact ⟨0, by omega, by omega, by omega⟩
        by_cases h2 : m < 4; · exact ⟨1, by omega, by omega, by omega⟩
        by_cases h3 : m < 8; · exact ⟨2, by omega, by omega, by omega⟩
        by_cases h4 : m < 16; · exact ⟨3, by omega, by omega, by omega⟩
        by_cases h5 : m < 32; · exact ⟨4, by omega, by omega, by omega⟩
        by_cases h6 : m < 64; · exact ⟨5, by omega, by omega, by omega⟩
        by_cases h7 : m < 128; · exact ⟨6, by omega, by omega, by omega⟩
        exact ⟨7, by omega, by omega, by omega⟩
      obtain ⟨k, hk, hlo, hhi⟩ := hex
      let r := m - 2 ^ k
      have hrlt : r < 2 ^ k := by rw [Nat.pow_succ] at hhi; omega
      have hrm : r < m := by have := Nat.two_pow_pos k; omega
      obtain ⟨hsmall, hmod⟩ := ih r hrm (by omega)
      have hstep := hchain k r (by
        by_cases h7 : k = 7
        · exact .inl ⟨h7, Nat.zero_le _⟩
        · exact .inr (by omega))
        hrlt hsmall
      rw [show r + 2 ^ k = m by omega] at hstep
      refine ⟨hstep.1, ?_⟩
      rw [hstep.2, Nat.mul_mod, hmod, ← Nat.mod_eq_of_lt (Dsig.Emit.MlDsa.zeta_lt r),
        ← Nat.mul_mod, ← zeta_factor k hk r hrlt, show r + 2 ^ k = m by omega]

/-! ## Region 5: `range` (`|z| < gamma1 - beta`) -/

theorem bwp_rangeL_of {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {least room : W .u64} (minZ spanZ : Word) (hsum : minZ.toNat + spanZ.toNat < 2 ^ 64) :
    ∀ (l : List (W .u64)) {n : Nat} {es : ESt},
      least.id < n → room.id < n → Below l n →
      V least.id = minZ → V room.id = spanZ →
      SemBWP mem sponge CallOk V g true n es (rangeProg.rangeL least room l) (fun _ n' _ =>
        n ≤ n' ∧ ∀ i, i < l.length →
          minZ.toNat ≤ ((vs V l).getD i 0#64).toNat ∧
          ((vs V l).getD i 0#64).toNat < minZ.toNat + spanZ.toNat)
  | [], n, es, _, _, _, _, _ =>
    .pure fun _ _ _ => ⟨Nat.le_refl _, fun i hi => absurd hi (by simp)⟩
  | x :: l, n, es, hl, hr, hbx, hle, hrm => by
    unfold rangeProg.rangeL
    have hx : x.id < n := hbx x List.mem_cons_self
    mstep d hd
    mstep uLt hlt
    refine (bwp_rangeL_of minZ spanZ hsum l (by omega) (by omega)
      (fun w hw => Nat.lt_of_lt_of_le (hbx w (List.mem_cons_of_mem _ hw)) (by omega)) hle hrm).weaken ?_
    intro _ n' _ _ ⟨hge, hrest⟩
    refine ⟨by omega, fun i hi => ?_⟩
    match i with
    | 0 =>
      show minZ.toNat ≤ (V x.id).toNat ∧ (V x.id).toNat < minZ.toNat + spanZ.toNat
      rw [hd, hle, hrm] at hlt
      have hsub : (V x.id - minZ).toNat < spanZ.toNat := hlt
      have hxv := (V x.id).isLt
      have hmv := minZ.isLt
      rw [BitVec.toNat_sub] at hsub
      omega
    | i + 1 =>
      exact hrest i (by simpa using hi)

theorem bwp_rangeL {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {least room : W .u64} :
    ∀ (l : List (W .u64)) {n : Nat} {es : ESt},
      least.id < n → room.id < n → Below l n →
      V least.id = 7856326#64 → V room.id = 1048183#64 →
      SemBWP mem sponge CallOk V g true n es (rangeProg.rangeL least room l) (fun _ n' _ =>
        n ≤ n' ∧ ∀ i, i < l.length →
          7856326 ≤ ((vs V l).getD i 0#64).toNat ∧ ((vs V l).getD i 0#64).toNat < 8904509) :=
  bwp_rangeL_of 7856326#64 1048183#64 (by decide)

def rangeC_of (minZ spanZ : Nat) : RegionContract := fun mem p n _ _ =>
  n ≠ 0#64 → ∀ k, k < 8 * n.toNat → minZ ≤ (wd mem p k).toNat ∧ (wd mem p k).toNat < minZ + spanZ

def rangeC : RegionContract := rangeC_of 7856326 1048183

theorem range_region_of {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (name : String) (minZ spanZ : Word) (hsum : minZ.toNat + spanZ.toNat < 2 ^ 64)
    (h₅ : K 5 = rangeC_of minZ.toNat spanZ.toNat) :
    RegionSatisfiesContract book sponge K (SemM.regionC 5 name 1 0 (rangeProg minZ spanZ)) := by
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
  refine (bwp_rangeL_of minZ spanZ hsum c (by widx) (by widx) bc hleast hroom).step ?_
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

theorem range_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book) (h₅ : K 5 = rangeC) :
    RegionSatisfiesContract book sponge K rangeSrc :=
  range_region_of K "mldsa_range" 7856326#64 1048183#64 (by decide) h₅

/-- `rangeC_of` with `n = 32` bounds all 256 polynomial coefficients at `p`. -/
theorem rangeC_of_poly {mem : Heap} {p : Word} {minZ spanZ : Nat}
    (h : rangeC_of minZ spanZ mem p 32#64 [] 0#64) :
    ∀ j, j < 256 → minZ ≤ (polyVal mem p j).toNat ∧ (polyVal mem p j).toNat < minZ + spanZ := by
  have hall := h (by decide)
  have h32 : (32#64 : Word).toNat = 32 := rfl
  rw [h32] at hall
  intro j hj
  by_cases h128 : j < 128
  · rw [polyVal_wd_lo mem p h128]; exact hall (2 * j) (by omega)
  · have hsub : j - 128 < 128 := by omega
    rw [show j = (j - 128) + 128 by omega, polyVal_wd_hi mem p hsub]
    exact hall (2 * (j - 128) + 1) (by omega)

/-- `rangeC` with `n = 32` bounds all 256 polynomial coefficients at `p`. -/
theorem rangeC_poly {mem : Heap} {p : Word} (h : rangeC mem p 32#64 [] 0#64) :
    ∀ j, j < 256 → 7856326 ≤ (polyVal mem p j).toNat ∧ (polyVal mem p j).toNat < 8904509 :=
  rangeC_of_poly h

/-! ## Region 3: `ntt` (8-layer rotated Cooley–Tukey NTT) -/

/-- Upper bound on coefficients after layer `l ≤ 8`: `2^24 + 2^14 + 3 l q` (`< 2^28`). -/
def nttBound (l : Nat) : Nat := 16793600 + l * 25141251

/-- Rotate an 8-bit index left by `l` bits (`0 ≤ l ≤ 8`). -/
def rotl8 (l j : Nat) : Nat := ((j <<< l) ||| (j >>> (8 - l))) % 256

theorem rotl8_zero : ∀ j, j < 256 → rotl8 0 j = j := by decide +kernel
theorem rotl8_eight : ∀ j, j < 256 → rotl8 8 j = j := by decide +kernel

/-- Bit-rotation geometry of layer `l` of FIPS 204 Algorithm 41:
for every `l < 8` and `j < 256`, the lower-half / upper-half partner of `j` maps to `(i, i + 128)`
at layer `l` and `(2 i, 2 i + 1)` at layer `l + 1`, with root index `2^l + i % 2^l`. -/
theorem rotl8_step : ∀ l, l < 8 → ∀ j, j < 256 →
    let len := 128 >>> l
    if j % (2 * len) < len then
      let i := rotl8 l j
      i < 128 ∧ rotl8 l (j + len) = i + 128 ∧ rotl8 (l + 1) j = 2 * i ∧
        i % 2 ^ l = j / (2 * len)
    else
      let i := rotl8 l (j - len)
      i < 128 ∧ rotl8 l j = i + 128 ∧ rotl8 (l + 1) j = 2 * i + 1 ∧
        i % 2 ^ l = j / (2 * len) := by decide +kernel

/-- What a single butterfly `(l, i)` (`l < 8, i < 128`) establishes on `mem` at `base`. -/
def NttButterfly (mem : Heap) (z base : Word) (l i : Nat) : Prop :=
  let x1 := (polyVal mem (base + w64 (128 * l)) i).toNat
  let x2 := (polyVal mem (base + w64 (128 * l)) (i + 128)).toNat
  let y1 := (polyVal mem (base + w64 (128 * (l + 1))) (2 * i)).toNat
  let y2 := (polyVal mem (base + w64 (128 * (l + 1))) (2 * i + 1)).toNat
  let w := (polyVal mem z (2 ^ l + i % 2 ^ l)).toNat
  x1 < nttBound l → x2 < nttBound l →
    y1 < nttBound (l + 1) ∧ y2 < nttBound (l + 1) ∧
    y1 % q = (x1 + w * x2) % q ∧
    y2 % q = (x1 + (q - w * x2 % q)) % q

def nttC : RegionContract := fun mem p o cs _ =>
  ∀ (base : Word) (l : Nat), l < 8 →
    (cs.getD 1 0#64).toNat < 128 → cs.getD 2 0#64 = w64 (2 ^ l) →
    p = base + w64 (128 * l + (cs.getD 1 0#64).toNat) →
    o = base + w64 (128 * (l + 1) + 2 * ((cs.getD 1 0#64).toNat % 64)) →
    RootsOk mem (cs.getD 0 0#64) →
    ∀ l' i', ((l' = l ∧ (cs.getD 1 0#64).toNat ≤ i') ∨ (l < l' ∧ l' < 8)) → i' < 128 →
      NttButterfly mem (cs.getD 0 0#64) base l' i'

private theorem and_pow2_sub_one : ∀ l, l < 8 → ∀ i, i < 128 →
    (w64 i &&& (w64 (2 ^ l) - 1#64)) = w64 (i % 2 ^ l) := by
  decide

private theorem shl1_pow2 : ∀ l, l < 7 →
    w64 (2 ^ l) <<< 1 = w64 (2 ^ (l + 1)) := by
  decide

private theorem ntt_o_step (base : Word) (l i : Nat) (hi : i < 128) :
    (base + w64 (128 * (l + 1) + 2 * (i % 64))) +
      (if i + 1 = 64 then 0xFFFFFFFFFFFFFF82#64 else 2#64) =
      if i + 1 = 128 then base + w64 (128 * (l + 2) + 0)
      else base + w64 (128 * (l + 1) + 2 * ((i + 1) % 64)) := by
  by_cases h64 : i + 1 = 64
  · simp only [h64, show (64 : Nat) ≠ 128 by decide, ite_true, ite_false]
    rw [show i % 64 = 63 by omega, show (64 : Nat) % 64 = 0 by decide, Nat.mul_zero, Nat.add_zero]
    rw [w64_add, BitVec.add_assoc, BitVec.add_assoc (w64 (128 * (l + 1))),
      show w64 (2 * 63) + 0xFFFFFFFFFFFFFF82#64 = 0#64 by decide, BitVec.add_zero]
    simp only [Nat.add_zero]
  · simp only [h64, ite_false]
    by_cases h128 : i + 1 = 128
    · simp only [h128, ite_true]
      rw [show i % 64 = 63 by omega, BitVec.add_assoc, show (2#64 : Word) = w64 2 from rfl,
        ← w64_add, show 128 * (l + 1) + 2 * 63 + 2 = 128 * (l + 2) + 0 by omega]
    · simp only [h128, ite_false]
      rw [BitVec.add_assoc, show (2#64 : Word) = w64 2 from rfl, ← w64_add,
        show 128 * (l + 1) + 2 * (i % 64) + 2 = 128 * (l + 1) + 2 * ((i + 1) % 64) by omega]

set_option maxHeartbeats 600000 in
theorem ntt_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book) (h₃ : K 3 = nttC) :
    RegionSatisfiesContract book sponge K nttSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₃]
  unfold nttProg
  mstep p hp
  mstep o ho
  mstep z hz
  mstep i hi
  mstep h hh
  mstep zero h0
  mstep one h1
  mstep top htop
  mstep last hlast
  mstep hm hhm
  mstep lo hlo
  mstep up hup
  mstep m hm'
  mstep a ha
  mstep c hc
  mstep w hw
  mstep x hx
  refine (bwp_mulRedW (by widx) h0 (by widx) (by widx)).step ?_
  intro t _ _ _ ⟨_, bt, ht⟩
  mstep s hs
  mstep u hu
  mstep d hd
  mstep i₆ hi₆
  mstep half hhalf
  mstep y₁ hy₁
  mstep o₂ ho₂
  mstep y₂ hy₂
  mstep v₁ hv₁
  mstep v₂ hv₂
  mstep uReq1 hreq1
  mstep uReq2 hreq2
  mstep i₁ hi₁
  mstep wrap hwrap
  mstep i' hi'
  mstep h₁ hh₁
  mstep h' hh'
  mstep p' hp'
  mstep c64 hc64
  mstep mid hmid
  mstep back hback
  mstep two htwo
  mstep step hstep
  mstep o' ho'
  mstep fin hfin
  mstep more hmore
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx) (fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl <;> widx) rfl).weaken ?_
  intro ret _ _ _ ⟨_, hnext⟩
  intro base l hl hiLt hhl hpEq hoEq hRoots
  have ep : V p.id = a0 := hp.trans e0
  have eo : V o.id = a1 := ho.trans e1
  have ez : V z.id = cs.getD 0 0#64 := hz.trans (hvc 0 (by decide))
  have ei : V i.id = cs.getD 1 0#64 := hi.trans (hvc 1 (by decide))
  have eh : V h.id = w64 (2 ^ l) := (hh.trans (hvc 2 (by decide))).trans hhl
  let iv := (cs.getD 1 0#64).toNat
  have eiW : V i.id = w64 iv := by
    rw [ei]; exact BitVec.eq_of_toNat_eq (by rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (cs.getD 1 0#64).isLt])
  have hlastB : (V last.id).getLsbD 0 = decide (l = 7) := by
    rw [hlast, eh, htop, maskOf_getLsbD_zero]
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hwEq : V w.id = polyVal mem (cs.getD 0 0#64) (2 ^ l + iv % 2 ^ l) := by
    have elo : V lo.id = w64 (iv % 2 ^ l) := by
      rw [hlo, hhm, eiW, eh, h1]; exact and_pow2_sub_one l hl iv hiLt
    rw [hw, hlastB]
    by_cases h7 : l = 7
    · subst h7
      simp only [decide_true, ite_true]
      dsimp only [W.toConsPtr] at hc
      rw [hc.2, ha, ez, hm', elo, hup, hlastB]
      simp only [decide_true, ite_true, h0, BitVec.add_zero]
      have hmod : iv % 2 ^ 7 = iv := Nat.mod_eq_of_lt hiLt
      rw [hmod, show 2 ^ 7 + iv = iv + 128 by omega, polyVal_hi mem _ hiLt]
    · simp only [h7, decide_false, Bool.false_eq_true, ite_false]
      dsimp only [W.toConsPtr] at hc
      rw [hc.1, ha, ez, hm', elo, hup, hlastB]
      simp only [h7, decide_false, Bool.false_eq_true, ite_false, eh, ← w64_add]
      have hsum : iv % 2 ^ l + 2 ^ l < 128 := by
        have hlt2 : iv % 2 ^ l < 2 ^ l := Nat.mod_lt _ (Nat.two_pow_pos l)
        have hle64 : 2 ^ l ≤ 64 := show 2 ^ l ≤ 2 ^ 6 from Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
        omega
      rw [show iv % 2 ^ l + 2 ^ l = 2 ^ l + iv % 2 ^ l by omega, polyVal_lo mem _ (by omega)]
  dsimp only [W.toConsPtr] at hx hy₁ hy₂
  have hx1 : V x.1.id = polyVal mem (base + w64 (128 * l)) iv := by
    rw [hx.1, ep, hpEq, w64_add, ← BitVec.add_assoc, polyVal_lo mem _ hiLt]
  have hx2 : V x.2.id = polyVal mem (base + w64 (128 * l)) (iv + 128) := by
    rw [hx.2, ep, hpEq, w64_add, ← BitVec.add_assoc, polyVal_hi mem _ hiLt]
  have hhalfB : (V half.id).getLsbD 0 = decide (64 ≤ iv) := by
    rw [hhalf, hi₆, eiW, maskOf_getLsbD_zero]
    have : (w64 iv >>> 6).getLsbD 0 = decide (64 ≤ iv) := by
      simp only [BitVec.getLsbD_ushiftRight, w64, BitVec.getLsbD_ofNat, Nat.add_zero,
        show (6 : Nat) < 64 by decide, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : iv / 2 ^ 6 = if 64 ≤ iv then 1 else 0 := by
        change (cs.getD 1 0#64).toNat / 64 = if 64 ≤ (cs.getD 1 0#64).toNat then 1 else 0
        split <;> omega
      rw [hdiv]
      by_cases h64 : 64 ≤ iv <;> simp [h64]
    exact this
  have hv1Eq : V v₁.id = polyVal mem (base + w64 (128 * (l + 1))) (2 * iv) := by
    rw [hv₁, hhalfB]
    by_cases h64 : 64 ≤ iv
    · simp only [h64, decide_true, ite_true, hy₁.2, eo, hoEq, w64_add, ← BitVec.add_assoc]
      rw [show 2 * iv = (2 * (iv % 64)) + 128 by omega, polyVal_hi mem _ (by omega)]
    · simp only [h64, decide_false, Bool.false_eq_true, ite_false, hy₁.1, eo, hoEq, w64_add, ← BitVec.add_assoc]
      rw [show iv % 64 = iv by omega, polyVal_lo mem _ (by omega)]
  have hv2Eq : V v₂.id = polyVal mem (base + w64 (128 * (l + 1))) (2 * iv + 1) := by
    rw [hv₂, hhalfB]
    by_cases h64 : 64 ≤ iv
    · simp only [h64, decide_true, ite_true]
      rw [hy₂.2, ho₂, eo, hoEq, BitVec.add_assoc, show (1#64 : Word) = w64 1 from rfl, ← w64_add,
        show 128 * (l + 1) + 2 * (iv % 64) + 1 = 128 * (l + 1) + (2 * (iv % 64) + 1) by omega,
        w64_add, ← BitVec.add_assoc, show 2 * iv + 1 = (2 * (iv % 64) + 1) + 128 by omega,
        polyVal_hi mem _ (by omega)]
    · simp only [h64, decide_false, Bool.false_eq_true, ite_false]
      rw [hy₂.1, ho₂, eo, hoEq, BitVec.add_assoc, show (1#64 : Word) = w64 1 from rfl, ← w64_add,
        show 128 * (l + 1) + 2 * (iv % 64) + 1 = 128 * (l + 1) + (2 * iv + 1) by omega,
        w64_add, ← BitVec.add_assoc, polyVal_lo mem _ (by omega)]
  have hcur : NttButterfly mem (cs.getD 0 0#64) base l iv := by
    intro hbx1 hbx2
    have hroot := hRoots (2 ^ l + iv % 2 ^ l) (by
      have hlt2 := Nat.mod_lt iv (Nat.two_pow_pos l)
      have hle128 : 2 ^ l ≤ 128 := show 2 ^ l ≤ 2 ^ 7 from Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      omega)
    have hprod : (V w.id).toNat * (V x.2.id).toNat < 9007199254740992 := by
      rw [hwEq, hx2]
      have hbl : nttBound l ≤ nttBound 7 := by unfold nttBound; omega
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega : (polyVal mem (cs.getD 0 0#64) (2 ^ l + iv % 2 ^ l)).toNat ≤ 16793600)
        (by omega : (polyVal mem (base + w64 (128 * l)) (iv + 128)).toNat ≤ nttBound 7)) (by decide)
    have hmul := ht (by rw [hwEq]; omega) hprod
    rw [hwEq, hx2] at hmul
    have hsN : (V s.id).toNat = (polyVal mem (base + w64 (128 * l)) iv).toNat + (V t.id).toNat := by
      rw [hs, hx1, BitVec.toNat_add]
      have : nttBound l ≤ nttBound 7 := by unfold nttBound; omega
      exact Nat.mod_eq_of_lt (by unfold nttBound at *; omega)
    have huN : (V u.id).toNat = (polyVal mem (base + w64 (128 * l)) iv).toNat + 25141251 := by
      rw [hu, hx1, BitVec.toNat_add]
      have : (25141251#64 : Word).toNat = 25141251 := rfl
      rw [this]
      have : nttBound l ≤ nttBound 7 := by unfold nttBound; omega
      exact Nat.mod_eq_of_lt (by unfold nttBound at *; omega)
    have hdN : (V d.id).toNat = (polyVal mem (base + w64 (128 * l)) iv).toNat + 25141251 - (V t.id).toNat := by
      rw [hd, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, huN]; omega), huN]
    rw [← hv1Eq, ← hv2Eq, hreq1, hreq2, hsN, hdN]
    refine ⟨by unfold nttBound at *; omega, by unfold nttBound at *; omega, ?_, ?_⟩
    · unfold q; rw [Nat.add_mod, hmul.2, ← Nat.add_mod]
    · have htq : (V t.id).toNat % q = (polyVal mem (cs.getD 0 0#64) (2 ^ l + iv % 2 ^ l)).toNat *
          (polyVal mem (base + w64 (128 * l)) (iv + 128)).toNat % q := hmul.2
      generalize (polyVal mem (base + w64 (128 * l)) iv).toNat = X1 at *
      generalize (V t.id).toNat = T at *
      generalize (polyVal mem (cs.getD 0 0#64) (2 ^ l + iv % 2 ^ l)).toNat *
          (polyVal mem (base + w64 (128 * l)) (iv + 128)).toNat = P at *
      unfold q at *; omega
  intro l' idx' hord hi'lt
  by_cases hsame : l' = l ∧ idx' = iv
  · rcases hsame with ⟨rfl, rfl⟩
    exact hcur
  · have hi1N : (V i₁.id).toNat = iv + 1 := by
      rw [hi₁, ei, h1, BitVec.toNat_add]
      have : (1#64 : Word).toNat = 1 := rfl
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hwrapB : (V wrap.id).getLsbD 0 = decide (iv + 1 = 128) := by
      rw [hwrap, htop, maskOf_getLsbD_zero]
      by_cases hw : iv + 1 = 128
      · simp only [hw, decide_true, decide_eq_true_eq]
        exact BitVec.eq_of_toNat_eq (by rw [hi1N, hw]; rfl)
      · simp only [hw, decide_false, decide_eq_false_iff_not]
        intro heq; exact hw (by rw [← hi1N, heq]; rfl)
    have hmidB : (V mid.id).getLsbD 0 = decide (iv + 1 = 64) := by
      rw [hmid, hc64, maskOf_getLsbD_zero]
      by_cases hm : iv + 1 = 64
      · simp only [hm, decide_true, decide_eq_true_eq]
        exact BitVec.eq_of_toNat_eq (by rw [hi1N, hm]; rfl)
      · simp only [hm, decide_false, decide_eq_false_iff_not]
        intro heq; exact hm (by rw [← hi1N, heq]; rfl)
    have hnotFin : ¬ (iv + 1 = 128 ∧ l = 7) := by
      rintro ⟨h128, rfl⟩
      rcases hord with ⟨rfl, hle⟩ | ⟨hlt, hlt8⟩ <;> omega
    have hmT : (V more.id).getLsbD 0 = true := by
      rw [hmore, hfin, BitVec.getLsbD_not, BitVec.getLsbD_and, hwrapB, hlastB]
      simp only [show (0 : Nat) < 64 by decide, decide_true, Bool.true_and]
      by_cases h128 : iv + 1 = 128 <;> by_cases h7 : l = 7 <;> simp_all
    obtain ⟨_, _, hcall⟩ := hnext hmT
    have hrec := hcall rfl
    have hr3 : (cNtt).toNat = 3 := rfl
    rw [hr3, h₃] at hrec
    dsimp only at hrec
    have ho'eq : V o'.id = if iv + 1 = 128 then base + w64 (128 * (l + 2) + 0)
        else base + w64 (128 * (l + 1) + 2 * ((iv + 1) % 64)) := by
      rw [ho', eo, hoEq, hstep, hmidB, hback, htwo]
      simp only [decide_eq_true_eq]
      exact ntt_o_step base l iv hiLt
    have hp'eq : V p'.id = base + w64 (128 * l + iv + 1) := by
      rw [hp', ep, hpEq, BitVec.add_assoc, show (1#64 : Word) = w64 1 from rfl, ← w64_add]
    have hcs0 : (vs V [z, i', h']).getD 0 0#64 = cs.getD 0 0#64 := ez
    have hcs1 : (vs V [z, i', h']).getD 1 0#64 = V i'.id := rfl
    have hcs2 : (vs V [z, i', h']).getD 2 0#64 = V h'.id := rfl
    by_cases h128 : iv + 1 = 128
    · have hl7 : l < 7 := by omega
      have hi'eq : V i'.id = 0#64 := by rw [hi', hwrapB, decide_eq_true h128]; simp [h0]
      have hh'eq : V h'.id = w64 (2 ^ (l + 1)) := by
        rw [hh', hwrapB, decide_eq_true h128]; simp only [ite_true, hh₁, eh]
        exact shl1_pow2 l hl7
      have hres := hrec base (l + 1) (by omega)
        (by rw [hcs1, hi'eq]; decide)
        (by rw [hcs2, hh'eq])
        (by rw [hp'eq, hcs1, hi'eq, show (0#64 : Word).toNat = 0 from rfl, show 128 * l + iv + 1 = 128 * (l + 1) + 0 by omega])
        (by rw [ho'eq, ite_eq_left h128, hcs1, hi'eq, show (0#64 : Word).toNat = 0 from rfl])
        (by rw [hcs0]; exact hRoots)
      rw [hcs0] at hres
      refine hres l' idx' ?_ hi'lt
      rcases hord with ⟨rfl, hle⟩ | ⟨hlt, hlt8⟩
      · omega
      · by_cases he : l' = l + 1
        · exact .inl ⟨he, by rw [hcs1, hi'eq]; exact Nat.zero_le _⟩
        · exact .inr ⟨by omega, hlt8⟩
    · have hi'eq : V i'.id = V i₁.id := by rw [hi', hwrapB, decide_eq_false h128]; simp
      have hh'eq : V h'.id = w64 (2 ^ l) := by rw [hh', hwrapB, decide_eq_false h128]; simp [eh]
      have hres := hrec base l hl
        (by rw [hcs1, hi'eq, hi1N]; omega)
        (by rw [hcs2, hh'eq])
        (by rw [hp'eq, hcs1, hi'eq, hi1N, Nat.add_assoc])
        (by rw [ho'eq, ite_eq_right h128, hcs1, hi'eq, hi1N])
        (by rw [hcs0]; exact hRoots)
      rw [hcs0] at hres
      refine hres l' idx' ?_ hi'lt
      rcases hord with ⟨rfl, hle⟩ | ⟨hlt, hlt8⟩
      · exact .inl ⟨rfl, by rw [hcs1, hi'eq, hi1N]; omega⟩
      · exact .inr ⟨hlt, hlt8⟩

/-- **8-layer NTT soundness:** given `RootsOk mem z`, `nttC` from `(base, base + 128, [z, 0, 1])`,
and input coefficients `< 16793600`, layer 8 at `base + 1024` holds `Dsig.Emit.MlDsa.ntt` mod `q`
with coefficients `< nttBound 8` (`< 2 ^ 28`). -/
theorem ntt_sound_of_nttC {mem : Heap} {z base : Word} (hRoots : RootsOk mem z)
    (hntt : nttC mem base (base + 128#64) [z, 0#64, 1#64] 0#64)
    (hin : ∀ j, j < 256 → (polyVal mem base j).toNat < 16793600) :
    ∀ j, j < 256 →
      (polyVal mem (base + 1024#64) j).toNat < nttBound 8 ∧
      (polyVal mem (base + 1024#64) j).toNat % q =
        (ntt (tab fun k => (polyVal mem base k).toNat)).getD j 0 := by
  have hall : ∀ l i, l < 8 → i < 128 → NttButterfly mem z base l i := by
    intro l i hl hi
    have h := hntt base 0 (by decide) (by simp) rfl
      (by simp [w64]) (by simp [w64]) hRoots l i
      (by
        by_cases hz : l = 0
        · exact .inl ⟨hz, by simp⟩
        · exact .inr ⟨by omega, hl⟩) hi
    exact h
  have hlayer : ∀ l, l ≤ 8 → ∀ j, j < 256 →
      (polyVal mem (base + w64 (128 * l)) (rotl8 l j)).toNat < nttBound l ∧
      (polyVal mem (base + w64 (128 * l)) (rotl8 l j)).toNat % q =
        (nttUpTo l (tab fun k => (polyVal mem base k).toNat)).getD j 0 % q := by
    intro l
    induction l with
    | zero =>
      intro _ j hj
      rw [rotl8_zero j hj, Nat.mul_zero, show base + w64 0 = base by simp [w64]]
      refine ⟨hin j hj, ?_⟩
      simp only [nttUpTo, tab_getD _ hj]
    | succ l ih =>
      intro hl j hj
      have ihL := ih (by omega)
      have hrot := rotl8_step l (by omega) j hj
      simp only [nttUpTo, nttLayer, tab_getD _ hj]
      rw [← nttStep_congr l (by omega)
        (fun k => (polyVal mem (base + w64 (128 * l)) (rotl8 l k)).toNat)
        (fun k => (nttUpTo l (tab fun m => (polyVal mem base m).toNat)).getD k 0)
        (fun k hk => (ihL k hk).2) j hj]
      by_cases hr : j % (2 * (128 >>> l)) < 128 >>> l
      · simp only [hr, ite_true] at hrot
        obtain ⟨hiLt, hhi, hnext, hmod⟩ := hrot
        have hjl : j + (128 >>> l) < 256 := by
          have hl7 := Dsig.Emit.MlDsa.layer_consts l (by omega)
          exact Dsig.Emit.MlDsa.idx_lo_lt hl7.2.2.1 hl7.2.2.2 hj hr
        have hbf := hall l (rotl8 l j) (by omega) hiLt (ihL j hj).1 (by rw [← hhi]; exact (ihL _ hjl).1)
        have hrt := hRoots (2 ^ l + rotl8 l j % 2 ^ l) (by
          have h1 := Nat.mod_lt (rotl8 l j) (Nat.two_pow_pos l)
          have h2 : 2 ^ l ≤ 128 := show 2 ^ l ≤ 2 ^ 7 from Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
          omega)
        rw [hnext]
        refine ⟨hbf.1, ?_⟩
        rw [hbf.2.2.1, nttStep_lo l _ j hr, Nat.mod_mod, hhi, hmod]
        rw [hmod] at hrt
        have hmul : (polyVal mem z (2 ^ l + j / (2 * (128 >>> l)))).toNat *
            (polyVal mem (base + w64 (128 * l)) (rotl8 l j + 128)).toNat % q =
            zeta (2 ^ l + j / (2 * (128 >>> l))) *
            (polyVal mem (base + w64 (128 * l)) (rotl8 l j + 128)).toNat % q := by
          conv => lhs; rw [Nat.mul_mod, hrt.2, ← Nat.mod_eq_of_lt (Dsig.Emit.MlDsa.zeta_lt _), ← Nat.mul_mod]
        rw [Nat.add_mod, hmul, ← Nat.add_mod]
      · simp only [hr, ite_false] at hrot
        obtain ⟨hiLt, hhi, hnext, hmod⟩ := hrot
        have hjge : 128 >>> l ≤ j := by
          have hl7 := Dsig.Emit.MlDsa.layer_consts l (by omega)
          exact (Dsig.Emit.MlDsa.idx_hi hl7.2.2.1 (by omega)).2.2
        have hjml : j - (128 >>> l) < 256 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj
        have hbf := hall l (rotl8 l (j - (128 >>> l))) (by omega) hiLt
          (ihL _ hjml).1 (by rw [← hhi]; exact (ihL j hj).1)
        have hrt := hRoots (2 ^ l + rotl8 l (j - (128 >>> l)) % 2 ^ l) (by
          have h1 := Nat.mod_lt (rotl8 l (j - (128 >>> l))) (Nat.two_pow_pos l)
          have h2 : 2 ^ l ≤ 128 := show 2 ^ l ≤ 2 ^ 7 from Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
          omega)
        rw [hnext]
        refine ⟨hbf.2.1, ?_⟩
        rw [hbf.2.2.2, nttStep_hi l _ j hr, Nat.mod_mod, hhi, hmod]
        rw [hmod] at hrt
        have hmul : (polyVal mem z (2 ^ l + j / (2 * (128 >>> l)))).toNat *
            (polyVal mem (base + w64 (128 * l)) (rotl8 l (j - (128 >>> l)) + 128)).toNat % q =
            zeta (2 ^ l + j / (2 * (128 >>> l))) *
            (polyVal mem (base + w64 (128 * l)) (rotl8 l (j - (128 >>> l)) + 128)).toNat % q := by
          conv => lhs; rw [Nat.mul_mod, hrt.2, ← Nat.mod_eq_of_lt (Dsig.Emit.MlDsa.zeta_lt _), ← Nat.mul_mod]
        rw [hmul]
  intro j hj
  obtain ⟨h1, h2⟩ := hlayer 8 (Nat.le_refl 8) j hj
  rw [rotl8_eight j hj] at h1 h2
  have hlt := nttUpTo_lt (tab fun k => (polyVal mem base k).toNat) 8 j (by decide)
  rw [Nat.mod_eq_of_lt hlt] at h2
  exact ⟨h1, h2⟩

/-! ## Region 4: `ntts` (18 polynomials, with `range` on the first 5) -/

/-- A polynomial at `base` whose layer 8 at `base + 1024` equals `ntt` whenever its layer 0 is `< 16793600`. -/
def NttDone (mem : Heap) (base : Word) : Prop :=
  (∀ j, j < 256 → (polyVal mem base j).toNat < 16793600) →
    ∀ j, j < 256 →
      (polyVal mem (base + 1024#64) j).toNat < nttBound 8 ∧
      (polyVal mem (base + 1024#64) j).toNat % q =
        (ntt (tab fun k => (polyVal mem base k).toNat)).getD j 0

def nttsC_of (nonZ minZ spanZ : Nat) : RegionContract := fun mem p n cs _ =>
  n ≠ 0#64 → RootsOk mem (cs.getD 0 0#64) →
    ∀ k, k < n.toNat →
      NttDone mem (p + w64 (1152 * k)) ∧
      (nonZ < n.toNat - k → ∀ j, j < 256 →
        minZ ≤ (polyVal mem (p + w64 (1152 * k)) j).toNat ∧
        (polyVal mem (p + w64 (1152 * k)) j).toNat < minZ + spanZ)

def nttsC : RegionContract := nttsC_of 13 7856326 1048183

theorem ntts_region_of {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (name : String) (nonZ : Word) (minZ spanZ : Nat)
    (h₃ : K 3 = nttC) (h₄ : K 4 = nttsC_of nonZ.toNat minZ spanZ)
    (h₅ : K 5 = rangeC_of minZ spanZ) :
    RegionSatisfiesContract book sponge K (SemM.regionC 4 name 1 1 (nttsProg nonZ)) := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₄]
  unfold nttsProg
  mstep p hp
  mstep n hn
  mstep z hz
  mstep zero h0
  mstep one h1
  mstep others hothers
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
    · intro hnonZ
      have hofT : (V ofZ.id).getLsbD 0 = true := by
        rw [hofZ, hothers, en, maskOf_getLsbD_zero, decide_eq_true_eq]
        exact hnonZ
      have hcr := hcallR (by simp [hofT]) rfl
      have hr5 : (cRange).toNat = 5 := rfl
      rw [hkr, hr5, h₅, ep, hr32] at hcr
      exact rangeC_of_poly hcr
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
    refine ⟨hres.1, fun hnonZ => hres.2 (by omega)⟩

theorem ntts_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (h₃ : K 3 = nttC) (h₄ : K 4 = nttsC) (h₅ : K 5 = rangeC) :
    RegionSatisfiesContract book sponge K nttsSrc :=
  ntts_region_of K "mldsa_ntts" 13#64 7856326 1048183 h₃ h₄ h₅

#assert_std_axioms zeta_region rootsOk_of_zetaC range_region_of range_region ntt_region ntt_sound_of_nttC ntts_region_of ntts_region

end PanZk.Zkvm.MlDsaBook
