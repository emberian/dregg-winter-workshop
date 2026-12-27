-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryQuorumCert1024.Horner
import PanZk.Zkvm.DirectoryQuorumCert1024.Ntt56
import PanZk.Zkvm.MlDsaBook.Ntt

/-!
# The roots and the transform: regions 20, 21 and 22

* Region `20` (`zetaSrc`): the table at `arg0` holds the 256 roots `zeta56`, each below `qC`
  (`zetaC`, `rootsOk_of_zetaC`). The first root is required to be `1` by the region itself.
* Region `21` (`nttSrc`): a butterfly of a layer (`nttC`, `NttButterfly56`). A coefficient is below
  `(2 l + 1) qC` after `l` layers. `ntt_sound_of_nttC`: the eighth layer of a polynomial whose
  coefficients are canonical is `ntt56` of it modulo `qC`, below `17 qC`.
* Region `22` (`nttsSrc`): `arg1` polynomials, a carried number of cells apart (`nttsC`).

The proofs are those of `MlDsaBook.Ntt` for its regions `2`, `3` and `4`, with the product by
`bwp_mulQ56` in place of `bwp_mulRedW` and the congruences modulo `qC`. The cells of a polynomial
(`polyVal`), the rotation of an index by a layer (`rotl8`, `rotl8_step`) and the rule of `factorW`
mention no modulus and are imported from there.
-/

namespace PanZk.Zkvm.QuorumCertBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.SolanaSquared.Book (Word w64)
open PanZk.Zkvm.MlDsaBook (vs wd w64_add polyVal polyVal_lo polyVal_hi bwp_factorW factorEval rotl8
  rotl8_zero rotl8_eight rotl8_step lanes_left bwp_loopW)
open PanZk.Zkvm.QuorumCert (qC zeta56 zeta56_lt ntt56 ntt56UpTo ntt56Layer ntt56Step ntt56Step_lo
  ntt56Step_hi ntt56Step_congr ntt56UpTo_lt)
open Dsig.Emit.MlDsa (tab tab_getD)

set_option autoImplicit false

/-! ## Words that differ by `0` or `q` -/

theorem qcW_toNat : (qcW : Word).toNat = 72057560751931393 := rfl

/-- A word below `q` that differs from one below `2 q` by `0` or `q` is its residue. -/
theorem sub_zero_or_q {t x : Word} (hx : x.toNat < 72057560751931393)
    (ht : t.toNat < 144115121503862786) (h : t - x = 0#64 ∨ t - x = qcW) :
    x.toNat = t.toNat % 72057560751931393 := by
  rcases h with h | h
  · have e := congrArg BitVec.toNat h
    rw [BitVec.toNat_sub] at e
    have z0 : (0#64 : Word).toNat = 0 := rfl
    rw [z0] at e
    omega
  · have e := congrArg BitVec.toNat h
    rw [BitVec.toNat_sub, qcW_toNat] at e
    omega

/-! ## Region 20: the roots -/

/-- `psi56 ^ (2 ^ (7 - k)) mod qC`: what takes the roots below `2^k` to those from `2^k` on. -/
def factorNat56 : Nat → Nat
  | 0 => 29405106274107139
  | 1 => 10121745208262018
  | 2 => 50798108973037284
  | 3 => 4837374990290313
  | 4 => 4110419124543547
  | 5 => 14767239558307979
  | 6 => 9756870722742419
  | _ => 27052943967158448

theorem factorNat56_lt (k : Nat) : factorNat56 k < 72057560751931393 := by
  unfold factorNat56
  split <;> decide

theorem zeta56_factor : ∀ k, k < 8 → ∀ r, r < 2 ^ k →
    zeta56 (r + 2 ^ k) = factorNat56 k * zeta56 r % qC := by decide +kernel

theorem factorEval_pow2_56 : ∀ k, k < 8 →
    factorEval (w64 (2 ^ k)) factors56 0#64 = w64 (factorNat56 k) := by decide

/-- The table at `z` holds the roots. -/
def RootsOk56 (mem : Heap) (z : Word) : Prop :=
  ∀ m, m < 256 → (polyVal mem z m).toNat = zeta56 m

/-- What the lanes from the stride `2^k` and the offset `r` on establish. -/
def ZetaChain56 (mem : Heap) (z : Word) (k r : Nat) : Prop :=
  ∀ k' r', ((k' = k ∧ r ≤ r') ∨ k' < k) → r' < 2 ^ k' →
    (polyVal mem z r').toNat < qC →
    (polyVal mem z (r' + 2 ^ k')).toNat < qC ∧
    (polyVal mem z (r' + 2 ^ k')).toNat = factorNat56 k' * (polyVal mem z r').toNat % qC

def zetaC : RegionContract := fun mem z r cs _ =>
  ∀ k, k < 8 → cs.getD 0 0#64 = w64 (2 ^ k) → r.toNat < 2 ^ k →
    (k = 7 → r = 0#64 → (mem z).1 = 1#64) ∧ ZetaChain56 mem z k r.toNat

theorem zeta_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (h₂₀ : K 20 = zetaC) : RegionSatisfiesContract book sponge K zetaSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₂₀]
  unfold zetaProg
  mstep z hz
  mstep r hr
  mstep h hh
  mstep zero h0
  mstep one h1
  mstep top htop
  mstep qc hqc
  mstep first hfirst
  mstep a ha
  mstep c hc
  refine (bwp_factorW factors56 (by widx) (by widx) (by decide)).step ?_
  intro g _ _ _ ⟨_, bg, hg⟩
  refine (bwp_mulQ56 (by widx) h0 (by widx) (by widx)).step ?_
  intro t _ _ _ ⟨_, bt, ht⟩
  mstep later hlater
  mstep b hb
  refine bwp_withGuard_bind (by widx) fun g' _ _ _ _ => ?_
  refine (bwp_consReadW (by widx)).weaken ?_
  intro d _ _ _ ⟨_, bd1, bd2, hd, _⟩
  mstep x hx
  mstep uLt hxlt
  mstep e he
  refine (bwp_zeroModW (by widx) (by widx) (by widx) h0 hqc).step ?_
  intro ok _ _ _ ⟨_, bok, hok⟩
  mstep uReq hreq
  mstep r₀ hr₀
  mstep init hinit
  refine bwp_withGuard_bind (by widx) fun g'' _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by widx) (by widx))).weaken ?_
  intro _ _ _ _ ⟨_, _, hone⟩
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
  have hpow : 2 ^ k ≤ 128 :=
    show 2 ^ k ≤ 2 ^ 7 from Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  have erW : a1 = w64 a1.toNat :=
    BitVec.eq_of_toNat_eq (by rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt a1.isLt])
  dsimp only [W.toConsPtr] at hc
  have hc1 : V c.1.id = polyVal mem a0 a1.toNat := by
    rw [hc.1, ha, ez, er]; conv => lhs; rw [erW]
    exact (polyVal_lo mem a0 (by omega)).symm
  have hfirstB : (V first.id).getLsbD 0 = decide (k = 7) := by
    rw [hfirst, eh, htop, maskOf_getLsbD_zero]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨fun h7 hr0 => ?_, ?_⟩
  · -- The first root is `1`.
    have hf1 : (V first.id).getLsbD 0 = true := hfirstB.trans (decide_eq_true h7)
    have hr1 : (V r₀.id).getLsbD 0 = true := by
      rw [hr₀, maskOf_getLsbD_zero]
      exact decide_eq_true (by rw [er, h0]; exact hr0)
    have hinitT : (true && (V init.id).getLsbD 0) = true := by
      simp only [hinit, BitVec.getLsbD_and, hf1, hr1, Bool.and_self]
    have h1' := hone hinitT
    rw [hc.1, ha, ez, er, hr0, BitVec.add_zero, h1] at h1'
    exact h1'
  have eg : V g.id = w64 (factorNat56 k) := by
    rw [hg, eh, h0, factorEval_pow2_56 k hk]
  have egN : (V g.id).toNat = factorNat56 k := by
    have hlt := factorNat56_lt k
    rw [eg, w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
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
        have : 2 ^ k ≤ 64 :=
          show 2 ^ k ≤ 2 ^ 6 from Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
        omega
      exact (polyVal_lo mem a0 hlt128).symm
  have hxq : (V x.id).toNat < 72057560751931393 := by
    rw [hqc] at hxlt; exact hxlt
  have hcur : (polyVal mem a0 a1.toNat).toNat < qC →
      (polyVal mem a0 (a1.toNat + 2 ^ k)).toNat < qC ∧
      (polyVal mem a0 (a1.toNat + 2 ^ k)).toNat =
        factorNat56 k * (polyVal mem a0 a1.toNat).toNat % qC := by
    intro hsmall
    have hsmall' : (polyVal mem a0 a1.toNat).toNat < 72057560751931393 := hsmall
    rw [← hxEq]
    have hres := ht (by rw [hc1]; omega)
    have hz := hok hreq
    rw [he] at hz
    have hsub := sub_zero_or_q hxq (by have := hres.1; omega) hz
    have hf56 : factorNat56 k < 2 ^ 56 := Nat.lt_of_lt_of_le (factorNat56_lt k) (by decide)
    refine ⟨hxq, ?_⟩
    show (V x.id).toNat = factorNat56 k * (polyVal mem a0 a1.toNat).toNat % 72057560751931393
    rw [hsub, hres.2, egN, Nat.mod_eq_of_lt hf56, hc1]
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
          Nat.mod_eq_of_lt (by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show k - 1 ≤ 7 by omega); omega)]
        conv => lhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]
        exact Nat.mul_div_cancel _ (by decide)
      have hne0 : V h'.id ≠ 0#64 := by
        intro hz
        have := congrArg BitVec.toNat (hh'eq.symm.trans hz)
        rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show k - 1 ≤ 7 by omega); omega)] at this
        have hpos : 0 < 2 ^ (k - 1) := Nat.two_pow_pos _
        have : (0#64 : Word).toNat = 0 := rfl
        omega
      have hmT : (V more.id).getLsbD 0 = true := by
        rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact hne0
      obtain ⟨_, _, hcall⟩ := hnext hmT
      have hrec := hcall rfl
      have hr20 : (cZeta).toNat = 20 := rfl
      rw [hr20, h₂₀] at hrec
      dsimp only at hrec
      have hr'0 : V r'.id = 0#64 := by rw [hr', hwrapB, decide_eq_true hw]; simp [h0]
      have hch := (hrec (k - 1) (by omega) (by simpa [vs] using hh'eq)
        (by rw [hr'0]; exact Nat.two_pow_pos _)).2
      rw [ez] at hch
      refine hch k' r'' ?_ hr''lt hsmall
      by_cases he' : k' = k - 1
      · exact .inl ⟨he', by rw [hr'0]; exact Nat.zero_le _⟩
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
      have hr20 : (cZeta).toNat = 20 := rfl
      rw [hr20, h₂₀] at hrec
      dsimp only at hrec
      have hr'eq : V r'.id = V r₁.id := by rw [hr', hwrapB, decide_eq_false hw]; simp
      have hch := (hrec k hk (by simpa [vs] using hh'eq) (by rw [hr'eq, er1N]; omega)).2
      rw [ez, hr'eq, er1N] at hch
      refine hch k' r'' ?_ hr''lt hsmall
      rcases hord with ⟨rfl, hle⟩ | hlt
      · exact .inl ⟨rfl, by omega⟩
      · exact .inr hlt

/-- From the first lane on, the table holds the roots. -/
theorem rootsOk_of_zetaC {mem : Heap} {z : Word} (hzeta : zetaC mem z 0#64 [128#64] 0#64) :
    RootsOk56 mem z := by
  obtain ⟨hone, hchain⟩ := hzeta 7 (by decide) rfl (by decide)
  have h0 : (mem z).1 = 1#64 := hone rfl rfl
  intro m hm
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hz : m = 0
    · subst hz
      have hp0 : polyVal mem z 0 = 1#64 := by
        rw [polyVal_lo mem z (by decide), show w64 0 = 0#64 from rfl, BitVec.add_zero, h0]
      rw [hp0]
      decide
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
      have hrlt : m - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ] at hhi; omega
      have hrm : m - 2 ^ k < m := by have := Nat.two_pow_pos k; omega
      have hprev := ih (m - 2 ^ k) hrm (by omega)
      have hstep := hchain k (m - 2 ^ k) (by
        by_cases h7 : k = 7
        · exact .inl ⟨h7, Nat.zero_le _⟩
        · exact .inr (by omega))
        hrlt (by rw [hprev]; exact zeta56_lt _)
      rw [show m - 2 ^ k + 2 ^ k = m by omega] at hstep
      rw [hstep.2, hprev]
      have hf := zeta56_factor k hk (m - 2 ^ k) hrlt
      rw [show m - 2 ^ k + 2 ^ k = m by omega] at hf
      exact hf.symm

/-! ## Region 21: a butterfly -/

/-- A bound of a coefficient after `l` layers: `(2 l + 1) qC`. -/
def nttBound56 (l : Nat) : Nat := (2 * l + 1) * 72057560751931393

/-- What the butterfly `i` of the layer `l` establishes. -/
def NttButterfly56 (mem : Heap) (z base : Word) (l i : Nat) : Prop :=
  let x1 := (polyVal mem (base + w64 (128 * l)) i).toNat
  let x2 := (polyVal mem (base + w64 (128 * l)) (i + 128)).toNat
  let y1 := (polyVal mem (base + w64 (128 * (l + 1))) (2 * i)).toNat
  let y2 := (polyVal mem (base + w64 (128 * (l + 1))) (2 * i + 1)).toNat
  let w := (polyVal mem z (2 ^ l + i % 2 ^ l)).toNat
  x1 < nttBound56 l →
    y1 < nttBound56 (l + 1) ∧ y2 < nttBound56 (l + 1) ∧
    y1 % qC = (x1 + w * x2) % qC ∧
    y2 % qC = (x1 + (qC - w * x2 % qC)) % qC

def nttC : RegionContract := fun mem p o cs _ =>
  ∀ (base : Word) (l : Nat), l < 8 →
    (cs.getD 1 0#64).toNat < 128 → cs.getD 2 0#64 = w64 (2 ^ l) →
    p = base + w64 (128 * l + (cs.getD 1 0#64).toNat) →
    o = base + w64 (128 * (l + 1) + 2 * ((cs.getD 1 0#64).toNat % 64)) →
    RootsOk56 mem (cs.getD 0 0#64) →
    ∀ l' i', ((l' = l ∧ (cs.getD 1 0#64).toNat ≤ i') ∨ (l < l' ∧ l' < 8)) → i' < 128 →
      NttButterfly56 mem (cs.getD 0 0#64) base l' i'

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
theorem ntt_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (h₂₁ : K 21 = nttC) : RegionSatisfiesContract book sponge K nttSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₂₁]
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
  refine (bwp_fold56W (by widx)).step ?_
  intro v _ _ _ ⟨_, bv, hv⟩
  refine (bwp_mulQ56 (by widx) h0 (by widx) (by widx)).step ?_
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
    rw [ei]
    exact BitVec.eq_of_toNat_eq
      (by rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (cs.getD 1 0#64).isLt])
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
        have hle64 : 2 ^ l ≤ 64 :=
          show 2 ^ l ≤ 2 ^ 6 from Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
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
    · simp only [h64, decide_false, Bool.false_eq_true, ite_false, hy₁.1, eo, hoEq, w64_add,
        ← BitVec.add_assoc]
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
  have hcur : NttButterfly56 mem (cs.getD 0 0#64) base l iv := by
    intro hbx1
    have hroot := hRoots (2 ^ l + iv % 2 ^ l) (by
      have hlt2 := Nat.mod_lt iv (Nat.two_pow_pos l)
      have hle128 : 2 ^ l ≤ 128 :=
        show 2 ^ l ≤ 2 ^ 7 from Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      omega)
    have hwlt : (V w.id).toNat < 72057560751931393 := by
      rw [hwEq, hroot]; exact zeta56_lt _
    have lx2 := (V x.2.id).isLt
    have hvlt : (V v.id).toNat < 144115188075855872 := by
      have := fold56N_lt (x := (V x.2.id).toNat) (by omega)
      rw [hv]; omega
    have hmul := ht hvlt
    have htlt := hmul.1
    have htmod : (V t.id).toNat % 72057560751931393 =
        (polyVal mem (cs.getD 0 0#64) (2 ^ l + iv % 2 ^ l)).toNat *
          (polyVal mem (base + w64 (128 * l)) (iv + 128)).toNat % 72057560751931393 := by
      rw [hmul.2, Nat.mod_eq_of_lt (show (V w.id).toNat < 2 ^ 56 from
        Nat.lt_of_lt_of_le hwlt (by decide)), Nat.mul_mod, hv, fold56N_mod, ← Nat.mul_mod, hwEq, hx2]
    have hb7 : nttBound56 l ≤ nttBound56 7 := by unfold nttBound56; omega
    have hsN : (V s.id).toNat = (polyVal mem (base + w64 (128 * l)) iv).toNat + (V t.id).toNat := by
      rw [hs, hx1, BitVec.toNat_add]
      exact Nat.mod_eq_of_lt (by unfold nttBound56 at *; omega)
    have huN : (V u.id).toNat =
        (polyVal mem (base + w64 (128 * l)) iv).toNat + 144115121503862786 := by
      rw [hu, hx1, BitVec.toNat_add]
      have : (twoQW : Word).toNat = 144115121503862786 := rfl
      rw [this]
      exact Nat.mod_eq_of_lt (by unfold nttBound56 at *; omega)
    have hdN : (V d.id).toNat =
        (polyVal mem (base + w64 (128 * l)) iv).toNat + 144115121503862786 - (V t.id).toNat := by
      rw [hd, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, huN]; omega), huN]
    rw [← hv1Eq, ← hv2Eq, hreq1, hreq2, hsN, hdN]
    refine ⟨by unfold nttBound56 at *; omega, by unfold nttBound56 at *; omega, ?_, ?_⟩
    · show ((polyVal mem (base + w64 (128 * l)) iv).toNat + (V t.id).toNat) % 72057560751931393 =
        ((polyVal mem (base + w64 (128 * l)) iv).toNat +
          (polyVal mem (cs.getD 0 0#64) (2 ^ l + iv % 2 ^ l)).toNat *
            (polyVal mem (base + w64 (128 * l)) (iv + 128)).toNat) % 72057560751931393
      rw [Nat.add_mod, htmod, ← Nat.add_mod]
    · show ((polyVal mem (base + w64 (128 * l)) iv).toNat + 144115121503862786 - (V t.id).toNat) %
          72057560751931393 =
        ((polyVal mem (base + w64 (128 * l)) iv).toNat + (72057560751931393 -
          (polyVal mem (cs.getD 0 0#64) (2 ^ l + iv % 2 ^ l)).toNat *
            (polyVal mem (base + w64 (128 * l)) (iv + 128)).toNat % 72057560751931393)) %
          72057560751931393
      generalize (polyVal mem (base + w64 (128 * l)) iv).toNat = X1 at *
      generalize (V t.id).toNat = T at *
      generalize (polyVal mem (cs.getD 0 0#64) (2 ^ l + iv % 2 ^ l)).toNat *
          (polyVal mem (base + w64 (128 * l)) (iv + 128)).toNat = P at *
      omega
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
    have hr21 : (cNtt).toNat = 21 := rfl
    rw [hr21, h₂₁] at hrec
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
        (by rw [hp'eq, hcs1, hi'eq, show (0#64 : Word).toNat = 0 from rfl,
          show 128 * l + iv + 1 = 128 * (l + 1) + 0 by omega])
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

/-- **The eighth layer is the transform.** With the roots at `z`, the butterflies from the first on,
and canonical coefficients at `base`, the cells at `base + 1024` hold `ntt56` of the polynomial
modulo `qC`, below `17 qC`. -/
theorem ntt_sound_of_nttC {mem : Heap} {z base : Word} (hRoots : RootsOk56 mem z)
    (hntt : nttC mem base (base + 128#64) [z, 0#64, 1#64] 0#64)
    (hin : ∀ j, j < 256 → (polyVal mem base j).toNat < qC) :
    ∀ j, j < 256 →
      (polyVal mem (base + 1024#64) j).toNat < nttBound56 8 ∧
      (polyVal mem (base + 1024#64) j).toNat % qC =
        (ntt56 (tab fun k => (polyVal mem base k).toNat)).getD j 0 := by
  have hall : ∀ l i, l < 8 → i < 128 → NttButterfly56 mem z base l i := by
    intro l i hl hi
    have h := hntt base 0 (by decide) (by simp) rfl
      (by simp [w64]) (by simp [w64]) hRoots l i
      (by
        by_cases hz : l = 0
        · exact .inl ⟨hz, by simp⟩
        · exact .inr ⟨by omega, hl⟩) hi
    exact h
  have hlayer : ∀ l, l ≤ 8 → ∀ j, j < 256 →
      (polyVal mem (base + w64 (128 * l)) (rotl8 l j)).toNat < nttBound56 l ∧
      (polyVal mem (base + w64 (128 * l)) (rotl8 l j)).toNat % qC =
        (ntt56UpTo l (tab fun k => (polyVal mem base k).toNat)).getD j 0 % qC := by
    intro l
    induction l with
    | zero =>
      intro _ j hj
      rw [rotl8_zero j hj, Nat.mul_zero, show base + w64 0 = base by simp [w64]]
      refine ⟨?_, ?_⟩
      · have h := hin j hj
        show (polyVal mem base j).toNat < (2 * 0 + 1) * 72057560751931393
        have h' : (polyVal mem base j).toNat < 72057560751931393 := h
        omega
      · simp only [ntt56UpTo, tab_getD _ hj]
    | succ l ih =>
      intro hl j hj
      have ihL := ih (by omega)
      have hrot := rotl8_step l (by omega) j hj
      simp only [ntt56UpTo, ntt56Layer, tab_getD _ hj]
      rw [← ntt56Step_congr l (by omega)
        (fun k => (polyVal mem (base + w64 (128 * l)) (rotl8 l k)).toNat)
        (fun k => (ntt56UpTo l (tab fun m => (polyVal mem base m).toNat)).getD k 0)
        (fun k hk => (ihL k hk).2) j hj]
      by_cases hr : j % (2 * (128 >>> l)) < 128 >>> l
      · simp only [hr, ite_true] at hrot
        obtain ⟨hiLt, hhi, hnext, hmod⟩ := hrot
        have hbf := hall l (rotl8 l j) (by omega) hiLt (ihL j hj).1
        have hrt := hRoots (2 ^ l + rotl8 l j % 2 ^ l) (by
          have h1 := Nat.mod_lt (rotl8 l j) (Nat.two_pow_pos l)
          have h2 : 2 ^ l ≤ 128 :=
            show 2 ^ l ≤ 2 ^ 7 from Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
          omega)
        rw [hnext]
        refine ⟨hbf.1, ?_⟩
        rw [hbf.2.2.1, ntt56Step_lo l _ j hr, Nat.mod_mod, hhi, hrt, hmod]
      · simp only [hr, ite_false] at hrot
        obtain ⟨hiLt, hhi, hnext, hmod⟩ := hrot
        have hjml : j - (128 >>> l) < 256 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj
        have hbf := hall l (rotl8 l (j - (128 >>> l))) (by omega) hiLt (ihL _ hjml).1
        have hrt := hRoots (2 ^ l + rotl8 l (j - (128 >>> l)) % 2 ^ l) (by
          have h1 := Nat.mod_lt (rotl8 l (j - (128 >>> l))) (Nat.two_pow_pos l)
          have h2 : 2 ^ l ≤ 128 :=
            show 2 ^ l ≤ 2 ^ 7 from Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
          omega)
        rw [hnext]
        refine ⟨hbf.2.1, ?_⟩
        rw [hbf.2.2.2, ntt56Step_hi l _ j hr, Nat.mod_mod, hhi, hrt, hmod]
  intro j hj
  obtain ⟨h1, h2⟩ := hlayer 8 (Nat.le_refl 8) j hj
  rw [rotl8_eight j hj] at h1 h2
  have hlt := ntt56UpTo_lt (tab fun k => (polyVal mem base k).toNat) 8 j (by decide) hj
  rw [Nat.mod_eq_of_lt hlt] at h2
  exact ⟨h1, h2⟩

/-! ## Region 22: the polynomials -/

/-- The polynomial at `base` has its transform at `base + 1024` when its coefficients are
canonical. -/
def NttDone56 (mem : Heap) (base : Word) : Prop :=
  (∀ j, j < 256 → (polyVal mem base j).toNat < qC) →
    ∀ j, j < 256 →
      (polyVal mem (base + 1024#64) j).toNat < nttBound56 8 ∧
      (polyVal mem (base + 1024#64) j).toNat % qC =
        (ntt56 (tab fun k => (polyVal mem base k).toNat)).getD j 0

def nttsC : RegionContract := fun mem p n cs _ =>
  n ≠ 0#64 → RootsOk56 mem (cs.getD 0 0#64) →
    ∀ st : Nat, cs.getD 1 0#64 = w64 st →
      ∀ k, k < n.toNat → NttDone56 mem (p + w64 (st * k))

theorem ntts_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (h₂₁ : K 21 = nttC) (h₂₂ : K 22 = nttsC) :
    RegionSatisfiesContract book sponge K nttsSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₂₂]
  unfold nttsProg
  mstep p hp
  mstep n hn
  mstep z hz
  mstep stride hst
  mstep zero h0
  mstep one h1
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
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> widx) rfl).weaken ?_
  intro _ _ _ _ ⟨_, hnext⟩ nz hRoots st hstEq
  have ep : V p.id = a0 := hp.trans e0
  have en : V n.id = a1 := hn.trans e1
  have ez : V z.id = cs.getD 0 0#64 := hz.trans (hvc 0 (by decide))
  have est : V stride.id = w64 st := (hst.trans (hvc 1 (by decide))).trans hstEq
  have en' : V n'.id = a1 - 1#64 := by rw [hn', en, h1]
  obtain ⟨hl, hz_iff⟩ := lanes_left nz en'
  intro k hk
  match k with
  | 0 =>
    rw [Nat.mul_zero, show a0 + w64 0 = a0 by simp [w64]]
    have hcn := hcallN rfl rfl
    have hr21 : (cNtt).toNat = 21 := rfl
    rw [hkn, hr21, h₂₁, ep, ho, ep] at hcn
    simp only [List.map_cons, List.map_nil, ez, h0, h1] at hcn
    exact ntt_sound_of_nttC hRoots hcn
  | k + 1 =>
    have hne0 : V n'.id ≠ 0#64 := by
      intro hz0; have := hz_iff.1 hz0; omega
    have hmT : (V more.id).getLsbD 0 = true := by
      rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact hne0
    obtain ⟨_, _, hcall⟩ := hnext hmT
    have hrec := hcall rfl
    have hr22 : (cNtts).toNat = 22 := rfl
    rw [hr22, h₂₂] at hrec
    dsimp only at hrec
    have hres := hrec hne0 (by simpa [vs, ez] using hRoots) st est k (by omega)
    rw [hp', ep, est, BitVec.add_assoc, ← w64_add,
      show st + st * k = st * (k + 1) by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]] at hres
    exact hres

/-! ## The premises, inhabited; and what the contracts refuse -/

/-- The roots the table must hold are below `qC`, and the first is `1`. -/
theorem zeta56_table_ok : zeta56 0 = 1 ∧ ∀ m, m < 256 → zeta56 m < qC :=
  ⟨by decide, fun m _ => zeta56_lt m⟩

/-- A memory of zeros is not a table of roots: its first root would be `0`. -/
#tooth tooth_roots_not_zero : ¬ RootsOk56 (fun _ => (0#64, 0#64)) 0#64 := fun h =>
  absurd (h 0 (by decide)) (by decide)

/-- And the region's contract says so of its first lane. -/
#tooth tooth_zeta_first_root : ¬ zetaC (fun _ => (0#64, 0#64)) 0#64 0#64 [128#64] 0#64 := fun h =>
  absurd ((h 7 (by decide) rfl (by decide)).1 rfl rfl) (by decide)

end PanZk.Zkvm.QuorumCertBook

#assert_std_axioms PanZk.Zkvm.QuorumCertBook.zeta_region PanZk.Zkvm.QuorumCertBook.rootsOk_of_zetaC
  PanZk.Zkvm.QuorumCertBook.ntt_region PanZk.Zkvm.QuorumCertBook.ntt_sound_of_nttC
  PanZk.Zkvm.QuorumCertBook.ntts_region PanZk.Zkvm.QuorumCertBook.zeta56_factor
  PanZk.Zkvm.QuorumCertBook.sub_zero_or_q PanZk.Zkvm.QuorumCertBook.zeta56_table_ok
  PanZk.Zkvm.QuorumCertBook.tooth_roots_not_zero PanZk.Zkvm.QuorumCertBook.tooth_zeta_first_root
