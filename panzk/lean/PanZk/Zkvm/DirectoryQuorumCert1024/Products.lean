-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryQuorumCert1024.Roots

/-!
# Products of transformed polynomials: regions 25 and 24

A lane is one coefficient: the cell `c` of a transformed polynomial holds the coefficients `c`
(`hf = false`) and `c + 128` (`hf = true`), `tcoef`; a polynomial that lies in order has the coefficient
`c + 128 hf` in its word of that number, `ocoef`.

* Region `25` (`prodSrc`): `T = X Y` modulo `q` at every coefficient that is left, `T` below `18 q`
  (`prodC`, `ProdAt`). `Y` lies in order or as a transform is, by a carried mask.
* Region `24` (`multSrc`): `Σ_s Â_s ẑ_s = v̂ + t` modulo `q` at every coefficient that is left, eleven
  products each, `v̂` below `18 q` and `t` below `q` (`multC`, `MultAt`). The matrix's word is taken at
  56 bits.
-/

namespace PanZk.Zkvm.QuorumCertBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.SolanaSquared.Book (Word w64)
open PanZk.Zkvm.MlDsaBook (vs wd w64_add polyVal polyVal_lo polyVal_hi lanes_left bwp_loopW)

set_option autoImplicit false

/-! ## Coefficients by cell and half -/

/-- The coefficient `c` or `c + 128` of a polynomial laid as a transform is. -/
def tcoef (mem : Heap) (p : Word) (c : Nat) (hf : Bool) : Word :=
  if hf then (mem (p + w64 c)).2 else (mem (p + w64 c)).1

/-- The same of a polynomial that lies in order, two words a cell. -/
def ocoef (mem : Heap) (p : Word) (c : Nat) (hf : Bool) : Word :=
  if c % 2 = 1 then (mem (p + w64 (c / 2 + if hf then 64 else 0))).2
  else (mem (p + w64 (c / 2 + if hf then 64 else 0))).1

theorem tcoef_false (mem : Heap) (p : Word) {c : Nat} (h : c < 128) :
    tcoef mem p c false = polyVal mem p c := by
  unfold tcoef
  rw [ite_eq_right Bool.false_ne_true]
  exact (polyVal_lo mem p h).symm

theorem tcoef_true (mem : Heap) (p : Word) {c : Nat} (h : c < 128) :
    tcoef mem p c true = polyVal mem p (c + 128) := by
  unfold tcoef
  rw [ite_eq_left rfl]
  exact (polyVal_hi mem p h).symm

theorem ocoef_eq (mem : Heap) (p : Word) (c : Nat) (hf : Bool) :
    ocoef mem p c hf = wd mem p (c + if hf then 128 else 0) := by
  unfold ocoef wd
  cases hf
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, Nat.add_zero, Nat.add_zero]
    by_cases hc : c % 2 = 1
    · rw [ite_eq_left hc, ite_eq_right (by omega)]
    · rw [ite_eq_right hc, ite_eq_left (by omega)]
  · rw [ite_eq_left rfl, ite_eq_left rfl, show (c + 128) % 2 = c % 2 by omega,
      show (c + 128) / 2 = c / 2 + 64 by omega]
    by_cases hc : c % 2 = 1
    · rw [ite_eq_left hc, ite_eq_right (by omega)]
    · rw [ite_eq_right hc, ite_eq_left (by omega)]

theorem word_w64 (x : Word) : x = w64 x.toNat :=
  BitVec.eq_of_toNat_eq (by rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

theorem shr1_w64 (x : Word) : x >>> 1 = w64 (x.toNat / 2) := by
  apply BitVec.eq_of_toNat_eq
  have lx := x.isLt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, w64, BitVec.toNat_ofNat, Nat.pow_one]
  exact (Nat.mod_eq_of_lt (by omega)).symm

theorem bit0_word (x : Word) : x.getLsbD 0 = decide (x.toNat % 2 = 1) := by
  rw [BitVec.getLsbD, Nat.testBit_zero]

/-- What a lane reads of a transformed polynomial. -/
theorem tcoef_read {mem : Heap} {p i half c1 c2 : Word} (h1 : c1 = (mem (p + i)).1)
    (h2 : c2 = (mem (p + i)).2) :
    (if half.getLsbD 0 = true then c2 else c1) = tcoef mem p i.toNat (half.getLsbD 0) := by
  unfold tcoef
  rw [h1, h2, ← word_w64 i]

/-- What a lane reads of a polynomial that lies in order. -/
theorem ocoef_read {mem : Heap} {p i half c1 c2 : Word}
    (h1 : c1 = (mem (p + ((i >>> 1) + (if half.getLsbD 0 = true then 64#64 else 0#64)))).1)
    (h2 : c2 = (mem (p + ((i >>> 1) + (if half.getLsbD 0 = true then 64#64 else 0#64)))).2) :
    (if (maskOf (i.getLsbD 0)).getLsbD 0 = true then c2 else c1) =
      ocoef mem p i.toNat (half.getLsbD 0) := by
  have eoff : (i >>> 1) + (if half.getLsbD 0 = true then 64#64 else 0#64) =
      w64 (i.toNat / 2 + if half.getLsbD 0 = true then 64 else 0) := by
    rw [shr1_w64]
    cases half.getLsbD 0
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, BitVec.add_zero, Nat.add_zero]
    · rw [ite_eq_left rfl, ite_eq_left rfl, show (64#64 : Word) = w64 64 from rfl, ← w64_add]
  unfold ocoef
  rw [h1, h2, eoff, maskOf_getLsbD_zero, bit0_word i]
  simp only [decide_eq_true_eq]

theorem shl_136 : ∀ j, j < 11 → (w64 j <<< 7) + (w64 j <<< 3) = w64 (136 * j) := by decide

theorem shl_1280 : ∀ j, j < 11 → (w64 j <<< 10) + (w64 j <<< 8) = w64 (1280 * j) := by decide

theorem eighteenQW_toNat : (eighteenQW : Word).toNat = 1297036093534765074 := rfl

theorem nineteenQW_toNat : (nineteenQW : Word).toNat = 1369093654286696467 := rfl

/-! ## Region 25: a product of two transformed polynomials -/

/-- `T = X Y` modulo `q` at the coefficient of the cell `c` and the half `hf`, `T` below `18 q`. -/
@[reducible] def ProdAt (mem : Heap) (x y t : Word) (ord : Bool) (c : Nat) (hf : Bool) : Prop :=
  (tcoef mem t c hf).toNat < 1297036093534765074 ∧
  (tcoef mem t c hf).toNat % 72057560751931393 =
    (tcoef mem x c hf).toNat * (if ord then ocoef mem y c hf else tcoef mem y c hf).toNat %
      72057560751931393

def prodC : RegionContract := fun mem x n cs _ =>
  n ≠ 0#64 → (cs.getD 3 0#64).toNat + n.toNat ≤ 128 →
    ∀ c hf, ((c = (cs.getD 3 0#64).toNat ∧ ((cs.getD 4 0#64).getLsbD 0 = true → hf = true)) ∨
        ((cs.getD 3 0#64).toNat < c ∧ c < (cs.getD 3 0#64).toNat + n.toNat)) →
      ProdAt mem x (cs.getD 0 0#64) (cs.getD 1 0#64) ((cs.getD 2 0#64).getLsbD 0) c hf

/-- The check of a product: `p + 18 q - wt` reduces to `0` or `q`. -/
theorem prod_check {wx wy wt p g1 : Nat} (hp : p < 72066390130950144)
    (hpm : p % 72057560751931393 =
      fold56N wx % 2 ^ 57 * fold56N wy % 72057560751931393)
    (hwx : wx < 18446744073709551616) (hwt : wt < 1297036093534765074)
    (hg1 : g1 = p + 1297036093534765074 - wt)
    (hr : fold56N g1 = 0 ∨ fold56N g1 = 72057560751931393) :
    wt % 72057560751931393 = wx * wy % 72057560751931393 := by
  have hf := fold56N_lt hwx
  have h1 : fold56N wx % 2 ^ 57 = fold56N wx := Nat.mod_eq_of_lt (by omega)
  have h2 : p % 72057560751931393 = wx * wy % 72057560751931393 := by
    rw [hpm, h1, Nat.mul_mod, fold56N_mod, fold56N_mod, ← Nat.mul_mod]
  have hm := fold56N_mod g1
  have h3 : g1 % 72057560751931393 = 0 := by
    rcases hr with e | e
    · rw [e] at hm; omega
    · rw [e] at hm; omega
  rw [← h2]
  omega

theorem prod_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (h₂₅ : K 25 = prodC) : RegionSatisfiesContract book sponge K prodSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₂₅]
  unfold prodProg
  mstep x hx
  mstep n hn
  mstep y hy
  mstep t ht
  mstep ord hord
  mstep i hi
  mstep half hhalf
  mstep zero h0
  mstep one h1
  mstep qc hqc
  mstep c64 hc64
  mstep px hpx
  mstep cx hcx
  mstep wx hwx
  mstep i₁ hi₁
  mstep odd hodd
  mstep up hup
  mstep off hoff
  mstep at_ hat
  mstep py hpy
  mstep cy hcy
  mstep ws hws
  mstep wn hwn
  mstep wy hwy
  mstep pt hpt
  mstep ct hct
  mstep wt hwt
  mstep k18 hk18
  mstep uLt hwtlt
  refine (bwp_fold56W (by widx)).step ?_
  intro x' _ _ _ ⟨_, bx', hx'⟩
  refine (bwp_fold56W (by widx)).step ?_
  intro y' _ _ _ ⟨_, by', hy'⟩
  refine (bwp_mulQ57 (by widx) h0 (by widx) (by widx)).step ?_
  intro p _ _ _ ⟨_, bp, hp⟩
  mstep g hg
  mstep g₁ hg₁
  refine (bwp_fold56W (by widx)).step ?_
  intro r _ _ _ ⟨_, br, hr⟩
  refine (bwp_zeroModW (by widx) (by widx) (by widx) h0 hqc).step ?_
  intro ok _ _ _ ⟨_, bok, hok⟩
  mstep uReq hreq
  mstep half' hhalf'
  mstep step hstep
  mstep i' hi'
  mstep n' hn'
  mstep more hmore
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx) (fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> widx) rfl).weaken ?_
  intro ret _ _ _ ⟨_, hnext⟩ nz hroom
  have ex : V x.id = a0 := hx.trans e0
  have en : V n.id = a1 := hn.trans e1
  have ey : V y.id = cs.getD 0 0#64 := hy.trans (hvc 0 (by decide))
  have et : V t.id = cs.getD 1 0#64 := ht.trans (hvc 1 (by decide))
  have eord : V ord.id = cs.getD 2 0#64 := hord.trans (hvc 2 (by decide))
  have ei : V i.id = cs.getD 3 0#64 := hi.trans (hvc 3 (by decide))
  have ehalf : V half.id = cs.getD 4 0#64 := hhalf.trans (hvc 4 (by decide))
  dsimp only [W.toConsPtr] at hcx hcy hct
  -- What the lane read.
  rw [hpx] at hcx
  have hwxE : V wx.id = tcoef mem (V x.id) (V i.id).toNat ((V half.id).getLsbD 0) :=
    hwx.trans (tcoef_read hcx.1 hcx.2)
  rw [hpt] at hct
  have hwtE : V wt.id = tcoef mem (V t.id) (V i.id).toNat ((V half.id).getLsbD 0) :=
    hwt.trans (tcoef_read hct.1 hct.2)
  have hwyE : V wy.id = (if (V ord.id).getLsbD 0 = true
      then ocoef mem (V y.id) (V i.id).toNat ((V half.id).getLsbD 0)
      else tcoef mem (V y.id) (V i.id).toNat ((V half.id).getLsbD 0)) := by
    by_cases hO : (V ord.id).getLsbD 0 = true
    · have hat' : V at_.id = V off.id := by rw [hat, ite_eq_left hO]
      have hcyO := hcy
      rw [hpy, hat', hoff, hi₁, hup, hc64, h0] at hcyO
      rw [ite_eq_left hO, hwy, ite_eq_left hO, hws, hodd]
      exact ocoef_read hcyO.1 hcyO.2
    · have hat' : V at_.id = V i.id := by rw [hat, ite_eq_right hO]
      have hcyN := hcy
      rw [hpy, hat'] at hcyN
      rw [ite_eq_right hO, hwy, ite_eq_right hO, hwn]
      exact tcoef_read hcyN.1 hcyN.2
  -- The check.
  have hwtlt' : (V wt.id).toNat < 1297036093534765074 := by
    rw [hk18] at hwtlt; exact hwtlt
  have lwx := (V wx.id).isLt
  have lwy := (V wy.id).isLt
  have hy'lt : (V y'.id).toNat < 144115188075855872 := by
    have := fold56N_lt (x := (V wy.id).toNat) (by omega)
    rw [hy']; omega
  have hpp := hp hy'lt
  have hpm : (V p.id).toNat % 72057560751931393 =
      fold56N (V wx.id).toNat % 2 ^ 57 * fold56N (V wy.id).toNat % 72057560751931393 := by
    rw [hpp.2, hx', hy']
  have hgN : (V g.id).toNat = (V p.id).toNat + 1297036093534765074 := by
    have hlt := hpp.1
    rw [hg, BitVec.toNat_add, eighteenQW_toNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hg1N : (V g₁.id).toNat = (V p.id).toNat + 1297036093534765074 - (V wt.id).toNat := by
    rw [hg₁, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hgN]; omega), hgN]
  have hrr : fold56N (V g₁.id).toNat = 0 ∨ fold56N (V g₁.id).toNat = 72057560751931393 := by
    rcases hok hreq with e | e
    · exact Or.inl (hr.symm.trans (congrArg BitVec.toNat e))
    · exact Or.inr (hr.symm.trans (congrArg BitVec.toNat e))
  have hcur0 : ProdAt mem (V x.id) (V y.id) (V t.id) ((V ord.id).getLsbD 0) (V i.id).toNat
      ((V half.id).getLsbD 0) := by
    unfold ProdAt
    rw [← hwtE, ← hwxE, ← hwyE]
    exact ⟨hwtlt', prod_check hpp.1 hpm (by omega) hwtlt' hg1N hrr⟩
  have hcur : ProdAt mem a0 (cs.getD 0 0#64) (cs.getD 1 0#64) ((cs.getD 2 0#64).getLsbD 0)
      (cs.getD 3 0#64).toNat ((cs.getD 4 0#64).getLsbD 0) := by
    rw [ex, ey, et, eord, ei, ehalf] at hcur0; exact hcur0
  -- The lanes after this one.
  intro c hf hpos
  have hr25 : (cProd).toNat = 25 := rfl
  by_cases hB : (cs.getD 4 0#64).getLsbD 0 = true
  · have hstepV : V step.id = 1#64 := by rw [hstep, ehalf, ite_eq_left hB, h1]
    have hi'V : V i'.id = cs.getD 3 0#64 + 1#64 := by rw [hi', ei, hstepV]
    have hn'V : V n'.id = a1 - 1#64 := by rw [hn', en, hstepV]
    obtain ⟨hl, hz_iff⟩ := lanes_left nz hn'V
    rcases hpos with ⟨hc, hhf⟩ | ⟨hlo, hhi⟩
    · rw [hc, hhf hB]
      rw [hB] at hcur
      exact hcur
    · have hne0 : V n'.id ≠ 0#64 := by
        intro hz0; have := hz_iff.1 hz0; omega
      have hmT : (V more.id).getLsbD 0 = true := by
        rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact hne0
      obtain ⟨_, _, hcall⟩ := hnext hmT
      have hrec := hcall rfl
      rw [hr25, h₂₅] at hrec
      dsimp only at hrec
      have hi'N : (V i'.id).toNat = (cs.getD 3 0#64).toNat + 1 := by
        have h1N : (1#64 : Word).toNat = 1 := rfl
        rw [hi'V, BitVec.toNat_add, h1N]
        exact Nat.mod_eq_of_lt (by omega)
      have hh'F : (V half'.id).getLsbD 0 = false := by
        rw [hhalf', BitVec.getLsbD_not, ehalf, hB] <;> decide
      have hres : ProdAt mem (V x.id) (V y.id) (V t.id) ((V ord.id).getLsbD 0) c hf :=
        hrec hne0 (by show (V i'.id).toNat + (V n'.id).toNat ≤ 128; omega) c hf (by
          by_cases hc1 : c = (cs.getD 3 0#64).toNat + 1
          · refine Or.inl ⟨?_, fun h => ?_⟩
            · show c = (V i'.id).toNat
              omega
            · have h' : (V half'.id).getLsbD 0 = true := h
              rw [hh'F] at h'
              exact absurd h' Bool.false_ne_true
          · refine Or.inr ⟨?_, ?_⟩
            · show (V i'.id).toNat < c
              omega
            · show c < (V i'.id).toNat + (V n'.id).toNat
              omega)
      rw [ex, ey, et, eord] at hres
      exact hres
  · have hBf : (cs.getD 4 0#64).getLsbD 0 = false := Bool.eq_false_iff.mpr hB
    have hstepV : V step.id = 0#64 := by rw [hstep, ehalf, ite_eq_right hB, h0]
    have hi'V : V i'.id = cs.getD 3 0#64 := by rw [hi', ei, hstepV, BitVec.add_zero]
    have hn'V : V n'.id = a1 := by rw [hn', en, hstepV, BitVec.sub_zero]
    by_cases hhere : c = (cs.getD 3 0#64).toNat ∧ hf = false
    · rw [hhere.1, hhere.2]
      rw [hBf] at hcur
      exact hcur
    · have hne0 : V n'.id ≠ 0#64 := by rw [hn'V]; exact nz
      have hmT : (V more.id).getLsbD 0 = true := by
        rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact hne0
      obtain ⟨_, _, hcall⟩ := hnext hmT
      have hrec := hcall rfl
      rw [hr25, h₂₅] at hrec
      dsimp only at hrec
      have hres : ProdAt mem (V x.id) (V y.id) (V t.id) ((V ord.id).getLsbD 0) c hf :=
        hrec hne0 (by show (V i'.id).toNat + (V n'.id).toNat ≤ 128; rw [hi'V, hn'V]; exact hroom)
          c hf (by
          rcases hpos with ⟨hc, _⟩ | ⟨hlo, hhi⟩
          · refine Or.inl ⟨?_, fun _ => ?_⟩
            · show c = (V i'.id).toNat
              rw [hi'V]; exact hc
            · cases hf
              · exact absurd ⟨hc, rfl⟩ hhere
              · rfl
          · refine Or.inr ⟨?_, ?_⟩
            · show (V i'.id).toNat < c
              rw [hi'V]; exact hlo
            · show c < (V i'.id).toNat + (V n'.id).toNat
              rw [hi'V, hn'V]; exact hhi)
      rw [ex, ey, et, eord] at hres
      exact hres

/-! ## Region 24: a row's equation -/

/-- The product of the matrix's polynomial `s` and of `ẑ_s` at a coefficient. -/
def multTerm (mem : Heap) (a zh : Word) (c : Nat) (hf : Bool) (s : Nat) : Nat :=
  (ocoef mem (a + w64 (136 * s)) c hf).toNat % 2 ^ 56 *
    (tcoef mem (zh + w64 (1280 * s)) c hf).toNat

/-- The sum of `m` of them from the polynomial `s` on. -/
def multSum (mem : Heap) (a zh : Word) (c : Nat) (hf : Bool) : Nat → Nat → Nat
  | _, 0 => 0
  | s, m + 1 => multTerm mem a zh c hf s + multSum mem a zh c hf (s + 1) m

/-- The row's equation at a coefficient, from the product `s` on with `acc` for those before it:
`v̂` below `18 q`, `t` below `q`, and the sum congruent to `v̂ + t`. -/
@[reducible] def MultAt (mem : Heap) (a zh vh th : Word) (c : Nat) (hf : Bool) (s acc : Nat) : Prop :=
  (tcoef mem vh c hf).toNat < 1297036093534765074 ∧
  (tcoef mem th c hf).toNat < 72057560751931393 ∧
  (acc + multSum mem a zh c hf s (11 - s)) % 72057560751931393 =
    ((tcoef mem vh c hf).toNat + (tcoef mem th c hf).toNat) % 72057560751931393

def multC : RegionContract := fun mem a n cs _ =>
  n ≠ 0#64 → (cs.getD 6 0#64).toNat + n.toNat ≤ 128 → (cs.getD 3 0#64).toNat ≤ 10 →
    (cs.getD 5 0#64).toNat ≤ (cs.getD 3 0#64).toNat * 72066390130950144 →
    MultAt mem a (cs.getD 0 0#64) (cs.getD 1 0#64) (cs.getD 2 0#64) (cs.getD 6 0#64).toNat
      ((cs.getD 4 0#64).getLsbD 0) (cs.getD 3 0#64).toNat (cs.getD 5 0#64).toNat ∧
    ∀ c hf, ((c = (cs.getD 6 0#64).toNat ∧ (cs.getD 4 0#64).getLsbD 0 = false ∧ hf = true) ∨
        ((cs.getD 6 0#64).toNat < c ∧ c < (cs.getD 6 0#64).toNat + n.toNat)) →
      MultAt mem a (cs.getD 0 0#64) (cs.getD 1 0#64) (cs.getD 2 0#64) c hf 0 0

/-- A product that is not the row's last. -/
theorem multAt_step {mem : Heap} {a zh vh th : Word} {c : Nat} {hf : Bool} {s acc y : Nat}
    (hs : s < 11)
    (hy : y % 72057560751931393 = multTerm mem a zh c hf s % 72057560751931393)
    (h : MultAt mem a zh vh th c hf (s + 1) (acc + y)) : MultAt mem a zh vh th c hf s acc := by
  unfold MultAt at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  rw [← h3, show 11 - s = (11 - (s + 1)) + 1 by omega]
  show (acc + (multTerm mem a zh c hf s + multSum mem a zh c hf (s + 1) (11 - (s + 1)))) %
      72057560751931393 =
    (acc + y + multSum mem a zh c hf (s + 1) (11 - (s + 1))) % 72057560751931393
  generalize multSum mem a zh c hf (s + 1) (11 - (s + 1)) = R
  generalize multTerm mem a zh c hf s = T at hy ⊢
  omega

/-- The row's last product, with its check: `acc + y + 19 q - v̂ - t` is `0` modulo `q`. -/
theorem multAt_last {mem : Heap} {a zh vh th : Word} {c : Nat} {hf : Bool} {acc y g2 : Nat}
    (hy : y % 72057560751931393 = multTerm mem a zh c hf 10 % 72057560751931393)
    (hv : (tcoef mem vh c hf).toNat < 1297036093534765074)
    (ht : (tcoef mem th c hf).toNat < 72057560751931393)
    (hg2 : g2 = acc + y + 1369093654286696467 - (tcoef mem vh c hf).toNat -
      (tcoef mem th c hf).toNat)
    (hr : fold56N g2 = 0 ∨ fold56N g2 = 72057560751931393) :
    MultAt mem a zh vh th c hf 10 acc := by
  unfold MultAt
  refine ⟨hv, ht, ?_⟩
  show (acc + (multTerm mem a zh c hf 10 + 0)) % 72057560751931393 =
    ((tcoef mem vh c hf).toNat + (tcoef mem th c hf).toNat) % 72057560751931393
  have hm := fold56N_mod g2
  have h3 : g2 % 72057560751931393 = 0 := by
    rcases hr with e | e
    · rw [e] at hm; omega
    · rw [e] at hm; omega
  generalize multTerm mem a zh c hf 10 = T at hy ⊢
  generalize (tcoef mem vh c hf).toNat = Vv at hv hg2 ⊢
  generalize (tcoef mem th c hf).toNat = Tt at ht hg2 ⊢
  omega

set_option maxHeartbeats 800000 in
theorem mult_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (h₂₄ : K 24 = multC) : RegionSatisfiesContract book sponge K multSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₂₄]
  unfold multProg
  mstep a ha
  mstep n hn
  mstep zh hzh
  mstep vh hvh
  mstep th hth
  mstep j hj
  mstep half hhalf
  mstep acc hacc
  mstep i hi
  mstep zero h0
  mstep one h1
  mstep qc hqc
  mstep ten hten
  mstep last hlast
  mstep i₁ hi₁
  mstep odd hodd
  mstep c64 hc64
  mstep up hup
  mstep off hoff
  mstep j₇ hj₇
  mstep j₃ hj₃
  mstep ja hja
  mstep a₁ ha₁
  mstep pm hpm
  mstep j₁₀ hj₁₀
  mstep j₈ hj₈
  mstep jz hjz
  mstep z₁ hz₁
  mstep pz hpz
  mstep c hc
  mstep d hd
  mstep x hx
  mstep v hv
  refine (bwp_fold56W (by widx)).step ?_
  intro v' _ _ _ ⟨_, bv', hv'⟩
  refine (bwp_mulQ56 (by widx) h0 (by widx) (by widx)).step ?_
  intro y _ _ _ ⟨_, by_, hy⟩
  mstep sum hsum
  refine bwp_withGuard_bind (by widx) fun g' _ _ _ _ => ?_
  mstep pv hpv
  mstep rv hrv
  mstep wv hwv
  mstep pt hpt
  mstep rt hrt
  mstep wt hwt
  mstep k18 hk18
  mstep uLt1 hwvlt
  mstep uLt2 hwtlt
  mstep g hg
  mstep g₁ hg₁
  mstep g₂ hg₂
  refine (bwp_fold56W (by widx)).step ?_
  intro r _ _ _ ⟨_, br, hr⟩
  refine (bwp_zeroModW (by widx) (by widx) (by widx) h0 hqc).step ?_
  intro ok _ _ _ ⟨_, bok, hok⟩
  refine (SemBWP.of_semWP (wp_requireW (by widx))).weaken ?_
  intro _ _ _ _ ⟨_, _, hreq⟩
  mstep j₁ hj₁
  mstep j' hj'
  mstep half' hhalf'
  mstep acc' hacc'
  mstep both hboth
  mstep step hstep
  mstep i' hi'
  mstep n' hn'
  mstep more hmore
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx) (fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> widx) rfl).weaken ?_
  intro ret _ _ _ ⟨_, hnext⟩ nz hroom hj10 haccle
  have ea : V a.id = a0 := ha.trans e0
  have en : V n.id = a1 := hn.trans e1
  have ezh : V zh.id = cs.getD 0 0#64 := hzh.trans (hvc 0 (by decide))
  have evh : V vh.id = cs.getD 1 0#64 := hvh.trans (hvc 1 (by decide))
  have eth : V th.id = cs.getD 2 0#64 := hth.trans (hvc 2 (by decide))
  have ej : V j.id = cs.getD 3 0#64 := hj.trans (hvc 3 (by decide))
  have ehalf : V half.id = cs.getD 4 0#64 := hhalf.trans (hvc 4 (by decide))
  have eacc : V acc.id = cs.getD 5 0#64 := hacc.trans (hvc 5 (by decide))
  have ei : V i.id = cs.getD 6 0#64 := hi.trans (hvc 6 (by decide))
  have ejW : V j.id = w64 (cs.getD 3 0#64).toNat := by rw [ej]; exact word_w64 _
  have hjaW : V ja.id = w64 (136 * (cs.getD 3 0#64).toNat) := by
    rw [hja, hj₇, hj₃, ejW]; exact shl_136 _ (by omega)
  have hjzW : V jz.id = w64 (1280 * (cs.getD 3 0#64).toNat) := by
    rw [hjz, hj₁₀, hj₈, ejW]; exact shl_1280 _ (by omega)
  dsimp only [W.toConsPtr] at hc hd hrv hrt
  -- The two factors.
  rw [hpm, ha₁, hoff, hi₁, hup, hc64, h0] at hc
  have hxE : V x.id = ocoef mem (a0 + w64 (136 * (cs.getD 3 0#64).toNat)) (cs.getD 6 0#64).toNat
      ((cs.getD 4 0#64).getLsbD 0) := by
    have hx2 : V x.id =
        if (maskOf ((V i.id).getLsbD 0)).getLsbD 0 = true then V c.2.id else V c.1.id := by
      rw [hx, hodd]
    have h := hx2.trans (ocoef_read hc.1 hc.2)
    rw [ea, hjaW, ei, ehalf] at h
    exact h
  rw [hpz, hz₁] at hd
  have hvE : V v.id = tcoef mem (cs.getD 0 0#64 + w64 (1280 * (cs.getD 3 0#64).toNat))
      (cs.getD 6 0#64).toNat ((cs.getD 4 0#64).getLsbD 0) := by
    have h := hv.trans (tcoef_read hd.1 hd.2)
    rw [ezh, hjzW, ei, ehalf] at h
    exact h
  have lv := (V v.id).isLt
  have hv'lt : (V v'.id).toNat < 144115188075855872 := by
    have := fold56N_lt (x := (V v.id).toNat) (by omega)
    rw [hv']; omega
  have hyy := hy hv'lt
  have hylt := hyy.1
  have hyterm : (V y.id).toNat % 72057560751931393 =
      multTerm mem a0 (cs.getD 0 0#64) (cs.getD 6 0#64).toNat ((cs.getD 4 0#64).getLsbD 0)
        (cs.getD 3 0#64).toNat % 72057560751931393 := by
    unfold multTerm
    rw [← hxE, ← hvE, hyy.2, Nat.mul_mod, hv', fold56N_mod, ← Nat.mul_mod]
  have hsumN : (V sum.id).toNat = (cs.getD 5 0#64).toNat + (V y.id).toNat := by
    rw [hsum, eacc, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  have hlastB : (V last.id).getLsbD 0 = decide ((cs.getD 3 0#64).toNat = 10) := by
    rw [hlast, maskOf_getLsbD_zero, ej, hten]
    by_cases h10 : (cs.getD 3 0#64).toNat = 10
    · rw [decide_eq_true h10, decide_eq_true (BitVec.eq_of_toNat_eq (h10.trans rfl))]
    · rw [decide_eq_false h10,
        decide_eq_false (fun e => h10 ((congrArg BitVec.toNat e).trans rfl))]
  have hr24 : (cMult).toNat = 24 := rfl
  have hcs0 : (vs V [zh, vh, th, j', (⟨half'.id⟩ : W .u64), acc', i']).getD 0 0#64 = V zh.id := rfl
  have hcs1 : (vs V [zh, vh, th, j', (⟨half'.id⟩ : W .u64), acc', i']).getD 1 0#64 = V vh.id := rfl
  have hcs2 : (vs V [zh, vh, th, j', (⟨half'.id⟩ : W .u64), acc', i']).getD 2 0#64 = V th.id := rfl
  have hcs3 : (vs V [zh, vh, th, j', (⟨half'.id⟩ : W .u64), acc', i']).getD 3 0#64 = V j'.id := rfl
  have hcs4 : (vs V [zh, vh, th, j', (⟨half'.id⟩ : W .u64), acc', i']).getD 4 0#64 = V half'.id :=
    rfl
  have hcs5 : (vs V [zh, vh, th, j', (⟨half'.id⟩ : W .u64), acc', i']).getD 5 0#64 = V acc'.id :=
    rfl
  have hcs6 : (vs V [zh, vh, th, j', (⟨half'.id⟩ : W .u64), acc', i']).getD 6 0#64 = V i'.id := rfl
  by_cases h10 : (cs.getD 3 0#64).toNat = 10
  · -- The row's last product: the check, and then the next coefficient.
    have hlT : (V last.id).getLsbD 0 = true := by rw [hlastB, decide_eq_true h10]
    have hG : (true && (V last.id).getLsbD 0) = true := (Bool.true_and _).trans hlT
    have hrv' := hrv hG
    have hrt' := hrt hG
    rw [hpv] at hrv'
    rw [hpt] at hrt'
    have hwvE : V wv.id = tcoef mem (cs.getD 1 0#64) (cs.getD 6 0#64).toNat
        ((cs.getD 4 0#64).getLsbD 0) := by
      have h := hwv.trans (tcoef_read hrv'.1 hrv'.2)
      rw [evh, ei, ehalf] at h
      exact h
    have hwtE : V wt.id = tcoef mem (cs.getD 2 0#64) (cs.getD 6 0#64).toNat
        ((cs.getD 4 0#64).getLsbD 0) := by
      have h := hwt.trans (tcoef_read hrt'.1 hrt'.2)
      rw [eth, ei, ehalf] at h
      exact h
    have hwvlt' : (V wv.id).toNat < 1297036093534765074 := by
      have h := hwvlt hG
      rw [hk18] at h; exact h
    have hwtlt' : (V wt.id).toNat < 72057560751931393 := by
      have h := hwtlt hG
      rw [hqc] at h; exact h
    have hgN : (V g.id).toNat = (V sum.id).toNat + 1369093654286696467 := by
      rw [hg, BitVec.toNat_add, nineteenQW_toNat]
      exact Nat.mod_eq_of_lt (by omega)
    have hg1N : (V g₁.id).toNat = (V sum.id).toNat + 1369093654286696467 - (V wv.id).toNat := by
      rw [hg₁, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hgN]; omega), hgN]
    have hg2N : (V g₂.id).toNat =
        (cs.getD 5 0#64).toNat + (V y.id).toNat + 1369093654286696467 - (V wv.id).toNat -
          (V wt.id).toNat := by
      rw [hg₂, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hg1N]; omega), hg1N, hsumN]
    have hrr : fold56N (V g₂.id).toNat = 0 ∨ fold56N (V g₂.id).toNat = 72057560751931393 := by
      rcases hok (hreq hG) with e | e
      · exact Or.inl (hr.symm.trans (congrArg BitVec.toNat e))
      · exact Or.inr (hr.symm.trans (congrArg BitVec.toNat e))
    have hcur : MultAt mem a0 (cs.getD 0 0#64) (cs.getD 1 0#64) (cs.getD 2 0#64)
        (cs.getD 6 0#64).toNat ((cs.getD 4 0#64).getLsbD 0) 10 (cs.getD 5 0#64).toNat := by
      rw [h10] at hyterm
      rw [hwvE] at hwvlt' hg2N
      rw [hwtE] at hwtlt' hg2N
      exact multAt_last hyterm hwvlt' hwtlt' hg2N hrr
    refine ⟨by rw [h10]; exact hcur, fun c hf hpos => ?_⟩
    -- The carried words of the next lane.
    have hj'V : V j'.id = 0#64 := by rw [hj', ite_eq_left hlT, h0]
    have hacc'V : V acc'.id = 0#64 := by rw [hacc', ite_eq_left hlT, h0]
    have hh'B : (V half'.id).getLsbD 0 = !((cs.getD 4 0#64).getLsbD 0) := by
      rw [hhalf', BitVec.getLsbD_xor, hlT, ehalf, Bool.xor_true]
    have hbothB : (V both.id).getLsbD 0 = (cs.getD 4 0#64).getLsbD 0 := by
      rw [hboth, BitVec.getLsbD_and, hlT, ehalf, Bool.true_and]
    have z0 : (0#64 : Word).toNat = 0 := rfl
    by_cases hB : (cs.getD 4 0#64).getLsbD 0 = true
    · -- The cell is done: the next is its neighbour's first half.
      have hstepV : V step.id = 1#64 := by rw [hstep, hbothB, ite_eq_left hB, h1]
      have hi'V : V i'.id = cs.getD 6 0#64 + 1#64 := by rw [hi', ei, hstepV]
      have hn'V : V n'.id = a1 - 1#64 := by rw [hn', en, hstepV]
      obtain ⟨hl, hz_iff⟩ := lanes_left nz hn'V
      rcases hpos with ⟨_, hBf, _⟩ | ⟨hlo, hhi⟩
      · rw [hB] at hBf
        exact absurd hBf (by decide)
      · have hne0 : V n'.id ≠ 0#64 := by
          intro hz0; have := hz_iff.1 hz0; omega
        have hmT : (V more.id).getLsbD 0 = true := by
          rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact hne0
        obtain ⟨_, _, hcall⟩ := hnext hmT
        have hrec := hcall rfl
        rw [hr24, h₂₄] at hrec
        dsimp only at hrec
        have hi'N : (V i'.id).toNat = (cs.getD 6 0#64).toNat + 1 := by
          have h1N : (1#64 : Word).toNat = 1 := rfl
          rw [hi'V, BitVec.toNat_add, h1N]
          exact Nat.mod_eq_of_lt (by omega)
        have hh'F : (V half'.id).getLsbD 0 = false := by rw [hh'B, hB] <;> rfl
        have hres := hrec hne0 (by rw [hcs6]; omega) (by rw [hcs3, hj'V, z0]; omega)
          (by rw [hcs5, hacc'V, z0]; exact Nat.zero_le _)
        rw [hcs0, hcs1, hcs2, hcs3, hcs4, hcs5, hcs6, hj'V, hacc'V, z0, hh'F, hi'N, ea, ezh, evh,
          eth] at hres
        by_cases hc1 : c = (cs.getD 6 0#64).toNat + 1
        · cases hf
          · rw [hc1]; exact hres.1
          · exact hres.2 c true (Or.inl ⟨hc1, rfl, rfl⟩)
        · exact hres.2 c hf (Or.inr ⟨by omega, by omega⟩)
    · -- The second half of the same cell.
      have hBf : (cs.getD 4 0#64).getLsbD 0 = false := Bool.eq_false_iff.mpr hB
      have hstepV : V step.id = 0#64 := by rw [hstep, hbothB, ite_eq_right hB, h0]
      have hi'V : V i'.id = cs.getD 6 0#64 := by rw [hi', ei, hstepV, BitVec.add_zero]
      have hn'V : V n'.id = a1 := by rw [hn', en, hstepV, BitVec.sub_zero]
      have hne0 : V n'.id ≠ 0#64 := by rw [hn'V]; exact nz
      have hmT : (V more.id).getLsbD 0 = true := by
        rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact hne0
      obtain ⟨_, _, hcall⟩ := hnext hmT
      have hrec := hcall rfl
      rw [hr24, h₂₄] at hrec
      dsimp only at hrec
      have hh'T : (V half'.id).getLsbD 0 = true := by rw [hh'B, hBf] <;> rfl
      have hres := hrec hne0 (by rw [hcs6, hi'V, hn'V]; exact hroom)
        (by rw [hcs3, hj'V, z0]; omega) (by rw [hcs5, hacc'V, z0]; exact Nat.zero_le _)
      rw [hcs0, hcs1, hcs2, hcs3, hcs4, hcs5, hcs6, hj'V, hacc'V, z0, hh'T, hi'V, hn'V, ea, ezh,
        evh, eth] at hres
      rcases hpos with ⟨hc, _, hhf⟩ | ⟨hlo, hhi⟩
      · rw [hc, hhf]; exact hres.1
      · exact hres.2 c hf (Or.inr ⟨hlo, hhi⟩)
  · -- Not the last: the next product of the same coefficient.
    have hlF : ¬ (V last.id).getLsbD 0 = true := by
      rw [hlastB, decide_eq_false h10]; exact Bool.false_ne_true
    have hlF' : (V last.id).getLsbD 0 = false := Bool.eq_false_iff.mpr hlF
    have hj'V : V j'.id = cs.getD 3 0#64 + 1#64 := by rw [hj', ite_eq_right hlF, hj₁, ej, h1]
    have hacc'V : V acc'.id = V sum.id := by rw [hacc', ite_eq_right hlF]
    have hh'B : (V half'.id).getLsbD 0 = (cs.getD 4 0#64).getLsbD 0 := by
      rw [hhalf', BitVec.getLsbD_xor, hlF', ehalf, Bool.xor_false]
    have hbothF : ¬ (V both.id).getLsbD 0 = true := by
      rw [hboth, BitVec.getLsbD_and, hlF', Bool.false_and]; exact Bool.false_ne_true
    have hstepV : V step.id = 0#64 := by rw [hstep, ite_eq_right hbothF, h0]
    have hi'V : V i'.id = cs.getD 6 0#64 := by rw [hi', ei, hstepV, BitVec.add_zero]
    have hn'V : V n'.id = a1 := by rw [hn', en, hstepV, BitVec.sub_zero]
    have hne0 : V n'.id ≠ 0#64 := by rw [hn'V]; exact nz
    have hmT : (V more.id).getLsbD 0 = true := by
      rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact hne0
    obtain ⟨_, _, hcall⟩ := hnext hmT
    have hrec := hcall rfl
    rw [hr24, h₂₄] at hrec
    dsimp only at hrec
    have hj'N : (V j'.id).toNat = (cs.getD 3 0#64).toNat + 1 := by
      have h1N : (1#64 : Word).toNat = 1 := rfl
      rw [hj'V, BitVec.toNat_add, h1N]
      exact Nat.mod_eq_of_lt (by omega)
    have hres := hrec hne0 (by rw [hcs6, hi'V, hn'V]; exact hroom)
      (by rw [hcs3, hj'N]; omega) (by rw [hcs5, hacc'V, hsumN, hcs3, hj'N]; omega)
    rw [hcs0, hcs1, hcs2, hcs3, hcs4, hcs5, hcs6, hj'N, hacc'V, hsumN, hh'B, hi'V, hn'V, ea, ezh,
      evh, eth] at hres
    exact ⟨multAt_step (by omega) hyterm hres.1, hres.2⟩

/-! ## The premises, inhabited; and what the contracts refuse -/

/-- A memory of zeros has `T = X Y` at its first coefficient. -/
theorem prodAt_witness : ProdAt (fun _ => (0#64, 0#64)) 0#64 0#64 0#64 false 0 false := by
  unfold ProdAt tcoef
  decide

/-- A product that is `1` where both factors are `0` is refused. -/
#tooth tooth_prod_refuses : ¬ ProdAt (fun p => if p = 5#64 then (1#64, 1#64) else (0#64, 0#64))
    0#64 0#64 5#64 false 0 false := by
  unfold ProdAt tcoef
  intro h
  exact absurd h.2 (by decide)

end PanZk.Zkvm.QuorumCertBook

#assert_std_axioms PanZk.Zkvm.QuorumCertBook.prod_region PanZk.Zkvm.QuorumCertBook.mult_region
  PanZk.Zkvm.QuorumCertBook.prod_check PanZk.Zkvm.QuorumCertBook.multAt_step
  PanZk.Zkvm.QuorumCertBook.multAt_last PanZk.Zkvm.QuorumCertBook.ocoef_eq
  PanZk.Zkvm.QuorumCertBook.prodAt_witness PanZk.Zkvm.QuorumCertBook.tooth_prod_refuses
