-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MlDsa44Book.Hint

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

/-! ## Region 15 (`mult44Src`) -/

def Mult44InputsOk (mem : Heap) (aBase zBase tBase : Word) : Prop :=
  (∀ s j, s < 4 → j < 256 → (polyVal mem (aBase + w64 (128 * s)) j).toNat < q) ∧
  (∀ s j, s < 5 → j < 256 → (polyVal mem (zBase + w64 (1152 * s)) j).toNat < nttBound 8) ∧
  (∀ j, j < 256 → (polyVal mem tBase j).toNat < nttBound 8) ∧
  (∀ j, j < 256 → (polyVal mem (tBase + 4608#64) j).toNat < nttBound 8)

def Mult44CoeffOk (mem : Heap) (aBase zBase tBase : Word) (k : Nat) : Prop :=
  (polyVal mem (tBase + 4608#64) k).toNat % q =
    wHatCoeff44
      (fun _ s j => (polyVal mem (aBase + w64 (128 * s)) j).toNat)
      (fun s j => (polyVal mem (zBase + w64 (1152 * s)) j).toNat)
      (fun j => (polyVal mem (zBase + w64 (1152 * 4)) j).toNat)
      (fun j => (polyVal mem tBase j).toNat)
      0 k

def mult44C : RegionContract := fun mem a n cs _ =>
  ∀ (aBase zBase tBase : Word) (idx : Nat),
    idx < 128 → n = w64 (128 - idx) →
    a = aBase + w64 idx → cs.getD 0 0#64 = zBase + w64 idx → cs.getD 1 0#64 = tBase + w64 idx →
    (cs.getD 2 0#64).toNat < 5 →
    (cs.getD 4 0#64).toNat < (cs.getD 2 0#64).toNat * 16793600 + 1 →
    (cs.getD 4 0#64).toNat % q = sumRange (cs.getD 2 0#64).toNat (fun s =>
      (polyVal mem (aBase + w64 (128 * s)) (if (cs.getD 3 0#64).getLsbD 0 then idx + 128 else idx)).toNat *
      (polyVal mem (zBase + w64 (1152 * s)) (if (cs.getD 3 0#64).getLsbD 0 then idx + 128 else idx)).toNat) % q →
    Mult44InputsOk mem aBase zBase tBase →
    ∀ k, k < 256 →
      ((idx < k % 128) ∨ (k % 128 = idx ∧ ((cs.getD 3 0#64).getLsbD 0 = false ∨ 128 ≤ k))) →
      Mult44CoeffOk mem aBase zBase tBase k

private theorem j_xor_1152_44 : ∀ j, j < 5 →
    ((w64 j <<< 7) ^^^ (w64 j <<< 10)) = w64 (1152 * j) := by decide

private theorem foldN_nttBound8_44 {x : Nat} (hx : x < nttBound 8) : foldN x < 8601600 := by
  unfold foldN nttBound at *; omega

set_option maxHeartbeats 900000 in
theorem mult44_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book) (h₁₅ : K 15 = mult44C) :
    RegionSatisfiesContract book sponge K mult44Src := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₁₅]
  unfold multProg
  mstep a ha; mstep n hn; mstep z hz; mstep t ht; mstep j hj; mstep half hhalf; mstep acc hacc
  mstep zero h0; mstep one h1; mstep four hfour; mstep last hlast
  mstep j₇ hj₇; mstep j₁₀ hj₁₀; mstep k hk; mstep pa hpa; mstep pz hpz
  mstep p hp; mstep qW_ hqW_; mstep c hc; mstep d hd; mstep x hx; mstep v hv
  refine (bwp_foldW (by widx)).step ?_
  intro x' _ _ _ ⟨_, bx', hx'⟩
  refine (bwp_mulRedW (by widx) h0 (by widx) (by widx)).step ?_
  intro y _ _ _ ⟨_, by_, hy⟩
  mstep three hthree; mstep e he; mstep u hu; mstep sum hsum
  refine bwp_withGuard_bind (by widx) fun g' _ _ _ _ => ?_
  mstep b hb_; mstep r hr_; mstep w hw_; mstep g hg_; mstep g' hg'_
  refine (bwp_redW (by widx)).step ?_
  intro r' _ _ _ ⟨_, br', hr'⟩
  mstep q_ hq_; mstep none_ hnone; mstep once honce; mstep ok hok
  refine (SemBWP.of_semWP (wp_requireW (by widx))).weaken ?_
  intro _ _ _ _ ⟨_, _, hreqLast⟩
  mstep j₁ hj₁; mstep j' hj'; mstep half' hhalf'; mstep acc' hacc'
  mstep both hboth; mstep step hstep; mstep a' ha'; mstep z' hz'; mstep t' ht'; mstep n' hn'; mstep more hmore
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> widx) rfl).weaken ?_
  intro _ _ _ _ ⟨_, hnext⟩
  intro aBase zBase tBase idx hidx hnEq haEq hzEq htEq hjLt haccLt haccMod hIn
  have ea : V a.id = aBase + w64 idx := (ha.trans e0).trans haEq
  have en : V n.id = w64 (128 - idx) := (hn.trans e1).trans hnEq
  have ez : V z.id = zBase + w64 idx := (hz.trans (hvc 0 (by decide))).trans hzEq
  have et : V t.id = tBase + w64 idx := (ht.trans (hvc 1 (by decide))).trans htEq
  have ej : V j.id = cs.getD 2 0#64 := hj.trans (hvc 2 (by decide))
  have ehalf : V half.id = cs.getD 3 0#64 := hhalf.trans (hvc 3 (by decide))
  have eacc : V acc.id = cs.getD 4 0#64 := hacc.trans (hvc 4 (by decide))
  generalize hjvDef : (cs.getD 2 0#64).toNat = jv at hjLt haccLt haccMod
  generalize hhbDef : (cs.getD 3 0#64).getLsbD 0 = hb at haccMod
  let pos := if hb then idx + 128 else idx
  have hposEq : (if hb = true then idx + 128 else idx) = pos := rfl
  rw [hposEq] at haccMod
  have hposLt : pos < 256 := by dsimp only [pos]; cases hb <;> simp <;> omega
  have ejW : V j.id = w64 jv := by
    rw [ej]; exact BitVec.eq_of_toNat_eq (by rw [w64, BitVec.toNat_ofNat, ← hjvDef, Nat.mod_eq_of_lt (cs.getD 2 0#64).isLt])
  have hj7Eq : V j₇.id = w64 (128 * jv) := by
    rw [hj₇, ejW]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, show (7 : UInt8).toNat = 7 from rfl, Nat.shiftLeft_eq,
      w64, w64, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]; omega
  have hkEq : V k.id = w64 (1152 * jv) := by
    rw [hk, hj₇, hj₁₀, ejW, show (7 : UInt8).toNat = 7 from rfl, show (10 : UInt8).toNat = 10 from rfl]
    exact j_xor_1152_44 jv hjLt
  have hlastB : (V last.id).getLsbD 0 = decide (jv = 4) := by
    rw [hlast, ej, hfour, maskOf_getLsbD_zero]
    by_cases h4 : jv = 4
    · simp only [h4, decide_true, decide_eq_true_eq]
      exact BitVec.eq_of_toNat_eq (by rw [hjvDef, h4]; rfl)
    · simp only [h4, decide_false, decide_eq_false_iff_not]
      intro heq; exact h4 (by rw [← hjvDef, heq]; rfl)
  have hpaEq : V pa.id = aBase + w64 (128 * jv) + w64 idx := by
    rw [hpa, ea, hj7Eq, BitVec.add_assoc, BitVec.add_comm (w64 idx), ← BitVec.add_assoc]
  have hpzEq : V pz.id = zBase + w64 (1152 * jv) + w64 idx := by
    rw [hpz, ez, hkEq, BitVec.add_assoc, BitVec.add_comm (w64 idx), ← BitVec.add_assoc]
  have hpolyRead : ∀ base : Word,
      (if hb then (mem (base + w64 idx)).2 else (mem (base + w64 idx)).1) = polyVal mem base pos := fun base => by
    dsimp only [pos]; cases hb
    · simp [polyVal_lo mem base hidx]
    · simp [polyVal_hi mem base hidx]
  have hxv : V x.id = (if jv = 4 then polyVal mem (zBase + w64 (1152 * 4)) pos
      else polyVal mem (aBase + w64 (128 * jv)) pos) ∧
      V v.id = (if jv = 4 then polyVal mem tBase pos
      else polyVal mem (zBase + w64 (1152 * jv)) pos) := by
    dsimp only [W.toConsPtr] at hc hd
    rw [hx, hv, ehalf, hhbDef, hc.1, hc.2, hd.1, hd.2, hp, hqW_, hlastB, hpaEq, hpzEq, et]
    by_cases h4 : jv = 4
    · simp only [h4, decide_true, ↓reduceIte, hpolyRead, and_self]
    · simp only [h4, decide_false, Bool.false_eq_true, ↓reduceIte, hpolyRead, and_self]
  have hxLt : (V x.id).toNat < nttBound 8 := by
    rw [hxv.1]
    by_cases h4 : jv = 4
    · simp only [h4, ↓reduceIte]; exact hIn.2.1 4 pos (by decide) hposLt
    · simp only [h4, ↓reduceIte]
      have := hIn.1 jv pos (by omega) hposLt
      unfold q nttBound at *; omega
  have hvLt : (V v.id).toNat < nttBound 8 := by
    rw [hxv.2]
    by_cases h4 : jv = 4
    · simp only [h4, ↓reduceIte]; exact hIn.2.2.1 pos hposLt
    · simp only [h4, ↓reduceIte]; exact hIn.2.1 jv pos (by omega) hposLt
  have hx'Lt : (V x'.id).toNat < 8601600 := by rw [hx']; exact foldN_nttBound8_44 hxLt
  have hprodLt : (V x'.id).toNat * (V v.id).toNat < 9007199254740992 := by
    unfold nttBound at hvLt; exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' hx'Lt hvLt) (by decide)
  have hyN : (V y.id).toNat < 16793600 ∧ (V y.id).toNat % q = ((V x.id).toNat * (V v.id).toNat) % q := by
    obtain ⟨hyBound, hyMod⟩ := hy (by omega) hprodLt
    refine ⟨hyBound, ?_⟩
    rw [show (q : Nat) = 8380417 from rfl, hyMod, Nat.mul_mod, hx', foldN_mod, ← Nat.mul_mod]
  have hsumOk : if jv = 4 then Mult44CoeffOk mem aBase zBase tBase pos else
      (V sum.id).toNat < (jv + 1) * 16793600 + 1 ∧
      (V sum.id).toNat % q = sumRange (jv + 1) (fun s =>
        (polyVal mem (aBase + w64 (128 * s)) pos).toNat *
        (polyVal mem (zBase + w64 (1152 * s)) pos).toNat) % q := by
    by_cases h4 : jv = 4
    · simp only [h4, ↓reduceIte]
      have hlT : (V last.id).getLsbD 0 = true := by rw [hlastB, h4]; rfl
      have hreq := hreqLast (by simp [hlT])
      rw [hok, hnone, honce, h0, hq_, BitVec.getLsbD_or, maskOf_getLsbD_zero, maskOf_getLsbD_zero] at hreq
      have hr0q : (V r'.id).toNat % q = 0 := by
        simp only [Bool.or_eq_true] at hreq
        rcases hreq with h0r | hqr
        · rw [decide_eq_true_eq] at h0r; rw [h0r]; rfl
        · rw [decide_eq_true_eq] at hqr; rw [hqr]; rfl
      have heN : (V e.id).toNat = 25141251 - (V y.id).toNat := by
        rw [he, hthree, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; have : (25141251#64 : Word).toNat = 25141251 := rfl; omega)]
        rfl
      have huN : (V u.id).toNat = 25141251 - (V y.id).toNat := by simp only [hu, hlT, ↓reduceIte, heN]
      have hsumN : (V sum.id).toNat = (cs.getD 4 0#64).toNat + (25141251 - (V y.id).toNat) := by
        rw [hsum, eacc, BitVec.toNat_add, huN]; omega
      have hbEq : V b.id = tBase + 4608#64 + w64 idx := by
        rw [hb_, et, BitVec.add_assoc, BitVec.add_comm (w64 idx), ← BitVec.add_assoc]
      have hwVal : V w.id = polyVal mem (tBase + 4608#64) pos := by
        dsimp only [W.toConsPtr] at hr_
        have hrT := hr_ (by simp [hlT])
        rw [hw_, ehalf, hhbDef, hrT.1, hrT.2, hbEq, hpolyRead]
      have hwLt : (V w.id).toNat < nttBound 8 := by rw [hwVal]; exact hIn.2.2.2 pos hposLt
      have hg'N : (V g'.id).toNat = (V sum.id).toNat + 268173344 - (V w.id).toNat := by
        have hgN : (V g.id).toNat = (V sum.id).toNat + 268173344 := by
          rw [hg_, BitVec.toNat_add]; have : (268173344#64 : Word).toNat = 268173344 := rfl; rw [this]; omega
        rw [hg'_, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hgN]; unfold nttBound at hwLt; omega), hgN]
      have hr'Mod : (V r'.id).toNat % q = (V g'.id).toNat % q := by
        rw [hr', show (q : Nat) = 8380417 from rfl, foldN_mod, foldN_mod, foldN_mod]
      rw [hr'Mod, hg'N, hsumN] at hr0q
      unfold Mult44CoeffOk wHatCoeff44 lCols44
      rw [h4] at haccMod
      have hyMod : (V y.id).toNat % q =
          ((polyVal mem (zBase + w64 (1152 * 4)) pos).toNat * (polyVal mem tBase pos).toNat) % q := by
        rw [hyN.2, hxv.1, hxv.2]; simp only [h4, ↓reduceIte]
      rw [← hwVal]
      generalize sumRange 4 (fun s =>
        (polyVal mem (aBase + w64 (128 * s)) pos).toNat *
        (polyVal mem (zBase + w64 (1152 * s)) pos).toNat) = S at haccMod ⊢
      generalize (polyVal mem (zBase + w64 (1152 * 4)) pos).toNat * (polyVal mem tBase pos).toNat = P at hyMod ⊢
      have hboundW : (V w.id).toNat < 268173344 := by unfold nttBound at hwLt; omega
      have hboundY : (V y.id).toNat < 25141251 := by omega
      rw [show q = 8380417 from rfl] at hr0q haccMod hyMod ⊢
      omega
    · simp only [h4, ↓reduceIte]
      have hlF : (V last.id).getLsbD 0 = false := by rw [hlastB, decide_eq_false h4]
      have huEq : V u.id = V y.id := by rw [hu, hlF]; rfl
      have hsumN : (V sum.id).toNat = (cs.getD 4 0#64).toNat + (V y.id).toNat := by
        rw [hsum, eacc, huEq, BitVec.toNat_add]; omega
      refine ⟨by omega, ?_⟩
      rw [hsumN, Nat.add_mod, haccMod, hyN.2, hxv.1, hxv.2, ite_eq_right h4, ite_eq_right h4,
        ← Nat.add_mod, Dsig.Emit.MlDsa.ByteBridge.sumRange_succ jv]
  intro target htargetLt hord
  by_cases hhit : jv = 4 ∧ target = pos
  · rcases hhit with ⟨h4, rfl⟩
    simpa only [h4, ↓reduceIte] using hsumOk
  · have hbothB : (V both.id).getLsbD 0 = decide (jv = 4 ∧ hb = true) := by
      rw [hboth, BitVec.getLsbD_and, hlastB, ehalf, hhbDef]
      by_cases h4 : jv = 4 <;> cases hb <;> simp [h4]
    have hnotEnd : ¬ (jv = 4 ∧ hb = true ∧ idx = 127) := by
      rintro ⟨h4, hbt, h127⟩
      rcases hord with hlt | ⟨heq, hor⟩
      · omega
      · rcases hor with hf | hge
        · rw [hbt] at hf; cases hf
        · apply hhit; refine ⟨h4, ?_⟩; dsimp only [pos]; simp only [hbt, ↓reduceIte]; omega
    have hstepEq : V step.id = if jv = 4 ∧ hb = true then 1#64 else 0#64 := by
      rw [hstep, hbothB, h1, h0]
      by_cases hb' : jv = 4 ∧ hb = true <;> simp [hb']
    let idx' := if jv = 4 ∧ hb = true then idx + 1 else idx
    have hidx'Lt : idx' < 128 := by
      dsimp only [idx']
      split
      next h => have hne : idx ≠ 127 := fun heq => hnotEnd ⟨h.1, h.2, heq⟩; omega
      · exact hidx
    have hn'Eq : V n'.id = w64 (128 - idx') := by
      rw [hn', en, hstepEq]; dsimp only [idx']
      split
      · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, w64, BitVec.toNat_ofNat]; omega
      · exact BitVec.sub_zero _
    have hne0 : V n'.id ≠ 0#64 := by
      intro hz
      have hto := congrArg BitVec.toNat (hn'Eq.symm.trans hz)
      rw [w64, BitVec.toNat_ofNat, show (0#64 : Word).toNat = 0 from rfl] at hto; omega
    have hmT : (V more.id).getLsbD 0 = true := by
      rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact hne0
    obtain ⟨_, _, hcall⟩ := hnext hmT
    have hrec := hcall rfl
    have hr15 : (cMult).toNat = 15 := rfl
    rw [hr15, h₁₅] at hrec
    unfold mult44C at hrec
    have hj1N : (V j₁.id).toNat = jv + 1 := by
      rw [hj₁, ej, h1, BitVec.toNat_add, hjvDef]; have : (1#64 : Word).toNat = 1 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]
    have hj'N : (V j'.id).toNat = if jv = 4 then 0 else jv + 1 := by
      rw [hj', hlastB, h0]; by_cases h4 : jv = 4 <;> simp [h4, hj1N]
    have hhalf'B : (V half'.id).getLsbD 0 = (hb != decide (jv = 4)) := by
      rw [hhalf', ehalf, BitVec.getLsbD_xor, hlastB, hhbDef]
    have hacc'Eq : V acc'.id = if jv = 4 then 0#64 else V sum.id := by
      rw [hacc', hlastB, h0]; by_cases h4 : jv = 4 <;> simp [h4]
    have advance (base : Word) : base + w64 idx + V step.id = base + w64 idx' := by
      rw [hstepEq]; dsimp only [idx']
      split
      · simp only [BitVec.add_assoc, w64_add idx 1, show w64 1 = 1#64 from rfl]
      · exact BitVec.add_zero _
    have ha'Eq : V a'.id = aBase + w64 idx' := by rw [ha', ea, advance]
    have hz'Eq : V z'.id = zBase + w64 idx' := by rw [hz', ez, advance]
    have ht'Eq : V t'.id = tBase + w64 idx' := by rw [ht', et, advance]
    simp only [vs, List.map, List.getD_cons_zero, List.getD_cons_succ] at hrec
    rw [hj'N, hhalf'B, hacc'Eq] at hrec
    refine hrec aBase zBase tBase idx' hidx'Lt hn'Eq ha'Eq hz'Eq ht'Eq
      (by by_cases h4 : jv = 4 <;> simp only [h4, ↓reduceIte] <;> omega)
      (by
        by_cases h4 : jv = 4
        · simp only [h4, ↓reduceIte]; decide
        · simp only [h4, ↓reduceIte] at hsumOk ⊢; exact hsumOk.1)
      (by
        by_cases h4 : jv = 4
        · simp only [h4, ↓reduceIte]; rfl
        · simp only [h4, ↓reduceIte, decide_false] at hsumOk ⊢
          have hbSame : (hb != false) = hb := by cases hb <;> rfl
          have hiSame : idx' = idx := by dsimp only [idx']; simp [h4]
          rw [hbSame, hiSame, hposEq]; exact hsumOk.2)
      hIn target htargetLt ?_
    by_cases h4 : jv = 4
    · cases hbf : hb
      · dsimp only [idx']
        simp only [h4, hbf, Bool.false_eq_true, and_false, ↓reduceIte, decide_true, Bool.false_bne]
        rcases hord with hlt | ⟨heq, _⟩
        · exact .inl hlt
        · right; refine ⟨heq, .inr ?_⟩
          apply Classical.byContradiction; intro hlt128
          apply hhit; refine ⟨h4, ?_⟩; dsimp only [pos]; simp only [hbf, Bool.false_eq_true, ↓reduceIte]; omega
      · dsimp only [idx']
        simp only [h4, hbf, and_self, ↓reduceIte, decide_true, bne_self_eq_false]
        rcases hord with hlt | ⟨heq, hor⟩
        · by_cases heq1 : target % 128 = idx + 1
          · exact .inr ⟨heq1, .inl trivial⟩
          · exact .inl (by omega)
        · rcases hor with hf | hge
          · rw [hbf] at hf; cases hf
          · apply False.elim; apply hhit; refine ⟨h4, ?_⟩; dsimp only [pos]; simp only [hbf, ↓reduceIte]; omega
    · dsimp only [idx']
      have hbSame : (hb != false) = hb := by cases hb <;> rfl
      simp only [h4, false_and, ↓reduceIte, decide_false, hbSame]
      exact hord

/-! ## Region 14 (`row44Src`) -/

private theorem sumRange_256_halves44 (f : Nat → Nat) :
    sumRange 256 f = sumRange 128 (fun k => f k + f (k + 128)) := by
  have hadd : ∀ m, sumRange (128 + m) f = sumRange 128 f + sumRange m (fun k => f (128 + k)) := by
    intro m; induction m with
    | zero => simp [sumRange]
    | succ m ih =>
      rw [show 128 + (m + 1) = (128 + m) + 1 by omega, Dsig.Emit.MlDsa.ByteBridge.sumRange_succ (128 + m),
        ih, Dsig.Emit.MlDsa.ByteBridge.sumRange_succ m]; omega
  rw [show (256 : Nat) = 128 + 128 by decide, hadd 128]
  have hsum : ∀ m (g1 g2 : Nat → Nat), sumRange m g1 + sumRange m g2 = sumRange m (fun k => g1 k + g2 k) := by
    intro m g1 g2; induction m with
    | zero => simp [sumRange]
    | succ m ih =>
      rw [Dsig.Emit.MlDsa.ByteBridge.sumRange_succ, Dsig.Emit.MlDsa.ByteBridge.sumRange_succ,
        Dsig.Emit.MlDsa.ByteBridge.sumRange_succ, ← ih]; omega
  rw [hsum]
  apply Dsig.Emit.MlDsa.ByteBridge.sumRange_congr
  intro k _; rw [Nat.add_comm 128 k]

private theorem bit_lt2_toNat44 (x : Word) (hx : x.toNat < 2) :
    x.toNat = if x.getLsbD 0 then 1 else 0 := by
  have h01 : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases h01 with h | h <;> rw [← BitVec.testBit_toNat, h] <;> decide

private theorem evens_len44 : ∀ l : List (W .u64), (rowProg.evens l).length = l.length / 2
  | [] => rfl | [_] => by simp [rowProg.evens]
  | _ :: _ :: tl => by simp only [rowProg.evens, List.length_cons, evens_len44 tl]; omega

private theorem odds_len44 : ∀ l : List (W .u64), (rowProg.odds l).length = l.length / 2
  | [] => rfl | [_] => by simp [rowProg.odds]
  | _ :: _ :: tl => by simp only [rowProg.odds, List.length_cons, odds_len44 tl]; omega

private theorem evens_getD44 (V : Nat → Word) :
    ∀ (l : List (W .u64)) (i : Nat), 2 * i + 1 < l.length →
      (vs V (rowProg.evens l)).getD i 0#64 = (vs V l).getD (2 * i) 0#64
  | [], _, h => by simp at h | [_], _, h => by simp at h | _ :: _ :: _, 0, _ => rfl
  | _ :: _ :: tl, i + 1, h => by
    have ih := evens_getD44 V tl i (by simp at h; omega)
    simp only [rowProg.evens, vs, List.map_cons] at ih ⊢
    rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega]; exact ih

private theorem odds_getD44 (V : Nat → Word) :
    ∀ (l : List (W .u64)) (i : Nat), 2 * i + 1 < l.length →
      (vs V (rowProg.odds l)).getD i 0#64 = (vs V l).getD (2 * i + 1) 0#64
  | [], _, h => by simp at h | [_], _, h => by simp at h | _ :: _ :: _, 0, _ => rfl
  | _ :: _ :: tl, i + 1, h => by
    have ih := odds_getD44 V tl i (by simp at h; omega)
    simp only [rowProg.odds, vs, List.map_cons] at ih ⊢
    rw [show 2 * (i + 1) + 1 = (2 * i + 1 + 1) + 1 by omega]; exact ih

private theorem below_evens44 {n : Nat} : ∀ {l : List (W .u64)}, Below l n → Below (rowProg.evens l) n
  | [], _ => below_nil | [_], _ => below_nil
  | _ :: _ :: tl, h => fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw'
    · exact h w List.mem_cons_self
    · exact below_evens44 (fun u hu => h u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))) w hw'

private theorem below_odds44 {n : Nat} : ∀ {l : List (W .u64)}, Below l n → Below (rowProg.odds l) n
  | [], _ => below_nil | [_], _ => below_nil
  | _ :: _ :: tl, h => fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw'
    · exact h w (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact below_odds44 (fun u hu => h u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))) w hw'

def Row44Ok (mem : Heap) (p t h _g w a z : Word) (r : Nat) : Prop :=
  let pr := p + w64 (20 * r)
  let tr := t + w64 (1152 * r)
  let hr := h + w64 (128 * r)
  let wr := w + w64 (12 * r)
  let ar := a + w64 (512 * r)
  unpackC mem pr tr [0#64, 4#64] 0#64 ∧
  (∀ j, j < 256 → (polyVal mem (tr + 4608#64) j).toNat < q ∧ (polyVal mem hr j).toNat < 2) ∧
  (∀ k, k < 192 →
    let grp := k / 3
    let rem := k % 3
    let a0 := useHint44 ((polyVal mem hr (4 * grp)).getLsbD 0) (polyVal mem (tr + 4608#64) (4 * grp)).toNat
    let a1 := useHint44 ((polyVal mem hr (4 * grp + 1)).getLsbD 0) (polyVal mem (tr + 4608#64) (4 * grp + 1)).toNat
    let a2 := useHint44 ((polyVal mem hr (4 * grp + 2)).getLsbD 0) (polyVal mem (tr + 4608#64) (4 * grp + 2)).toNat
    let a3 := useHint44 ((polyVal mem hr (4 * grp + 3)).getLsbD 0) (polyVal mem (tr + 4608#64) (4 * grp + 3)).toNat
    wordByte (wd mem wr (k / 8)) (k % 8) =
      if rem == 0 then UInt8.ofNat (a0 % 64 + 64 * (a1 % 4))
      else if rem == 1 then UInt8.ofNat ((a1 % 64) / 4 + 16 * (a2 % 16))
      else UInt8.ofNat ((a2 % 64) / 16 + 4 * (a3 % 64))) ∧
  (Mult44InputsOk mem ar z (tr + 1024#64) → ∀ j, j < 256 → Mult44CoeffOk mem ar z (tr + 1024#64) j)

def row44C : RegionContract := fun mem p n cs ret =>
  n ≠ 0#64 → n.toNat ≤ 4 →
    let t := cs.getD 0 0#64
    let h := cs.getD 1 0#64
    let g := cs.getD 2 0#64
    let w := cs.getD 3 0#64
    let a := cs.getD 4 0#64
    let z := cs.getD 5 0#64
    let c := cs.getD 6 0#64
    (∀ r, r < n.toNat → Row44Ok mem p t h g w a z r) ∧
    ret = c + w64 (sumRange n.toNat fun r => sumRange 256 fun j =>
      if (polyVal mem (h + w64 (128 * r)) j).getLsbD 0 then 1 else 0)

set_option maxHeartbeats 1200000 in
theorem row44_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (h₇ : K 7 = unpackC) (h₁₃ : K 13 = hint44C) (h₁₄ : K 14 = row44C) (h₁₅ : K 15 = mult44C) :
    RegionSatisfiesContract book sponge K row44Src := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₁₄]
  unfold row44Prog
  mstep p hp; mstep n hn; mstep t ht; mstep h hh; mstep g hg; mstep w hw; mstep a ha; mstep z hz; mstep c hc
  mstep zero h0; mstep one h1; mstep four hfour; mstep ku hku
  refine (bwp_callW (by widx) (by widx) (by widx) (fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallU, _⟩
  mstep m hm; mstep kh hkh; mstep wa hwa
  refine (bwp_callW (by widx) (by widx) (by widx) (fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> widx)).step ?_
  intro c' _ _ _ ⟨_, _, hcallH, _⟩
  refine (bwp_cellsW (by widx) 12 0 (Nat.le_refl _)).step ?_
  intro x _ _ _ ⟨_, bx, lx, hx⟩
  refine (bwp_cellsW (by widx) 12 0 (Nat.le_refl _)).step ?_
  intro y _ _ _ ⟨_, by_, ly, hy⟩
  refine (bwp_sameL rfl (rowProg.evens x) (y.take 12) (below_evens44 (Below.mono' bx (by omega)))
    (fun u hu => (Below.mono' by_ (by omega)) u (List.mem_of_mem_take hu))).step ?_
  intro _ _ _ _ ⟨_, hsameE⟩
  refine (bwp_sameL rfl (rowProg.odds x) (y.drop 12) (below_odds44 (Below.mono' bx (by omega)))
    (fun u hu => (Below.mono' by_ (by omega)) u (List.mem_of_mem_drop hu))).step ?_
  intro _ _ _ _ ⟨_, hsameO⟩
  mstep km hkm; mstep ta hta
  refine (bwp_callW (by widx) (by widx) (by widx) (fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallM, _⟩
  mstep p' hp'; mstep t' ht'; mstep h' hh'; mstep g' hg'; mstep w' hw'; mstep a' ha'; mstep n' hn'; mstep more hmore
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx) (fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> widx) rfl).weaken ?_
  intro ret _ _ _ ⟨hretDone, hnext⟩ nz hnLe
  have ep : V p.id = a0 := hp.trans e0
  have en : V n.id = a1 := hn.trans e1
  have et : V t.id = cs.getD 0 0#64 := ht.trans (hvc 0 (by decide))
  have eh : V h.id = cs.getD 1 0#64 := hh.trans (hvc 1 (by decide))
  have eg : V g.id = cs.getD 2 0#64 := hg.trans (hvc 2 (by decide))
  have ew : V w.id = cs.getD 3 0#64 := hw.trans (hvc 3 (by decide))
  have ea : V a.id = cs.getD 4 0#64 := ha.trans (hvc 4 (by decide))
  have ez : V z.id = cs.getD 5 0#64 := hz.trans (hvc 5 (by decide))
  have ec : V c.id = cs.getD 6 0#64 := hc.trans (hvc 6 (by decide))
  have en' : V n'.id = a1 - 1#64 := by rw [hn', en, h1]
  obtain ⟨hl, hz_iff⟩ := lanes_left nz en'
  have hU0 : unpackC mem a0 (cs.getD 0 0#64) [0#64, 4#64] 0#64 := by
    have hcu := hcallU rfl rfl
    have hr7 : (cUnpack).toNat = 7 := rfl
    rw [hku, hr7, h₇, ep, et] at hcu
    dsimp only [List.map] at hcu; rw [h0, hfour] at hcu; exact hcu
  have hH0 := by
    have hch := hcallH rfl rfl
    have hr13 : (cHint).toNat = 13 := rfl
    rw [hkh, hr13, h₁₃, hwa, et, hm] at hch
    unfold hint44C at hch
    simp only [List.map, List.getD_cons_zero, List.getD_cons_succ] at hch
    rw [eh, eg, h0, ec] at hch
    exact hch (by decide) (by decide) (by decide)
  obtain ⟨hHBounds, hc'Eq, hHPacks⟩ := hH0
  have h128N : (128#64 : Word).toNat = 128 := rfl
  have h0N : (0#64 : Word).toNat = 0 := rfl
  rw [h128N] at hHBounds hc'Eq hHPacks; rw [h0N] at hHPacks
  have hrow0 : Row44Ok mem a0 (cs.getD 0 0#64) (cs.getD 1 0#64) (cs.getD 2 0#64)
      (cs.getD 3 0#64) (cs.getD 4 0#64) (cs.getD 5 0#64) 0 := by
    simp only [Row44Ok, Nat.mul_zero, show w64 0 = 0#64 from rfl, BitVec.add_zero]
    refine ⟨hU0, ?_, ?_, ?_⟩
    · intro j hj
      by_cases h128 : j < 128
      · rw [polyVal_lo mem _ h128, polyVal_lo mem _ h128]
        have hb := hHBounds j h128; exact ⟨hb.1, hb.2.2.1⟩
      · have hsub : j - 128 < 128 := by omega
        rw [show j = (j - 128) + 128 by omega, polyVal_hi mem _ hsub, polyVal_hi mem _ hsub]
        have hb := hHBounds (j - 128) hsub; exact ⟨hb.2.1, hb.2.2.2⟩
    · intro k hk
      have hsameW : ∀ b, b < 12 →
          wd mem (cs.getD 3 0#64) b = (mem (cs.getD 2 0#64 + w64 b)).1 ∧
          wd mem (cs.getD 3 0#64) (12 + b) = (mem (cs.getD 2 0#64 + w64 b)).2 := fun b hb12 => by
        have he := hsameE b (by rw [evens_len44, lx]; exact hb12) (by simp [ly]; omega)
        have ho := hsameO b (by rw [odds_len44, lx]; exact hb12) (by simp [ly]; omega)
        rw [evens_getD44 V x b (by rw [lx]; omega), hx (2 * b) (by omega), eg] at he
        rw [odds_getD44 V x b (by rw [lx]; omega), hx (2 * b + 1) (by omega), eg] at ho
        have htakeY : (vs V (y.take 12)).getD b 0#64 = (vs V y).getD b 0#64 := by
          simp [vs_take, List.getD_eq_getElem?_getD, hb12]
        have hdropY : (vs V (y.drop 12)).getD b 0#64 = (vs V y).getD (12 + b) 0#64 := by
          simp [vs_drop, List.getD_eq_getElem?_getD]
        rw [htakeY, hy b (by omega), ew] at he
        rw [hdropY, hy (12 + b) (by omega), ew] at ho
        simp only [↓reduceIte, Nat.mul_zero, Nat.zero_add] at he ho
        rw [← he, ← ho]
        simp only [wd, show 2 * b % 2 = 0 by omega, show 2 * b / 2 = b by omega, ↓reduceIte,
          show (2 * b + 1) % 2 = 1 by omega, show (2 * b + 1) / 2 = b by omega]
        exact ⟨trivial, rfl⟩
      have hlt64 : ∀ b w, useHint44 b w < 64 := fun b w => Nat.lt_trans (useHint44_lt_44 b w) (by decide)
      by_cases hk96 : k < 96
      · let t := k / 24
        let b := k % 24
        have ht4 : t < 4 := by omega
        have hb24 : b < 24 := by omega
        have hpack := hHPacks t (by omega)
        have htri : ((mem (cs.getD 2 0#64 + w64 (3 * t))).1,
                     (mem (cs.getD 2 0#64 + w64 (3 * t + 1))).1,
                     (mem (cs.getD 2 0#64 + w64 (3 * t + 2))).1) =
            packRun6 triZero ((List.range 32).map fun u =>
              useHint44 ((polyVal mem (cs.getD 1 0#64) (32 * t + u)).getLsbD 0)
                (polyVal mem (cs.getD 0 0#64 + 4608#64) (32 * t + u)).toNat) := by
          by_cases ht0 : t = 0
          · simp only [ht0, ↓reduceIte, Nat.mul_zero, Nat.zero_add, Nat.sub_zero] at hpack ⊢
            rw [hpack.1]
            apply congrArg (packRun6 triZero)
            apply List.map_congr_left; intro u hu
            have hu32 : u < 32 := List.mem_range.1 hu
            rw [polyVal_lo mem _ (by omega), polyVal_lo mem _ (by omega)]
          · simp only [ht0, ↓reduceIte, Nat.sub_zero] at hpack
            rw [hpack.1]
            apply congrArg (packRun6 triZero)
            apply List.map_congr_left; intro u hu
            have hu32 : u < 32 := List.mem_range.1 hu
            rw [polyVal_lo mem _ (by omega), polyVal_lo mem _ (by omega)]
        have hwd : wd mem (cs.getD 3 0#64) (k / 8) =
            triWord ((mem (cs.getD 2 0#64 + w64 (3 * t))).1,
                     (mem (cs.getD 2 0#64 + w64 (3 * t + 1))).1,
                     (mem (cs.getD 2 0#64 + w64 (3 * t + 2))).1) (b / 8) := by
          have hk8 : k / 8 = 3 * t + b / 8 := by omega
          rw [hk8, (hsameW (3 * t + b / 8) (by omega)).1]
          have hb3 : b / 8 = 0 ∨ b / 8 = 1 ∨ b / 8 = 2 := by omega
          rcases hb3 with h0' | h1' | h2' <;> simp [*, triWord]
        rw [hwd, htri, show k % 8 = b % 8 by omega]
        have hwb := wordByte_of_packRun6 (fun u =>
          useHint44 ((polyVal mem (cs.getD 1 0#64) (32 * t + u)).getLsbD 0)
            (polyVal mem (cs.getD 0 0#64 + 4608#64) (32 * t + u)).toNat)
          (fun _ _ => hlt64 _ _) triZero b hb24
        dsimp only at hwb
        rw [hwb, show b % 3 = k % 3 by omega,
          show 32 * t + 4 * (b / 3) = 4 * (k / 3) by omega,
          show 32 * t + (4 * (b / 3) + 1) = 4 * (k / 3) + 1 by omega,
          show 32 * t + (4 * (b / 3) + 2) = 4 * (k / 3) + 2 by omega,
          show 32 * t + (4 * (b / 3) + 3) = 4 * (k / 3) + 3 by omega]
      · let k' := k - 96
        let t := k' / 24
        let b := k' % 24
        have ht4 : t < 4 := by omega
        have hb24 : b < 24 := by omega
        have hpack := hHPacks t (by omega)
        have htri : ((mem (cs.getD 2 0#64 + w64 (3 * t))).2,
                     (mem (cs.getD 2 0#64 + w64 (3 * t + 1))).2,
                     (mem (cs.getD 2 0#64 + w64 (3 * t + 2))).2) =
            packRun6 triZero ((List.range 32).map fun u =>
              useHint44 ((polyVal mem (cs.getD 1 0#64) (128 + 32 * t + u)).getLsbD 0)
                (polyVal mem (cs.getD 0 0#64 + 4608#64) (128 + 32 * t + u)).toNat) := by
          by_cases ht0 : t = 0
          · simp only [ht0, ↓reduceIte, Nat.mul_zero, Nat.add_zero, Nat.sub_zero] at hpack ⊢
            rw [hpack.2]
            apply congrArg (packRun6 triZero)
            apply List.map_congr_left; intro u hu
            have hu32 : u < 32 := List.mem_range.1 hu
            rw [show 128 + u = u + 128 by omega, polyVal_hi mem _ (by omega), polyVal_hi mem _ (by omega)]
          · simp only [ht0, ↓reduceIte, Nat.sub_zero] at hpack
            rw [hpack.2]
            apply congrArg (packRun6 triZero)
            apply List.map_congr_left; intro u hu
            have hu32 : u < 32 := List.mem_range.1 hu
            rw [show 128 + 32 * t + u = (32 * t + u) + 128 by omega,
              polyVal_hi mem _ (by omega), polyVal_hi mem _ (by omega)]
        have hwd : wd mem (cs.getD 3 0#64) (k / 8) =
            triWord ((mem (cs.getD 2 0#64 + w64 (3 * t))).2,
                     (mem (cs.getD 2 0#64 + w64 (3 * t + 1))).2,
                     (mem (cs.getD 2 0#64 + w64 (3 * t + 2))).2) (b / 8) := by
          have hk8 : k / 8 = 12 + (3 * t + b / 8) := by omega
          rw [hk8, (hsameW (3 * t + b / 8) (by omega)).2]
          have hb3 : b / 8 = 0 ∨ b / 8 = 1 ∨ b / 8 = 2 := by omega
          rcases hb3 with h0' | h1' | h2' <;> simp [*, triWord]
        rw [hwd, htri, show k % 8 = b % 8 by omega]
        have hwb := wordByte_of_packRun6 (fun u =>
          useHint44 ((polyVal mem (cs.getD 1 0#64) (128 + 32 * t + u)).getLsbD 0)
            (polyVal mem (cs.getD 0 0#64 + 4608#64) (128 + 32 * t + u)).toNat)
          (fun _ _ => hlt64 _ _) triZero b hb24
        dsimp only at hwb
        rw [hwb, show b % 3 = k % 3 by omega,
          show 128 + 32 * t + 4 * (b / 3) = 4 * (k / 3) by omega,
          show 128 + 32 * t + (4 * (b / 3) + 1) = 4 * (k / 3) + 1 by omega,
          show 128 + 32 * t + (4 * (b / 3) + 2) = 4 * (k / 3) + 2 by omega,
          show 128 + 32 * t + (4 * (b / 3) + 3) = 4 * (k / 3) + 3 by omega]
    · intro hIn j hj
      have hcm := hcallM rfl rfl
      have hr15 : (cMult).toNat = 15 := rfl
      rw [hkm, hr15, h₁₅, ea, hm] at hcm
      unfold mult44C at hcm
      simp only [List.map, List.getD_cons_zero, List.getD_cons_succ] at hcm
      rw [ez, hta, et, h0] at hcm
      exact hcm (cs.getD 4 0#64) (cs.getD 5 0#64) (cs.getD 0 0#64 + 1024#64) 0 (by decide) rfl
        (by simp [w64]) (by simp [w64]) (by simp [w64]) (by decide) (by decide) (by simp [sumRange])
        hIn j hj (by
          by_cases h0j : j % 128 = 0
          · exact .inr ⟨h0j, .inl rfl⟩
          · exact .inl (by omega))
  have hc'Sum : V c'.id = cs.getD 6 0#64 + w64 (sumRange 256 fun j =>
      if (polyVal mem (cs.getD 1 0#64) j).getLsbD 0 then 1 else 0) := by
    rw [hc'Eq, sumRange_256_halves44]
    refine congrArg (cs.getD 6 0#64 + ·) (congrArg w64 ?_)
    apply Dsig.Emit.MlDsa.ByteBridge.sumRange_congr
    intro k hk
    have hb := hHBounds k hk
    rw [polyVal_lo mem _ hk, polyVal_hi mem _ hk, bit_lt2_toNat44 _ hb.2.2.1, bit_lt2_toNat44 _ hb.2.2.2]
  by_cases h0' : V n'.id = 0#64
  · have hzero : (V n'.id).toNat = 0 := hz_iff.1 h0'
    have hn1 : a1.toNat = 1 := by omega
    have hmF : (V more.id).getLsbD 0 = false := by rw [hmore, maskOf_getLsbD_zero, h0']; rfl
    refine ⟨(fun r hr => by rw [show r = 0 by omega]; exact hrow0), ?_⟩
    rw [hretDone hmF, hc'Sum, hn1]; simp [sumRange, w64]
  · have hmT : (V more.id).getLsbD 0 = true := by
      rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact h0'
    obtain ⟨_, _, hcall⟩ := hnext hmT
    have hrec := hcall rfl
    have hr14 : (cRow).toNat = 14 := rfl
    rw [hr14, h₁₄] at hrec
    unfold row44C at hrec
    simp only [vs, List.map, List.getD_cons_zero, List.getD_cons_succ] at hrec
    rw [hp', ep, ht', et, hh', eh, hg', eg, hw', ew, ha', ea, ez, hc'Sum] at hrec
    obtain ⟨hRows, hRet⟩ := hrec h0' (by omega)
    refine ⟨fun r hr => ?_, ?_⟩
    · match r with
      | 0 => exact hrow0
      | r + 1 =>
        have hr' := hRows r (by omega)
        have shift (x : Word) (n : Nat) :
            x + w64 n + w64 (n * r) = x + w64 (n * (r + 1)) := by
          rw [BitVec.add_assoc, ← w64_add, Nat.mul_succ, Nat.add_comm n]
        simp only [Row44Ok, show (20#64 : Word) = w64 20 from rfl, show (1152#64 : Word) = w64 1152 from rfl,
          show (128#64 : Word) = w64 128 from rfl, show (12#64 : Word) = w64 12 from rfl,
          show (512#64 : Word) = w64 512 from rfl, shift] at hr' ⊢
        exact hr'
    · rw [hRet, hl, sumRange_shift_one (V n'.id).toNat]
      have hshift : ∀ r, cs.getD 1 0#64 + 128#64 + w64 (128 * r) =
          cs.getD 1 0#64 + w64 (128 * (r + 1)) := by
        intro r
        rw [BitVec.add_assoc, show (128#64 : Word) = w64 128 from rfl, ← w64_add, Nat.mul_succ, Nat.add_comm 128]
      simp only [Nat.mul_zero, show w64 0 = 0#64 from rfl, BitVec.add_zero, hshift]
      rw [w64_add, BitVec.add_assoc]

#assert_std_axioms mult44_region row44_region

end PanZk.Zkvm.MlDsa44Book
