-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MlDsaBook.Sponge

/-!
# SHAKE's first twelve rounds, four a lane

The hash port permutes by the last twelve rounds of Keccak-f. SHAKE needs the first twelve too, and `MlDsaBook.spongeSrc`
writes them out: 10,200 of its 10,800 terms, and what a verifier pays for a proof grows with the terms of a program. Here a
region does four rounds and calls itself (`roundsSrc`, region 23), and `dirSpongeSrc` is the sponge of region 1 with a call in
their place. Its contract is the sponge's, `spongeC`, so whatever calls region 1 does not see which of them is there.
-/
namespace PanZk.Zkvm.SolanaSquared.DirectoryEditChild

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.SolanaSquared.Book (Word w64)
open PanZk.Zkvm.MlDsaBook
open Dsig.Compiler Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets (eval_word eval_xor eval_not)
open Dsig.Compiler.SlabKeccak (chiRow chi_alg bLin bLin_eval rhoPiLimb keccakRoundBV keccakRoundBV_congr rcF keccakFRounds
  keccakFRounds_succ keccakFRounds_congr keccakF keccakP12 keccakRounds_congr)

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

/-! ## Four rounds whose constants are words -/

/-- A round's row for the limb `i`, with the constant in the word `r`. -/
def chiRowV (b r i : Nat) : SlabAndRow :=
  ⟨(bLin b ((i + 1) % 5 + 5 * (i / 5))).not, bLin b ((i + 2) % 5 + 5 * (i / 5)),
    ((SlabLin.word (b + 25 + i)).xor (bLin b i)).xor (if i = 0 then SlabLin.word r else SlabLin.const 0#64)⟩

theorem chiRowV_sat_iff (w : Nat → BitVec 64) (b r i : Nat) :
    (chiRowV b r i).Sat w ↔ w (b + 25 + i) = keccakRoundBV (w r) (fun j => w (b + j)) i := by
  have e : (if i = 0 then SlabLin.word r else SlabLin.const 0#64).eval w = if i = 0 then w r else 0#64 := by
    split <;> simp [eval_word, SlabGadgets.eval_const]
  unfold SlabAndRow.Sat chiRowV keccakRoundBV
  simp only [eval_not, eval_xor, eval_word, e, bLin_eval]
  exact chi_alg _ _ _ _

/-- Four constants, then the states: the one that goes in and the ones after each round. -/
def fourCircuit : WordCircuit where
  numWords := 129
  inputWords := 29
  outputOffset := 104
  outputWords := 25
  andRows := ((List.range 4).flatMap fun k => (List.range 25).map (chiRowV (4 + 25 * k) k)).map slabRowToWord
  mulRows := []

def four_ : HostedCircuit := ⟨fourCircuit, rfl⟩

/-- `m` rounds from the one numbered `a`. -/
def roundsFrom (a : Nat) : Nat → (Nat → Word) → Nat → Word
  | 0, s => s
  | m + 1, s => keccakRoundBV (rcF (a + m)) (roundsFrom a m s)

theorem roundsFrom_congr (a : Nat) {s t : Nat → Word} (h : ∀ j, j < 25 → s j = t j) :
    ∀ m i, i < 25 → roundsFrom a m s i = roundsFrom a m t i
  | 0, i, hi => h i hi
  | m + 1, i, _ => keccakRoundBV_congr _ (fun j hj => roundsFrom_congr a h m j hj) i

theorem roundsFrom_add (a b : Nat) (s : Nat → Word) : ∀ m, roundsFrom (a + b) m (roundsFrom a b s) = roundsFrom a (b + m) s
  | 0 => rfl
  | m + 1 => by
    show keccakRoundBV (rcF (a + b + m)) (roundsFrom (a + b) m (roundsFrom a b s)) = keccakRoundBV (rcF (a + (b + m))) (roundsFrom a (b + m) s)
    rw [roundsFrom_add a b s m, Nat.add_assoc]

theorem roundsFrom_zero (s : Nat → Word) : ∀ m, roundsFrom 0 m s = keccakFRounds m s
  | 0 => by simp [roundsFrom, keccakFRounds]
  | m + 1 => by rw [keccakFRounds_succ, ← roundsFrom_zero s m, roundsFrom, Nat.zero_add]

theorem four_rounds {w : Nat → Word} {a : Nat} (h : fourCircuit.Sat w) (rc : ∀ k, k < 4 → w k = rcF (a + k)) :
    ∀ k, k ≤ 4 → ∀ i, i < 25 → w (4 + 25 * k + i) = roundsFrom a k (fun j => w (4 + j)) i := by
  have row : ∀ k, k < 4 → ∀ i, i < 25 → w (4 + 25 * k + 25 + i) = keccakRoundBV (w k) (fun j => w (4 + 25 * k + j)) i := fun k hk i hi => by
    have m : slabRowToWord (chiRowV (4 + 25 * k) k i) ∈ fourCircuit.andRows :=
      List.mem_map_of_mem (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, List.mem_map_of_mem (List.mem_range.2 hi)⟩)
    exact (chiRowV_sat_iff w _ _ i).1 ((slabRowToWord_sat_iff _ w).1 (h.1 _ m))
  intro k
  induction k with
  | zero => intro _ i _; rfl
  | succ k ih =>
    intro hk i hi
    rw [show 4 + 25 * (k + 1) + i = 4 + 25 * k + 25 + i by omega, row k (by omega) i hi, rc k (by omega)]
    exact keccakRoundBV_congr _ (fun j hj => ih (by omega) j hj) i

/-! ## A list of words in the heap -/

def spineM : List (W .u64) → W .u64 → SemM (W .u64)
  | [], t => pure t
  | x :: l, t => do
    let r ← spineM l t
    let c ← consAllocW x r
    pure c.fromConsPtr

theorem spineWord_cons {p x t : Word} (hp : mem p = (x, t)) :
    spineWord mem p 0 = x ∧ ∀ i, spineWord mem p (i + 1) = spineWord mem t i := by
  refine ⟨by simp [spineWord, spinePtr, hp], fun i => ?_⟩
  have hptr : ∀ j, spinePtr mem p (j + 1) = spinePtr mem t j := fun j => by
    induction j with
    | zero => simp [spinePtr, hp]
    | succ j ih => show (mem (spinePtr mem p (j + 1))).2 = (mem (spinePtr mem t j)).2; rw [ih]
  simp only [spineWord, hptr]

theorem spineM_bwp {gVal : Bool} : ∀ (l : List (W .u64)) {t : W .u64} {n : Nat} {es : ESt}, Below l n → t.id < n →
    SemBWP mem sponge C V g gVal n es (spineM l t) (fun r m _ => n ≤ m ∧ r.id < m ∧
      (gVal = true → ∀ i, i < l.length → spineWord mem (V r.id) i = (vs V l).getD i 0#64))
  | [], t, n, es, _, ht => by unfold spineM; exact .pure fun _ _ _ => ⟨Nat.le_refl _, ht, fun _ i h => absurd h (by simp)⟩
  | x :: l, t, n, es, hl, ht => by
    unfold spineM
    refine (spineM_bwp l (fun w m => hl w (List.mem_cons_of_mem _ m)) ht).step ?_
    intro r _ _ _ ⟨_, br, er⟩
    refine (bwp_consAllocW (Nat.lt_of_lt_of_le (hl x List.mem_cons_self) (by omega)) br).step ?_
    intro c _ _ _ ⟨_, bc, ec, _⟩
    refine .pure fun _ _ _ => ⟨by omega, bc, fun on i hi => ?_⟩
    obtain ⟨a, b⟩ := spineWord_cons (ec on)
    cases i with
    | zero => exact a
    | succ i => exact (b i).trans (er on i (by simpa using hi))

def unspineM : Nat → W .u64 → SemM (List (W .u64))
  | 0, _ => pure []
  | k + 1, p => do
    let c ← consReadW p.toConsPtr
    let r ← unspineM k c.2
    pure (c.1 :: r)

theorem unspineM_bwp : ∀ (k : Nat) {p : W .u64} {n : Nat} {es : ESt}, p.id < n →
    SemBWP mem sponge C V g true n es (unspineM k p) (fun l m _ => n ≤ m ∧ Below l m ∧ l.length = k ∧
      ∀ i, i < k → (vs V l).getD i 0#64 = spineWord mem (V p.id) i)
  | 0, _, _, _, _ => by unfold unspineM; exact .pure fun _ _ _ => ⟨Nat.le_refl _, below_nil, rfl, fun i h => absurd h (by omega)⟩
  | k + 1, p, n, es, hp => by
    unfold unspineM
    refine (bwp_consReadW (p := p.toConsPtr) hp).step ?_
    intro c _ _ _ ⟨_, b1, b2, ec, _⟩
    refine (unspineM_bwp k b2).step ?_
    intro r _ _ _ ⟨_, br, lr, er⟩
    refine .pure fun _ _ _ => ⟨by omega, fun w hw => ?_, by simp [lr], fun i hi => ?_⟩
    · rcases List.mem_cons.mp hw with rfl | hw
      · omega
      · exact br w hw
    · have both : mem (V p.id) = (V c.1.id, V c.2.id) := Prod.ext (ec rfl).1.symm (ec rfl).2.symm
      obtain ⟨a, b⟩ := spineWord_cons both
      cases i with
      | zero => exact a.symm
      | succ i => exact (er i (by omega)).trans (b i).symm

/-! ## The region of four rounds -/

def cRounds : Word := 23#64

/-- The constant of round `4 (3 - left) + k`. -/
def rcM (third second : W .mask) (k : Nat) : SemM (W .u64) := do
  let a ← constW (rcF k)
  let b ← constW (rcF (4 + k))
  let c ← constW (rcF (8 + k))
  let x ← muxW second b c
  muxW third a x

def roundsProg : SemM (W .u64) := do
  let left ← arg1W
  let zero ← constW 0#64
  let one ← constW 1#64
  let three ← constW 3#64
  let two ← constW 2#64
  let third ← left === three
  let second ← left === two
  let r0 ← rcM third second 0
  let r1 ← rcM third second 1
  let r2 ← rcM third second 2
  let r3 ← rcM third second 3
  let y ← blockW four_ ([r0, r1, r2, r3] ++ carried 0 25)
  let left' ← left -w one
  let more ← neZeroW left'
  -- The last lane alone leaves the state in the heap.
  let last ← ~w more
  let out ← withGuard last (spineM y zero)
  loopW cRounds more zero left' y out

def roundsSrc : SemSrc := SemM.regionC 23 "dir_rounds" 1 25 roundsProg

/-- The rounds left, four for each of `n`, up to the twelfth. -/
def roundsC : RegionContract := fun mem _ n cs ret => n ≠ 0#64 → n.toNat ≤ 3 →
  ∀ i, i < 25 → spineWord mem ret i = roundsFrom (12 - 4 * n.toNat) (4 * n.toNat) (fun j => cs.getD j 0#64) i

theorem rcM_bwp {third second : W .mask} (h3 : third.id < n) (h2 : second.id < n) (k : Nat) :
    SemBWP mem sponge C V g true n es (rcM third second k) (fun o m _ => n ≤ m ∧ o.id < m ∧
      V o.id = if (V third.id).getLsbD 0 then rcF k else if (V second.id).getLsbD 0 then rcF (4 + k) else rcF (8 + k)) := by
  unfold rcM
  bstep a ha
  bstep b hb
  bstep c hc
  bstep x hx
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).weaken ?_
  intro o _ _ _ ⟨_, bo, _, ho⟩
  refine ⟨by omega, bo, ?_⟩
  rw [ho, hx, ha, hb, hc]

theorem rounds_region {book : SemBook} (K : BookContracts book) (h23 : K 23 = roundsC) :
    RegionSatisfiesContract book sponge K roundsSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h23]
  unfold roundsProg arg1W
  simp only [pure_bind]
  bstep zero hz
  bstep one h1
  bstep three h3
  bstep two h2
  bstep third ht
  bstep second hs
  refine (rcM_bwp (by omega) (by omega) 0).step ?_
  intro r0 _ _ _ ⟨_, b0, c0⟩
  refine (rcM_bwp (by omega) (by omega) 1).step ?_
  intro r1 _ _ _ ⟨_, b1, c1⟩
  refine (rcM_bwp (by omega) (by omega) 2).step ?_
  intro r2 _ _ _ ⟨_, b2, c2⟩
  refine (rcM_bwp (by omega) (by omega) 3).step ?_
  intro r3 _ _ _ ⟨_, b3, c3⟩
  refine (bwp_blockW (c := four_) (ins := [r0, r1, r2, r3] ++ carried 0 25) (fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> omega
    · exact below_carried (by omega) w hw)).step ?_
  intro y _ _ _ ⟨_, by_, ly, v, sat, hin, hout⟩
  bstep left' hl
  bstep more hm
  bstep last hla
  refine bwp_withGuard_bind (by omega) fun g' _ _ _ _ => ?_
  refine (spineM_bwp y (Below.mono' by_ (by omega)) (by omega)).weaken ?_
  intro out _ _ _ ⟨_, bout, eout⟩
  refine (bwp_loopW (by omega) (by omega) (by omega) bout (Below.mono' by_ (by omega)) rfl).weaken ?_
  intro ret _ _ _ ⟨done, again⟩ nz small i hi
  have e1' : V (⟨1⟩ : W .u64).id = a1 := e1
  have en : V left'.id = a1 - 1#64 := by rw [hl, h1]; exact congrArg (· - 1#64) e1
  obtain ⟨len, zero_iff⟩ := lanes_left nz en
  have ly' : y.length = 25 := ly
  -- What the four constants are, by how much is left.
  have consts : ∀ k, k < 4 → v k = rcF (12 - 4 * a1.toNat + k) := fun k hk => by
    have third_ : (V third.id).getLsbD 0 = decide (a1 = 3#64) := by rw [ht, maskOf_getLsbD_zero, h3, e1']
    have second_ : (V second.id).getLsbD 0 = decide (a1 = 2#64) := by rw [hs, maskOf_getLsbD_zero, h2, e1']
    have which : a1 = 3#64 ∨ a1 = 2#64 ∨ a1 = 1#64 := by
      have : a1.toNat ≠ 0 := by omega
      rcases (by omega : a1.toNat = 3 ∨ a1.toNat = 2 ∨ a1.toNat = 1) with h | h | h
      · exact .inl (BitVec.eq_of_toNat_eq h)
      · exact .inr (.inl (BitVec.eq_of_toNat_eq h))
      · exact .inr (.inr (BitVec.eq_of_toNat_eq h))
    have at_ : v k = (vs V ([r0, r1, r2, r3] ++ carried 0 25)).getD k 0#64 := hin k (show k < 29 by omega)
    rw [at_]
    rw [third_, second_] at c0 c1 c2 c3
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
      simp only [vs, List.cons_append, List.nil_append, List.map_cons, List.getD_cons_zero, List.getD_cons_succ, c0, c1, c2, c3] <;>
      rcases which with rfl | rfl | rfl <;> rfl
  have start : ∀ j, j < 25 → v (4 + j) = cs.getD j 0#64 := fun j hj => by
    rw [hin (4 + j) (show 4 + j < 29 by omega), vs_append, getD_append_r (by simp [vs]), show 4 + j - (vs V [r0, r1, r2, r3]).length = j by simp [vs],
      vs_carried hj]
    exact hvc j hj
  have after : ∀ j, j < 25 → (vs V y).getD j 0#64 = roundsFrom (12 - 4 * a1.toNat) 4 (fun j => cs.getD j 0#64) j := fun j hj => by
    rw [hout j hj]
    refine (four_rounds sat consts 4 (Nat.le_refl _) j hj).trans ?_
    exact roundsFrom_congr _ start 4 j hj
  have rest : roundsFrom (12 - 4 * a1.toNat) (4 * a1.toNat) (fun j => cs.getD j 0#64) i =
      roundsFrom (12 - 4 * (V left'.id).toNat) (4 * (V left'.id).toNat) (fun j => (vs V y).getD j 0#64) i := by
    rw [show 4 * a1.toNat = 4 + 4 * (V left'.id).toNat by omega, ← roundsFrom_add,
      show 12 - (4 + 4 * (V left'.id).toNat) + 4 = 12 - 4 * (V left'.id).toNat by omega]
    refine (roundsFrom_congr _ (fun j hj => ?_) _ i hi).symm
    rw [after j hj, show 12 - 4 * a1.toNat = 12 - (4 + 4 * (V left'.id).toNat) by omega]
  rw [rest]
  by_cases fin : V left'.id = 0#64
  · have off : (V more.id).getLsbD 0 = false := by rw [hm, maskOf_getLsbD_zero, fin]; rfl
    rw [done off, eout (by rw [hla, BitVec.getLsbD_not, off]; rfl) i (by omega), zero_iff.1 fin]
    rfl
  · have on : (V more.id).getLsbD 0 = true := by rw [hm, maskOf_getLsbD_zero, decide_eq_true_eq]; exact fin
    obtain ⟨_, _, call⟩ := again on
    have said := call rfl
    rw [show cRounds.toNat = 23 from rfl, h23] at said
    exact said fin (show (V left'.id).toNat ≤ 3 by omega) i hi

/-! ## The sponge -/

/-- Keccak-f, its first twelve rounds in region 23 and the others at the hash port. -/
def keccakCallM (st : List (W .u64)) : SemM (List (W .u64)) := do
  let region ← constW cRounds
  let zero ← constW 0#64
  let three ← constW 3#64
  let r ← callW region zero three st
  let half ← unspineM 25 r
  permW half

theorem keccakCallM_bwp (hp : IsPerm sponge)
    (hC : ∀ r, C r → r.region = cRounds → r.status = 0#64 → roundsC mem r.arg0 r.arg1 r.carry r.ret)
    {st : List (W .u64)} (hs : Below st n) (len : st.length = 25) :
    SemBWP mem sponge C V g true n es (keccakCallM st) (fun o m _ => n ≤ m ∧ Below o m ∧ o.length = 25 ∧
      ∀ i, i < 25 → (vs V o).getD i 0#64 = keccakF (fun j => (vs V st).getD j 0#64) i) := by
  unfold keccakCallM
  bstep region hr
  bstep zero hz
  bstep three h3
  refine (bwp_callW (by omega) (by omega) (by omega) (fun w hw => Nat.lt_of_lt_of_le (hs w hw) (by omega))).step ?_
  intro r _ _ _ ⟨_, br, call, _⟩
  refine (unspineM_bwp 25 br).step ?_
  intro half _ _ _ ⟨_, bh, lh, eh⟩
  refine (bwp_permW hp bh lh).weaken ?_
  intro o _ _ _ ⟨_, bo, lo, ho⟩
  refine ⟨by omega, bo, lo, fun i hi => ?_⟩
  have said := hC _ (call rfl) hr rfl
  rw [show V three.id = 3#64 from h3] at said
  have twelve := said (show (3#64 : Word) ≠ 0#64 by decide) (show (3#64 : Word).toNat ≤ 3 by decide)
  rw [ho i hi, ← halves_are_keccak _ i]
  refine keccakRounds_congr (fun j hj => ?_) 12 i hi
  rw [eh j hj, twelve j hj, show 12 - 4 * (3#64 : Word).toNat = 0 from rfl, show 4 * (3#64 : Word).toNat = 12 from rfl, roundsFrom_zero]
  rfl

/-- `MlDsaBook.spongeProg` with a call for the rounds it writes out. -/
def dirSpongeProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let half ← carryInW 25 .mask
  let has ← carryInW 26 .mask
  let o ← carryInW 27
  let zero ← constW 0#64
  let one ← constW 1#64
  let m ← withGuard has (cellsW p 0 9)
  let w ← fromW half m 17
  let x ← xorL w (carried 0 25)
  let y ← keccakCallM x
  let out ← cellsW o 0 11
  sameL (out.take 21) y
  let up ← muxW half one zero
  let p₁ ← addKW p 8#64
  let p' ← p₁ +w up
  let half' ← ~w half
  let o' ← addKW o 11#64
  let n' ← n -w one
  let more ← neZeroW n'
  loopW cSponge more p' n' (y ++ [(⟨half'.id⟩ : W .u64), ⟨has.id⟩, o']) zero

def dirSpongeSrc : SemSrc := SemM.regionC 1 "dir_sponge" 1 28 dirSpongeProg

theorem dirSponge_region {book : SemBook} (hp : IsPerm sponge) (K : BookContracts book) (h₁ : K 1 = spongeC) (h₂₃ : K 23 = roundsC) :
    RegionSatisfiesContract book sponge K dirSpongeSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₁]
  unfold dirSpongeProg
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
  refine (keccakCallM_bwp hp (fun r hC reg st => by have := hC st; rw [reg] at this; exact h₂₃ ▸ this) bx lx).step ?_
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
      rw [show cSponge.toNat = 1 from rfl, h₁] at hsr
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

#assert_std_axioms chiRowV_sat_iff four_rounds spineM_bwp unspineM_bwp rounds_region keccakCallM_bwp dirSponge_region
end PanZk.Zkvm.SolanaSquared.DirectoryEditChild
