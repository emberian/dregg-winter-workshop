-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileEntryImpl
import PanZk.Zkvm.SolanaSquaredAgileEvalTms
import PanZk.Zkvm.SolanaSquaredAgileAluWord
import PanZk.Zkvm.SolanaSquaredAgileEntryDefer

/-!
# Region 13 counts the steps of a program

The order of two verifiers and the prize of the better one go by this count. `codeSteps` is the count of
`AgileVerifier`'s programs: one for each node, 512 more for a signature, and a loop's body as often as it
runs. `code_counted`: a successful call on a program that the heap has at `p` comes back with exactly that
number, and it is below `2 ^ 61`. Every activation refuses a count that is not, so no sum above it wraps.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (withG_bwp bit_mask)
open PanZk.Zkvm.ProofFission.Book (low high)
open PanZk.ZkLean.AgileVerifier (Tm Tms Fm Code bitsVal)

set_option autoImplicit false
set_option maxRecDepth 8192

/-! ## The count of a program -/

def tmSteps : Tm → Nat
  | .lit _ | .reg _ | .ext _ => 1
  | .rd a b | .hash a b | .add a b | .mul a b | .op _ a b => tmSteps a + tmSteps b + 1
  | .sig a b c d => tmSteps a + tmSteps b + tmSteps c + tmSteps d + 513

def fmSteps : Fm → Nat
  | .tt => 1
  | .eq a b => tmSteps a + tmSteps b + 1
  | .and f g | .or f g => fmSteps f + fmSteps g + 1

def codeSteps : Code → Nat
  | .set t => tmSteps t + 1
  | .assert f => fmSteps f + 1
  | .seq c d => codeSteps c + codeSteps d + 1
  | .loop n c => bitsVal n * codeSteps c + 1

/-! ## One activation -/

/-- The tags of a node with two children whose counts add up with one more. -/
def Two (x : Word) : Prop :=
  x = 2#64 ∨ x = 3#64 ∨ x = 4#64 ∨ x = 5#64 ∨ x = 6#64 ∨ x = 10#64 ∨ x = 11#64 ∨ x = 12#64 ∨ x = 15#64

/-- What one activation at `p` came back with, by the calls that it made on the children. -/
structure Once (mem : Heap) (sponge : SpongeRel) (p out : Word) : Prop where
  low : out.toNat < 2 ^ 61
  leaf : (mem p).1 = 0#64 ∨ (mem p).1 = 1#64 ∨ (mem p).1 = 8#64 ∨ (mem p).1 = 9#64 → out = 1#64
  one : (mem p).1 = 13#64 ∨ (mem p).1 = 14#64 → ∃ a, StepsRead mem sponge (mem (p + 1#64)).1 a ∧ out = a + 1#64
  loop : (mem p).1 = 16#64 → ∃ a m, StepsRead mem sponge (mem (p + 1#64)).1 a ∧ out = m + 1#64 ∧
    m.toNat = (mem p).2.toNat * a.toNat ∧ m.toNat < 2 ^ 61
  two : Two (mem p).1 → ∃ a b, StepsRead mem sponge (mem (p + 1#64)).1 a ∧ StepsRead mem sponge (mem (p + 1#64)).2 b ∧
    out = a + b + 1#64
  terms : (mem p).1 = 18#64 → ∃ a b, StepsRead mem sponge (mem (p + 1#64)).1 a ∧
    StepsRead mem sponge (mem (p + 1#64)).2 b ∧ out = a + b
  sig : (mem p).1 = 7#64 → ∃ a b c d, StepsRead mem sponge (mem (p + 1#64)).1 a ∧ StepsRead mem sponge (mem (p + 1#64)).2 b ∧
    StepsRead mem sponge (mem (p + 2#64)).1 c ∧ StepsRead mem sponge (mem (p + 2#64)).2 d ∧ out = 513#64 + a + b + c + d

section
variable {mem : Heap} {sponge : SpongeRel} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

private theorem test_bwp {tag : W .u64} (i : Nat) (ht : tag.id < n) :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g gVal n es (do eqW tag (← constW (BitVec.ofNat 64 i)))
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = maskOf (decide (V tag.id = BitVec.ofNat 64 i))) := by
  bstep c hc
  refine (SemBWP.of_semWP (wp_eqW (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, ho, _, e⟩
  exact ⟨by omega, ho, by rw [e, hc]⟩

private theorem kid_bwp {self q zero : W .u64} (hk : V self.id = BitVec.ofNat 64 astId) (z0 : V zero.id = 0#64)
    (sk : self.id < n) (sq : q.id < n) (sz : zero.id < n) :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g gVal n es (do
      let res ← callW self q zero
      let (hp, st) ← consReadW res.toConsPtr
      let h ← readD hp
      pure (h, st)) (fun o n' _ => n ≤ n' ∧ o.2.id < n' ∧ (gVal = true → StepsRead mem sponge (V q.id) (V o.2.id))) := by
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (by simp)) ?_
  intro r _ _ _ ⟨_, _, run, _⟩
  bstep c hc
  refine SemBWP.step ignoreResult_bwp ?_
  intro d _ _ _ _
  refine .pure fun _ _ _ => ⟨by omega, by wlt, fun t => ?_⟩
  have h := run t
  rw [hk, z0] at h
  exact ⟨_, _, _, h, (hc t).2⟩

private theorem alloc_lt {d : DW} :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g gVal n es (allocD d) (fun o n' _ => n ≤ n' ∧ o.id < n') :=
  ⟨fun _ _ _ _ _ _ => ⟨Nat.le_succ n, Nat.lt_succ_self n⟩⟩

private theorem small_of_shift {x : Word} (h : x >>> (61 : Nat) = 0#64) : x.toNat < 2 ^ 61 := by
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at e
  have : x.toNat / 2 ^ 61 = 0 := e
  omega

set_option maxHeartbeats 9000000 in
theorem once_bwp : SemBWP mem sponge (BookSem agileBook mem sponge) V ⟨2⟩ true 3 es astProg
    (fun o _ _ => Once mem sponge (V 0) (mem (V o.id)).2) := by
  unfold astProg
  bstep p ep
  bstep zero z0
  bstep one z1
  bstep self hk
  bstep node eh
  iterate 2
    refine SemBWP.step ignoreResult_bwp ?_
    intro _ _ _ _ _
    try dsimp only
  bstep p1 e1
  bstep p2 e2
  bfrag test_bwp 0 (by wlt) with isLit tisLit
  bfrag test_bwp 1 (by wlt) with isReg tisReg
  bfrag test_bwp 2 (by wlt) with isRd tisRd
  bfrag test_bwp 3 (by wlt) with isHash tisHash
  bfrag test_bwp 4 (by wlt) with isAdd tisAdd
  bfrag test_bwp 5 (by wlt) with isMul tisMul
  bfrag test_bwp 6 (by wlt) with isOp tisOp
  bfrag test_bwp 7 (by wlt) with isSig tisSig
  bfrag test_bwp 8 (by wlt) with isExt tisExt
  bfrag test_bwp 9 (by wlt) with isTt tisTt
  bfrag test_bwp 10 (by wlt) with isEq tisEq
  bfrag test_bwp 11 (by wlt) with isAnd tisAnd
  bfrag test_bwp 12 (by wlt) with isOr tisOr
  bfrag test_bwp 13 (by wlt) with isSet tisSet
  bfrag test_bwp 14 (by wlt) with isAss tisAss
  bfrag test_bwp 15 (by wlt) with isSeq tisSeq
  bfrag test_bwp 16 (by wlt) with isLoop tisLoop
  bfrag test_bwp 17 (by wlt) with isTmsN tisTmsN
  bfrag test_bwp 18 (by wlt) with isTmsC tisTmsC
  bfrag test_bwp 19 (by wlt) with isPrtN tisPrtN
  bfrag test_bwp 20 (by wlt) with isPrtC tisPrtC
  bfrag test_bwp 22 (by wlt) with isLblC tisLblC
  refine SemBWP.step (aluOr_bwp (by wlt) (by
    repeat first | exact fun _ h => absurd h List.not_mem_nil
                 | refine List.forall_mem_cons.2 ⟨by wlt, ?_⟩)) ?_
  intro isBin _ _ _ ⟨_, _, tisBin⟩
  refine SemBWP.step (aluOr_bwp (by wlt) (by
    repeat first | exact fun _ h => absurd h List.not_mem_nil
                 | refine List.forall_mem_cons.2 ⟨by wlt, ?_⟩)) ?_
  intro isUn _ _ _ ⟨_, _, tisUn⟩
  try dsimp only
  refine SemBWP.step (withG_bwp (fun (o : DW × W .u64) m => o.2.id < m) (fun o => V o.2.id = 1#64) (by wlt) ?_) ?_
  · intro _ _ _ _ _ _
    iterate 4
      refine SemBWP.step ignoreResult_bwp ?_
      intro _ _ _ _ _
      try dsimp only
    exact .pure fun _ _ _ => ⟨by omega, by wlt, fun _ => z1⟩
  intro nLit _ _ _ ⟨_, _, hLit⟩
  try dsimp only
  refine SemBWP.step (withG_bwp (fun (o : DW × W .u64) m => o.2.id < m) (fun o => V o.2.id = 1#64) (by wlt) ?_) ?_
  · intro _ _ _ _ _ _
    iterate 3
      refine SemBWP.step ignoreResult_bwp ?_
      intro _ _ _ _ _
      try dsimp only
    exact .pure fun _ _ _ => ⟨by omega, by wlt, fun _ => z1⟩
  intro nReg _ _ _ ⟨_, _, hReg⟩
  try dsimp only
  refine SemBWP.step (withG_bwp (fun (o : DW × W .u64) m => o.2.id < m) (fun o => V o.2.id = 1#64) (by wlt) ?_) ?_
  · intro _ _ _ _ _ _
    iterate 3
      refine SemBWP.step ignoreResult_bwp ?_
      intro _ _ _ _ _
      try dsimp only
    exact .pure fun _ _ _ => ⟨by omega, by wlt, fun _ => z1⟩
  intro nExt _ _ _ ⟨_, _, hExt⟩
  try dsimp only
  refine SemBWP.step (withG_bwp (fun (o : DW × W .u64) m => o.2.id < m)
    (fun o => ∃ a, StepsRead mem sponge (mem (V p.id + 1#64)).1 a ∧
      ((V isLoop.id).getLsbD 0 = false → V o.2.id = a + 1#64) ∧
      ((V isLoop.id).getLsbD 0 = true → ∃ m, V o.2.id = m + 1#64 ∧ m.toNat = (V node.2.id).toNat * a.toNat ∧ m.toNat < 2 ^ 61))
    (by wlt) ?_) ?_
  · intro _ _ _ _ _ active
    bstep c ec
    bfrag kid_bwp hk z0 (by wlt) (by wlt) (by wlt) with ch hch
    iterate 4
      refine SemBWP.step ignoreResult_bwp ?_
      intro _ _ _ _ _
      try dsimp only
    refine SemBWP.step (withG_bwp (fun (o : DW × W .u64) m => o.2.id < m)
      (fun o => ∃ m, V o.2.id = m + 1#64 ∧ m.toNat = (V node.2.id).toNat * (V ch.2.id).toNat ∧ m.toNat < 2 ^ 61) (by wlt) ?_) ?_
    · intro _ _ _ _ _ _
      iterate 6
        refine SemBWP.step ignoreResult_bwp ?_
        intro _ _ _ _ _
        try dsimp only
      refine SemBWP.step (mul64M_bwp (by wlt) (by wlt)) ?_
      rintro ⟨lo, hi⟩ _ _ _ ⟨_, ⟨_, _⟩, product⟩
      try dsimp only at *
      refine SemBWP.step (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))) ?_
      intro _ _ _ _ ⟨_, _, noHigh⟩
      bstep sh esh
      refine SemBWP.step (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))) ?_
      intro _ _ _ _ ⟨_, _, noTop⟩
      bstep st est
      refine .pure fun _ _ _ => ⟨by omega, by wlt, fun t => ⟨V lo.id, by rw [est, z1], ?_, ?_⟩⟩
      · have words := Contract.product_words (V node.2.id) (V ch.2.id)
        have h0 := (product t).2.symm.trans ((noHigh t).trans z0)
        rw [if_pos h0] at words
        rw [(product t).1]; exact words
      · have top := (noTop t).trans z0
        rw [esh] at top
        exact small_of_shift top
    intro lp _ _ _ ⟨_, _, hlp⟩
    try dsimp only
    bstep s1 es1
    iterate 2
      refine SemBWP.step ignoreResult_bwp ?_
      intro _ _ _ _ _
      try dsimp only
    bstep su esu
    refine .pure fun _ _ _ => ⟨by omega, by wlt, fun t => ?_⟩
    have read := hch t
    rw [(ec t).1, show p1.toConsPtr.id = p1.id from rfl, e1] at read
    refine ⟨_, read, fun off => ?_, fun yes => ?_⟩
    · change V su.id = _
      rw [esu, off, es1, z1]; rfl
    · obtain ⟨m, h⟩ := hlp t yes
      refine ⟨m, ?_, h.2⟩
      change V su.id = _
      rw [esu, yes]; exact h.1
  intro nUn _ _ _ ⟨_, _, hUn⟩
  try dsimp only
  refine SemBWP.step (withG_bwp (fun (o : DW × W .u64) m => o.2.id < m)
    (fun o => ∃ a b, StepsRead mem sponge (mem (V p.id + 1#64)).1 a ∧ StepsRead mem sponge (mem (V p.id + 1#64)).2 b ∧
      ((V isTmsC.id ||| V isLblC.id).getLsbD 0 = false → V o.2.id = a + b + 1#64) ∧
      ((V isTmsC.id).getLsbD 0 = true → V o.2.id = a + b))
    (by wlt) ?_) ?_
  · intro _ _ _ _ _ active
    bstep c ec
    bfrag kid_bwp hk z0 (by wlt) (by wlt) (by wlt) with x hx
    bfrag kid_bwp hk z0 (by wlt) (by wlt) (by wlt) with y hy
    bstep sum esum
    bstep sum1 esum1
    iterate 26
      refine SemBWP.step ignoreResult_bwp ?_
      intro _ _ _ _ _
      try dsimp only
    bstep free ef
    bstep inner ei
    bstep sb esb
    refine .pure fun _ _ _ => ⟨by omega, by wlt, fun t => ?_⟩
    have ra := hx t
    have rb := hy t
    rw [(ec t).1, show p1.toConsPtr.id = p1.id from rfl, e1] at ra
    rw [(ec t).2, show p1.toConsPtr.id = p1.id from rfl, e1] at rb
    refine ⟨_, _, ra, rb, fun off => ?_, fun on_ => ?_⟩
    · change V sb.id = _
      rw [esb, ef, off, esum1, esum, z1]; rfl
    · change V sb.id = _
      rw [esb, ef, BitVec.getLsbD_or, on_, ei, on_, esum]; rfl
  intro nBin _ _ _ ⟨_, _, hBin⟩
  try dsimp only
  refine SemBWP.step (withG_bwp (fun (o : DW × W .u64) m => o.2.id < m)
    (fun o => ∃ a b c d, StepsRead mem sponge (mem (V p.id + 1#64)).1 a ∧ StepsRead mem sponge (mem (V p.id + 1#64)).2 b ∧
      StepsRead mem sponge (mem (V p.id + 2#64)).1 c ∧ StepsRead mem sponge (mem (V p.id + 2#64)).2 d ∧
      V o.2.id = 513#64 + a + b + c + d)
    (by wlt) ?_) ?_
  · intro _ _ _ _ _ active
    bstep c1 ec1
    bstep c2 ec2
    bfrag kid_bwp hk z0 (by wlt) (by wlt) (by wlt) with x hx
    bfrag kid_bwp hk z0 (by wlt) (by wlt) (by wlt) with y hy
    bfrag kid_bwp hk z0 (by wlt) (by wlt) (by wlt) with u hu
    bfrag kid_bwp hk z0 (by wlt) (by wlt) (by wlt) with w hw
    iterate 5
      refine SemBWP.step ignoreResult_bwp ?_
      intro _ _ _ _ _
      try dsimp only
    bstep base eb
    bstep a1 f1
    bstep a2 f2
    bstep a3 f3
    bstep a4 f4
    refine .pure fun _ _ _ => ⟨by omega, by wlt, fun t => ?_⟩
    have ra := hx t
    have rb := hy t
    have rc := hu t
    have rd := hw t
    rw [(ec1 t).1, show p1.toConsPtr.id = p1.id from rfl, e1] at ra
    rw [(ec1 t).2, show p1.toConsPtr.id = p1.id from rfl, e1] at rb
    rw [(ec2 t).1, show p2.toConsPtr.id = p2.id from rfl, e2] at rc
    rw [(ec2 t).2, show p2.toConsPtr.id = p2.id from rfl, e2] at rd
    refine ⟨_, _, _, _, ra, rb, rc, rd, ?_⟩
    change V a4.id = _
    rw [f4, f3, f2, f1, eb]; rfl
  intro nSig _ _ _ ⟨_, _, hSig⟩
  try dsimp only
  iterate 15
    refine SemBWP.step ignoreResult_bwp ?_
    intro _ _ _ _ _
    try dsimp only
  bstep m1 u1
  bstep m2 u2
  bstep m3 u3
  bstep m4 u4
  bstep m5 u5
  bstep m6 u6
  bstep out u7
  bstep sh esh
  bstep _u top
  refine SemBWP.step alloc_lt ?_
  intro hp _ _ _ ⟨_, _⟩
  bstep ret eret
  refine .pure fun _ _ _ => ?_
  change Once mem sponge (V 0) (mem (V ret.id)).2
  rw [eret, ← ep.2]
  change Once mem sponge (V p.id) (V out.id)
  have bisLit := congrArg (fun x : Word => x.getLsbD 0) tisLit
  have bisReg := congrArg (fun x : Word => x.getLsbD 0) tisReg
  have bisRd := congrArg (fun x : Word => x.getLsbD 0) tisRd
  have bisHash := congrArg (fun x : Word => x.getLsbD 0) tisHash
  have bisAdd := congrArg (fun x : Word => x.getLsbD 0) tisAdd
  have bisMul := congrArg (fun x : Word => x.getLsbD 0) tisMul
  have bisOp := congrArg (fun x : Word => x.getLsbD 0) tisOp
  have bisSig := congrArg (fun x : Word => x.getLsbD 0) tisSig
  have bisExt := congrArg (fun x : Word => x.getLsbD 0) tisExt
  have bisTt := congrArg (fun x : Word => x.getLsbD 0) tisTt
  have bisEq := congrArg (fun x : Word => x.getLsbD 0) tisEq
  have bisAnd := congrArg (fun x : Word => x.getLsbD 0) tisAnd
  have bisOr := congrArg (fun x : Word => x.getLsbD 0) tisOr
  have bisSet := congrArg (fun x : Word => x.getLsbD 0) tisSet
  have bisAss := congrArg (fun x : Word => x.getLsbD 0) tisAss
  have bisSeq := congrArg (fun x : Word => x.getLsbD 0) tisSeq
  have bisLoop := congrArg (fun x : Word => x.getLsbD 0) tisLoop
  have bisTmsN := congrArg (fun x : Word => x.getLsbD 0) tisTmsN
  have bisTmsC := congrArg (fun x : Word => x.getLsbD 0) tisTmsC
  have bisPrtN := congrArg (fun x : Word => x.getLsbD 0) tisPrtN
  have bisPrtC := congrArg (fun x : Word => x.getLsbD 0) tisPrtC
  have bisLblC := congrArg (fun x : Word => x.getLsbD 0) tisLblC
  have bBin := congrArg (fun x : Word => x.getLsbD 0) tisBin
  have bUn := congrArg (fun x : Word => x.getLsbD 0) tisUn
  simp only [bit_mask] at bisLit bisReg bisRd bisHash bisAdd bisMul bisOp bisSig bisExt bisTt bisEq bisAnd bisOr bisSet bisAss bisSeq bisLoop bisTmsN bisTmsC bisPrtN bisPrtC bisLblC
  simp only [List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or, bisRd, bisHash, bisAdd, bisMul, bisOp, bisEq, bisAnd,
    bisOr, bisSet, bisAss, bisSeq, bisLoop, bisTmsC, bisLblC] at bBin bUn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e := top.trans z0
    rw [esh] at e
    exact small_of_shift e
  all_goals
    intro h
  · rcases h with h | h | h | h <;> have t := eh.1.trans h
    · have on_ : (V isLit.id).getLsbD 0 = true := by rw [bisLit, t]; rfl
      rw [u7, on_]; exact hLit rfl on_
    · have on_ : (V isReg.id).getLsbD 0 = true := by rw [bisReg, t]; rfl
      rw [u7, u6, on_]; simp only [bisLit, t]; exact hReg rfl on_
    · have on_ : (V isExt.id).getLsbD 0 = true := by rw [bisExt, t]; rfl
      rw [u7, u6, u5, on_]; simp only [bisLit, bisReg, t]; exact hExt rfl on_
    · rw [u7, u6, u5, u4, u3, u2, u1]
      simp only [bisLit, bisReg, bisExt, bisSig, bisTt, bBin, bUn, t]
      exact z1
  · obtain ⟨a, read, plain, _⟩ := hUn rfl (by rcases h with h | h <;> (simp only [bUn, eh.1.trans h] <;> rfl))
    refine ⟨a, read, ?_⟩
    have v := plain (by rcases h with h | h <;> (simp only [bisLoop, eh.1.trans h] <;> rfl))
    rw [← v, u7, u6, u5, u4]
    rcases h with h | h <;> (simp only [bisLit, bisReg, bisExt, bUn, eh.1.trans h] <;> rfl)
  · have t := eh.1.trans h
    obtain ⟨a, read, _, looped⟩ := hUn rfl (by simp only [bUn, t] <;> rfl)
    obtain ⟨m, v, prod, lt⟩ := looped (by simp only [bisLoop, t] <;> rfl)
    refine ⟨a, m, read, ?_, prod.trans (by rw [eh.2]; rfl), lt⟩
    rw [← v, u7, u6, u5, u4]
    simp only [bisLit, bisReg, bisExt, bUn, t] <;> rfl
  · unfold Two at h
    obtain ⟨a, b, ra, rb, plain, _⟩ := hBin rfl (by
      rcases h with h | h | h | h | h | h | h | h | h <;> (simp only [bBin, eh.1.trans h] <;> rfl))
    refine ⟨a, b, ra, rb, ?_⟩
    have v := plain (by
      rw [BitVec.getLsbD_or]
      rcases h with h | h | h | h | h | h | h | h | h <;> (simp only [bisTmsC, bisLblC, eh.1.trans h] <;> rfl))
    rw [← v, u7, u6, u5, u4, u3]
    rcases h with h | h | h | h | h | h | h | h | h <;> (simp only [bisLit, bisReg, bisExt, bUn, bBin, eh.1.trans h] <;> rfl)
  · have t := eh.1.trans h
    obtain ⟨a, b, ra, rb, _, terms⟩ := hBin rfl (by rw [bBin, t]; rfl)
    refine ⟨a, b, ra, rb, ?_⟩
    have v := terms (by rw [bisTmsC, t]; rfl)
    rw [← v, u7, u6, u5, u4, u3]
    simp only [bisLit, bisReg, bisExt, bUn, bBin, t] <;> rfl
  · have t := eh.1.trans h
    obtain ⟨a, b, c, d, ra, rb, rc, rd, v⟩ := hSig rfl (by rw [bisSig, t]; rfl)
    refine ⟨a, b, c, d, ra, rb, rc, rd, ?_⟩
    rw [← v, u7, u6, u5, u4, u3, u2]
    simp only [bisLit, bisReg, bisExt, bisSig, bUn, bBin, t] <;> rfl

theorem once_of {p s : Word} (h : StepsRead mem sponge p s) : Once mem sponge p s := by
  obtain ⟨_, _, _, run, rfl⟩ := h
  refine eval_unpack run rfl astId "ssq_agile_ast" 0 astProg rfl rfl
    (fun x _ _ ret => Once mem sponge x (mem ret).2) ?_
  intro x y cs _ V es h0 _ _
  rw [← h0]
  exact once_bwp

end

/-! ## The whole program -/

section
variable {mem : Heap} {sponge : SpongeRel}

private theorem sum_two {a b : Word} (ha : a.toNat < 2 ^ 61) (hb : b.toNat < 2 ^ 61) :
    (a + b + 1#64).toNat = a.toNat + b.toNat + 1 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem sum_one {a : Word} (ha : a.toNat < 2 ^ 61) : (a + 1#64).toNat = a.toNat + 1 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem sum_sig {a b c d : Word} (ha : a.toNat < 2 ^ 61) (hb : b.toNat < 2 ^ 61) (hc : c.toNat < 2 ^ 61) (hd : d.toNat < 2 ^ 61) :
    (513#64 + a + b + c + d).toNat = a.toNat + b.toNat + c.toNat + d.toNat + 513 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem twice {p s : Word} {x y : Nat} (h : StepsRead mem sponge p s) (tag : Two (mem p).1)
    (l : ∀ {q}, StepsRead mem sponge (mem (p + 1#64)).1 q → q.toNat = x)
    (r : ∀ {q}, StepsRead mem sponge (mem (p + 1#64)).2 q → q.toNat = y) : s.toNat = x + y + 1 := by
  obtain ⟨a, b, ra, rb, e⟩ := (once_of h).two tag
  rw [e, sum_two (once_of ra).low (once_of rb).low, l ra, r rb]

/-- Recover the counter from the AST result pair in this heap. -/
theorem StepsRead.of_run {p fuel ret left : Word}
    (run : BookSem agileBook mem sponge ⟨13#64, p, 0#64, fuel, ret, left, 0#64, []⟩) :
    StepsRead mem sponge p (mem ret).2 := ⟨fuel, ret, left, run, rfl⟩

/-- Each literal-index tape read in the wallet's views and translator
costs three steps. The child tags are checked on the two pointers the
accepted AST run actually traversed. -/
theorem literal_read_cost {p fuel ret left : Word}
    (run : BookSem agileBook mem sponge ⟨13#64, p, 0#64, fuel, ret, left, 0#64, []⟩)
    (tag : (mem p).1 = 2#64) (tape : (mem (mem (p + 1#64)).1).1 = 0#64)
    (index : (mem (mem (p + 1#64)).2).1 = 0#64) : (mem ret).2.toNat = 3 := by
  exact twice (x := 1) (y := 1) (StepsRead.of_run run) (.inl tag)
    (fun h => by rw [(once_of h).leaf (.inl tape)]; rfl)
    (fun h => by rw [(once_of h).leaf (.inl index)]; rfl)

theorem tm_counted : ∀ (t : Tm) {p s : Word}, TmAt mem p t → StepsRead mem sponge p s → s.toNat = tmSteps t
  | .lit _, _, _, h, r => by rw [(once_of r).leaf (.inl h.1)]; rfl
  | .reg _, _, _, h, r => by rw [(once_of r).leaf (.inr (.inl h.1))]; rfl
  | .ext _, _, _, h, r => by rw [(once_of r).leaf (.inr (.inr (.inl h.1)))]; rfl
  | .rd a b, _, _, h, r => twice r (.inl h.1) (tm_counted a h.2.1) (tm_counted b h.2.2)
  | .hash a b, _, _, h, r => twice r (.inr (.inl h.1)) (tm_counted a h.2.1) (tm_counted b h.2.2)
  | .add a b, _, _, h, r => twice r (.inr (.inr (.inl h.1))) (tm_counted a h.2.1) (tm_counted b h.2.2)
  | .mul a b, _, _, h, r => twice r (.inr (.inr (.inr (.inl h.1)))) (tm_counted a h.2.1) (tm_counted b h.2.2)
  | .op _ a b, _, _, h, r => twice r (.inr (.inr (.inr (.inr (.inl h.1))))) (tm_counted a h.2.2.1) (tm_counted b h.2.2.2)
  | .sig a b c d, _, _, h, r => by
    obtain ⟨_, _, _, _, ra, rb, rc, rd, e⟩ := (once_of r).sig h.1
    rw [e, sum_sig (once_of ra).low (once_of rb).low (once_of rc).low (once_of rd).low, tm_counted a h.2.1 ra,
      tm_counted b h.2.2.1 rb, tm_counted c h.2.2.2.1 rc, tm_counted d h.2.2.2.2 rd]
    rfl

/-- A cons contributes the cost of its term and its tail. Each typed
term contributes at least one step, even though a cons adds no step. -/
theorem tms_length_le {ts : Tms} {p s : Word} (shape : TmsAt mem p ts)
    (read : StepsRead mem sponge p s) : tmsLength ts ≤ s.toNat := by
  induction ts generalizing p s with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    obtain ⟨tag, head, tail⟩ := shape
    obtain ⟨a, b, ra, rb, eq⟩ := (once_of read).terms tag
    have ha := (once_of ra).low
    have hb := (once_of rb).low
    have pos : 1 ≤ a.toNat := by
      rw [tm_counted t head ra]
      cases t <;> simp only [tmSteps] <;> omega
    have := ih tail rb
    rw [tmsLength, eq, BitVec.toNat_add]
    omega

/-- A region 13 call on the same list precludes counter wrap in the
initial mode-3 call, including on the translation used by Improve. -/
theorem evalTms_exact {H : Comp} {Q : Asked} (hs : IsComp H Q sponge)
    {ts : Tms} {p tb base out s : Word} (shape : TmsAt mem p ts)
    (read : StepsRead mem sponge p s) (call : TmsCall mem sponge p tb base out) :
    out.toNat = tmsLength ts ∧ tmsLength ts < 2 ^ 61 ∧
    evalTable (bookInterp H Q) (evalTape mem tb) ts = outputTable mem base out.toNat ∧
    ∀ i, evalTable (bookInterp H Q) (evalTape mem tb) ts i < 2 ^ 256 := by
  have small := Nat.lt_of_le_of_lt (tms_length_le shape read) (once_of read).low
  obtain ⟨count, _, eq, bound⟩ := evalTms_eval hs call shape
  rw [Nat.mod_eq_of_lt (by omega)] at count
  rw [count]
  exact ⟨rfl, small, eq, bound⟩

#assert_std_axioms StepsRead.of_run literal_read_cost tms_length_le evalTms_exact

theorem fm_counted : ∀ (f : Fm) {p s : Word}, FmAt mem p f → StepsRead mem sponge p s → s.toNat = fmSteps f
  | .tt, _, _, h, r => by rw [(once_of r).leaf (.inr (.inr (.inr h)))]; rfl
  | .eq a b, _, _, h, r => twice r (.inr (.inr (.inr (.inr (.inr (.inl h.1)))))) (tm_counted a h.2.1) (tm_counted b h.2.2)
  | .and f g, _, _, h, r => twice r (.inr (.inr (.inr (.inr (.inr (.inr (.inl h.1))))))) (fm_counted f h.2.1) (fm_counted g h.2.2)
  | .or f g, _, _, h, r => twice r (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h.1)))))))) (fm_counted f h.2.1) (fm_counted g h.2.2)

/-- **The count is the program's.** -/
theorem code_counted : ∀ (c : Code) {p s : Word}, CodeAt mem p c → StepsRead mem sponge p s → s.toNat = codeSteps c
  | .set t, _, _, h, r => by
    obtain ⟨_, ra, e⟩ := (once_of r).one (.inl h.1)
    rw [e, sum_one (once_of ra).low, tm_counted t h.2 ra]; rfl
  | .assert f, _, _, h, r => by
    obtain ⟨_, ra, e⟩ := (once_of r).one (.inr h.1)
    rw [e, sum_one (once_of ra).low, fm_counted f h.2 ra]; rfl
  | .seq c d, _, _, h, r => twice r (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h.1)))))))) (code_counted c h.2.1) (code_counted d h.2.2)
  | .loop n c, _, _, h, r => by
    obtain ⟨_, m, ra, e, prod, lt⟩ := (once_of r).loop h.1
    rw [e, sum_one lt, prod, h.2.1, code_counted c h.2.2.2 ra]; rfl

/-- A program of `2 ^ 61` steps or more is counted by no successful call. -/
theorem long_code_refused {c : Code} {p s : Word} (h : CodeAt mem p c) (long : 2 ^ 61 ≤ codeSteps c) : ¬ StepsRead mem sponge p s :=
  fun r => absurd (once_of r).low (by rw [code_counted c h r]; omega)

/-- **The prize of a deferral by the steps of the two programs**: the one that comes in force takes fewer than the
one that was, and its finder has the reward for each step saved, up to the bounty. -/
theorem Deferred.prize_of_steps {H : PanZk.ZkLean.SemVmBook.Sponge64} {Q : PanZk.ZkLean.SemVmBook.Block64 → Prop}
    {cs : List Word} {ret : Word} {next : Dg} {codePtr : Word} {prize : Nat}
    (h : Deferred H Q mem sponge cs ret next codePtr prize) {new : Code} (opened : CodeAt mem codePtr new) :
    ∃ ptr code rounds, ImplOpened H Q mem sponge ptr (Contract.B mem 22) code rounds ∧ ∀ old, CodeAt mem code old →
      codeSteps new < codeSteps old ∧
        prize = min ((Contract.B mem 4).c.toNat * (codeSteps old - codeSteps new)) (Contract.B mem 1).a.toNat := by
  obtain ⟨was, now, ⟨ptr, code, rounds, read, counted⟩, counted', fewer, e⟩ := h.prize_eq
  refine ⟨ptr, code, rounds, read, fun old ho => ?_⟩
  rw [← code_counted old ho counted, ← code_counted new opened counted']
  exact ⟨fewer, e⟩

end

#assert_std_axioms once_bwp once_of tm_counted fm_counted code_counted long_code_refused Deferred.prize_of_steps

end PanZk.Zkvm.SolanaSquared.Agile
