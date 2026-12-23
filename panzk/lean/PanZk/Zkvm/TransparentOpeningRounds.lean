-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentClosingSpec

/-!
# The rounds of the opening of a binary proof, as steps

After the claim batch a proof opens one claim of its table: the value `v` at a point `z`. The verifier takes 64 values, one a lane of a word, whose
multilinear extension at the first six coordinates of `z` must be `v`; draws `α`; runs a sum-check from a claim made of the lanes and `α`, some of whose rounds
fold the code at two challenges; takes the coefficients of the last polynomial; and compares. `openingSteps` is that part as `TransparentRun.VOp` steps, over
any challenge field whose values are at most eight words, in the order `dsig_solana_wire::semvm::key` has it. `opening_accepts` is what the steps say:
the two equations of `Rounds`.

Two values the steps take as given from the exports stream, and a step that states them has to stand beside these for an opening to be checked:

* the claim the sum-check starts from, `Σ_(j < 64 w) α^j t_j`, where `t_j` has bit `j` of lane `u` at its place `u`;
* the weight at the end, `Σ_i c_i Π_t (1 + r_t + z_(6+t)^(2^i))`.

What the queries read, their places, the hashes of the rows and the folds of the rows, is not here: that needs the hashing in the table.
-/

namespace PanZk.Zkvm.TransparentOpeningRounds

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentVmSpec PanZk.Zkvm.TransparentVmSumcheck
open Dsig.BinField

set_option autoImplicit false

variable {F : ChallengeField}

/-- Two values of the field are drawn from one block of the duplex. -/
class TwoInBlock (F : ChallengeField) : Prop where
  words_le : 2 * F.words ≤ 17

instance : TwoInBlock bin320 := ⟨by decide⟩
instance : TwoInBlock bin192 := ⟨by decide⟩

/-! ## What is checked -/

/-- `Σ_u x_u eq(u, z)`, the first coordinate the low bit of `u`: a halving a coordinate. -/
def halve (z : F.E) : List F.E → List F.E
  | lo :: hi :: xs => (lo + z * (lo + hi)) :: halve z xs
  | _ => []

def lanesAt (zs xs : List F.E) : List F.E := zs.foldl (fun xs z => halve z xs) xs

/-- `Σ_u c_u Π r^(bits of u)`, the first coordinate the low bit. -/
def halveMono (r : F.E) : List F.E → List F.E
  | lo :: hi :: xs => (lo + r * hi) :: halveMono r xs
  | _ => []

def monoAt (rs cs : List F.E) : List F.E := rs.foldl (fun cs r => halveMono r cs) cs

/-- The claim after a round whose messages are `m0 .. m3` and whose challenges are `a`, `b`. -/
def foldNext (claim m0 m1 m2 m3 a b : F.E) : F.E := m0 + a * (claim + m1 + a * m1 + b * m3) + b * m2

/-- The claim after `i` folding rounds, whose messages are from absorbed word `a` on, four a round, and whose challenges are the first two values of
the drawn blocks from `b` on. -/
def foldClaim (S : Streams) (a b : Nat) (x : F.E) : Nat → F.E
  | 0 => x
  | i + 1 =>
    let at_ := a + 4 * F.words * i
    foldNext (foldClaim S a b x i) (extAt S 0 at_) (extAt S 0 (at_ + F.words)) (extAt S 0 (at_ + 2 * F.words)) (extAt S 0 (at_ + 3 * F.words))
      (extAt S 1 (17 * (b + i))) (extAt S 1 (17 * (b + i) + F.words))

/-- The claim after the stages `fs`, each of so many folding rounds, the root of the next code, `root` words, between two of them. -/
def stagesClaim (S : Streams) (root : Nat) : List Nat → Nat → Nat → F.E → F.E
  | [], _, _, x => x
  | [f], a, b, x => foldClaim S a b x f
  | f :: g :: fs, a, b, x => stagesClaim S root (g :: fs) (a + 4 * F.words * f + root) (b + f) (foldClaim S a b x f)

/-- Words the stages absorb. -/
def stagesWords (w root : Nat) : List Nat → Nat
  | [] => 0
  | [f] => 4 * w * f
  | f :: g :: fs => 4 * w * f + root + stagesWords w root (g :: fs)

/-- The form of an opening: the rounds of each stage, the words of a root, the variables of the last polynomial. -/
structure Form where
  folds : List Nat
  root : Nat
  final : Nat
  deriving Repr

/-- **The rounds of an opening**, whose first absorbed word is `a` and first drawn block `b`, on the point `z` and value `v` of the claim: the lanes' values at
the point's first six coordinates are `v`, and the sum-check from `start` ends in the last polynomial's value times `weight`. -/
def Rounds (S : Streams) (o : Form) (a b : Nat) (z : List F.E) (v start weight : F.E) : Prop :=
  let w := F.words
  let mid := a + 64 * w
  let low := mid + stagesWords w o.root o.folds
  let b' := b + 1 + o.folds.sum
  let tail := low + w * 2 ^ o.final + w
  (lanesAt (z.take 6) ((List.range 64).map fun u => extAt S 0 (a + w * u))).getD 0 0 = v ∧
    quadClaim S tail b' (stagesClaim S o.root o.folds mid (b + 1) start) o.final =
      (monoAt ((List.range o.final).map (roundCh S b')) ((List.range (2 ^ o.final)).map fun u => extAt S 0 (low + w * u))).getD 0 0 * weight

/-! ## The steps -/

/-- Two values drawn together. -/
def challenge2 : VM F (V × V) := do
  let off ← drawWords (2 * F.words)
  let a ← value (.input 1 off)
  let b ← value (.input 1 (off + F.words))
  return (a, b)

def halveSteps (z : V) : List V → VM F (List V)
  | lo :: hi :: xs => do
    let d ← add lo hi
    let p ← mul z d
    let v ← add lo p
    let vs ← halveSteps z xs
    return v :: vs
  | _ => return []

def lanesSteps : List V → List V → VM F (List V)
  | [], xs => return xs
  | z :: zs, xs => do lanesSteps zs (← halveSteps z xs)

def halveMonoSteps (r : V) : List V → VM F (List V)
  | lo :: hi :: xs => do
    let p ← mul r hi
    let v ← add lo p
    let vs ← halveMonoSteps r xs
    return v :: vs
  | _ => return []

def monoSteps : List V → List V → VM F (List V)
  | [], cs => return cs
  | r :: rs, cs => do monoSteps rs (← halveMonoSteps r cs)

def foldStep (claim : V) : VM F V := do
  let m0 ← recv1
  let m1 ← recv1
  let m2 ← recv1
  let m3 ← recv1
  let (a, b) ← challenge2
  let am ← mul a m1
  let bm ← mul b m3
  let inner ← lin 0 [(claim, 1), (m1, 1), (am, 1), (bm, 1)]
  let p ← mul a inner
  let q ← mul b m2
  lin 0 [(m0, 1), (p, 1), (q, 1)]

def foldSteps : Nat → V → VM F V
  | 0, claim => return claim
  | n + 1, claim => do foldStep (← foldSteps n claim)

def stagesSteps (root : Nat) : List Nat → V → VM F V
  | [], claim => return claim
  | [f], claim => foldSteps f claim
  | f :: g :: fs, claim => do
    let c ← foldSteps f claim
    let _ ← absorbFree root
    stagesSteps root (g :: fs) c

/-- The opening of the claim whose point is `z` and whose value is `v`. The two values given are the next two of the exports stream. -/
def openingSteps (o : Form) (z : List V) (v : V) : VM F Unit := do
  let xs ← recv 64
  let _ ← challenge2
  let l ← lanesSteps (z.take 6) xs
  assertEq (l.getD 0 0) v
  let start ← given
  let weight ← given
  let c ← stagesSteps o.root o.folds start
  let cs ← recv (2 ^ o.final)
  let _ ← absorbFree F.words
  let (r, c) ← verifyQuadRounds c o.final
  let e ← monoSteps r cs
  assertEq c (← mul (e.getD 0 0) weight)

/-- The steps for a claim of `n` coordinates that the exports stream has from word `at_` on, the point and then the value. -/
def openingProg (o : Form) (n at_ : Nat) : VM F Unit := do
  let z ← (List.range n).mapM fun i => value (.input 2 (at_ + exportWords F * i))
  let v ← value (.input 2 (at_ + exportWords F * n))
  openingSteps o z v

/-! ## What they compute -/

variable {S : Streams}

theorem challenge2_at [TwoInBlock F] {s : St F} (h : Inv S s) (hsq : s.cur.squeezing = false) :
    Spec S s challenge2 True (fun r s' => Holds S s' r.1 (extAt S 1 (17 * s.cur.sblocks)) ∧
      Holds S s' r.2 (extAt S 1 (17 * s.cur.sblocks + F.words)) ∧
      s'.cur.apos = s.cur.apos ∧ s'.cur.sblocks = s.cur.sblocks + 1 ∧ s'.epos = s.epos) := by
  obtain ⟨d1, d2, d3, -⟩ := draw_words s.cur hsq (2 * F.words) TwoInBlock.words_le
  refine Spec.bindT (drawWords_spec h (2 * F.words)) ?_
  rintro off s1 hE1 ⟨ho, hc1, he1⟩
  subst ho
  refine Spec.bindT (value_spec hE1.inv (op := .input 1 s.cur.draw.1) rfl) ?_
  rintro a s2 hE2 ⟨ha, hc2, he2⟩
  refine Spec.bindT (value_spec hE2.inv (op := .input 1 (s.cur.draw.1 + F.words)) rfl) ?_
  rintro b s3 hE3 ⟨hb, hc3, he3⟩
  have hc : s3.cur = drawN (2 * F.words - 1) s.cur.draw.2.1 := hc3.trans (hc2.trans hc1)
  exact Spec.pure hE3.inv _ ⟨d1 ▸ ha.mono hE3, d1 ▸ hb, by rw [hc, d2], by rw [hc, d3], he3.trans (he2.trans he1)⟩

theorem halveSteps_spec {z : V} {x : F.E} : ∀ (vs : List V) (xs : List F.E) (s : St F), Inv S s → Holds S s z x → HoldsL S s vs xs →
    Spec S s (halveSteps z vs) True (fun r s' => HoldsL S s' r (halve x xs) ∧ Same s s')
  | [], _, s, h, _, hv => by cases hv; exact Spec.pure h _ ⟨.nil, rfl, rfl⟩
  | [_], _, s, h, _, hv => by cases hv with | cons _ h2 => cases h2; exact Spec.pure h _ ⟨.nil, rfl, rfl⟩
  | lo :: hi :: vs, _, s, h, hz, hv => by
    cases hv with | cons hlo h2 => cases h2 with | cons hhi hr =>
    refine Spec.bindT (add_spec h hlo hhi) ?_
    rintro d s1 hE1 ⟨hd, hc1, he1⟩
    refine Spec.bindT (mul_spec hE1.inv (hz.mono hE1) hd) ?_
    rintro p s2 hE2 ⟨hp, hc2, he2⟩
    refine Spec.bindT (add_spec hE2.inv ((hlo.mono hE1).mono hE2) hp) ?_
    rintro v s3 hE3 ⟨hv, hc3, he3⟩
    refine Spec.bindT (halveSteps_spec vs _ s3 hE3.inv (((hz.mono hE1).mono hE2).mono hE3)
      (HoldsL.mono hE3 (HoldsL.mono hE2 (HoldsL.mono hE1 hr)))) ?_
    rintro rs s4 hE4 ⟨hrs, hc4, he4⟩
    exact Spec.pure hE4.inv _ ⟨.cons (hv.mono hE4) hrs, hc4.trans (hc3.trans (hc2.trans hc1)), he4.trans (he3.trans (he2.trans he1))⟩

theorem lanesSteps_spec : ∀ (zs : List V) (ps : List F.E) (vs : List V) (xs : List F.E) (s : St F), Inv S s → HoldsL S s zs ps → HoldsL S s vs xs →
    Spec S s (lanesSteps zs vs) True (fun r s' => HoldsL S s' r (lanesAt ps xs) ∧ Same s s')
  | [], _, _, _, s, h, hz, hv => by cases hz; exact Spec.pure h _ ⟨hv, rfl, rfl⟩
  | z :: zs, _, vs, xs, s, h, hz, hv => by
    cases hz with | cons h1 h2 =>
    refine Spec.bindT (halveSteps_spec vs xs s h h1 hv) ?_
    rintro r s1 hE1 ⟨hr, hc1, he1⟩
    exact (lanesSteps_spec zs _ r _ s1 hE1.inv (HoldsL.mono hE1 h2) hr).conseq Iff.rfl fun _ _ _ hq => ⟨hq.1, hq.2.1.trans hc1, hq.2.2.trans he1⟩

theorem halveMonoSteps_spec {r : V} {x : F.E} : ∀ (vs : List V) (xs : List F.E) (s : St F), Inv S s → Holds S s r x → HoldsL S s vs xs →
    Spec S s (halveMonoSteps r vs) True (fun r s' => HoldsL S s' r (halveMono x xs) ∧ Same s s')
  | [], _, s, h, _, hv => by cases hv; exact Spec.pure h _ ⟨.nil, rfl, rfl⟩
  | [_], _, s, h, _, hv => by cases hv with | cons _ h2 => cases h2; exact Spec.pure h _ ⟨.nil, rfl, rfl⟩
  | lo :: hi :: vs, _, s, h, hz, hv => by
    cases hv with | cons hlo h2 => cases h2 with | cons hhi hr =>
    refine Spec.bindT (mul_spec h hz hhi) ?_
    rintro p s2 hE2 ⟨hp, hc2, he2⟩
    refine Spec.bindT (add_spec hE2.inv (hlo.mono hE2) hp) ?_
    rintro v s3 hE3 ⟨hv, hc3, he3⟩
    refine Spec.bindT (halveMonoSteps_spec vs _ s3 hE3.inv ((hz.mono hE2).mono hE3) (HoldsL.mono hE3 (HoldsL.mono hE2 hr))) ?_
    rintro rs s4 hE4 ⟨hrs, hc4, he4⟩
    exact Spec.pure hE4.inv _ ⟨.cons (hv.mono hE4) hrs, hc4.trans (hc3.trans hc2), he4.trans (he3.trans he2)⟩

theorem monoSteps_spec : ∀ (zs : List V) (ps : List F.E) (vs : List V) (xs : List F.E) (s : St F), Inv S s → HoldsL S s zs ps → HoldsL S s vs xs →
    Spec S s (monoSteps zs vs) True (fun r s' => HoldsL S s' r (monoAt ps xs) ∧ Same s s')
  | [], _, _, _, s, h, hz, hv => by cases hz; exact Spec.pure h _ ⟨hv, rfl, rfl⟩
  | z :: zs, _, vs, xs, s, h, hz, hv => by
    cases hz with | cons h1 h2 =>
    refine Spec.bindT (halveMonoSteps_spec vs xs s h h1 hv) ?_
    rintro r s1 hE1 ⟨hr, hc1, he1⟩
    exact (monoSteps_spec zs _ r _ s1 hE1.inv (HoldsL.mono hE1 h2) hr).conseq Iff.rfl fun _ _ _ hq => ⟨hq.1, hq.2.1.trans hc1, hq.2.2.trans he1⟩

/-- Two lists related at every place. -/
theorem All₂.of_get {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {bs : List β}, as.length = bs.length →
    (∀ i (h : i < as.length) (h' : i < bs.length), R as[i] bs[i]) → All₂ R as bs
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | _ :: _, _ :: _, h, hr => .cons (hr 0 (Nat.succ_pos _) (Nat.succ_pos _)) (All₂.of_get (Nat.succ.inj h) fun i hi hi' =>
      hr (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hi'))

/-- The duplex position after `a` more absorbed words and `b` more blocks, the exports position as it was. -/
def Moved (s s' : St F) (a b : Nat) : Prop := s'.cur.apos = s.cur.apos + a ∧ s'.cur.sblocks = s.cur.sblocks + b ∧ s'.epos = s.epos

theorem foldStep_spec [TwoInBlock F] {s : St F} (h : Inv S s) {claim : V} {x : F.E} (hx : Holds S s claim x) :
    Spec S s (foldStep claim) True (fun v s' => Holds S s' v (foldClaim S s.cur.apos s.cur.sblocks x 1) ∧ Moved s s' (4 * F.words) 1) := by
  refine Spec.bindT (recv1_at h) ?_
  rintro m0 s1 hE1 ⟨h0, a1, b1, -, e1⟩
  refine Spec.bindT (recv1_at hE1.inv) ?_
  rintro m1 s2 hE2 ⟨h1, a2, b2, -, e2⟩
  refine Spec.bindT (recv1_at hE2.inv) ?_
  rintro m2 s3 hE3 ⟨h2, a3, b3, -, e3⟩
  refine Spec.bindT (recv1_at hE3.inv) ?_
  rintro m3 s4 hE4 ⟨h3, a4, b4, q4, e4⟩
  refine Spec.bindT (challenge2_at hE4.inv q4) ?_
  rintro ⟨a, b⟩ s5 hE5 ⟨ha, hb, a5, b5, e5⟩
  have h1' := ((h1.mono hE3).mono hE4).mono hE5
  refine Spec.bindT (mul_spec hE5.inv ha h1') ?_
  rintro am s6 hE6 ⟨ham, c6, e6⟩
  refine Spec.bindT (mul_spec hE6.inv (hb.mono hE6) ((h3.mono hE5).mono hE6)) ?_
  rintro bm s7 hE7 ⟨hbm, c7, e7⟩
  have hx' := (((((hx.mono hE1).mono hE2).mono hE3).mono hE4).mono hE5).mono hE6 |>.mono hE7
  refine Spec.bindT (lin_spec' hE7.inv 0 (.cons hx' (.cons ((h1'.mono hE6).mono hE7) (.cons (ham.mono hE7) (.cons hbm .nil))))) ?_
  rintro inner s8 hE8 ⟨hin, c8, e8⟩
  refine Spec.bindT (mul_spec hE8.inv (((ha.mono hE6).mono hE7).mono hE8) hin) ?_
  rintro p s9 hE9 ⟨hp, c9, e9⟩
  refine Spec.bindT (mul_spec hE9.inv ((((hb.mono hE6).mono hE7).mono hE8).mono hE9)
    ((((((h2.mono hE4).mono hE5).mono hE6).mono hE7).mono hE8).mono hE9)) ?_
  rintro q s10 hE10 ⟨hq, c10, e10⟩
  have h0' := ((((((((h0.mono hE2).mono hE3).mono hE4).mono hE5).mono hE6).mono hE7).mono hE8).mono hE9).mono hE10
  refine (lin_spec' hE10.inv 0 (.cons h0' (.cons (hp.mono hE10) (.cons hq .nil)))).conseq Iff.rfl ?_
  rintro v s11 - ⟨hv, c11, e11⟩
  have hc : s11.cur = s5.cur := by rw [c11, c10, c9, c8, c7, c6]
  refine ⟨?_, by rw [hc, a5, a4, a3, a2, a1]; omega, by rw [hc, b5, b4, b3, b2, b1], by rw [e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1]⟩
  simp only [a3, a2, a1, b4, b3, b2, b1, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil] at hv
  have hi : ∀ i j : Nat, i = j → (extAt S 0 i : F.E) = extAt S 0 j := fun _ _ h => by rw [h]
  show Holds S s11 v (foldNext x (extAt S 0 (s.cur.apos + 4 * F.words * 0)) (extAt S 0 (s.cur.apos + 4 * F.words * 0 + F.words))
    (extAt S 0 (s.cur.apos + 4 * F.words * 0 + 2 * F.words)) (extAt S 0 (s.cur.apos + 4 * F.words * 0 + 3 * F.words))
    (extAt S 1 (17 * (s.cur.sblocks + 0))) (extAt S 1 (17 * (s.cur.sblocks + 0) + F.words)))
  rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero, hi (s.cur.apos + 2 * F.words) (s.cur.apos + F.words + F.words) (by omega),
    hi (s.cur.apos + 3 * F.words) (s.cur.apos + F.words + F.words + F.words) (by omega)]
  have e : ∀ m0 m1 m2 m3 a b : F.E, 0 + 1 * m0 + 1 * (a * (0 + 1 * x + 1 * m1 + 1 * (a * m1) + 1 * (b * m3))) + 1 * (b * m2) =
      foldNext x m0 m1 m2 m3 a b := by
    intros
    unfold foldNext
    grind
  rw [← e]
  exact hv

/-- A round after `i` others is the round `i`. -/
theorem foldClaim_succ (a b : Nat) (x : F.E) (i : Nat) :
    foldClaim S (a + 4 * F.words * i) (b + i) (foldClaim S a b x i) 1 = foldClaim S a b x (i + 1) := rfl

theorem foldSteps_spec [TwoInBlock F] {claim : V} {x : F.E} : ∀ (n : Nat) (s : St F), Inv S s → Holds S s claim x →
    Spec S s (foldSteps n claim) True (fun v s' => Holds S s' v (foldClaim S s.cur.apos s.cur.sblocks x n) ∧ Moved s s' (4 * F.words * n) n)
  | 0, s, h, hx => Spec.pure h _ ⟨hx, rfl, rfl, rfl⟩
  | n + 1, s, h, hx => by
    refine Spec.bindT (foldSteps_spec n s h hx) ?_
    rintro c s1 hE1 ⟨hc, a1, b1, e1⟩
    refine (foldStep_spec hE1.inv hc).conseq Iff.rfl ?_
    rintro v s2 - ⟨hv, a2, b2, e2⟩
    rw [a1, b1, foldClaim_succ] at hv
    exact ⟨hv, by rw [a2, a1, Nat.mul_succ]; omega, by rw [b2, b1]; omega, e2.trans e1⟩

theorem stagesSteps_spec [TwoInBlock F] (root : Nat) : ∀ (fs : List Nat) (claim : V) (x : F.E) (s : St F), Inv S s → Holds S s claim x →
    Spec S s (stagesSteps root fs claim) True (fun v s' => Holds S s' v (stagesClaim S root fs s.cur.apos s.cur.sblocks x) ∧
      Moved s s' (stagesWords F.words root fs) fs.sum)
  | [], _, _, s, h, hx => Spec.pure h _ ⟨hx, rfl, rfl, rfl⟩
  | [f], _, _, s, h, hx => (foldSteps_spec f s h hx).conseq Iff.rfl fun _ _ _ hq => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2⟩
  | f :: g :: fs, _, x, s, h, hx => by
    refine Spec.bindT (foldSteps_spec f s h hx) ?_
    rintro c s1 hE1 ⟨hc, a1, b1, e1⟩
    refine Spec.bindT (absorbFree_spec hE1.inv root) ?_
    rintro _ s2 hE2 ⟨-, c2, e2⟩
    refine (stagesSteps_spec root (g :: fs) c _ s2 hE2.inv (hc.mono hE2)).conseq Iff.rfl ?_
    rintro v s3 - ⟨hv, a3, b3, e3⟩
    rw [c2, absorbN_apos, absorbN_sblocks, a1, b1] at hv
    rw [c2, absorbN_apos, a1] at a3
    rw [c2, absorbN_sblocks, b1] at b3
    exact ⟨hv, by rw [a3, stagesWords]; omega, by rw [b3, List.sum_cons, List.sum_cons, List.sum_cons]; omega, e3.trans (e2.trans e1)⟩

theorem halve_length (z : F.E) : ∀ xs : List F.E, (halve z xs).length = xs.length / 2
  | [] => by simp [halve]
  | [_] => by simp [halve]
  | _ :: _ :: xs => by simp only [halve, List.length_cons, halve_length z xs]; omega

theorem halveMono_length (z : F.E) : ∀ xs : List F.E, (halveMono z xs).length = xs.length / 2
  | [] => by simp [halveMono]
  | [_] => by simp [halveMono]
  | _ :: _ :: xs => by simp only [halveMono, List.length_cons, halveMono_length z xs]; omega

theorem lanesAt_length : ∀ (zs xs : List F.E), xs.length = 2 ^ zs.length → (lanesAt zs xs).length = 1
  | [], _, h => h
  | z :: zs, xs, h => lanesAt_length zs (halve z xs) (by rw [halve_length, h, List.length_cons, Nat.pow_succ]; omega)

theorem monoAt_length : ∀ (zs xs : List F.E), xs.length = 2 ^ zs.length → (monoAt zs xs).length = 1
  | [], _, h => h
  | z :: zs, xs, h => monoAt_length zs (halveMono z xs) (by rw [halveMono_length, h, List.length_cons, Nat.pow_succ]; omega)

theorem HoldsL.take {s : St F} {vs : List V} {xs : List F.E} (h : HoldsL S s vs xs) (n : Nat) : HoldsL S s (vs.take n) (xs.take n) := by
  induction h generalizing n with
  | nil => simp only [List.take_nil]; exact .nil
  | cons h1 _ ih =>
    cases n with
    | zero => exact .nil
    | succ n => exact .cons h1 (ih n)

theorem HoldsL.first {s : St F} {vs : List V} {xs : List F.E} (h : HoldsL S s vs xs) (hl : xs.length = 1) :
    Holds S s (vs.getD 0 0) (xs.getD 0 0) :=
  All₂.getD h 0 0 0 (by rw [TransparentClosingSpec.All₂.length h, hl]; exact Nat.one_pos)

/-- **What the steps check**: the two equations of `Rounds`, on the next two values of the exports stream. -/
theorem openingSteps_spec [OneBlock F] [TwoInBlock F] (o : Form) {s : St F} (h : Inv S s) {z : List V} {zv : List F.E} {v : V} {x : F.E}
    (hz : HoldsL S s z zv) (hx : Holds S s v x) (h6 : 6 ≤ zv.length) :
    Spec S s (openingSteps o z v)
      (Rounds S o s.cur.apos s.cur.sblocks zv x (extAt S 2 s.epos) (extAt S 2 (s.epos + exportWords F)))
      (fun _ s' => s'.cur.apos = s.cur.apos + 64 * F.words + stagesWords F.words o.root o.folds + F.words * 2 ^ o.final + F.words +
          2 * F.words * o.final ∧
        s'.cur.sblocks = s.cur.sblocks + 1 + o.folds.sum + o.final ∧ s'.epos = s.epos + 2 * exportWords F) := by
  unfold openingSteps
  refine Spec.bindT (recv_at h 64 (by decide)) ?_
  rintro xs s1 hE1 ⟨hxs, -, a1, b1, q1, e1⟩
  refine Spec.bindT (challenge2_at hE1.inv q1) ?_
  rintro _ s2 hE2 ⟨-, -, a2, b2, e2⟩
  refine Spec.bindT (lanesSteps_spec _ _ _ _ s2 hE2.inv (HoldsL.mono hE2 (HoldsL.mono hE1 (HoldsL.take hz 6))) (HoldsL.mono hE2 hxs)) ?_
  rintro l s3 hE3 ⟨hl, c3, e3⟩
  have hl1 := HoldsL.first hl (lanesAt_length _ _ (by
    rw [List.length_map, List.length_range, List.length_take, Nat.min_eq_left h6]))
  refine Spec.bind (assertEq_spec hE3.inv hl1 (((hx.mono hE1).mono hE2).mono hE3)) ?_
  rintro _ s4 hE4 ⟨c4, e4⟩
  refine Spec.bindT (given_spec hE4.inv) ?_
  rintro start s5 hE5 ⟨hs, c5, e5⟩
  refine Spec.bindT (given_spec hE5.inv) ?_
  rintro w s6 hE6 ⟨hw, c6, e6⟩
  have hc6 : s6.cur = s2.cur := by rw [c6, c5, c4, c3]
  refine Spec.bindT (stagesSteps_spec o.root o.folds start _ s6 hE6.inv (hs.mono hE6)) ?_
  rintro c s7 hE7 ⟨hc, a7, b7, e7⟩
  refine Spec.bindT (recv_at hE7.inv (2 ^ o.final) (Nat.two_pow_pos _)) ?_
  rintro cs s8 hE8 ⟨hcs, -, a8, b8, -, e8⟩
  refine Spec.bindT (absorbFree_spec hE8.inv F.words) ?_
  rintro _ s9 hE9 ⟨-, c9, e9⟩
  refine Spec.bindT (verifyQuadRounds_spec hE9.inv ((hc.mono hE8).mono hE9) o.final) ?_
  rintro ⟨r, c'⟩ s10 hE10 ⟨hr, hc', a10, b10, -, -, e10⟩
  refine Spec.bindT (monoSteps_spec r _ cs _ s10 hE10.inv hr (HoldsL.mono hE10 (HoldsL.mono hE9 hcs))) ?_
  rintro e s11 hE11 ⟨he, c11, e11⟩
  have he1 := HoldsL.first he (monoAt_length _ _ (by simp only [List.length_map, List.length_range]))
  refine Spec.bindT (mul_spec hE11.inv he1 (((((hw.mono hE7).mono hE8).mono hE9).mono hE10).mono hE11)) ?_
  rintro p s12 hE12 ⟨hp, c12, e12⟩
  have A2 : s2.cur.apos = s.cur.apos + 64 * F.words := by rw [a2, a1]; omega
  have B2 : s2.cur.sblocks = s.cur.sblocks + 1 := by rw [b2, b1]
  have A7 : s7.cur.apos = s.cur.apos + 64 * F.words + stagesWords F.words o.root o.folds := by rw [a7, hc6, A2]
  have B7 : s7.cur.sblocks = s.cur.sblocks + 1 + o.folds.sum := by rw [b7, hc6, B2]
  have A9 : s9.cur.apos = s.cur.apos + 64 * F.words + stagesWords F.words o.root o.folds + F.words * 2 ^ o.final + F.words := by
    rw [c9, absorbN_apos, a8, A7]
  have B9 : s9.cur.sblocks = s.cur.sblocks + 1 + o.folds.sum := by rw [c9, absorbN_sblocks, b8, B7]
  have E4 : s4.epos = s.epos := by rw [e4, e3, e2, e1]
  have E5 : s5.epos = s.epos + exportWords F := by rw [e5, E4]
  refine (assertEq_spec hE12.inv ((hc'.mono hE11).mono hE12) hp).conseq ?_ ?_
  · rw [hc6, A2, B2, A9, B9, A7, E4, E5]
  · rintro _ s13 - ⟨c13, e13⟩
    exact ⟨by rw [c13, c12, c11, a10, A9], by rw [c13, c12, c11, b10, B9], by rw [e13, e12, e11, e10, e9, e8, e7, e6, E5]; omega⟩

/-- **The program accepts exactly the streams of which the rounds of the opening hold**: from the duplex position `cur`, for a claim of `n` coordinates that the
exports stream has from word `at_` on. -/
theorem opening_accepts [OneBlock F] [TwoInBlock F] (o : Form) (n at_ : Nat) (h6 : 6 ≤ n) (cur : Cursor) (epos : Nat) (S : Streams) :
    accepts ((openingProg (F := F) o n at_).run { cur, epos }).2.prog S ↔
      Rounds (F := F) S o cur.apos cur.sblocks ((List.range n).map fun i => extAt S 2 (at_ + exportWords F * i)) (extAt S 2 (at_ + exportWords F * n))
        (extAt S 2 epos) (extAt S 2 (epos + exportWords F)) := by
  have h0 : Inv S ({ cur, epos } : St F) := inv_init cur epos
  refine accepts_iff _ cur epos (Spec.bindT (Q := fun _ _ => True)
    ((Spec.mapM _ (List.range n) (fun i g s' => Holds S s' g (extAt S 2 (at_ + exportWords F * i)))
      (fun _ s' => s'.cur = cur ∧ s'.epos = epos) (fun _ => True) (fun _ _ _ _ _ hE hg => hg.mono hE) ?_ _ h0 ⟨rfl, rfl⟩).conseq
      (by simp) fun _ _ _ hq => hq) ?_).1
  · intro i hi s1 h1 hc
    refine (value_spec h1 (op := .input 2 (at_ + exportWords F * (List.range n)[i])) rfl).conseq Iff.rfl ?_
    rintro a s2 - ⟨ha, c2, e2⟩
    rw [List.getElem_range] at ha
    exact ⟨ha, c2.trans hc.1, e2.trans hc.2⟩
  · rintro z s1 hE1 ⟨hzl, hz, hc1, he1⟩
    rw [List.length_range] at hzl
    have hzL : HoldsL S s1 z ((List.range n).map fun i => (extAt S 2 (at_ + exportWords F * i) : F.E)) :=
      All₂.of_get (by rw [hzl, List.length_map, List.length_range]) fun i hi hi' => by
        rw [List.getElem_map, List.getElem_range]; exact hz i hi
    refine Spec.bindT (value_spec hE1.inv (op := .input 2 (at_ + exportWords F * n)) rfl) ?_
    rintro v s2 hE2 ⟨hv, c2, e2⟩
    refine (openingSteps_spec o hE2.inv (HoldsL.mono hE2 hzL) hv (by rw [List.length_map, List.length_range]; exact h6)).conseq ?_
      fun _ _ _ _ => trivial
    rw [c2, hc1, e2, he1]

#assert_std_axioms challenge2_at foldSteps_spec stagesSteps_spec openingSteps_spec opening_accepts

end PanZk.Zkvm.TransparentOpeningRounds
