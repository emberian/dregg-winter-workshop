-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentOpeningBits

/-!
# The opening of a binary proof, whole, as steps

`openingWholeSteps` is the verifier of an opening of one claim as `TransparentRun.VOp` steps, with nothing taken as given from the exports stream
but the claim: the lanes' value at the point (`TransparentOpeningRounds`), the claim the sum-check starts from (`TransparentOpeningClaim`), the
folding rounds and the last ones, the weight at the end (`TransparentOpeningWeight`), the grinding word's and the queries' words' bits
(`TransparentOpeningBits`), the queries (`TransparentOpeningQueries`), and what the trees' blocks hold besides (`TiesOk`, `ConstsOk`, `PicksOk`). `Opened` is the conjunction of what the parts say, and
`openingWhole_accepts`: the program accepts exactly the streams of which `Opened` holds.

`Opened` speaks of the streams' words. What makes them an opening the verifier accepts besides: that each tree digest is the hash of its block, and
that the column words are the lanes' bits transposed (`TransparentOpeningClaim.Transposed`), a table that holds the words says.
-/

namespace PanZk.Zkvm.TransparentOpeningWhole

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentVmSpec PanZk.Zkvm.TransparentVmSumcheck
open PanZk.Zkvm.TransparentOpeningRounds PanZk.Zkvm.TransparentOpeningClaim PanZk.Zkvm.TransparentOpeningWeight
open PanZk.Zkvm.TransparentOpeningFoldSteps PanZk.Zkvm.TransparentOpeningBits
open PanZk.Zkvm.TransparentOpeningQueries (At QueryAt QueriesOk queriesSteps queriesSteps_spec)
open Dsig.BinField Dsig.Piop

set_option autoImplicit false

variable {F : ChallengeField} {S : Streams}

/-- What an opening has besides its rounds' form: the constants of the weight; the stream and the word the column words start at; the number of
queries; the drawn values to take apart; the queries; and what the trees have that no query chooses: values of the streams that are equal
(a canopy's digests in the blocks above them, its root and the root the transcript absorbed) and values that are constants (the addresses of a
canopy's blocks); and choices by bits that several trees share: the bits, the values to choose among, and the value that is the chosen one (the
words that the canopies' digests and the tops of a query's ways up have besides their first value, a word a tree in one value). -/
structure Rest (F : ChallengeField) where
  tc : List (List F.E)
  colS : Nat
  colAt : Nat
  queries : Nat
  bits : List (BitsAt F)
  qs : List (QueryAt F)
  ties : List (At × At) := []
  consts : List (At × F.E) := []
  picks : List (List At × List At × At) := []

/-- The values at the two places of each pair are equal. -/
def TiesOk (S : Streams) : List (At × At) → Prop
  | [] => True
  | t :: ts => (extAt S t.1.1 t.1.2 : F.E) = extAt S t.2.1 t.2.2 ∧ TiesOk S ts

def tiesSteps : List (At × At) → VM F Unit
  | [] => pure ()
  | t :: ts => do
    let x ← value (.input t.1.1 t.1.2)
    let y ← value (.input t.2.1 t.2.2)
    assertEq x y
    tiesSteps ts

theorem tiesSteps_spec : ∀ (ts : List (At × At)) (s : St F), Inv S s → Spec S s (tiesSteps ts) (TiesOk (F := F) S ts) (fun _ s' => Same s s')
  | [], s, h => Spec.pure h _ ⟨rfl, rfl⟩
  | t :: ts, s, h => by
    refine Spec.bindT (value_spec h (op := .input t.1.1 t.1.2) rfl) ?_
    rintro x s1 hE1 ⟨hx, c1, e1⟩
    refine Spec.bindT (value_spec hE1.inv (op := .input t.2.1 t.2.2) rfl) ?_
    rintro y s2 hE2 ⟨hy, c2, e2⟩
    refine Spec.bind (assertEq_spec hE2.inv (hx.mono hE2) hy) ?_
    rintro _ s3 hE3 ⟨c3, e3⟩
    exact (tiesSteps_spec ts s3 hE3.inv).conseq Iff.rfl fun _ _ _ hq => ⟨by rw [hq.1, c3, c2, c1], by rw [hq.2, e3, e2, e1]⟩

/-- The value at each place is its constant. -/
def ConstsOk (S : Streams) : List (At × F.E) → Prop
  | [] => True
  | t :: ts => (extAt S t.1.1 t.1.2 : F.E) = t.2 ∧ ConstsOk S ts

def constsSteps : List (At × F.E) → VM F Unit
  | [] => pure ()
  | t :: ts => do
    let x ← value (.input t.1.1 t.1.2)
    let c ← const t.2
    assertEq x c
    constsSteps ts

theorem constsSteps_spec : ∀ (ts : List (At × F.E)) (s : St F), Inv S s → Spec S s (constsSteps ts) (ConstsOk S ts) (fun _ s' => Same s s')
  | [], s, h => Spec.pure h _ ⟨rfl, rfl⟩
  | t :: ts, s, h => by
    refine Spec.bindT (value_spec h (op := .input t.1.1 t.1.2) rfl) ?_
    rintro x s1 hE1 ⟨hx, c1, e1⟩
    refine Spec.bindT (const_spec hE1.inv t.2) ?_
    rintro y s2 hE2 ⟨hy, c2, e2⟩
    refine Spec.bind (assertEq_spec hE2.inv (hx.mono hE2) hy) ?_
    rintro _ s3 hE3 ⟨c3, e3⟩
    exact (constsSteps_spec ts s3 hE3.inv).conseq Iff.rfl fun _ _ _ hq => ⟨by rw [hq.1, c3, c2, c1], by rw [hq.2, e3, e2, e1]⟩

/-- The value at the last place of each triple is the one of the values at the second places that the bits at the first choose. -/
def PicksOk (S : Streams) : List (List At × List At × At) → Prop
  | [] => True
  | t :: ts => sumE (muxVals (valsAt F S t.1) (valsAt F S t.2.1)) = (extAt S t.2.2.1 t.2.2.2 : F.E) ∧ PicksOk S ts

def picksSteps : List (List At × List At × At) → VM F Unit
  | [] => pure ()
  | t :: ts => do
    let bs ← readL t.1
    let xs ← readL t.2.1
    let m ← muxSteps bs xs
    let m0 ← TransparentVm.sum m
    let y ← value (.input t.2.2.1 t.2.2.2)
    assertEq m0 y
    picksSteps ts

theorem picksSteps_spec : ∀ (ts : List (List At × List At × At)) (s : St F), Inv S s →
    Spec S s (picksSteps ts) (PicksOk (F := F) S ts) (fun _ s' => Same s s')
  | [], s, h => Spec.pure h _ ⟨rfl, rfl⟩
  | t :: ts, s, h => by
    refine Spec.bindT (readL_spec h t.1) ?_
    rintro bs s1 hE1 ⟨hbs, c1, e1⟩
    refine Spec.bindT (readL_spec hE1.inv t.2.1) ?_
    rintro xs s2 hE2 ⟨hxs, c2, e2⟩
    refine Spec.bindT (muxSteps_spec bs xs _ _ s2 hE2.inv (HoldsL.mono hE2 hbs) hxs) ?_
    rintro m s3 hE3 ⟨hm, c3, e3⟩
    refine Spec.bindT (sum_spec hE3.inv hm) ?_
    rintro m0 s4 hE4 ⟨hm0, c4, e4⟩
    refine Spec.bindT (value_spec hE4.inv (op := .input t.2.2.1 t.2.2.2) rfl) ?_
    rintro y s5 hE5 ⟨hy, c5, e5⟩
    refine Spec.bind (assertEq_spec hE5.inv (hm0.mono hE5) hy) ?_
    rintro _ s6 hE6 ⟨c6, e6⟩
    exact (picksSteps_spec ts s6 hE6.inv).conseq Iff.rfl fun _ _ _ hq =>
      ⟨by rw [hq.1, c6, c5, c4, c3, c2, c1], by rw [hq.2, e6, e5, e4, e3, e2, e1]⟩

/-- The claim the sum-check starts from: the column words' sum by powers of the coin `α`, the second value of drawn block `b`. -/
def startOf (S : Streams) (R : Rest F) (b : Nat) : F.E :=
  UniPoly.evalCoeffs (givenWords F S R.colS R.colAt) (extAt S 1 (17 * b + F.words))

/-- The weight at the end: of the point's coordinates after the sixth and the rounds' challenges, at `α`. -/
def weightOf (S : Streams) (R : Rest F) (b : Nat) (z : List F.E) : F.E :=
  frobSum (sVals (extAt S 1 (17 * b + F.words))) (tVals R.tc (extAt S 1 (17 * b + F.words)))
    ((z.drop 6).zip (roundChs F S b (z.length - 6)))

/-- The absorbed word the last polynomial starts at, in an opening whose first absorbed word is `a`. -/
def lowOf (F : ChallengeField) (o : Form) (a : Nat) : Nat := a + 64 * F.words + stagesWords F.words o.root o.folds

/-- **What the opening's steps say**, of an opening whose first absorbed word is `a` and first drawn block `b`, on the point `z` and value `v` of
the claim: the rounds' two equations (`Rounds`) from the claim the column words sum to and with the weight of the point and the challenges; the
drawn values' bits; and the queries, on the last polynomial the rounds absorb. -/
def Opened (S : Streams) (o : Form) (R : Rest F) (a b : Nat) (z : List F.E) (v : F.E) : Prop :=
  Rounds S o a b z v (startOf S R b) (weightOf S R b z) ∧ AllBitsOk S R.bits ∧
    QueriesOk S ((List.range (2 ^ o.final)).map fun k => extAt S 0 (lowOf F o a + F.words * k)) (extAt S 0 (lowOf F o a + F.words * 2 ^ o.final))
      R.qs ∧ TiesOk (F := F) S R.ties ∧ ConstsOk S R.consts ∧ PicksOk (F := F) S R.picks

/-- The second equation of `Rounds`: the sum-check from `start` ends in the last polynomial's value times `weight`. -/
def RoundsEnd (S : Streams) (o : Form) (a b : Nat) (start weight : F.E) : Prop :=
  let w := F.words
  let mid := a + 64 * w
  let low := mid + stagesWords w o.root o.folds
  let b' := b + 1 + o.folds.sum
  let tail := low + w * 2 ^ o.final + w
  quadClaim S tail b' (stagesClaim S o.root o.folds mid (b + 1) start) o.final =
    (monoAt ((List.range o.final).map (roundCh S b')) ((List.range (2 ^ o.final)).map fun u => extAt S 0 (low + w * u))).getD 0 0 * weight

/-- The opening of the claim whose point is `z` and whose value is `v`, from a position whose drawn blocks so far are `b`. -/
def openingWholeSteps (o : Form) (R : Rest F) (b : Nat) (z : List V) (v : V) : VM F Unit := do
  let xs ← recv 64
  let ηα ← challenge2
  let l ← lanesSteps (z.take 6) xs
  assertEq (l.getD 0 0) v
  let start ← startSteps R.colS R.colAt ηα.2
  let c ← TransparentOpeningRounds.stagesSteps o.root o.folds start
  let cs ← recv (2 ^ o.final)
  let high ← recv1
  let rc ← verifyQuadRounds c o.final
  let rs ← (List.range (z.length - 6)).mapM fun t => value (.input 1 (17 * (b + 1 + t)))
  let w ← weightSteps R.tc ηα.2 (z.drop 6) rs
  let e ← monoSteps rc.1 cs
  assertEq rc.2 (← mul (e.getD 0 0) w)
  let _ ← absorbFree 1
  let _ ← drawWords (1 + R.queries)
  allBitsSteps R.bits
  queriesSteps cs high R.qs
  tiesSteps R.ties
  constsSteps R.consts
  picksSteps R.picks

theorem HoldsL.drop {s : St F} {vs : List V} {xs : List F.E} (h : HoldsL S s vs xs) (n : Nat) : HoldsL S s (vs.drop n) (xs.drop n) := by
  induction h generalizing n with
  | nil => simp only [List.drop_nil]; exact .nil
  | cons h1 h2 ih =>
    cases n with
    | zero => exact .cons h1 h2
    | succ n => exact ih n

/-- **What the steps check**: `Opened`, at the position they start from. -/
theorem openingWholeSteps_spec [OneBlock F] [TwoInBlock F] (o : Form) (R : Rest F) (htc : R.tc.length = F.words) {s : St F} (h : Inv S s)
    {z : List V} {zv : List F.E} {v : V} {x : F.E} (hz : HoldsL S s z zv) (hx : Holds S s v x) (h6 : 6 ≤ zv.length) :
    Spec S s (openingWholeSteps o R s.cur.sblocks z v) (Opened S o R s.cur.apos s.cur.sblocks zv x) (fun _ _ => True) := by
  have hzl : z.length = zv.length := TransparentClosingSpec.All₂.length hz
  unfold openingWholeSteps
  refine Spec.bindT (recv_at h 64 (by decide)) ?_
  rintro xs s1 hE1 ⟨hxs, -, a1, b1, q1, e1⟩
  refine Spec.bindT (challenge2_at hE1.inv q1) ?_
  rintro ηα s2 hE2 ⟨-, hα, a2, b2, e2⟩
  rw [b1] at hα
  refine Spec.bindT (lanesSteps_spec _ _ _ _ s2 hE2.inv (HoldsL.mono hE2 (HoldsL.mono hE1 (HoldsL.take hz 6))) (HoldsL.mono hE2 hxs)) ?_
  rintro l s3 hE3 ⟨hl, c3, e3⟩
  have hl1 := HoldsL.first hl (lanesAt_length _ _ (by
    rw [List.length_map, List.length_range, List.length_take, Nat.min_eq_left h6]))
  have hE03 : Ext S s s3 True := ((hE1.trans hE2).trans hE3).congr (by simp)
  refine (Spec.bind (c₂ := RoundsEnd S o s.cur.apos s.cur.sblocks (startOf S R s.cur.sblocks) (weightOf S R s.cur.sblocks zv) ∧
      AllBitsOk S R.bits ∧ QueriesOk S ((List.range (2 ^ o.final)).map fun k => (extAt S 0 (lowOf F o s.cur.apos + F.words * k) : F.E))
        (extAt S 0 (lowOf F o s.cur.apos + F.words * 2 ^ o.final)) R.qs ∧ TiesOk (F := F) S R.ties ∧ ConstsOk S R.consts ∧
        PicksOk (F := F) S R.picks)
    (assertEq_spec hE3.inv hl1 (hx.mono hE03)) ?_).conseq (c' := Opened S o R s.cur.apos s.cur.sblocks zv x)
    ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩ fun _ _ _ hq => hq
  rintro _ s4 hE4 ⟨c4, e4⟩
  have hα4 := (hα.mono hE3).mono hE4
  refine Spec.bindT (startSteps_spec hE4.inv R.colS R.colAt hα4) ?_
  rintro start s5 hE5 ⟨hs, c5, e5⟩
  have hc5 : s5.cur = s2.cur := by rw [c5, c4, c3]
  refine Spec.bindT (TransparentOpeningRounds.stagesSteps_spec o.root o.folds start _ s5 hE5.inv hs) ?_
  rintro c s7 hE7 ⟨hc, a7, b7, e7⟩
  refine Spec.bindT (recv_at hE7.inv (2 ^ o.final) (Nat.two_pow_pos _)) ?_
  rintro cs s8 hE8 ⟨hcs, -, a8, b8, -, e8⟩
  refine Spec.bindT (recv1_at hE8.inv) ?_
  rintro high s9 hE9 ⟨hhigh, a9, b9, -, e9⟩
  refine Spec.bindT (verifyQuadRounds_spec hE9.inv ((hc.mono hE8).mono hE9) o.final) ?_
  rintro rc s10 hE10 ⟨hr, hc', a10, b10, -, -, e10⟩
  refine Spec.bindT (inputs_spec hE10.inv 1 (fun t => 17 * (s.cur.sblocks + 1 + t)) (z.length - 6)) ?_
  rintro rs s11 hE11 ⟨hrs, c11, e11⟩
  have hE411 : Ext S s4 s11 True :=
    ((((((hE5.trans hE7).trans hE8).trans hE9).trans hE10).trans hE11)).congr (by simp)
  have hzd : HoldsL S s11 (z.drop 6) (zv.drop 6) :=
    HoldsL.mono hE411 (HoldsL.mono hE4 (HoldsL.mono hE03 (HoldsL.drop hz 6)))
  refine Spec.bindT (weightSteps_spec hE11.inv R.tc htc (hα4.mono hE411) hzd hrs) ?_
  rintro w s12 hE12 ⟨hw, c12, e12⟩
  refine Spec.bindT (monoSteps_spec rc.1 _ cs _ s12 hE12.inv (HoldsL.mono hE12 (HoldsL.mono hE11 hr))
    (HoldsL.mono hE12 (HoldsL.mono hE11 (HoldsL.mono hE10 (HoldsL.mono hE9 hcs))))) ?_
  rintro e s13 hE13 ⟨he, c13, e13⟩
  have he1 := HoldsL.first he (monoAt_length _ _ (by simp only [List.length_map, List.length_range]))
  refine Spec.bindT (mul_spec hE13.inv he1 (hw.mono hE13)) ?_
  rintro p s14 hE14 ⟨hp, c14, e14⟩
  have A2 : s2.cur.apos = s.cur.apos + 64 * F.words := by rw [a2, a1]; omega
  have B2 : s2.cur.sblocks = s.cur.sblocks + 1 := by rw [b2, b1]
  have A7 : s7.cur.apos = s.cur.apos + 64 * F.words + stagesWords F.words o.root o.folds := by rw [a7, hc5, A2]
  have B7 : s7.cur.sblocks = s.cur.sblocks + 1 + o.folds.sum := by rw [b7, hc5, B2]
  have A9 : s9.cur.apos = s.cur.apos + 64 * F.words + stagesWords F.words o.root o.folds + F.words * 2 ^ o.final + F.words := by
    rw [a9, a8, A7]
  have B9 : s9.cur.sblocks = s.cur.sblocks + 1 + o.folds.sum := by rw [b9, b8, B7]
  have A8 : s8.cur.apos = s.cur.apos + 64 * F.words + stagesWords F.words o.root o.folds + F.words * 2 ^ o.final := by rw [a8, A7]
  refine Spec.bind (c₂ := AllBitsOk S R.bits ∧ QueriesOk S ((List.range (2 ^ o.final)).map fun k =>
      (extAt S 0 (lowOf F o s.cur.apos + F.words * k) : F.E)) (extAt S 0 (lowOf F o s.cur.apos + F.words * 2 ^ o.final)) R.qs ∧
      TiesOk (F := F) S R.ties ∧ ConstsOk S R.consts ∧ PicksOk (F := F) S R.picks)
    ((assertEq_spec hE14.inv ((((hc'.mono hE11).mono hE12).mono hE13).mono hE14) hp).conseq
      (c' := RoundsEnd S o s.cur.apos s.cur.sblocks (startOf S R s.cur.sblocks) (weightOf S R s.cur.sblocks zv))
      (by rw [hc5, A2, B2, A9, B9, A7, hzl]; exact Iff.rfl) fun _ _ _ hq => hq) ?_
  rintro _ s15 hE15 ⟨c15, e15⟩
  refine Spec.bindT (absorbFree_spec hE15.inv 1) ?_
  rintro _ s16 hE16 -
  refine Spec.bindT (drawWords_spec hE16.inv (1 + R.queries)) ?_
  rintro _ s17 hE17 -
  refine Spec.bind (allBitsSteps_spec R.bits s17 hE17.inv) ?_
  rintro _ s18 hE18 -
  have hE918 : ∀ {v : V} {y : F.E}, Holds S s9 v y → Holds S s18 v y := fun hv =>
    ((((((((hv.mono hE10).mono hE11).mono hE12).mono hE13).mono hE14).mono hE15).mono hE16).mono hE17).mono hE18
  have hcs18 : HoldsL S s18 cs ((List.range (2 ^ o.final)).map fun k =>
      (extAt S 0 (s.cur.apos + 64 * F.words + stagesWords F.words o.root o.folds + F.words * k) : F.E)) := by
    rw [← A7]
    exact All₂.imp (fun _ _ hq => hE918 hq) (HoldsL.mono hE9 hcs)
  have hh18 : Holds S s18 high (extAt S 0 (s.cur.apos + 64 * F.words + stagesWords F.words o.root o.folds + F.words * 2 ^ o.final)) := by
    rw [← A8]
    exact hE918 hhigh
  refine Spec.bind (queriesSteps_spec R.qs s18 hE18.inv hcs18 hh18) ?_
  rintro _ s19 hE19 -
  refine Spec.bind (tiesSteps_spec R.ties s19 hE19.inv) ?_
  rintro _ s20 hE20 -
  refine Spec.bind (constsSteps_spec R.consts s20 hE20.inv) ?_
  rintro _ s21 hE21 -
  exact (picksSteps_spec R.picks s21 hE21.inv).conseq Iff.rfl fun _ _ _ _ => trivial

/-- The steps for a claim of `n` coordinates that the exports stream has from word `at_` on, the point and then the value, from a position whose
drawn blocks so far are `b`. -/
def openingWholeProg (o : Form) (R : Rest F) (b n at_ : Nat) : VM F Unit := do
  let z ← (List.range n).mapM fun i => value (.input 2 (at_ + exportWords F * i))
  let v ← value (.input 2 (at_ + exportWords F * n))
  openingWholeSteps o R b z v

/-- **The program accepts exactly the streams of which `Opened` holds**: from the duplex position `cur`, for a claim of `n` coordinates that the
exports stream has from word `at_` on. -/
theorem openingWhole_accepts [OneBlock F] [TwoInBlock F] (o : Form) (R : Rest F) (htc : R.tc.length = F.words) (n at_ : Nat) (h6 : 6 ≤ n)
    (cur : Cursor) (epos : Nat) (S : Streams) :
    accepts ((openingWholeProg (F := F) o R cur.sblocks n at_).run { cur, epos }).2.prog S ↔
      Opened S o R cur.apos cur.sblocks ((List.range n).map fun i => extAt S 2 (at_ + exportWords F * i)) (extAt S 2 (at_ + exportWords F * n)) := by
  have h0 : Inv S ({ cur, epos } : St F) := inv_init cur epos
  refine accepts_iff _ cur epos (Spec.bindT (Q := fun _ _ => True) (inputs_spec h0 2 (fun i => at_ + exportWords F * i) n) ?_).1
  rintro z s1 hE1 ⟨hz, hc1, he1⟩
  refine Spec.bindT (value_spec hE1.inv (op := .input 2 (at_ + exportWords F * n)) rfl) ?_
  rintro v s2 hE2 ⟨hv, c2, e2⟩
  have hc : s2.cur = cur := c2.trans hc1
  have := openingWholeSteps_spec o R htc hE2.inv (HoldsL.mono hE2 hz) hv (by rw [List.length_map, List.length_range]; exact h6)
  rw [hc] at this
  exact this

#assert_std_axioms tiesSteps_spec constsSteps_spec picksSteps_spec openingWholeSteps_spec openingWhole_accepts

end PanZk.Zkvm.TransparentOpeningWhole
