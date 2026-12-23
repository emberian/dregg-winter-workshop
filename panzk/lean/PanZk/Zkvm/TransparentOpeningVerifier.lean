-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentOpeningWhole

/-!
# The opening's steps are the binary verifier's check of an opening

`Dsig.Spine.Batch.binPcsVerifyAt` is the verifier of an opening over any challenge field, whose soundness is
`Dsig.Spine.Batch.binPcs_opening_sound`: the lanes' value at the point's first six coordinates is the claim (`colsOk`), the sum-check
of the ring switch runs from the lanes' claim to the last polynomial's value times the weight (`ringOk`), the last polynomial has its
length, and the query phase accepts. Here the steps' `Rounds` are read as those checks, on the data the streams hold:

* the lanes are the 64 values the opening absorbs first (`laneAt`), and the claim's value is their multilinear extension at the point's
  first six coordinates (`lanesAt_mle`);
* the prover's polynomials of a round are read from the absorbed words, its linear coefficient from the claim before
  (`ringPOf`: in characteristic two `q(0) + q(1)` is the sum of the linear and the square coefficient); the verifier's run over the coins
  is then the steps' claim, round by round (`affRun_claims`);
* `ring_of_rounds`: where `Rounds` holds with the start the lanes' claim and the weight the verifier's, `binPcsVerifyAt` is its query
  check alone.
-/

namespace PanZk.Zkvm.TransparentOpeningVerifier

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVmSumcheck PanZk.Zkvm.TransparentOpeningRounds
open Dsig.BinField Dsig.Piop
open Dsig.Spine (affRun affNext affOk)

set_option autoImplicit false

variable {F : ChallengeField}

/-! ## A run of rounds whose messages and claims are given -/

/-- The polynomials a prover of round `i` sends, from the claim `c` before it: a fold round's `q = m0 + (c + m1) X + m1 X^2`,
`e = m2 + m3 X`; a last round's `q = c0 + (c + c2) X + c2 X^2`. -/
def roundPolys (fold : Bool) (c : F.E) (m : F.E × F.E × F.E × F.E) : UniPoly F.E × UniPoly F.E :=
  if fold then (⟨[m.1, c + m.2.1, m.2.1]⟩, ⟨[m.2.2.1, m.2.2.2]⟩) else (⟨[m.1, c + m.2.1, m.2.1]⟩, ⟨[]⟩)

/-- The claim after round `i` of a run of `N` fold rounds and then last rounds, from `c0`, with messages `msg` and coins `coin`. -/
def claimSeq (N : Nat) (msg : Nat → F.E × F.E × F.E × F.E) (coin : Nat → F.E × F.E) (c0 : F.E) : Nat → F.E
  | 0 => c0
  | i + 1 => affNext (decide (i < N)) (roundPolys (decide (i < N)) (claimSeq N msg coin c0 i) (msg i)).1
      (roundPolys (decide (i < N)) (claimSeq N msg coin c0 i) (msg i)).2 (coin i).1 (coin i).2

theorem claimSeq_succ (N : Nat) (msg : Nat → F.E × F.E × F.E × F.E) (coin : Nat → F.E × F.E) (c0 : F.E) (i : Nat) :
    claimSeq N msg coin c0 (i + 1) = affNext (decide (i < N)) (roundPolys (decide (i < N)) (claimSeq N msg coin c0 i) (msg i)).1
      (roundPolys (decide (i < N)) (claimSeq N msg coin c0 i) (msg i)).2 (coin i).1 (coin i).2 := rfl

/-- The prover whose polynomials after `pref` are those of round `pref.length`. -/
def proverOf (N : Nat) (msg : Nat → F.E × F.E × F.E × F.E) (coin : Nat → F.E × F.E) (c0 : F.E) (pref : List (F.E × F.E)) :
    UniPoly F.E × UniPoly F.E :=
  roundPolys (decide (pref.length < N)) (claimSeq N msg coin c0 pref.length) (msg pref.length)

theorem eval3 (a b c x : F.E) : UniPoly.eval (⟨[a, b, c]⟩ : UniPoly F.E) x = a + b * x + c * (x * x) := by
  show CommRingOps.add a (CommRingOps.mul x (CommRingOps.add b (CommRingOps.mul x (CommRingOps.add c (CommRingOps.mul x CommRingOps.zero))))) = _
  show a + x * (b + x * (c + x * 0)) = _
  grind

theorem eval2 (a b x : F.E) : UniPoly.eval (⟨[a, b]⟩ : UniPoly F.E) x = a + b * x := by
  show a + x * (b + x * 0) = _
  grind

theorem roundPolys_ok (fold : Bool) (c : F.E) (m : F.E × F.E × F.E × F.E) :
    affOk fold (roundPolys fold c m).1 (roundPolys fold c m).2 c = true := by
  have h : CommRingOps.add (UniPoly.eval (⟨[m.1, c + m.2.1, m.2.1]⟩ : UniPoly F.E) CommRingOps.zero)
      (UniPoly.eval (⟨[m.1, c + m.2.1, m.2.1]⟩ : UniPoly F.E) CommRingOps.one) = c := by
    show UniPoly.eval (⟨[m.1, c + m.2.1, m.2.1]⟩ : UniPoly F.E) 0 + UniPoly.eval (⟨[m.1, c + m.2.1, m.2.1]⟩ : UniPoly F.E) 1 = c
    rw [eval3, eval3]
    grind
  cases fold <;> simp [roundPolys, affOk, h]

/-- **The verifier's run is the claims, round by round.** Over coins `coin 0, coin 1, ..`, the run of `proverOf` from the claim
after round `k` ends at the claim after the last round. -/
theorem affRun_claims (N : Nat) (msg : Nat → F.E × F.E × F.E × F.E) (coin : Nat → F.E × F.E) (c0 : F.E) (n : Nat) :
    ∀ k, k ≤ n →
      affRun (proverOf N msg coin c0) N ((List.range k).map coin) (claimSeq N msg coin c0 k)
        (((List.range (n - k)).map fun i => coin (k + i))) = some (claimSeq N msg coin c0 n) := by
  intro k hk
  induction h : n - k generalizing k with
  | zero =>
    have : k = n := by omega
    subst this
    rfl
  | succ d ih =>
    rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero]
    unfold affRun
    have hl : ((List.range k).map coin).length = k := by rw [List.length_map, List.length_range]
    have hok := roundPolys_ok (decide (k < N)) (claimSeq N msg coin c0 k) (msg k)
    simp only [proverOf, hl, hok, ↓reduceIte]
    have e1 : (List.range k).map coin ++ [coin k] = (List.range (k + 1)).map coin := by
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    have e2 : List.map (fun i => coin (k + i)) (List.map Nat.succ (List.range d)) =
        (List.range d).map fun i => coin (k + 1 + i) := by
      rw [List.map_map]
      exact List.map_congr_left fun i _ => by simp only [Function.comp]; congr 1; omega
    rw [e1, e2]
    exact ih (k + 1) (by omega) (by omega)

#assert_std_axioms eval3 roundPolys_ok affRun_claims

/-! ## The claims are the steps' -/

theorem next_fold (c m0 m1 m2 m3 a b : F.E) :
    affNext true (roundPolys true c (m0, m1, m2, m3)).1 (roundPolys true c (m0, m1, m2, m3)).2 a b = foldNext c m0 m1 m2 m3 a b := by
  show (if true = true then _ else _) = _
  simp only [↓reduceIte]
  show UniPoly.eval (⟨[m0, c + m1, m1]⟩ : UniPoly F.E) a + b * UniPoly.eval (⟨[m2, m3]⟩ : UniPoly F.E) a = _
  rw [eval3, eval2]
  unfold foldNext
  grind

theorem next_last (c c0 c2 m2 m3 r b : F.E) :
    affNext false (roundPolys false c (c0, c2, m2, m3)).1 (roundPolys false c (c0, c2, m2, m3)).2 r b =
      Dsig.Crypto.HiddenAlgebra.quadNext c c0 c2 r := by
  show (if false = true then _ else _) = _
  simp only [Bool.false_eq_true, ↓reduceIte]
  show UniPoly.eval (⟨[c0, c + c2, c2]⟩ : UniPoly F.E) r = _
  rw [eval3]
  unfold Dsig.Crypto.HiddenAlgebra.quadNext
  grind

/-- The four messages of a fold round at absorbed word `p`. -/
def fourAt (S : Streams) (p : Nat) : F.E × F.E × F.E × F.E :=
  (extAt S 0 p, extAt S 0 (p + F.words), extAt S 0 (p + 2 * F.words), extAt S 0 (p + 3 * F.words))

/-- A stage's rounds: `f` fold rounds from round `k`, whose messages are from absorbed word `a` on and whose coins are drawn blocks
`b` on. -/
def StageAt (S : Streams) (msg : Nat → F.E × F.E × F.E × F.E) (coin : Nat → F.E × F.E) (k f a b : Nat) : Prop :=
  ∀ i, i < f → msg (k + i) = fourAt S (a + 4 * F.words * i) ∧
    coin (k + i) = (extAt S 1 (17 * (b + i)), extAt S 1 (17 * (b + i) + F.words))

theorem claimSeq_stage (S : Streams) (N : Nat) (msg : Nat → F.E × F.E × F.E × F.E) (coin : Nat → F.E × F.E) (c0 : F.E)
    (k f a b : Nat) (hN : k + f ≤ N) (h : StageAt S msg coin k f a b) :
    ∀ j, j ≤ f → claimSeq N msg coin c0 (k + j) = foldClaim S a b (claimSeq N msg coin c0 k) j
  | 0, _ => rfl
  | j + 1, hj => by
    obtain ⟨hm, hc⟩ := h j (by omega)
    rw [← Nat.add_assoc, claimSeq_succ, show decide (k + j < N) = true from decide_eq_true (by omega), hm, hc,
      claimSeq_stage S N msg coin c0 k f a b hN h j (by omega)]
    exact next_fold _ _ _ _ _ _ _

/-- **The fold rounds of the stages** are `stagesClaim`'s, where each stage's messages and coins are where the steps read them. -/
def StagesAt (S : Streams) (msg : Nat → F.E × F.E × F.E × F.E) (coin : Nat → F.E × F.E) (root : Nat) : List Nat → Nat → Nat → Nat → Prop
  | [], _, _, _ => True
  | [f], k, a, b => StageAt S msg coin k f a b
  | f :: g :: fs, k, a, b => StageAt S msg coin k f a b ∧ StagesAt S msg coin root (g :: fs) (k + f) (a + 4 * F.words * f + root) (b + f)

theorem claimSeq_stages (S : Streams) (N : Nat) (msg : Nat → F.E × F.E × F.E × F.E) (coin : Nat → F.E × F.E) (c0 : F.E) (root : Nat) :
    ∀ (fs : List Nat) (k a b : Nat), k + fs.sum ≤ N → StagesAt S msg coin root fs k a b →
      claimSeq N msg coin c0 (k + fs.sum) = stagesClaim S root fs a b (claimSeq N msg coin c0 k)
  | [], k, _, _, _, _ => by simp only [List.sum_nil, Nat.add_zero]; rfl
  | [f], k, a, b, hN, h => by
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hN ⊢
    exact claimSeq_stage S N msg coin c0 k f a b hN h f (Nat.le_refl f)
  | f :: g :: fs, k, a, b, hN, ⟨h1, h2⟩ => by
    have hs : (f :: g :: fs).sum = f + (g :: fs).sum := List.sum_cons
    rw [hs] at hN ⊢
    rw [← Nat.add_assoc, claimSeq_stages S N msg coin c0 root (g :: fs) (k + f) _ _ (by omega) h2,
      claimSeq_stage S N msg coin c0 k f a b (by omega) h1 f (Nat.le_refl f)]
    rfl

/-- **The last rounds** are `quadClaim`'s. -/
theorem claimSeq_last (S : Streams) (N : Nat) (msg : Nat → F.E × F.E × F.E × F.E) (coin : Nat → F.E × F.E) (c0 : F.E) (t b : Nat)
    (h : ∀ j, (msg (N + j)).1 = extAt S 0 (t + 2 * F.words * j) ∧ (msg (N + j)).2.1 = extAt S 0 (t + 2 * F.words * j + F.words) ∧
      (coin (N + j)).1 = extAt S 1 (17 * (b + j))) :
    ∀ j, claimSeq N msg coin c0 (N + j) = quadClaim S t b (claimSeq N msg coin c0 N) j
  | 0 => rfl
  | j + 1 => by
    obtain ⟨h1, h2, h3⟩ := h j
    rw [← Nat.add_assoc, claimSeq_succ, show decide (N + j < N) = false from decide_eq_false (by omega),
      claimSeq_last S N msg coin c0 t b h j,
      show msg (N + j) = ((msg (N + j)).1, (msg (N + j)).2.1, (msg (N + j)).2.2.1, (msg (N + j)).2.2.2) from rfl, next_last, h1, h2, h3]
    rfl

#assert_std_axioms next_fold next_last claimSeq_stage claimSeq_stages claimSeq_last

/-! ## The lanes' value is their multilinear extension -/

open Dsig.Category (mle)
open Dsig.Spine (bitsNat)

theorem mle_lin (c : F.E) : ∀ (zs : List F.E) (f g : List Bool → F.E),
    mle zs (fun bs => f bs + c * (g bs + f bs)) = mle zs f + c * (mle zs g + mle zs f)
  | [], _, _ => rfl
  | r :: rs, f, g => by
    show CommRingOps.add (mle rs fun bs => f (false :: bs) + c * (g (false :: bs) + f (false :: bs)))
        (CommRingOps.mul r (CommRingOps.sub (mle rs fun bs => f (true :: bs) + c * (g (true :: bs) + f (true :: bs)))
          (mle rs fun bs => f (false :: bs) + c * (g (false :: bs) + f (false :: bs))))) =
      CommRingOps.add (CommRingOps.add (mle rs fun bs => f (false :: bs)) (CommRingOps.mul r (CommRingOps.sub (mle rs fun bs => f (true :: bs))
          (mle rs fun bs => f (false :: bs)))))
        (CommRingOps.mul c (CommRingOps.add (CommRingOps.add (mle rs fun bs => g (false :: bs)) (CommRingOps.mul r (CommRingOps.sub
          (mle rs fun bs => g (true :: bs)) (mle rs fun bs => g (false :: bs)))))
          (CommRingOps.add (mle rs fun bs => f (false :: bs)) (CommRingOps.mul r (CommRingOps.sub (mle rs fun bs => f (true :: bs))
          (mle rs fun bs => f (false :: bs)))))))
    rw [mle_lin c rs (fun bs => f (false :: bs)) (fun bs => g (false :: bs)), mle_lin c rs (fun bs => f (true :: bs)) (fun bs => g (true :: bs))]
    generalize mle rs (fun bs => f (false :: bs)) = A
    generalize mle rs (fun bs => f (true :: bs)) = B
    generalize mle rs (fun bs => g (false :: bs)) = C
    generalize mle rs (fun bs => g (true :: bs)) = D
    show A + c * (C + A) + r * (B + c * (D + B) - (A + c * (C + A))) = A + r * (B - A) + c * (C + r * (D - C) + (A + r * (B - A)))
    grind

theorem halve_getD (z : F.E) : ∀ (xs : List F.E) (j : Nat), 2 * j + 1 < xs.length →
    (halve z xs).getD j 0 = xs.getD (2 * j) 0 + z * (xs.getD (2 * j + 1) 0 + xs.getD (2 * j) 0)
  | lo :: hi :: rest, 0, _ => by
    show lo + z * (lo + hi) = lo + z * (hi + lo)
    grind
  | lo :: hi :: rest, j + 1, h => by
    show (halve z rest).getD j 0 = rest.getD (2 * j) 0 + z * (rest.getD (2 * j + 1) 0 + rest.getD (2 * j) 0)
    exact halve_getD z rest j (by simp only [List.length_cons] at h; omega)
  | [], _, h => absurd h (by simp)
  | [_], _, h => absurd h (by simp)

theorem bitsNat_lt' : ∀ bs : List Bool, bitsNat bs < 2 ^ bs.length := Dsig.Spine.bitsNat_lt

/-- **The lanes' value is their multilinear extension**: halving by each coordinate in turn, the low bit first. -/
theorem lanesAt_mle : ∀ (zs xs : List F.E), xs.length = 2 ^ zs.length →
    (lanesAt zs xs).getD 0 0 = mle zs (fun bs => xs.getD (bitsNat bs) 0)
  | [], xs, h => by
    show xs.getD 0 0 = xs.getD 0 0
    rfl
  | z :: zs, xs, h => by
    have hh : (halve z xs).length = 2 ^ zs.length := by
      rw [halve_length, h, List.length_cons, Nat.pow_succ]; omega
    show (lanesAt zs (halve z xs)).getD 0 0 = _
    rw [lanesAt_mle zs (halve z xs) hh]
    show _ = CommRingOps.add (mle zs fun bs => xs.getD (bitsNat (false :: bs)) 0)
      (CommRingOps.mul z (CommRingOps.sub (mle zs fun bs => xs.getD (bitsNat (true :: bs)) 0) (mle zs fun bs => xs.getD (bitsNat (false :: bs)) 0)))
    have e : ∀ x y : F.E, CommRingOps.add x (CommRingOps.mul z (CommRingOps.sub y x)) = x + z * (y + x) := fun x y => by
      show x + z * (y - x) = x + z * (y + x)
      grind
    rw [e, ← mle_lin]
    apply Dsig.Spine.mle_congr_len
    intro bs hbs
    have hb := bitsNat_lt' bs
    rw [hbs] at hb
    rw [halve_getD z xs (bitsNat bs) (by rw [h, List.length_cons, Nat.pow_succ]; omega)]
    simp only [bitsNat, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [Nat.add_comm 1]

#assert_std_axioms mle_lin halve_getD lanesAt_mle

/-! ## The prover the streams hold -/

open PanZk.Zkvm.TransparentOpeningWhole (lowOf)
open PanZk.Zkvm.TransparentOpeningClaim (ringClaim laneAt)
open Dsig.Spine (binPcsVerifyAt BinPcsShape laneDot combinedProverLane withWord rlc)

/-- The absorbed word of fold round `i` of stages `fs` from word `a0`, the root of the next code, `root` words, between two stages. -/
def posOf (F : ChallengeField) (root : Nat) : List Nat → Nat → Nat → Nat
  | [], a0, i => a0 + 4 * F.words * i
  | [_], a0, i => a0 + 4 * F.words * i
  | f :: g :: fs, a0, i => if i < f then a0 + 4 * F.words * i else posOf F root (g :: fs) (a0 + 4 * F.words * f + root) (i - f)

/-- Where the last rounds' messages start, in an opening whose first absorbed word is `a`. -/
def tailOf (F : ChallengeField) (o : Form) (a : Nat) : Nat := lowOf F o a + F.words * 2 ^ o.final + F.words

/-- The messages of round `i`, as the steps read them. -/
def msgOf (S : Streams) (o : Form) (a i : Nat) : F.E × F.E × F.E × F.E :=
  if i < o.folds.sum then fourAt S (posOf F o.root o.folds (a + 64 * F.words) i)
  else (extAt S 0 (tailOf F o a + 2 * F.words * (i - o.folds.sum)), extAt S 0 (tailOf F o a + 2 * F.words * (i - o.folds.sum) + F.words), 0, 0)

/-- The coins of round `i`: the first two values of drawn block `b + 1 + i`, the second zero in a last round. -/
def coinOf (S : Streams) (o : Form) (b i : Nat) : F.E × F.E :=
  (extAt S 1 (17 * (b + 1 + i)), if i < o.folds.sum then extAt S 1 (17 * (b + 1 + i) + F.words) else 0)

/-- The coins of the whole run. -/
def coinsOf (S : Streams) (o : Form) (b : Nat) : List (F.E × F.E) := (List.range (o.folds.sum + o.final)).map (coinOf S o b)

/-- The last polynomial: its low coefficients and its high one. -/
def finalOfS (S : Streams) (o : Form) (a : Nat) : List F.E :=
  (List.range (2 ^ o.final)).map (fun u => extAt S 0 (lowOf F o a + F.words * u)) ++ [extAt S 0 (lowOf F o a + F.words * 2 ^ o.final)]

/-- The verifier's value of the last polynomial at the last rounds' coins: its low coefficients by monomials. -/
def finalEvalM (T : Nat) (fin r : List F.E) : F.E := (monoAt r (fin.take (2 ^ T))).getD 0 0

theorem stagesAt_of (S : Streams) (msg : Nat → F.E × F.E × F.E × F.E) (coin : Nat → F.E × F.E) (root : Nat) :
    ∀ (fs : List Nat) (k a0 b0 : Nat), (∀ i, i < fs.sum → msg (k + i) = fourAt S (posOf F root fs a0 i) ∧
      coin (k + i) = (extAt S 1 (17 * (b0 + i)), extAt S 1 (17 * (b0 + i) + F.words))) → StagesAt S msg coin root fs k a0 b0
  | [], _, _, _, _ => trivial
  | [f], k, a0, b0, h => fun i hi => h i (by simp only [List.sum_cons, List.sum_nil]; omega)
  | f :: g :: fs, k, a0, b0, h => by
    have hs : (f :: g :: fs).sum = f + (g :: fs).sum := List.sum_cons
    refine ⟨fun i hi => ?_, stagesAt_of S msg coin root (g :: fs) (k + f) _ (b0 + f) fun i hi => ?_⟩
    · have := h i (by rw [hs]; omega)
      simp only [posOf, hi, ↓reduceIte] at this
      exact this
    · have := h (f + i) (by rw [hs]; omega)
      simp only [posOf, show ¬ (f + i < f) by omega, ↓reduceIte, show f + i - f = i by omega] at this
      rw [← Nat.add_assoc, ← Nat.add_assoc] at this
      exact this

/-- **The verifier's run of the rounds on the streams' prover and coins is the steps' claim.** -/
theorem run_of_rounds (S : Streams) (o : Form) (a b : Nat) (x M : F.E)
    (h : quadClaim S (tailOf F o a) (b + 1 + o.folds.sum) (stagesClaim S o.root o.folds (a + 64 * F.words) (b + 1) x) o.final = M) :
    affRun (proverOf o.folds.sum (msgOf S o a) (coinOf S o b) x) o.folds.sum [] x (coinsOf S o b) = some M := by
  have r := affRun_claims o.folds.sum (msgOf S o a) (coinOf S o b) x (o.folds.sum + o.final) 0 (Nat.zero_le _)
  simp only [List.range_zero, List.map_nil, Nat.sub_zero, Nat.zero_add] at r
  rw [show claimSeq o.folds.sum (msgOf S o a) (coinOf S o b) x 0 = x from rfl] at r
  unfold coinsOf
  rw [r, claimSeq_last S o.folds.sum (msgOf S o a) (coinOf S o b) x (tailOf F o a) (b + 1 + o.folds.sum) (fun j => by
      simp only [msgOf, coinOf, show ¬ (o.folds.sum + j < o.folds.sum) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      exact ⟨trivial, trivial, by rw [← Nat.add_assoc]⟩) o.final]
  have hst := claimSeq_stages S o.folds.sum (msgOf S o a) (coinOf S o b) x o.root o.folds 0 (a + 64 * F.words) (b + 1) (by omega)
    (stagesAt_of S _ _ o.root o.folds 0 _ (b + 1) fun i hi => by
      simp only [Nat.zero_add, msgOf, coinOf, hi, ↓reduceIte]
      exact ⟨trivial, trivial⟩)
  rw [Nat.zero_add] at hst
  rw [hst, ← h]
  rfl

#assert_std_axioms stagesAt_of run_of_rounds

/-! ## The verifier of an opening, on the streams -/

theorem combinedProverLane_one (L : Nat → Nat → F.E) (η : F.E) : combinedProverLane 1 L η = L 0 := funext fun u => by
  show CommRingOps.add (L 0 u) (CommRingOps.mul η CommRingOps.zero) = L 0 u
  show L 0 u + η * 0 = L 0 u
  grind

theorem drop_coins (S : Streams) (o : Form) (b : Nat) :
    ((coinsOf (F := F) S o b).map Prod.fst).drop o.folds.sum = (List.range o.final).map (roundCh S (b + 1 + o.folds.sum)) := by
  unfold coinsOf
  rw [List.range_add, List.map_append, List.map_append, List.drop_left' (by simp), List.map_map, List.map_map]
  exact List.map_congr_left fun j _ => by
    show extAt S 1 (17 * (b + 1 + (o.folds.sum + j))) = extAt S 1 (17 * (b + 1 + o.folds.sum + j))
    rw [← Nat.add_assoc]

theorem length_finalOfS (S : Streams) (o : Form) (a : Nat) : (finalOfS (F := F) S o a).length = 2 ^ o.final + 1 := by
  simp [finalOfS]

theorem take_finalOfS (S : Streams) (o : Form) (a : Nat) :
    (finalOfS (F := F) S o a).take (2 ^ o.final) = (List.range (2 ^ o.final)).map (fun u => extAt S 0 (lowOf F o a + F.words * u)) := by
  unfold finalOfS
  rw [List.take_left' (by simp)]

/-- **The steps' rounds are the verifier's checks of an opening, but the queries.** Where `Rounds` holds of the streams with the start
the lanes' claim and the weight the verifier's `wEval` at the coins, the binary verifier `binPcsVerifyAt` of the one claim `(z, v)`, on
the lanes, the prover and the last polynomial the streams hold and their coins, is its query check alone. -/
theorem verifyAt_of_rounds (S : Streams) (o : Form) (a b : Nat) (z : List F.E) (v η α : F.E) (p : BinPcsShape)
    (hN : p.totalFolds = o.folds.sum) (hT : p.finalVars = o.final) (hz : 6 ≤ z.length)
    (wEval : F.E → F.E → List F.E → F.E) (bfa : F.E → F.E → List (F.E × F.E) → List F.E → List Nat → Bool) (qIdx : List Nat)
    (hR : Rounds S o a b z v (ringClaim (laneAt S a) α) (wEval η α ((coinsOf S o b).map Prod.fst))) :
    binPcsVerifyAt F p [(z, v)] none (fun _ u => laneAt S a u)
        (fun _ α' => proverOf o.folds.sum (msgOf S o a) (coinOf S o b) (ringClaim (laneAt S a) α'))
        (fun _ _ _ => finalOfS S o a) (finalEvalM o.final) wEval bfa η α (coinsOf S o b) qIdx =
      bfa η α ((coinsOf S o b).take p.totalFolds) (finalOfS S o a) qIdx := by
  obtain ⟨h1, h2⟩ := hR
  -- the lanes' value
  have hl : (z.take 6).length = 6 := by rw [List.length_take]; omega
  have cols : laneDot (z.take 6) (laneAt (F := F) S a) = v := by
    rw [← h1, lanesAt_mle _ _ (by rw [List.length_map, List.length_range, hl])]
    unfold laneDot
    apply Dsig.Spine.mle_congr_len
    intro bs hbs
    have hb := bitsNat_lt' bs
    rw [hbs, hl] at hb
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb, Option.map_some, Option.getD_some]
    rfl
  -- the claim the rounds start from
  have sig : withWord 1 η (Dsig.Crypto.RingSwitchSubfield.sigma F.bits
      (fun k => Dsig.Crypto.RingSwitchSubfield.ofLimb0 (Dsig.Spine.packedRow (combinedProverLane 1 (fun _ u => laneAt (F := F) S a u) η) k)) α)
      none = ringClaim (laneAt S a) α := by
    rw [combinedProverLane_one]
    rfl
  -- the run
  have run := run_of_rounds S o a b (ringClaim (laneAt S a) α) _ h2
  have fe : finalEvalM (F := F) o.final (finalOfS S o a) (((coinsOf S o b).map Prod.fst).drop o.folds.sum) =
      (monoAt (F := F) ((List.range o.final).map (roundCh S (b + 1 + o.folds.sum)))
        ((List.range (2 ^ o.final)).map fun u => extAt S 0 (lowOf F o a + F.words * u))).getD 0 0 := by
    unfold finalEvalM
    rw [take_finalOfS, drop_coins]
  simp only [lowOf] at fe
  have hring : affRun (proverOf o.folds.sum (msgOf S o a) (coinOf S o b) (ringClaim (laneAt S a) α)) p.totalFolds []
      (ringClaim (laneAt S a) α) (coinsOf S o b) =
      some (CommRingOps.mul (finalEvalM o.final (finalOfS S o a) (((coinsOf S o b).map Prod.fst).drop p.totalFolds))
        (wEval η α ((coinsOf S o b).map Prod.fst))) := by
    rw [hN, fe]
    exact run
  unfold binPcsVerifyAt
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Option.map_none, sig, hring, cols, List.range_one, List.all_cons,
    List.all_nil, Bool.and_true, List.getD_cons_zero, hT, length_finalOfS, decide_true, Bool.true_and]

#assert_std_axioms combinedProverLane_one drop_coins verifyAt_of_rounds

end PanZk.Zkvm.TransparentOpeningVerifier
