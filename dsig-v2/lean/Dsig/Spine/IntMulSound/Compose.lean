/-
# `Dsig.Spine.IntMulSound.Compose` — the multiplier's receiver as one counted reduction

`Plan.chain` is the receiver of `dsig_slab::intmul::IntMulCo` (protocol v3) for a `Plan` (row
groups over one instance), the committed words `seg`, the committed mask bits `mbit`, the public
mask basis and the generator `gen`: the steps of `Dsig.Spine.IntMulSound.Steps`,
`Dsig.Spine.IntMulSound.Tree` and `Dsig.Spine.IntMulSound.Bits` on the tables of
`Dsig.Spine.IntMulSound.Instance`, in protocol order:

1. the root (`rootRed`): `r0`, the sent `y0_g` of every group;
2. the first batched tree GKR from `r0` over `[var_0, lin_0, var_1, lin_1, …]` (`tree0`);
3. and 4. the columns `ŝ`, `γ`, `Q`, the Frobenius sum-check over the columns of every group
   (`colRed`), ending in the sent `Âbar_k` and `B_k`;
5. the second batched tree GKR from `r2` over the base trees of every product (`tree1`), its
   roots the sent `Âbar_k` (`toTree1`);
6. and 7. the bit batching of the `2 K + 2 G + 1` claims (`batch`: the base and linear trees'
   leaf claims, the `B_k`, the mask claims `A_g` and `C`), the split and the two gathers
   (`bitRed`);

and a last receiver step that hands the two evaluation claims to the polynomial commitment: the
segment's extension at `(θ, ρ_w)` and the mask segment's at `(θ, ρ_m)` (`Plan.finalOut`).

Every sum-check round is received as the wire sends it: a cubic round (the tree layers, the
Frobenius step) as `[c0, c2, c3]`, a quadratic one (the bit batching, the gathers) as `[c0, c2]`,
with `c1 = claim - c0 - c0 - c2 (- c3)` and the next claim the round polynomial at the challenge
in Horner's form (`scRedC`; `dsig_slab::intmul::cubic_step`, `Dsig.Verifier.IntMulC.cubicNext`
and `quadNext`).

* `Plan.chain_degSum` (the error budget): the flips sum to
  `Dsig.Spine.IntMulExponent.errorNumerator n m mm kb G K D0 D1`.
* `Plan.chain_run_public`: the receiver reads no committed data. Two committed segments and
  masks give receivers with the same challenges and the same run (`Red.SameRun`); the committed
  tables enter only the claims.

Its soundness, `Plan.chain_sound` and the counted `Plan.chain_count`, `chain_count_generator`,
is `Dsig.Spine.IntMulSound.Sound`.

The receiver's last step also checks the lengths of the points it built (true of every run on
`N` challenges). The link from `Plan.chain` to `verify_in` in
`crates/dsig-slab/src/intmul.rs` is by reading only.
-/
import Dsig.Spine.IntMulSound.Instance
import Dsig.Spine.IntMulOrder
import Dsig.Piop.TwistEndToEndChar2

namespace Dsig.Spine.IntMulSound

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.BinField (sqIter npow)
open Dsig.Spine.IntMulExponent (HasOrder errorNumerator)
open Dsig.Compiler.SlabSum (order)

/-- What the column phase ends in: `((x3, γ), Q)`, `r2`, the sent `Âbar_k` and `B_k`. -/
abbrev ColC (R : Type) := Ctx4 R × List R × List R
/-- The claims after the second batched tree GKR: its state (the base trees' leaf claims) and
the column phase's. -/
abbrev LeafC (R : Type) := BT R × ColC R
/-- After the gathers. -/
abbrev BitC (R : Type) := ((((LeafC R × R) × List R) × R) × List R × R) × List R × R
/-- The two evaluation claims: segment value, mask value, segment point, mask point. -/
abbrev Final (R : Type) := R × R × List R × List R

section Access

variable {R : Type}

/-- The first batched GKR's state (its leaf claims), the columns' context, `γ`, `Q`, `r2` and the
Frobenius step's sent values, read from the bit batching's context. -/
def lcX3 (y : LeafC R) : Ctx3 R := y.2.1.1.1
def lcBt0 (y : LeafC R) : BT R := y.2.1.1.1.1
def lcGam (y : LeafC R) : List R := y.2.1.1.2
def lcQ (y : LeafC R) : R := y.2.1.2
def lcR2 (y : LeafC R) : List R := y.2.2.1
def lcSent (y : LeafC R) : List R := y.2.2.2

end Access

namespace Plan

section Chain

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
variable (P : Plan) (seg : Nat → BitVec 64) (gen : R) (basis : Nat → R) (mbit : Nat → Bool)

/-- Column `c`'s row point: the `r1` of its group. -/
def colRow (x : Ctx3 R) (c : Nat) : List R := r1Of P.n x (P.colOf c).1

/-- `W_c(r2) = eq(γ, c) eq(r1_(g(c))^(2^j_c), r2)`. -/
def wB (y : LeafC R) (c : Nat) : R :=
  mul (eqTab (lcGam y) c) (eqPoints ((P.colRow (lcX3 y) c).map fun r => sqIter r (P.jcol c)) (lcR2 y))

/-- Step 6's coefficient of bit `s` of `b_k` of group `g`: `W_(c)(r2)` of its column
`c = cOff g + col_k + s`. -/
def coefB (y : LeafC R) (g k s : Nat) : R :=
  if s < (P.grp g).lb k then P.wB y (P.cOff g + blockOff (P.grp g).lb k + s) else zero

/-- What the linear trees' leaf claims and the first batch's point length carry through the
column phase. -/
def carry0 (x : BT R) : Bool :=
  decide (x.1.length = P.n + P.D0) && (List.range P.G).all fun g =>
    treeIn (((P.grp g).lin seg gen).leaf P.n) (P.n + (P.grp g).kc) 0 (x.2.2 (2 * g + 1))

/-- The column phase of every group. -/
def colPhase : Red R (BT R) (ColC R) :=
  colRed (P.cols seg gen) (maskQ basis mbit) P.n P.kb P.kbg (P.carry0 seg gen)

/-- The sent `B_k` are `bSum`. -/
def bOK (co : ColC R) : Bool :=
  (List.range P.K).all fun k =>
    decide (co.2.2.getD (P.K + k) zero
      = bSum (P.cols seg gen) (colPt (P.cols seg gen) P.n co.1.1.1) co.1.1.2 co.2.1 k)

/-- What the second batched GKR carries of the column phase. -/
def inCO (co : ColC R) : Bool :=
  (ok4 (P.cols seg gen) (maskQ basis mbit) P.n P.kb P.kbg (P.carry0 seg gen) co.1
    && decide (co.2.1.length = P.n)) && P.bOK seg gen co

/-- The second batched GKR's start: the point `r2` and the sent `Âbar_k` as the base trees'
root claims. -/
def toTree1 (co : ColC R) (_ : List R) : Option (BT R × ColC R) :=
  some ((co.2.1, fun k => co.2.2.getD k zero, fun k => (co.2.1, co.2.2.getD k zero)), co)

/-- The claim of run `r` of group `g`: `a_k` in claim `kOff g + k`, `b_k` in claim
`K + G + kOff g + k`, `c_j` in claim `K + g`. -/
def segGrp (g r : Nat) : Nat :=
  if r < 2 * (P.grp g).K then
    (if r % 2 = 0 then P.kOff g + r / 2 else P.K + P.G + P.kOff g + r / 2)
  else P.K + g

/-- The coefficient of bit `s` of run `r` of group `g`. -/
def segCoef (y : LeafC R) (g r s : Nat) : R :=
  if r < 2 * (P.grp g).K then
    (if r % 2 = 0 then
      (P.grp g).coefA gen ((y.1.2.2 (P.kOff g + r / 2)).1.drop P.n) (r / 2) s
     else P.coefB y g (r / 2) s)
  else (P.grp g).coefC gen (((lcBt0 y).2.2 (2 * g + 1)).1.drop P.n) (r - 2 * (P.grp g).K) s

/-- The row point of run `r` of group `g`: `a_k` at the point `r3` of its base tree's leaf
claim, `b_k` at `r2`, `c_j` at the point `r4_g` of the group's linear tree's leaf claim. -/
def segPts (y : LeafC R) (g r : Nat) : List R :=
  if r < 2 * (P.grp g).K then
    (if r % 2 = 0 then (y.1.2.2 (P.kOff g + r / 2)).1.take P.n else lcR2 y)
  else ((lcBt0 y).2.2 (2 * g + 1)).1.take P.n

/-- The segment's runs: global run `ρ` is run `r` of group `g` for `(g, r) = runOf ρ`. -/
def segRuns : Runs (LeafC R) R where
  grp ρ := P.segGrp (P.runOf ρ).1 (P.runOf ρ).2
  coef y ρ s := P.segCoef gen y (P.runOf ρ).1 (P.runOf ρ).2 s
  pts y ρ := P.segPts y (P.runOf ρ).1 (P.runOf ρ).2

/-- The mask's runs: run `2 c` is column `c`'s part of the mask claim `A_g` of its group
(coefficient `eq(ρ_g, i) basis_t` on bit `t`, `(g, i) = colOf c`), run `2 c + 1` its part of `C`
(`eq(γ, c) basis_t^(2^j_c)`); no rows, no row point. -/
def maskRuns : Runs (LeafC R) R where
  grp ρ := if ρ % 2 = 0 then 2 * P.K + P.G + (P.colOf (ρ / 2)).1 else 2 * P.K + 2 * P.G
  coef y ρ s :=
    if s < 320 then
      (if ρ % 2 = 0 then mul (eqTab (rhoOf P.n (lcX3 y) (P.colOf (ρ / 2)).1) (P.colOf (ρ / 2)).2) (basis s)
       else mul (eqTab (lcGam y) (ρ / 2)) (sqIter (basis s) (P.jcol (ρ / 2))))
    else zero
  pts _ _ := []

/-- Mask claim `A_g`'s value `s_g + 1 + Σ_i eq(ρ_g, i) (ŝ_(cOff g + i) + 1)`. -/
def valA (y : LeafC R) (g : Nat) : R :=
  add (add (vClaim (lcX3 y) g).2 one)
    (sumTo (fun i => mul (eqTab (rhoOf P.n (lcX3 y) g) i) (add (sHatAt (lcX3 y) (P.cOff g + i)) one))
      (P.LBg g))

/-- Step 6's claims, numbered (`NG = 2 K + 2 G + 1`): `k`: `L_A,k = s_a,k + 1`; `K + g`:
`L_C,g = s_c,g + 1`; `K + G + k`: the sent `B_k`; `2 K + G + g`: `A_g`; `2 K + 2 G`: `Q`. -/
def batch : Batch (LeafC R) R where
  NG := 2 * P.K + 2 * P.G + 1
  vals y t :=
    if t < P.K then add (y.1.2.2 t).2 one
    else if t < P.K + P.G then add ((lcBt0 y).2.2 (2 * (t - P.K) + 1)).2 one
    else if t < 2 * P.K + P.G then (lcSent y).getD (P.K + (t - P.K - P.G)) zero
    else if t < 2 * P.K + 2 * P.G then P.valA y (t - 2 * P.K - P.G)
    else lcQ y

/-- The lengths the bit batching carries: the two batches' points, `γ` and `r2`. -/
def okY (y : LeafC R) : Bool :=
  (decide (y.1.1.length = P.n + P.D1)
    && (List.range P.K).all (fun k => decide ((y.1.2.2 k).1.length = P.n + P.d1 k)))
  && (decide ((lcBt0 y).1.length = P.n + P.D0)
    && (List.range P.G).all (fun g =>
      decide (((lcBt0 y).2.2 (2 * g)).1.length = P.n + (P.grp g).kb)
        && decide (((lcBt0 y).2.2 (2 * g + 1)).1.length = P.n + (P.grp g).kc)))
  && (decide ((lcGam y).length = P.kb) && decide ((lcR2 y).length = P.n))

/-- The bit batching and the two gathers. -/
def bitPhase : Red R (LeafC R) (BitC R) :=
  bitRed (P.words seg) (P.maskWords mbit) (P.segRuns gen) (P.maskRuns basis) P.batch P.okY

/-- The lengths the last step checks. -/
def lensH (o : BitC R) : Bool :=
  okP (P.words seg) (P.maskWords mbit) (P.segRuns gen) (P.maskRuns basis) P.okY o.1.1.1.1.1
    && decide (o.1.1.1.2.length = 6) && decide (o.1.2.1.length = P.m) && decide (o.2.1.length = P.mm)

/-- The receiver's last step: check the lengths and hand over the two evaluation claims. -/
def finalCheck (o : BitC R) (_ : List R) : Option (Final R) :=
  if P.lensH seg gen basis mbit o = true
  then some (o.1.2.2, o.2.2, o.1.1.1.2 ++ o.1.2.1, o.1.1.1.2 ++ o.2.1) else none

/-- **The two evaluation claims**: the segment value is the committed segment's extension at
`(θ, ρ_w)` and the mask value is the committed mask's extension at `(θ, ρ_m)`. -/
def finalOut (b : Final R) : Bool :=
  decide (b.1 = mle (P.words seg).segTab b.2.2.1)
    && decide (b.2.1 = mle (P.maskWords mbit).segTab b.2.2.2)

/-- **The receiver.** Steps 1 to 7 of protocol v3 and the hand-over of the evaluation claims. -/
def chain : Red R Unit (Final R) :=
  ((((((rootRed (P.tree0 seg gen) P.G).comp
    (batchTreeRed (P.tree0 seg gen) 10 11 0 P.D0)).comp
    (P.colPhase seg gen basis mbit)).comp
    (Red.step 0 toTree1 (colOut (P.cols seg gen) (maskQ basis mbit) P.n P.kb P.kbg
      (P.carry0 seg gen)))).comp
    ((batchTreeRed (P.tree1 seg gen) 12 13 0 P.D1).frame (P.inCO seg gen basis mbit))).comp
    (P.bitPhase seg gen basis mbit)).comp
    (Red.step 0 (P.finalCheck seg gen basis mbit)
      (bitOut (P.words seg) (P.maskWords mbit) (P.segRuns gen) (P.maskRuns basis) P.okY))

end Chain

section Budget

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
variable (P : Plan) (seg : Nat → BitVec 64) (gen : R) (basis : Nat → R) (mbit : Nat → Bool)

/-- **The error budget.** The round-by-round bounds of the receiver's steps sum to
`errorNumerator n m mm kb G K D0 D1`. -/
theorem chain_degSum :
    degSum (P.chain seg gen basis mbit).deg 0 (P.chain seg gen basis mbit).N
      = errorNumerator P.n P.m P.mm P.kb P.G P.K P.D0 P.D1 := by
  have hI : ∀ {A B : Type} (f : A → List R → Option B) (inA : A → Bool),
      degSum (Red.step (R := R) 0 f inA).deg 0 (Red.step (R := R) 0 f inA).N = 0 := fun _ _ => rfl
  simp only [chain, colPhase, bitPhase, Red.comp_degSum, Red.frame_degSum, rootRed_degSum,
    batchTreeRed_degSum, colRed_degSum, bitRed_degSum, batchNum_eq, hI]
  show _ + (2 * P.K + 2 * P.G + 1 - 1 + 2 * 6 + 2 * P.m + 2 * P.mm) + 0 = _
  unfold errorNumerator
  simp only [tree0, tree1, Nat.add_zero]
  omega

end Budget

end Plan

section SameRun

variable {R : Type}

/-- Two reductions with the same number of challenges and the same receiver: on every strategy,
input claim and challenges they run the same checks and leave the same claim. -/
def Red.SameRun {A B : Type} (ρ ρ' : Red R A B) : Prop := ρ.N = ρ'.N ∧ ρ.run = ρ'.run

theorem Red.SameRun.comp {A B C : Type} {ρ₁ ρ₁' : Red R A B} {ρ₂ ρ₂' : Red R B C}
    (h₁ : ρ₁.SameRun ρ₁') (h₂ : ρ₂.SameRun ρ₂') : (ρ₁.comp ρ₂).SameRun (ρ₁'.comp ρ₂') := by
  obtain ⟨hN₁, hr₁⟩ := h₁
  obtain ⟨hN₂, hr₂⟩ := h₂
  refine ⟨by simp only [Red.comp_N, hN₁, hN₂], ?_⟩
  unfold Red.comp
  dsimp only
  rw [hN₁, hr₁, hr₂]

theorem Red.SameRun.frame {A B C : Type} {ρ ρ' : Red R A B} (h : ρ.SameRun ρ') (inC inC' : C → Bool) :
    (ρ.frame inC).SameRun (ρ'.frame inC') := by
  obtain ⟨hN, hr⟩ := h
  refine ⟨hN, ?_⟩
  unfold Red.frame
  dsimp only
  rw [hr]

theorem step_sameRun {A B : Type} (k : Nat) (f : A → List R → Option B) (inA inA' : A → Bool) :
    (Red.step k f inA).SameRun (Red.step k f inA') := ⟨rfl, rfl⟩

variable [LawfulIntegralDomain R] [DecidableEq R]

theorem scRedC_sameRun {X : Type} (k N D : Nat) (ts ts' : X → List (Term R))
    (ok ok' : X → Bool) : (scRedC k N D ts ok).SameRun (scRedC k N D ts' ok') := ⟨rfl, rfl⟩

theorem powRed_sameRun {X : Type} (M : Nat) (cs cs' : X → List R) (ok ok' : X → Bool) :
    (powRed M cs ok).SameRun (powRed M cs' ok') := ⟨rfl, rfl⟩

theorem zeroRed_sameRun {X : Type} (n : Nat) (tab tab' : X → Nat → R) (ok ok' : X → Bool) :
    (zeroRed n tab ok).SameRun (zeroRed n tab' ok') := ⟨rfl, rfl⟩

theorem vlineRed_sameRun {X : Type} (T : Nat) (act : X → Nat → Bool) (ok ok' : X → Bool)
    (f f' : X → Nat → R → R) : (vlineRed T act ok f).SameRun (vlineRed T act ok' f') := ⟨rfl, rfl⟩

/-- Two batches with the same number of trees, row variables and depths run the same receiver. -/
theorem layer_sameRun (F F' : Trees R) (hn : F.n = F'.n) (hT : F.T = F'.T) (hd : F.d = F'.d)
    (tagR tagC l : Nat) : (F.layer tagR tagC l).SameRun (F'.layer tagR tagC l) := by
  obtain ⟨n, T, L, d⟩ := F
  obtain ⟨n', T', L', d'⟩ := F'
  simp only at hn hT hd
  subst hn hT hd
  have ht : Trees.target (R := R) ⟨n, T, L, d⟩ = Trees.target ⟨n, T, L', d⟩ := rfl
  have hc : Trees.check (R := R) ⟨n, T, L, d⟩ = Trees.check ⟨n, T, L', d⟩ := rfl
  have hx : Trees.next (R := R) ⟨n, T, L, d⟩ = Trees.next ⟨n, T, L', d⟩ := rfl
  unfold Trees.layer
  rw [ht, hc, hx]
  exact ((((powRed_sameRun _ _ _ _ _).comp (step_sameRun _ _ _ _)).comp
    (scRedC_sameRun _ _ _ _ _ _ _)).comp (step_sameRun _ _ _ _)).comp
    ((vlineRed_sameRun _ _ _ _ _ _).comp (step_sameRun _ _ _ _))

theorem batchTreeRed_sameRun (F F' : Trees R) (hn : F.n = F'.n) (hT : F.T = F'.T) (hd : F.d = F'.d)
    (tagR tagC : Nat) : ∀ k l, (batchTreeRed F tagR tagC l k).SameRun (batchTreeRed F' tagR tagC l k)
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, l => Red.SameRun.comp (layer_sameRun F F' hn hT hd tagR tagC l)
      (batchTreeRed_sameRun F F' hn hT hd tagR tagC k (l + 1))

theorem rootRed_sameRun (F F' : Trees R) (hn : F.n = F'.n) (G : Nat) :
    (rootRed F G).SameRun (rootRed F' G) := by
  unfold rootRed
  rw [hn]
  exact ⟨rfl, rfl⟩

theorem colRed_sameRun (C C' : Cols R) (hK : C.K = C'.K) (hG : C.G = C'.G) (hlen : C.len = C'.len)
    (hjc : C.jc = C'.jc) (q q' : Nat → R) (n kb : Nat) (kbg : Nat → Nat) (carry carry' : BT R → Bool) :
    (colRed C q n kb kbg carry).SameRun (colRed C' q' n kb kbg carry') := by
  obtain ⟨K, G, len, kc, jc, bits, base, abar⟩ := C
  obtain ⟨K', G', len', kc', jc', bits', base', abar'⟩ := C'
  simp only at hK hG hlen hjc
  subst hK hG hlen hjc
  have h4 : twistStep (R := R) ⟨K, G, len, kc, jc, bits, base, abar⟩
      = twistStep ⟨K, G, len, kc', jc, bits', base', abar'⟩ := rfl
  have h5 : frobFinal (R := R) ⟨K, G, len, kc, jc, bits, base, abar⟩ n
      = frobFinal ⟨K, G, len, kc', jc, bits', base', abar'⟩ n := rfl
  unfold colRed
  rw [h4, h5]
  exact ((((step_sameRun _ _ _ _).comp (zeroRed_sameRun _ _ _ _ _)).comp (step_sameRun _ _ _ _)).comp
    (scRedC_sameRun _ _ _ _ _ _ _)).comp (step_sameRun _ _ _ _)

theorem bitRed_sameRun {X : Type} (G G' H H' : Words) (hn : G.n = G'.n) (hm : G.m = G'.m)
    (hc : G.count = G'.count) (hM : G.M = G'.M) (hW : G.W = G'.W) (hrd : G.rd = G'.rd)
    (hn' : H.n = H'.n) (hm' : H.m = H'.m) (hc' : H.count = H'.count) (hM' : H.M = H'.M)
    (hW' : H.W = H'.W) (hrd' : H.rd = H'.rd)
    (A Bm : Runs X R) (B : Batch X R) (ok ok' : X → Bool) :
    (bitRed G H A Bm B ok).SameRun (bitRed G' H' A Bm B ok') := by
  obtain ⟨n, m, M, count, W, rd, wbit⟩ := G
  obtain ⟨n', m', M', count', W', rd', wbit'⟩ := G'
  obtain ⟨hn₀, hm₀, hM₀, hc₀, hW₀, hrd₀, hw₀⟩ := H
  obtain ⟨hn₁, hm₁, hM₁, hc₁, hW₁, hrd₁, hw₁⟩ := H'
  simp only at hn hm hc hM hW hrd hn' hm' hc' hM' hW' hrd'
  subst hn hm hc hM hW hrd hn' hm' hc' hM' hW' hrd'
  have hs : segFinal (R := R) ⟨n, m, M, count, W, rd, wbit⟩ A
      = segFinal ⟨n, m, M, count, W, rd, wbit'⟩ A := rfl
  have hk : maskFinal (R := R) ⟨hn₀, hm₀, hM₀, hc₀, hW₀, hrd₀, hw₀⟩ Bm
      = maskFinal ⟨hn₀, hm₀, hM₀, hc₀, hW₀, hrd₀, hw₁⟩ Bm := rfl
  unfold bitRed
  rw [hs, hk]
  exact (((((((powRed_sameRun _ _ _ _ _).comp (step_sameRun _ _ _ _)).comp
    (scRedC_sameRun _ _ _ _ _ _ _)).comp (step_sameRun _ _ _ _)).comp
    ((scRedC_sameRun _ _ _ _ _ _ _).comp (step_sameRun _ _ _ _))).comp (step_sameRun _ _ _ _)).comp
    ((scRedC_sameRun _ _ _ _ _ _ _).comp (step_sameRun _ _ _ _)))

/-- **The receiver reads no committed data.** Two committed segments and masks give receivers
with the same challenges and the same run: the committed tables enter `Plan.chain` only through
the claims its soundness is about. -/
theorem Plan.chain_run_public (P : Plan) (seg seg' : Nat → BitVec 64) (gen : R) (basis : Nat → R)
    (mbit mbit' : Nat → Bool) :
    (P.chain seg gen basis mbit).SameRun (P.chain seg' gen basis mbit') := by
  have sA := rootRed_sameRun (P.tree0 seg gen) (P.tree0 seg' gen) rfl P.G
  have sB := batchTreeRed_sameRun (P.tree0 seg gen) (P.tree0 seg' gen) rfl rfl rfl 10 11 P.D0 0
  have sC := colRed_sameRun (P.cols seg gen) (P.cols seg' gen) rfl rfl rfl rfl (Plan.maskQ basis mbit)
    (Plan.maskQ basis mbit') P.n P.kb P.kbg (P.carry0 seg gen) (P.carry0 seg' gen)
  have sE := (batchTreeRed_sameRun (P.tree1 seg gen) (P.tree1 seg' gen) rfl rfl rfl 12 13 P.D1 0).frame
    (P.inCO seg gen basis mbit) (P.inCO seg' gen basis mbit')
  have sG := bitRed_sameRun (P.words seg) (P.words seg') (P.maskWords mbit) (P.maskWords mbit')
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (P.segRuns gen) (P.maskRuns basis) P.batch
    P.okY P.okY
  have hF : P.finalCheck seg gen basis mbit = P.finalCheck seg' gen basis mbit' := rfl
  unfold Plan.chain Plan.colPhase Plan.bitPhase
  rw [hF]
  exact (((((sA.comp sB).comp sC).comp (step_sameRun _ _ _ _)).comp sE).comp sG).comp
    (step_sameRun _ _ _ _)

end SameRun

end Dsig.Spine.IntMulSound
