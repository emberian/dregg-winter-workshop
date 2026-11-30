import Dsig.Crypto.ZkBitPcs
import Dsig.Crypto.PadsInterpolation

/-!
# `Dsig.Crypto.ZkSpine`

The simulator of a whole zero-knowledge spine proof (`crates/dsig-spine/src/zk.rs`), and the
ring switch's packing identity that the bit-table opening's simulator assumed. The spine's
simulator uses the BaseFold and masked-sumcheck simulators directly; in place of the per-lane
flip of `zk_bitpcs_simulator` it flips all random bits jointly, because table-blinded claims read
the same blinding half as the lanes.

## The packing identity

`zk_bitpcs.rs` packs table bit `(y, u)` (word `y`, lane `u`) into word `y` as
`Σ_u [b_{y,u}] β_u`, sends the lanes `s_u = Σ_y [b_{y,u}] e_y`, and asks the zero-knowledge
BaseFold to open the linear query with weights `φ(e_y)`, `φ(x) = Σ_k coord_k(x) α^k`, against the
value `σ = Σ_k α^k Σ_u coord_k(s_u) β_u` (`ring_query_at`). `ring_switch_identity`: for additive
coordinate maps, `Σ_y φ(e_y) · word_y = σ(s)` for every table. `zk_bitpcs_simulator_packed` is
`Dsig.Crypto.ZkBitPcs.zk_bitpcs_simulator` with its hypothesis `hring` discharged by it, for the
table `data ‖ blinding` and `e_y = (1 + z_b) e'_y` on the data half, `z_b e'_y` on the blinding
half.

## The spine

A spine proof reveals, for one table with data bits `d` and random bits `R` (the blinding rows
of segments and the blinding half; `isRand` says which positions):

* the claim values the coprocessors return (`claimVal`, each a linear form in the table bits),
* the 64 lanes of the opening at the batching point,
* the transcript of every masked sumcheck (the coprocessors' and the batching one), each
  `ZkSumcheckChar2.transcript` of its honest round polynomials under its mask,
* the zero-knowledge BaseFold view of the table's opening (`ZkBaseFold.view` of the packed table),
* the zero-knowledge BaseFold view of the mask bank's opening,
* the leaf salts both openings reveal (uniform and independent of the witness; `Ψ` keeps them).

Sumcheck rounds are in coefficient form here; the Rust sends evaluations at `deg + 1` nodes,
which determine them.

`spine_simulator`: for two data tables `d, d'` that both satisfy the relation, the map
`Ψ(R, G, c_T, c_M) = (R ⊕ fl, G + δ, φ_T c_T, φ_M c_M)` sends the view of `d` to the view of
`d'`, and has the inverse `spineCoinsInv` on both sides. Each step uses one part's theorem:

1. one flip `fl` of the random bits makes every revealed claim and every lane equal (`JointSpans`);
2. with the claims and lanes equal, every sumcheck's claim and final value are equal, and
   `char2_masked_sumcheck_simulator_bijection` gives the mask shift `δ_j` of sumcheck `j`;
3. with the lanes equal, `ring_switch_identity` makes the table's linear query equal, and
   `basefold_simulator_bijection` gives `φ_T`;
4. the shifted masks reveal the same mask values, so the bank's linear query is equal, and
   `basefold_simulator_bijection` gives `φ_M` (the mask bank's message is shifted by step 2).

Steps 2–4 are where the parts' theorems enter: they prove the view equality. That `Ψ` is a
bijection (`spineCoinsInv_spineCoins`, `spineCoins_spineCoinsInv`) is elementary (XOR twice, a
characteristic-2 shift twice, `phi` and `phiInv`); it would hold for a wrong shift too. Under
uniform random bits, masks and coins the two views are identically distributed.

## Hypotheses that remain

* `JointSpans`: the random bits' linear forms (claims and lanes together) reach every target.
  `zk.rs`'s run-time checks are meant to give it: each segment-blinded claim has rank 320 on
  its own region (`segment_blinding_holds`), weighs no other claim's region and nothing of the
  blinding half (`check_regions`), and the lanes and table-blinded claims have full joint rank
  on the blinding half (`table_blinding_holds`), so the random bits can be solved region by
  region and then on the blinding half. Before `check_regions` had its support and top-coordinate
  rules the checks did not imply `JointSpans` (a segment claim could read the lanes' bits). The
  implication from the checks to `JointSpans` is argued in `zk.rs`, not mechanised.
* `RightInverse` for both BaseFold shapes: [Dia25, Lemma 4.4].
* `hcons`: each coprocessor's honest round polynomials are consistent with a claim and a final
  value that are functions of the revealed claims and lanes (the coprocessor's completeness).
  The view has no other slot: every value a coprocessor's proof carries besides its sumcheck
  transcripts must be one of the claims (a linear form in the table bits). The in-tree
  zero-knowledge coprocessors send only claim values (the gate circuit's `finals`, the wiring's
  value, the XOR-AND circuit's `finals` and `value`); one that sent anything else would be
  outside this theorem.
* `hbankQ`: the mask bank's opening query reads only the mask values the transcripts reveal (the
  bank layout of `zk_masks.rs`).
* Every claim point, claim weight `Wc`, the random positions `isRand` and the sumcheck shapes
  are public functions of the verifier's coins (they are fields of `Pub`). In `zk.rs` every
  claim point is a lift of sumcheck challenges; a coprocessor whose claim point depended on the
  witness would be outside this theorem.
* `hd`, `hd'`: the relation does not read random positions (blinding rows carry no equation);
  a relation that did would make these hypotheses false.
* Unit challenges (`hrho`, `hpinv`): fail with probability at most `n / |F|` per sumcheck
  (`ZkSumcheckChar2.zero_challenge_count`).
* The model of `Dsig.Crypto.ZkBaseFold`: interactive, ideal commitments (roots and authentication
  paths are not in the view), verifier coins fixed. Hiding of the salted Merkle layer and zero
  knowledge after Fiat–Shamir are not modelled.

`views_differ_when_a_claim_and_a_lane_share_their_only_random_bit`: without `JointSpans` the
parts' flips do not compose. When a claim and a lane read the same single random bit, two data
tables that the lane cannot tell apart but the claim can have different views under every choice
of random bits.

[Dia25] Diamond. Zero-knowledge polynomial commitment in binary fields. ePrint 2025/1015.
-/

namespace Dsig.Crypto.ZkSpine

set_option autoImplicit false

open Lean.Grind
open Dsig.Crypto.ZkSumcheckChar2 (psum psum_add psum_mul_left psum_congr Transcript transcript
  Consistent maskSum ev addMask delta pre char2_masked_sumcheck_simulator_bijection)
open Dsig.Crypto.ZkBaseFold (Shape Coins query phi phiInv RightInverse
  basefold_simulator_bijection phi_left_inverse phi_right_inverse)

section Sums

variable {F : Type} [CommRing F]

theorem psum_zero (n : Nat) : psum n (fun _ => (0 : F)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [psum, ih]; grind

theorem psum_mul_right (n : Nat) (c : F) (f : Nat → F) :
    psum n (fun k => f k * c) = psum n f * c := by
  induction n with
  | zero => simp only [psum]; grind
  | succ n ih => simp only [psum, ih]; grind

theorem psum_swap (n m : Nat) (f : Nat → Nat → F) :
    psum n (fun i => psum m (fun j => f i j)) = psum m (fun j => psum n (fun i => f i j)) := by
  induction n with
  | zero => simp only [psum]; exact (psum_zero m).symm
  | succ n ih => simp only [psum]; rw [ih, psum_add]

theorem psum_mul_psum (n m : Nat) (f g : Nat → F) :
    psum n f * psum m g = psum n (fun i => psum m (fun j => f i * g j)) := by
  rw [← psum_mul_right]
  exact psum_congr _ _ _ fun i _ => (psum_mul_left m (f i) g).symm

theorem psum_append (a b : Nat) (f : Nat → F) :
    psum (a + b) f = psum a f + psum b (fun i => f (a + i)) := by
  induction b with
  | zero => simp only [Nat.add_zero, psum]; grind
  | succ b ih => rw [← Nat.add_assoc]; simp only [psum, ih]; grind

/-- `Σ_{y < n} [b_y] w_y`: a linear form in a bit vector. -/
def lin (n : Nat) (w : Nat → F) (b : Nat → Bool) : F := psum n (fun y => if b y then w y else 0)

/-- In characteristic 2 a linear form turns `XOR` of bit vectors into `+`. -/
theorem lin_xor (h2 : (2 : F) = 0) (n : Nat) (w : Nat → F) (b c : Nat → Bool) :
    lin n w (fun y => xor (b y) (c y)) = lin n w b + lin n w c := by
  unfold lin
  rw [← psum_add]
  refine psum_congr _ _ _ fun y _ => ?_
  rcases hb : b y <;> rcases hc : c y <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · grind
  · grind
  · grind
  · have : w y + w y = 2 * w y := by grind
    rw [this, h2]; grind

end Sums

/-! ## The ring switch's packing identity -/

section Packing

variable {F : Type} [CommRing F]

/-- Word `y` of the packed table: `Σ_{u < U} [b_{y,u}] β_u`. -/
def word (U : Nat) (β : Nat → F) (tb : Nat → Nat → Bool) (y : Nat) : F := lin U β (tb y)

/-- Lane `u`: `Σ_{y < Yw} [b_{y,u}] e_y`. -/
def laneOf (Yw : Nat) (e : Nat → F) (tb : Nat → Nat → Bool) (u : Nat) : F :=
  lin Yw e (fun y => tb y u)

/-- `φ(x) = Σ_{k < K} coord_k(x) α^k` (`PhiLut::apply`). -/
def phiMap (coord : Nat → F → F) (α : F) (K : Nat) (x : F) : F :=
  psum K (fun k => coord k x * α ^ k)

/-- `σ = Σ_{k < K} α^k Σ_{u < U} coord_k(s_u) β_u` (the value `ring_query_at` computes). -/
def sigmaOf (coord : Nat → F → F) (α : F) (K U : Nat) (β : Nat → F) (s : Nat → F) : F :=
  psum K (fun k => α ^ k * psum U (fun u => coord k (s u) * β u))

variable (coord : Nat → F → F) (hadd : ∀ k a b, coord k (a + b) = coord k a + coord k b)
include hadd

theorem coord_zero (k : Nat) : coord k 0 = 0 := by
  have h := hadd k 0 0
  have e : (0 : F) + 0 = 0 := by grind
  rw [e] at h
  grind

theorem coord_psum (k n : Nat) (f : Nat → F) : coord k (psum n f) = psum n (fun i => coord k (f i)) := by
  induction n with
  | zero => simp only [psum]; exact coord_zero coord hadd k
  | succ n ih => simp only [psum]; rw [hadd, ih]

theorem coord_lin (k n : Nat) (w : Nat → F) (b : Nat → Bool) :
    coord k (lin n w b) = lin n (fun y => coord k (w y)) b := by
  unfold lin
  rw [coord_psum coord hadd]
  refine psum_congr _ _ _ fun y _ => ?_
  by_cases hb : b y
  · simp only [hb, ↓reduceIte]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact coord_zero coord hadd k

/-- **The packing identity of ring switching.** The linear query with weights `φ(e_y)` on the
packed words equals `σ` of the lanes, for every table. -/
theorem ring_switch_identity (α : F) (K U Yw : Nat) (β e : Nat → F) (tb : Nat → Nat → Bool) :
    psum Yw (fun y => phiMap coord α K (e y) * word U β tb y) =
      sigmaOf coord α K U β (laneOf Yw e tb) := by
  -- Both sides are `Σ_y Σ_k Σ_u [b_{y,u}] coord_k(e_y) α^k β_u`.
  let X : Nat → Nat → Nat → F := fun y k u => if tb y u then coord k (e y) * α ^ k * β u else 0
  have hl : psum Yw (fun y => phiMap coord α K (e y) * word U β tb y) =
      psum Yw (fun y => psum K (fun k => psum U (fun u => X y k u))) := by
    refine psum_congr _ _ _ fun y _ => ?_
    unfold phiMap word lin
    rw [psum_mul_psum]
    refine psum_congr _ _ _ fun k _ => psum_congr _ _ _ fun u _ => ?_
    by_cases h : tb y u
    · simp only [X, h, ↓reduceIte]
    · simp only [X, h, Bool.false_eq_true, ↓reduceIte]; grind
  have hr : sigmaOf coord α K U β (laneOf Yw e tb) =
      psum K (fun k => psum U (fun u => psum Yw (fun y => X y k u))) := by
    unfold sigmaOf
    refine psum_congr _ _ _ fun k _ => ?_
    rw [← psum_mul_left]
    refine psum_congr _ _ _ fun u _ => ?_
    unfold laneOf
    rw [coord_lin coord hadd]
    unfold lin
    rw [← psum_mul_right, ← psum_mul_left]
    refine psum_congr _ _ _ fun y _ => ?_
    by_cases h : tb y u
    · simp only [X, h, ↓reduceIte]; grind
    · simp only [X, h, Bool.false_eq_true, ↓reduceIte]; grind
  rw [hl, hr]
  have hs : ∀ k, psum U (fun u => psum Yw (fun y => X y k u)) =
      psum Yw (fun y => psum U (fun u => X y k u)) := fun k => psum_swap U Yw (fun u y => X y k u)
  rw [psum_congr K _ _ fun k _ => hs k]
  exact psum_swap Yw K (fun y k => psum U (fun u => X y k u))

end Packing

/-! ## The packing identity in the bit-table opening's simulator -/

section BitPcs

open Dsig.Crypto.ZkBitPcs (Blind lane beta Spans zk_bitpcs_simulator)

variable {F : Type} [CommRing F]

/-- The table `data ‖ blinding`: words `y < Y` hold the data bits `d y u`, words `Y + y` hold the
blinding bits `B u y`. -/
def dataBlind (Y : Nat) (d : Nat → Nat → Bool) (B : Nat → Nat → Bool) : Nat → Nat → Bool :=
  fun y u => if y < Y then d y u else B u (y - Y)

/-- The lane weights at a point whose last coordinate is `z_b`: `(1 + z_b) e'_y` on the data half,
`z_b e'_y` on the blinding half. -/
def halfWeights (bl : Blind F) (y : Nat) : F :=
  if y < bl.Y then (1 + bl.zb) * bl.e y else bl.zb * bl.e (y - bl.Y)

/-- The data half's contribution to lane `u`. -/
def dataLane (bl : Blind F) (d : Nat → Nat → Bool) (u : Nat) : F := lin bl.Y bl.e (fun y => d y u)

theorem laneOf_dataBlind (bl : Blind F) (d B : Nat → Nat → Bool) (u : Nat) :
    laneOf (bl.Y + bl.Y) (halfWeights bl) (dataBlind bl.Y d B) u = lane bl (dataLane bl d u) (B u) := by
  unfold laneOf lane dataLane beta lin
  rw [psum_append, ← psum_mul_left, ← psum_mul_left]
  congr 1
  · refine psum_congr _ _ _ fun y hy => ?_
    simp only [dataBlind, halfWeights, hy, ↓reduceIte]
    by_cases h : d y u
    · simp only [h, ↓reduceIte]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; grind
  · refine psum_congr _ _ _ fun y _ => ?_
    have h1 : ¬ bl.Y + y < bl.Y := by omega
    have h2 : bl.Y + y - bl.Y = y := by omega
    simp only [dataBlind, halfWeights, h1, h2, ↓reduceIte]
    by_cases h : B u y
    · simp only [h, ↓reduceIte]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; grind

/-- **The bit-table opening's simulator, with the ring switch's identity proved.** The hypothesis
`hring` of `zk_bitpcs_simulator` holds for the packed table `data ‖ blinding` when the BaseFold
query's weights are `φ(e_y)` of the lane weights (what `ring_query_at` sends); what remains are
`Spans` (checked at run time), Lemma 4.4 (`hA`) and the model. -/
theorem zk_bitpcs_simulator_packed (bl : Blind F) (S : Shape F)
    (coord : Nat → F → F) (hadd : ∀ k a b, coord k (a + b) = coord k a + coord k b)
    (α : F) (K U : Nat) (β : Nat → F)
    (hm : S.m = bl.Y + bl.Y) (hT : ∀ y, S.T y = phiMap coord α K (halfWeights bl y))
    (h2 : (2 : F) = 0) (zbInv : F) (hz : zbInv * bl.zb = 1) (hspan : Spans bl)
    (Ainv : (Nat → F) → Nat → F) (hA : RightInverse S Ainv)
    (x x' : Nat → Nat → Bool) (αB : F) (B : Nat → Nat → Bool) (c : Coins F) :
    let fl := Dsig.Crypto.ZkBitPcs.flip bl zbInv hspan (dataLane bl x) (dataLane bl x')
    let B' := Dsig.Crypto.ZkBitPcs.xorWith B fl
    let pack := fun (x : Nat → Nat → Bool) (B : Nat → Nat → Bool) => word U β (dataBlind bl.Y x B)
    let c' := phi S Ainv αB (pack x B) (pack x' B') c
    Dsig.Crypto.ZkBitPcs.view bl S (dataLane bl) pack αB x B c =
        Dsig.Crypto.ZkBitPcs.view bl S (dataLane bl) pack αB x' B' c' ∧
      Dsig.Crypto.ZkBitPcs.xorWith B' fl = B ∧ phiInv S Ainv αB (pack x B) (pack x' B') c' = c := by
  intro fl B' pack c'
  have hring : ∀ x B, query S (pack x B) =
      sigmaOf coord α K U β (fun u => lane bl (dataLane bl x u) (B u)) := by
    intro x B
    unfold query
    rw [hm, psum_congr _ _ _ fun y _ => by rw [hT y]]
    rw [ring_switch_identity coord hadd α K U (bl.Y + bl.Y) β (halfWeights bl) (dataBlind bl.Y x B)]
    congr 1
    funext u
    exact laneOf_dataBlind bl x B u
  exact zk_bitpcs_simulator bl S (dataLane bl) pack (sigmaOf coord α K U β) hring h2 zbInv hz hspan
    Ainv hA x x' αB B c

end BitPcs

/-! ## The spine -/

section Spine

variable {F : Type} [CommRing F]

/-- The public data of one spine proof, with every verifier coin fixed. -/
structure Pub (F : Type) where
  /-- Packed words of the table, lanes per word (64), and `GF(2)`-coordinates of `F` (320). -/
  Yw : Nat
  U : Nat
  K : Nat
  /-- The lane weights `e_y` at the opening point, the packing basis, the coordinate maps and the
  ring-switch challenge. -/
  e : Nat → F
  β : Nat → F
  coord : Nat → F → F
  αr : F
  /-- `nc` revealed claims; claim `i` has weight `Wc i y u` on table bit `(y, u)`. -/
  nc : Nat
  Wc : Nat → Nat → Nat → F
  /-- The random (blinding) positions of the table. -/
  isRand : Nat → Nat → Bool
  /-- `J` masked sumchecks; sumcheck `j` has `n j` rounds of degrees `deg j`, challenges `r j`
  and mask coefficient `rho j`. -/
  J : Nat
  n : Nat → Nat
  deg : Nat → Nat → Nat
  r : Nat → Nat → F
  rho : Nat → F
  /-- The table opening's and the mask bank opening's BaseFold shapes and challenges. -/
  ST : Shape F
  αT : F
  SM : Shape F
  αM : F

variable (P : Pub F)

/-- The table: data bits where `isRand` is false, random bits where it is true. -/
def merge (d R : Nat → Nat → Bool) : Nat → Nat → Bool :=
  fun y u => if P.isRand y u then R y u else d y u

/-- Claim `i`'s value on table `tb`. -/
def claimVal (tb : Nat → Nat → Bool) (i : Nat) : F := psum P.Yw (fun y => lin P.U (P.Wc i y) (tb y))

/-- The revealed claims (`0` past the last). -/
def claimVec (tb : Nat → Nat → Bool) (i : Nat) : F := if i < P.nc then claimVal P tb i else 0

/-- The revealed lanes (`0` past the last). -/
def laneVec (tb : Nat → Nat → Bool) (u : Nat) : F := if u < P.U then laneOf P.Yw P.e tb u else 0

/-- One flip of random positions reaches every target value of the claims and lanes together. -/
def JointSpans : Prop :=
  ∀ tc tl : Nat → F, ∃ c : Nat → Nat → Bool, (∀ y u, c y u = true → P.isRand y u = true) ∧
    (∀ i, i < P.nc → claimVal P c i = tc i) ∧ (∀ u, u < P.U → laneOf P.Yw P.e c u = tl u)

/-- The prover's randomness: random table bits, the masks (`G j k c`: coefficient `c` of round
`k` of sumcheck `j`), the two BaseFold openings' pads and masks, and the leaf salts of the two
openings' committed codewords (`zk_pcs` opens the salts of the queried stage-0 fibers). -/
structure SCoins (F : Type) where
  R : Nat → Nat → Bool
  G : Nat → Nat → Nat → F
  cT : Coins F
  cM : Coins F
  saltsT : Nat → F
  saltsM : Nat → F

/-- What the verifier sees. -/
structure SView (F : Type) (J : Nat) (n : Nat → Nat) where
  claims : Nat → F
  lanes : Nat → F
  sumchecks : (j : Fin J) → Transcript F (n j.val)
  table : ZkBaseFold.View F
  bank : ZkBaseFold.View F
  /-- The opened leaf salts (all of them; the queried ones are a projection). -/
  saltsT : Nat → F
  saltsM : Nat → F

/-- The view of data `d` under coins `c`. `Wsc j tb` are sumcheck `j`'s honest round polynomials
on table `tb`; `bankMsg G` is the mask bank's message. -/
def view (Wsc : Nat → (Nat → Nat → Bool) → Nat → Nat → F)
    (bankMsg : (Nat → Nat → Nat → F) → Nat → F) (d : Nat → Nat → Bool) (c : SCoins F) :
    SView F P.J P.n :=
  let tb := merge P d c.R
  { claims := claimVec P tb
    lanes := laneVec P tb
    sumchecks := fun j => transcript (P.n j.val) (P.deg j.val) (P.r j.val) (P.rho j.val) (Wsc j.val tb) (c.G j.val)
    table := ZkBaseFold.view P.ST P.αT (word P.U P.β tb) c.cT.p c.cT.a c.cT.b
    bank := ZkBaseFold.view P.SM P.αM (bankMsg c.G) c.cM.p c.cM.a c.cM.b
    saltsT := c.saltsT
    saltsM := c.saltsM }

/-- The flip: random bits whose claims and lanes are the difference of the two data tables'. -/
noncomputable def flipOf (hspan : JointSpans P) (d d' : Nat → Nat → Bool) : Nat → Nat → Bool :=
  Classical.choose (hspan
    (fun i => claimVal P (merge P d fun _ _ => false) i - claimVal P (merge P d' fun _ _ => false) i)
    (fun u => laneOf P.Yw P.e (merge P d fun _ _ => false) u - laneOf P.Yw P.e (merge P d' fun _ _ => false) u))

theorem flipOf_spec (hspan : JointSpans P) (d d' : Nat → Nat → Bool) :
    (∀ y u, flipOf P hspan d d' y u = true → P.isRand y u = true) ∧
    (∀ i, i < P.nc → claimVal P (flipOf P hspan d d') i =
      claimVal P (merge P d fun _ _ => false) i - claimVal P (merge P d' fun _ _ => false) i) ∧
    (∀ u, u < P.U → laneOf P.Yw P.e (flipOf P hspan d d') u =
      laneOf P.Yw P.e (merge P d fun _ _ => false) u - laneOf P.Yw P.e (merge P d' fun _ _ => false) u) :=
  Classical.choose_spec (hspan _ _)

/-- `XOR` of two bit tables. -/
def xorT (a b : Nat → Nat → Bool) : Nat → Nat → Bool := fun y u => xor (a y u) (b y u)

theorem xorT_xorT (a b : Nat → Nat → Bool) : xorT (xorT a b) b = a := by
  funext y u; simp [xorT]

omit [CommRing F] in
/-- The table splits as its data part `XOR` its random part. -/
theorem merge_split (d R : Nat → Nat → Bool) :
    merge P d R = xorT (merge P d fun _ _ => false) (merge P (fun _ _ => false) R) := by
  funext y u; unfold merge xorT; by_cases h : P.isRand y u <;> simp [h]

omit [CommRing F] in
theorem merge_xor_supported (R c : Nat → Nat → Bool) (hc : ∀ y u, c y u = true → P.isRand y u = true) :
    merge P (fun _ _ => false) (xorT R c) = xorT (merge P (fun _ _ => false) R) c := by
  funext y u; unfold merge xorT
  by_cases h : P.isRand y u
  · simp [h]
  · have : c y u = false := by
      cases hcu : c y u
      · rfl
      · exact absurd (hc y u hcu) (by simp [h])
    simp [h, this]

theorem claimVal_xor (h2 : (2 : F) = 0) (a b : Nat → Nat → Bool) (i : Nat) :
    claimVal P (xorT a b) i = claimVal P a i + claimVal P b i := by
  unfold claimVal
  rw [← psum_add]
  exact psum_congr _ _ _ fun y _ => lin_xor h2 _ _ _ _

theorem laneOf_xor (h2 : (2 : F) = 0) (e : Nat → F) (Yw : Nat) (a b : Nat → Nat → Bool) (u : Nat) :
    laneOf Yw e (xorT a b) u = laneOf Yw e a u + laneOf Yw e b u :=
  lin_xor h2 Yw e (fun y => a y u) (fun y => b y u)

/-- After the flip, the second table reveals the first table's claims and lanes. -/
theorem revealed_eq (h2 : (2 : F) = 0) (hspan : JointSpans P) (d d' R : Nat → Nat → Bool) :
    claimVec P (merge P d' (xorT R (flipOf P hspan d d'))) = claimVec P (merge P d R) ∧
    laneVec P (merge P d' (xorT R (flipOf P hspan d d'))) = laneVec P (merge P d R) := by
  obtain ⟨hsup, hcl, hln⟩ := flipOf_spec P hspan d d'
  have hsplit := merge_split P d' (xorT R (flipOf P hspan d d'))
  rw [merge_xor_supported P R _ hsup] at hsplit
  refine ⟨funext fun i => ?_, funext fun u => ?_⟩
  · unfold claimVec
    by_cases hi : i < P.nc
    · simp only [hi, ↓reduceIte]
      rw [hsplit, claimVal_xor P h2, claimVal_xor P h2, hcl i hi, merge_split P d R, claimVal_xor P h2]
      grind
    · simp only [hi, ↓reduceIte]
  · unfold laneVec
    by_cases hu : u < P.U
    · simp only [hu, ↓reduceIte]
      rw [hsplit, laneOf_xor h2, laneOf_xor h2, hln u hu, merge_split P d R, laneOf_xor h2]
      grind
    · simp only [hu, ↓reduceIte]

theorem addMask_twice (h2 : (2 : F) = 0) (G D : Nat → Nat → F) : addMask (addMask G D) D = G := by
  funext k c; unfold addMask
  have : D k c + D k c = 2 * D k c := by grind
  rw [Lean.Grind.Semiring.add_assoc, this, h2]; grind

variable (Wsc : Nat → (Nat → Nat → Bool) → Nat → Nat → F)
  (bankMsg : (Nat → Nat → Nat → F) → Nat → F)
  (rhoInv : Nat → F) (pinv : Nat → Nat → F)
  (AinvT AinvM : (Nat → F) → Nat → F)

/-- The mask shift of every sumcheck for tables `tb ↦ tb'`. -/
def shiftMasks (tb tb' : Nat → Nat → Bool) (G : Nat → Nat → Nat → F) : Nat → Nat → Nat → F :=
  fun j => if j < P.J then
    addMask (G j) (delta (P.n j) (P.deg j) (P.r j) (rhoInv j) (pinv j) (Wsc j tb) (Wsc j tb'))
  else G j

/-- **The simulator's coin map** `Ψ`, for data `d ↦ d'`. -/
noncomputable def spineCoins (hspan : JointSpans P) (d d' : Nat → Nat → Bool) (c : SCoins F) : SCoins F :=
  let R' := xorT c.R (flipOf P hspan d d')
  let tb := merge P d c.R
  let tb' := merge P d' R'
  let G' := shiftMasks P Wsc rhoInv pinv tb tb' c.G
  { R := R'
    G := G'
    cT := phi P.ST AinvT P.αT (word P.U P.β tb) (word P.U P.β tb') c.cT
    cM := phi P.SM AinvM P.αM (bankMsg c.G) (bankMsg G') c.cM
    saltsT := c.saltsT
    saltsM := c.saltsM }

/-- Its inverse. -/
noncomputable def spineCoinsInv (hspan : JointSpans P) (d d' : Nat → Nat → Bool) (c' : SCoins F) : SCoins F :=
  let R := xorT c'.R (flipOf P hspan d d')
  let tb := merge P d R
  let tb' := merge P d' c'.R
  let G := shiftMasks P Wsc rhoInv pinv tb tb' c'.G
  { R := R
    G := G
    cT := phiInv P.ST AinvT P.αT (word P.U P.β tb) (word P.U P.β tb') c'.cT
    cM := phiInv P.SM AinvM P.αM (bankMsg G) (bankMsg c'.G) c'.cM
    saltsT := c'.saltsT
    saltsM := c'.saltsM }

theorem shiftMasks_twice (h2 : (2 : F) = 0) (tb tb' : Nat → Nat → Bool) (G : Nat → Nat → Nat → F) :
    shiftMasks P Wsc rhoInv pinv tb tb' (shiftMasks P Wsc rhoInv pinv tb tb' G) = G := by
  funext j; unfold shiftMasks
  by_cases hj : j < P.J
  · simp only [hj, ↓reduceIte]; exact addMask_twice h2 _ _
  · simp only [hj, ↓reduceIte]

theorem spineCoinsInv_spineCoins (h2 : (2 : F) = 0) (hspan : JointSpans P) (d d' : Nat → Nat → Bool)
    (c : SCoins F) :
    spineCoinsInv P Wsc bankMsg rhoInv pinv AinvT AinvM hspan d d'
      (spineCoins P Wsc bankMsg rhoInv pinv AinvT AinvM hspan d d' c) = c := by
  cases c with
  | mk R G cT cM sT sM =>
    simp only [spineCoins, spineCoinsInv, xorT_xorT, shiftMasks_twice P Wsc rhoInv pinv h2,
      phi_left_inverse]

theorem spineCoins_spineCoinsInv (h2 : (2 : F) = 0) (hspan : JointSpans P) (d d' : Nat → Nat → Bool)
    (c : SCoins F) :
    spineCoins P Wsc bankMsg rhoInv pinv AinvT AinvM hspan d d'
      (spineCoinsInv P Wsc bankMsg rhoInv pinv AinvT AinvM hspan d d' c) = c := by
  cases c with
  | mk R G cT cM sT sM =>
    simp only [spineCoins, spineCoinsInv, xorT_xorT, shiftMasks_twice P Wsc rhoInv pinv h2,
      phi_right_inverse]

/-- **The spine's simulator.** Two data tables `d, d'` that satisfy the relation `Rel` (for any
random bits) have equal views under coins related by `spineCoins`, which is a bijection of the
coins with inverse `spineCoinsInv`. Running the honest spine prover on any fixed satisfying
`d'` with uniform coins is therefore a perfect simulator of the view of `d`. -/
theorem spine_simulator (h2 : (2 : F) = 0)
    (hadd : ∀ k a b, P.coord k (a + b) = P.coord k a + P.coord k b)
    (hm : P.ST.m = P.Yw) (hT : ∀ y, P.ST.T y = phiMap P.coord P.αr P.K (P.e y))
    (hAT : RightInverse P.ST AinvT) (hAM : RightInverse P.SM AinvM)
    (hspan : JointSpans P)
    (hrho : ∀ j, j < P.J → P.rho j * rhoInv j = 1)
    (hpinv : ∀ j, j < P.J → ∀ k, k < P.n j → pre (P.r j) k * pinv j k = 1)
    (hdeg : ∀ j k, 1 ≤ P.deg j k)
    (Rel : (Nat → Nat → Bool) → Prop) (cl fin : Nat → (Nat → F) → (Nat → F) → F)
    (hcons : ∀ j, j < P.J → ∀ tb, Rel tb →
      Consistent (P.n j) (P.deg j) (P.r j) (Wsc j tb)
        (cl j (claimVec P tb) (laneVec P tb)) (fin j (claimVec P tb) (laneVec P tb)))
    (hbankQ : ∀ G G' : Nat → Nat → Nat → F,
      (∀ j, j < P.J → maskSum (P.n j) (P.deg j) (G j) = maskSum (P.n j) (P.deg j) (G' j) ∧
        ∀ k, k < P.n j → ev (P.deg j k) (G j k) (P.r j k) = ev (P.deg j k) (G' j k) (P.r j k)) →
      query P.SM (bankMsg G) = query P.SM (bankMsg G'))
    (d d' : Nat → Nat → Bool) (hd : ∀ R, Rel (merge P d R)) (hd' : ∀ R, Rel (merge P d' R))
    (c : SCoins F) :
    view P Wsc bankMsg d c =
        view P Wsc bankMsg d' (spineCoins P Wsc bankMsg rhoInv pinv AinvT AinvM hspan d d' c) ∧
      spineCoinsInv P Wsc bankMsg rhoInv pinv AinvT AinvM hspan d d'
        (spineCoins P Wsc bankMsg rhoInv pinv AinvT AinvM hspan d d' c) = c ∧
      ∀ c' : SCoins F, spineCoins P Wsc bankMsg rhoInv pinv AinvT AinvM hspan d d'
        (spineCoinsInv P Wsc bankMsg rhoInv pinv AinvT AinvM hspan d d' c') = c' := by
  refine ⟨?_, spineCoinsInv_spineCoins P Wsc bankMsg rhoInv pinv AinvT AinvM h2 hspan d d' c,
    spineCoins_spineCoinsInv P Wsc bankMsg rhoInv pinv AinvT AinvM h2 hspan d d'⟩
  obtain ⟨hC, hL⟩ := revealed_eq P h2 hspan d d' c.R
  have hRel := hd c.R
  have hRel' := hd' (xorT c.R (flipOf P hspan d d'))
  simp only [view, spineCoins]
  generalize xorT c.R (flipOf P hspan d d') = R' at hC hL hRel' ⊢
  generalize merge P d c.R = tb at hC hL hRel ⊢
  generalize merge P d' R' = tb' at hC hL hRel' ⊢
  -- Step 2: each sumcheck's transcript.
  have hsc : ∀ j, (hj : j < P.J) → transcript (P.n j) (P.deg j) (P.r j) (P.rho j) (Wsc j tb) (c.G j) =
      transcript (P.n j) (P.deg j) (P.r j) (P.rho j) (Wsc j tb')
        (shiftMasks P Wsc rhoInv pinv tb tb' c.G j) := by
    intro j hj
    have hW := hcons j hj tb hRel
    have hW' := hcons j hj tb' hRel'
    rw [hC, hL] at hW'
    have := (char2_masked_sumcheck_simulator_bijection h2 (hrho j hj) (hdeg j) (hpinv j hj) hW hW').1 (c.G j)
    simp only [shiftMasks, hj, ↓reduceIte]
    exact this
  -- Step 3: the table opening.
  have hqT : query P.ST (word P.U P.β tb) = query P.ST (word P.U P.β tb') := by
    have hq : ∀ t, query P.ST (word P.U P.β t) = sigmaOf P.coord P.αr P.K P.U P.β (laneOf P.Yw P.e t) := by
      intro t
      unfold query
      rw [hm, psum_congr _ _ _ fun y _ => by rw [hT y]]
      exact ring_switch_identity P.coord hadd P.αr P.K P.U P.Yw P.β P.e t
    rw [hq, hq]
    unfold sigmaOf
    refine psum_congr _ _ _ fun k _ => congrArg _ (psum_congr _ _ _ fun u hu => ?_)
    have := congrFun hL u
    simp only [laneVec, hu, ↓reduceIte] at this
    rw [this]
  -- Step 4: the bank opening.
  have hqM : query P.SM (bankMsg c.G) = query P.SM (bankMsg (shiftMasks P Wsc rhoInv pinv tb tb' c.G)) := by
    refine hbankQ _ _ fun j hj => ?_
    have h := hsc j hj
    simp only [transcript, Transcript.mk.injEq] at h
    obtain ⟨hs, -, he⟩ := h
    exact ⟨hs, fun k hk => congrFun he ⟨k, hk⟩⟩
  -- Assemble.
  congr 1
  · exact hC.symm
  · exact hL.symm
  · funext j; exact hsc j.val j.isLt
  · exact basefold_simulator_bijection P.ST AinvT hAT _ _ hqT P.αT c.cT
  · exact basefold_simulator_bijection P.SM AinvM hAM _ _ hqM P.αM c.cM

end Spine

/-! ## The spine's simulator with Lemma 4.4 discharged -/

section Triangular

open Dsig.Crypto.PadsInterpolation (basis pads_right_inverse)

variable {F : Type} [Field F] (P : Pub F)

/-- `spine_simulator` with the right inverses of both openings' pads maps obtained from
`Dsig.Crypto.PadsInterpolation.pads_right_inverse` instead of assumed: each shape's high basis
values factor as `w_i h_j(x_i)` through a degree-triangular basis at distinct points with nonzero
weights. -/
theorem spine_simulator_of_triangular_pads (h2 : (2 : F) = 0)
    (Wsc : Nat → (Nat → Nat → Bool) → Nat → Nat → F)
    (bankMsg : (Nat → Nat → Nat → F) → Nat → F) (rhoInv : Nat → F) (pinv : Nat → Nat → F)
    (CT CM : Nat → Nat → F) (xT wT xM wM : Nat → F)
    (hHT : ∀ j i, j < P.ST.κ → i < P.ST.q → P.ST.H j i = wT i * basis CT j (xT i))
    (hHM : ∀ j i, j < P.SM.κ → i < P.SM.q → P.SM.H j i = wM i * basis CM j (xM i))
    (hleadT : ∀ j, CT j j ≠ 0) (hleadM : ∀ j, CM j j ≠ 0)
    (hwT : ∀ i, i < P.ST.q → wT i ≠ 0) (hwM : ∀ i, i < P.SM.q → wM i ≠ 0)
    (hdistT : ∀ i j, i < P.ST.q → j < P.ST.q → i ≠ j → xT i ≠ xT j)
    (hdistM : ∀ i j, i < P.SM.q → j < P.SM.q → i ≠ j → xM i ≠ xM j)
    (hqT : P.ST.q ≤ P.ST.κ) (hqM : P.SM.q ≤ P.SM.κ)
    (hadd : ∀ k a b, P.coord k (a + b) = P.coord k a + P.coord k b)
    (hm : P.ST.m = P.Yw) (hT : ∀ y, P.ST.T y = phiMap P.coord P.αr P.K (P.e y))
    (hspan : JointSpans P)
    (hrho : ∀ j, j < P.J → P.rho j * rhoInv j = 1)
    (hpinv : ∀ j, j < P.J → ∀ k, k < P.n j → pre (P.r j) k * pinv j k = 1)
    (hdeg : ∀ j k, 1 ≤ P.deg j k)
    (Rel : (Nat → Nat → Bool) → Prop) (cl fin : Nat → (Nat → F) → (Nat → F) → F)
    (hcons : ∀ j, j < P.J → ∀ tb, Rel tb →
      Consistent (P.n j) (P.deg j) (P.r j) (Wsc j tb)
        (cl j (claimVec P tb) (laneVec P tb)) (fin j (claimVec P tb) (laneVec P tb)))
    (hbankQ : ∀ G G' : Nat → Nat → Nat → F,
      (∀ j, j < P.J → maskSum (P.n j) (P.deg j) (G j) = maskSum (P.n j) (P.deg j) (G' j) ∧
        ∀ k, k < P.n j → ev (P.deg j k) (G j k) (P.r j k) = ev (P.deg j k) (G' j k) (P.r j k)) →
      query P.SM (bankMsg G) = query P.SM (bankMsg G'))
    (d d' : Nat → Nat → Bool) (hd : ∀ R, Rel (merge P d R)) (hd' : ∀ R, Rel (merge P d' R)) :
    ∃ AinvT AinvM : (Nat → F) → Nat → F, ∀ c : SCoins F,
      view P Wsc bankMsg d c =
          view P Wsc bankMsg d' (spineCoins P Wsc bankMsg rhoInv pinv AinvT AinvM hspan d d' c) ∧
        spineCoinsInv P Wsc bankMsg rhoInv pinv AinvT AinvM hspan d d'
          (spineCoins P Wsc bankMsg rhoInv pinv AinvT AinvM hspan d d' c) = c ∧
        ∀ c' : SCoins F, spineCoins P Wsc bankMsg rhoInv pinv AinvT AinvM hspan d d'
          (spineCoinsInv P Wsc bankMsg rhoInv pinv AinvT AinvM hspan d d' c') = c' := by
  obtain ⟨AinvT, hAT⟩ := pads_right_inverse CT P.ST xT wT hHT hleadT hwT hdistT hqT
  obtain ⟨AinvM, hAM⟩ := pads_right_inverse CM P.SM xM wM hHM hleadM hwM hdistM hqM
  exact ⟨AinvT, AinvM, fun c => spine_simulator P Wsc bankMsg rhoInv pinv AinvT AinvM h2 hadd hm hT
    hAT hAM hspan hrho hpinv hdeg Rel cl fin hcons hbankQ d d' hd hd' c⟩

end Triangular

/-! ## Without `JointSpans` the parts' flips do not compose -/

/-- One word, one lane, one claim. Bit `(0, 0)` is random; bit `(1, 0)` is data. The lane reads
only the random bit; the claim reads both. -/
def sharedPub : Pub Int where
  Yw := 2
  U := 1
  K := 0
  e := fun y => if y = 0 then 1 else 0
  β := fun _ => 1
  coord := fun _ _ => 0
  αr := 0
  nc := 1
  Wc := fun _ _ _ => 1
  isRand := fun y u => y = 0 && u = 0
  J := 0
  n := fun _ => 0
  deg := fun _ _ => 1
  r := fun _ _ => 0
  rho := fun _ => 1
  ST := ⟨0, 0, 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0⟩
  αT := 0
  SM := ⟨0, 0, 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0⟩
  αM := 0

/-- **A claim and a lane that share their only random bit separate two data tables.** The data
tables with bit `(1, 0)` set and clear give the same lane distribution, but no pair of random bits
gives them equal (claim, lane): equal lanes force equal random bits, and then the claims differ by
the data bit. -/
theorem views_differ_when_a_claim_and_a_lane_share_their_only_random_bit (R R' : Nat → Nat → Bool) :
    (claimVec sharedPub (merge sharedPub (fun y u => y = 1 && u = 0) R) 0,
        laneVec sharedPub (merge sharedPub (fun y u => y = 1 && u = 0) R) 0) ≠
      (claimVec sharedPub (merge sharedPub (fun _ _ => false) R') 0,
        laneVec sharedPub (merge sharedPub (fun _ _ => false) R') 0) := by
  cases h : R 0 0 <;> cases h' : R' 0 0 <;>
    simp [claimVec, laneVec, claimVal, laneOf, lin, merge, sharedPub, psum, h, h']

end Dsig.Crypto.ZkSpine
