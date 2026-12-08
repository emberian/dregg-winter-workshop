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

## Discharged and remaining hypotheses

* `JointSpans` — **mechanised** by `jointSpans_of_checked_regions` (`CheckedBlinding`) for the legacy
  dense full-blinding-half model: each segment-blinded group has full joint `eq` span on its own region
  (`segment_blinding_holds` / `group_blinding_holds`), weighs no other group's region and nothing
  of the blinding half (`check_regions`), and the lanes and table-blinded claims have full joint
  span on the blinding half (`table_blinding_holds`). The current sparse-prefix Rust path separately
  enforces `sparse_table_blinding_holds` at opening/finish; `check_regions` handles only segment regions.
  The dense random bits are solved in three block-triangular stages: segment regions `0 .. G - 1`, blinding-half lanes `1 .. U - 1`, and blinding-half lane `0` (with all table-blinded claims).
  `segment_claim_weighing_blinding_half_breaks_joint_spans` and
  `segment_claim_weighing_other_region_breaks_joint_spans` prove that dropping either non-interference
  rule of `check_regions` breaks `JointSpans`.
* `RightInverse` for both BaseFold shapes ([Dia25, Lemma 4.4]) — **mechanised** for the concrete
  Lin–Chung–Han novel basis on the affine domain by
  `Dsig.Crypto.PadsInterpolation.novelBaseFold_right_inverse`, composed with
  `jointSpans_of_checked_regions` in `spine_simulator_of_checked_novel`.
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

/-! ## Legacy dense `JointSpans` from `check_regions` and `table_blinding_holds` -/

section CheckedRegions

variable {F : Type} [CommRing F]

/-- What the legacy dense run-time blinding checks of `crates/dsig-spine/src/zk.rs` establish on `P : Pub F`:
* the table has `P.Yw = Y + Y` words (data half `< Y`, blinding half `Y .. 2Y - 1`) and `0 < P.U`
  lanes (`U = 64`);
* claims `i < P.nc` are partitioned by `claimGroup` into segment-blinded groups `some g` (`g < G`)
  and table-blinded claims `none`;
* each group `g < G` owns a region `inReg g` inside the data half's random positions, pairwise
  disjoint across groups (`check_regions`);
* every segment-blinded claim in group `g` gives zero weight to every other group's region and to
  the blinding half (`check_regions`: `!overlap(&support, q)` and `r.contains(&(n - 1, false))`),
  factors on `inReg g` as `wSeg i * eqSeg i y u` with invertible `wSeg i` (`point[coord] ≠ 0`), and
  group `g`'s `eqSeg` forms jointly span `F` per claim (`segment_blinding_holds` /
  `group_blinding_holds`);
* the entire blinding half is random, lane weights on the blinding half are `zb * eRho y` with
  invertible `zb` and `eRho` spanning `F` (`zk_bitpcs::blinding_spans(rho)`), and on lane `0` each
  table-blinded claim has weight `γ i * eTab i y` with invertible `γ i` (`z[n-1] ≠ 0` and
  `eq(z_lo, 0) ≠ 0`) such that `(eRho, eTab)` jointly span `F` and all table-blinded claims
  (`table_blinding_holds`). The current sparse-prefix predicate is outside this dense structure. -/
structure CheckedBlinding (P : Pub F) where
  Y : Nat
  hYw : P.Yw = Y + Y
  hU : 0 < P.U
  G : Nat
  claimGroup : Nat → Option Nat
  hGroupBound : ∀ i g, i < P.nc → claimGroup i = some g → g < G
  inReg : Nat → Nat → Nat → Bool
  hRegData : ∀ g y u, g < G → inReg g y u = true → y < Y ∧ u < P.U ∧ P.isRand y u = true
  hRegDisj : ∀ g g' y u, g < G → g' < G → g ≠ g' → inReg g y u = true → inReg g' y u = false
  hOtherZero : ∀ i g g' y u, i < P.nc → claimGroup i = some g → g' < G → g' ≠ g →
    inReg g' y u = true → P.Wc i y u = 0
  hBlindZero : ∀ i g y u, i < P.nc → claimGroup i = some g → y < Y → u < P.U →
    P.Wc i (Y + y) u = 0
  wSeg : Nat → F
  wSegInv : Nat → F
  eqSeg : Nat → Nat → Nat → F
  hwSeg : ∀ i g, i < P.nc → claimGroup i = some g → wSegInv i * wSeg i = 1
  hWcSeg : ∀ i g y u, i < P.nc → claimGroup i = some g → inReg g y u = true →
    P.Wc i y u = wSeg i * eqSeg i y u
  hGroupEqSpan : ∀ g, g < G → ∀ target : Nat → F, ∃ cg : Nat → Nat → Bool,
    (∀ y u, cg y u = true → inReg g y u = true) ∧
    ∀ i, i < P.nc → claimGroup i = some g →
      psum Y (fun y => lin P.U (eqSeg i y) (cg y)) = target i
  hRandBlind : ∀ y u, y < Y → u < P.U → P.isRand (Y + y) u = true
  zb : F
  zbInv : F
  eRho : Nat → F
  hzb : zbInv * zb = 1
  heBlind : ∀ y, y < Y → P.e (Y + y) = zb * eRho y
  heRhoSpan : ∀ v : F, ∃ b : Nat → Bool, lin Y eRho b = v
  γ : Nat → F
  γInv : Nat → F
  eTab : Nat → Nat → F
  hγ : ∀ i, i < P.nc → claimGroup i = none → γInv i * γ i = 1
  hWcTab0 : ∀ i y, i < P.nc → claimGroup i = none → y < Y →
    P.Wc i (Y + y) 0 = γ i * eTab i y
  hTabJointSpan : ∀ (vLane0 : F) (vTab : Nat → F), ∃ b0 : Nat → Bool,
    lin Y eRho b0 = vLane0 ∧
    ∀ i, i < P.nc → claimGroup i = none → lin Y (eTab i) b0 = vTab i

theorem lin_zero_of_false (n : Nat) (w : Nat → F) (b : Nat → Bool)
    (hb : ∀ u, u < n → b u = false) : lin n w b = 0 := by
  unfold lin
  rw [psum_congr n _ (fun _ => 0) fun u hu => by simp [hb u hu]]
  exact psum_zero n

theorem claimVal_zero_of_zero_on_true (P : Pub F) (c : Nat → Nat → Bool) (i : Nat)
    (hz : ∀ y u, y < P.Yw → u < P.U → c y u = true → P.Wc i y u = 0) :
    claimVal P c i = 0 := by
  unfold claimVal
  rw [psum_congr P.Yw _ (fun _ => 0) fun y hy => ?_, psum_zero P.Yw]
  unfold lin
  rw [psum_congr P.U _ (fun _ => 0) fun u hu => ?_, psum_zero P.U]
  by_cases h : c y u = true
  · simp [h, hz y u hy hu h]
  · simp [h]

/-- Per-group scaling (`segment_blinding_holds` + `group_blinding_holds`): invertible
`point[coord]` weights `wSeg i` plus joint `eq` surjectivity on `inReg g` yield full group
surjectivity for `claimVal` supported on `inReg g`. -/
theorem group_surjective_of_scaled_eq {P : Pub F} (CB : CheckedBlinding P) {g : Nat} (hg : g < CB.G)
    (target : Nat → F) :
    ∃ cg : Nat → Nat → Bool,
      (∀ y u, cg y u = true → CB.inReg g y u = true) ∧
      ∀ i, i < P.nc → CB.claimGroup i = some g → claimVal P cg i = target i := by
  obtain ⟨cg, hsup, heq⟩ := CB.hGroupEqSpan g hg (fun i => CB.wSegInv i * target i)
  refine ⟨cg, hsup, fun i hi hgi => ?_⟩
  unfold claimVal
  rw [CB.hYw, psum_append]
  have hhi : psum CB.Y (fun y => lin P.U (P.Wc i (CB.Y + y)) (cg (CB.Y + y))) = 0 := by
    rw [psum_congr CB.Y _ (fun _ => 0) fun y _ => ?_, psum_zero CB.Y]
    refine lin_zero_of_false P.U _ _ fun u _ => ?_
    cases h : cg (CB.Y + y) u
    · rfl
    · have := (CB.hRegData g (CB.Y + y) u hg (hsup _ _ h)).1
      omega
  have hlo : psum CB.Y (fun y => lin P.U (P.Wc i y) (cg y)) =
      CB.wSeg i * psum CB.Y (fun y => lin P.U (CB.eqSeg i y) (cg y)) := by
    rw [← psum_mul_left]
    refine psum_congr CB.Y _ _ fun y _ => ?_
    unfold lin
    rw [← psum_mul_left]
    refine psum_congr P.U _ _ fun u _ => ?_
    by_cases h : cg y u = true
    · simp only [h, ↓reduceIte, CB.hWcSeg i g y u hi hgi (hsup y u h)]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; grind
  rw [hhi, hlo, heq i hi hgi]
  have hw := CB.hwSeg i g hi hgi
  grind

/-- Combine per-group flips `0 .. k - 1` by pointwise `XOR`. -/
def xorGroups : Nat → (Nat → Nat → Nat → Bool) → Nat → Nat → Bool
  | 0, _ => fun _ _ => false
  | k + 1, f => xorT (xorGroups k f) (f k)

theorem xorGroups_true : ∀ (k : Nat) (f : Nat → Nat → Nat → Bool) (y u : Nat),
    xorGroups k f y u = true → ∃ g, g < k ∧ f g y u = true
  | 0, _, _, _, h => by simp [xorGroups] at h
  | k + 1, f, y, u, h => by
      simp only [xorGroups, xorT] at h
      by_cases hfk : f k y u = true
      · exact ⟨k, by omega, hfk⟩
      · simp only [Bool.not_eq_true] at hfk
        rw [hfk, Bool.xor_false] at h
        obtain ⟨g, hg, hfg⟩ := xorGroups_true k f y u h
        exact ⟨g, by omega, hfg⟩

theorem claimVal_xorGroups (P : Pub F) (h2 : (2 : F) = 0) (f : Nat → Nat → Nat → Bool) (i : Nat) :
    ∀ k : Nat, claimVal P (xorGroups k f) i = psum k (fun g => claimVal P (f g) i)
  | 0 => by
      simp only [xorGroups, psum]
      exact claimVal_zero_of_zero_on_true P _ i fun _ _ _ _ h => by simp at h
  | k + 1 => by
      simp only [xorGroups, psum]
      rw [claimVal_xor P h2, claimVal_xorGroups P h2 f i k]

/-- **Block-triangular blinding solver (`JointSpans` from `CheckedBlinding`).**
In characteristic 2, the run-time region and table-blinding checks imply `JointSpans P`. -/
theorem jointSpans_of_checked_regions {P : Pub F} (h2 : (2 : F) = 0) (CB : CheckedBlinding P) :
    JointSpans P := by
  intro tc tl
  -- Stage 1: solve every segment-blinded group `g < CB.G` on its own data-half region.
  have hexSeg : ∀ g : Nat, ∃ cg : Nat → Nat → Bool,
      g < CB.G → (∀ y u, cg y u = true → CB.inReg g y u = true) ∧
        ∀ i, i < P.nc → CB.claimGroup i = some g → claimVal P cg i = tc i := by
    intro g
    by_cases hg : g < CB.G
    · obtain ⟨cg, h1, h2'⟩ := group_surjective_of_scaled_eq CB hg tc
      exact ⟨cg, fun _ => ⟨h1, h2'⟩⟩
    · exact ⟨fun _ _ => false, fun h => absurd h hg⟩
  let cg : Nat → Nat → Nat → Bool := fun g => Classical.choose (hexSeg g)
  have hcg : ∀ g, g < CB.G → (∀ y u, cg g y u = true → CB.inReg g y u = true) ∧
      ∀ i, i < P.nc → CB.claimGroup i = some g → claimVal P (cg g) i = tc i :=
    fun g hg => Classical.choose_spec (hexSeg g) hg
  let cSeg : Nat → Nat → Bool := xorGroups CB.G cg
  have hcSeg_rand : ∀ y u, cSeg y u = true → P.isRand y u = true := by
    intro y u h
    obtain ⟨g, hg, hgyu⟩ := xorGroups_true CB.G cg y u h
    exact (CB.hRegData g y u hg ((hcg g hg).1 y u hgyu)).2.2
  have hcSeg_claims : ∀ i g, i < P.nc → CB.claimGroup i = some g → claimVal P cSeg i = tc i := by
    intro i g hi hgi
    have hg : g < CB.G := CB.hGroupBound i g hi hgi
    rw [claimVal_xorGroups P h2 cg i CB.G]
    have hsingle : psum CB.G (fun g' => claimVal P (cg g') i) =
        psum CB.G (fun g' => if g' = g then tc i else 0) := by
      refine psum_congr CB.G _ _ fun g' hg' => ?_
      by_cases heq : g' = g
      · subst heq
        simp only [↓reduceIte]
        exact (hcg g' hg').2 i hi hgi
      · simp only [heq, ↓reduceIte]
        refine claimVal_zero_of_zero_on_true P (cg g') i fun y u _ _ htrue => ?_
        exact CB.hOtherZero i g g' y u hi hgi hg' heq ((hcg g' hg').1 y u htrue)
    rw [hsingle]
    have := Dsig.Crypto.ZkSumcheckChar2.psum_single CB.G g (fun _ => tc i)
    simpa [hg] using this
  -- Stage 2: solve lanes `1 .. P.U - 1` on their blinding-half bits.
  let bHi : Nat → Nat → Bool := fun u =>
    Classical.choose (CB.heRhoSpan (CB.zbInv * (tl u - laneOf P.Yw P.e cSeg u)))
  have hbHi : ∀ u, lin CB.Y CB.eRho (bHi u) = CB.zbInv * (tl u - laneOf P.Yw P.e cSeg u) :=
    fun u => Classical.choose_spec (CB.heRhoSpan _)
  let cHi : Nat → Nat → Bool := fun y u =>
    decide (CB.Y ≤ y ∧ y < CB.Y + CB.Y ∧ 1 ≤ u ∧ u < P.U) && bHi u (y - CB.Y)
  have hcHi_rand : ∀ y u, cHi y u = true → P.isRand y u = true := by
    intro y u h
    simp only [cHi, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hy1, hy2, _, hu2⟩, _⟩ := h
    have hr := CB.hRandBlind (y - CB.Y) u (by omega) hu2
    rwa [show CB.Y + (y - CB.Y) = y by omega] at hr
  have hcHi_seg : ∀ i g, i < P.nc → CB.claimGroup i = some g → claimVal P cHi i = 0 := by
    intro i g hi hgi
    refine claimVal_zero_of_zero_on_true P cHi i fun y u _ hu htrue => ?_
    simp only [cHi, Bool.and_eq_true, decide_eq_true_eq] at htrue
    obtain ⟨⟨hy1, hy2, _, _⟩, _⟩ := htrue
    have hz := CB.hBlindZero i g (y - CB.Y) u hi hgi (by omega) hu
    rwa [show CB.Y + (y - CB.Y) = y by omega] at hz
  have hcHi_lane : ∀ u, 1 ≤ u → u < P.U → laneOf P.Yw P.e cHi u = tl u - laneOf P.Yw P.e cSeg u := by
    intro u hu1 hu2
    have hsplit : laneOf P.Yw P.e cHi u =
        psum CB.Y (fun y => if cHi y u = true then P.e y else 0) +
        psum CB.Y (fun y => if cHi (CB.Y + y) u = true then P.e (CB.Y + y) else 0) := by
      unfold laneOf lin; rw [CB.hYw, psum_append]
    have hlo : psum CB.Y (fun y => if cHi y u = true then P.e y else 0) = 0 := by
      rw [psum_congr CB.Y _ (fun _ => 0) fun y hy => ?_, psum_zero CB.Y]
      have : cHi y u = false := by simp [cHi]; omega
      simp [this]
    have hhi : psum CB.Y (fun y => if cHi (CB.Y + y) u = true then P.e (CB.Y + y) else 0) =
        CB.zb * lin CB.Y CB.eRho (bHi u) := by
      unfold lin
      rw [← psum_mul_left]
      refine psum_congr CB.Y _ _ fun y hy => ?_
      have hc : cHi (CB.Y + y) u = bHi u y := by
        have hcond : CB.Y ≤ CB.Y + y ∧ CB.Y + y < CB.Y + CB.Y ∧ 1 ≤ u ∧ u < P.U :=
          ⟨by omega, by omega, hu1, hu2⟩
        simp [cHi, hcond, Nat.add_sub_cancel_left]
      rw [hc, CB.heBlind y hy]
      by_cases hb : bHi u y = true <;> simp [hb] <;> grind
    rw [hsplit, hlo, hhi, hbHi u]
    calc 0 + CB.zb * (CB.zbInv * (tl u - laneOf P.Yw P.e cSeg u))
        = (CB.zbInv * CB.zb) * (tl u - laneOf P.Yw P.e cSeg u) := by grind
      _ = tl u - laneOf P.Yw P.e cSeg u := by rw [CB.hzb]; grind
  let cPre : Nat → Nat → Bool := xorT cSeg cHi
  -- Stage 3: solve lane `0` and all table-blinded claims jointly on lane `0` of the blinding half.
  obtain ⟨b0, hb0_lane, hb0_tab⟩ := CB.hTabJointSpan
    (CB.zbInv * (tl 0 - laneOf P.Yw P.e cPre 0))
    (fun i => CB.γInv i * (tc i - claimVal P cPre i))
  let c0 : Nat → Nat → Bool := fun y u =>
    decide (CB.Y ≤ y ∧ y < CB.Y + CB.Y ∧ u = 0) && b0 (y - CB.Y)
  have hc0_rand : ∀ y u, c0 y u = true → P.isRand y u = true := by
    intro y u h
    simp only [c0, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hy1, hy2, rfl⟩, _⟩ := h
    have hr := CB.hRandBlind (y - CB.Y) 0 (by omega) CB.hU
    rwa [show CB.Y + (y - CB.Y) = y by omega] at hr
  have hc0_seg : ∀ i g, i < P.nc → CB.claimGroup i = some g → claimVal P c0 i = 0 := by
    intro i g hi hgi
    refine claimVal_zero_of_zero_on_true P c0 i fun y u _ hu htrue => ?_
    simp only [c0, Bool.and_eq_true, decide_eq_true_eq] at htrue
    obtain ⟨⟨hy1, hy2, _⟩, _⟩ := htrue
    have hz := CB.hBlindZero i g (y - CB.Y) u hi hgi (by omega) hu
    rwa [show CB.Y + (y - CB.Y) = y by omega] at hz
  have hc0_tab : ∀ i, i < P.nc → CB.claimGroup i = none →
      claimVal P c0 i = tc i - claimVal P cPre i := by
    intro i hi hnone
    have hsplit : claimVal P c0 i =
        psum CB.Y (fun y => lin P.U (P.Wc i y) (c0 y)) +
        psum CB.Y (fun y => lin P.U (P.Wc i (CB.Y + y)) (c0 (CB.Y + y))) := by
      unfold claimVal; rw [CB.hYw, psum_append]
    have hlo : psum CB.Y (fun y => lin P.U (P.Wc i y) (c0 y)) = 0 := by
      rw [psum_congr CB.Y _ (fun _ => 0) fun y hy => ?_, psum_zero CB.Y]
      refine lin_zero_of_false P.U _ _ fun u _ => ?_
      simp [c0]; omega
    have hhi : psum CB.Y (fun y => lin P.U (P.Wc i (CB.Y + y)) (c0 (CB.Y + y))) =
        CB.γ i * lin CB.Y (CB.eTab i) b0 := by
      unfold lin
      rw [← psum_mul_left]
      refine psum_congr CB.Y _ _ fun y hy => ?_
      have hsingle : psum P.U (fun u => if c0 (CB.Y + y) u = true then P.Wc i (CB.Y + y) u else 0) =
          psum P.U (fun u => if u = 0 then (if b0 y = true then P.Wc i (CB.Y + y) 0 else 0) else 0) := by
        refine psum_congr P.U _ _ fun u _ => ?_
        by_cases hu0 : u = 0
        · subst hu0
          have hcond : CB.Y ≤ CB.Y + y ∧ CB.Y + y < CB.Y + CB.Y ∧ (0 : Nat) = 0 :=
            ⟨by omega, by omega, rfl⟩
          simp [c0, hcond, Nat.add_sub_cancel_left]
        · simp [c0, hu0]
      rw [hsingle]
      have hp := Dsig.Crypto.ZkSumcheckChar2.psum_single P.U 0
        (fun _ => if b0 y = true then P.Wc i (CB.Y + y) 0 else 0)
      have hU0 := CB.hU
      simp only [hU0, ↓reduceIte] at hp
      rw [hp, CB.hWcTab0 i y hi hnone hy]
      by_cases hb : b0 y = true <;> simp [hb] <;> grind
    rw [hsplit, hlo, hhi, hb0_tab i hi hnone]
    calc 0 + CB.γ i * (CB.γInv i * (tc i - claimVal P cPre i))
        = (CB.γInv i * CB.γ i) * (tc i - claimVal P cPre i) := by grind
      _ = tc i - claimVal P cPre i := by rw [CB.hγ i hi hnone]; grind
  have hc0_lane_hi : ∀ u, 1 ≤ u → laneOf P.Yw P.e c0 u = 0 := by
    intro u hu1
    refine lin_zero_of_false P.Yw P.e (fun y => c0 y u) fun y _ => ?_
    simp [c0]; omega
  have hc0_lane0 : laneOf P.Yw P.e c0 0 = tl 0 - laneOf P.Yw P.e cPre 0 := by
    have hsplit : laneOf P.Yw P.e c0 0 =
        psum CB.Y (fun y => if c0 y 0 = true then P.e y else 0) +
        psum CB.Y (fun y => if c0 (CB.Y + y) 0 = true then P.e (CB.Y + y) else 0) := by
      unfold laneOf lin; rw [CB.hYw, psum_append]
    have hlo : psum CB.Y (fun y => if c0 y 0 = true then P.e y else 0) = 0 := by
      rw [psum_congr CB.Y _ (fun _ => 0) fun y hy => ?_, psum_zero CB.Y]
      have : c0 y 0 = false := by simp [c0]; omega
      simp [this]
    have hhi : psum CB.Y (fun y => if c0 (CB.Y + y) 0 = true then P.e (CB.Y + y) else 0) =
        CB.zb * lin CB.Y CB.eRho b0 := by
      unfold lin
      rw [← psum_mul_left]
      refine psum_congr CB.Y _ _ fun y hy => ?_
      have hc : c0 (CB.Y + y) 0 = b0 y := by
        have hcond : CB.Y ≤ CB.Y + y ∧ CB.Y + y < CB.Y + CB.Y ∧ (0 : Nat) = 0 :=
          ⟨by omega, by omega, rfl⟩
        simp [c0, hcond, Nat.add_sub_cancel_left]
      rw [hc, CB.heBlind y hy]
      by_cases hb : b0 y = true <;> simp [hb] <;> grind
    rw [hsplit, hlo, hhi, hb0_lane]
    calc 0 + CB.zb * (CB.zbInv * (tl 0 - laneOf P.Yw P.e cPre 0))
        = (CB.zbInv * CB.zb) * (tl 0 - laneOf P.Yw P.e cPre 0) := by grind
      _ = tl 0 - laneOf P.Yw P.e cPre 0 := by rw [CB.hzb]; grind
  -- Assemble `c = xorT cPre c0`.
  refine ⟨xorT cPre c0, fun y u h => ?_, fun i hi => ?_, fun u hu => ?_⟩
  · simp only [xorT, cPre] at h
    by_cases h0 : c0 y u = true
    · exact hc0_rand y u h0
    · simp only [Bool.not_eq_true] at h0
      rw [h0, Bool.xor_false] at h
      by_cases hh : cHi y u = true
      · exact hcHi_rand y u hh
      · simp only [Bool.not_eq_true] at hh
        rw [hh, Bool.xor_false] at h
        exact hcSeg_rand y u h
  · rw [claimVal_xor P h2]
    cases hgrp : CB.claimGroup i with
    | some g =>
        have hpre : claimVal P cPre i = tc i := by
          show claimVal P (xorT cSeg cHi) i = tc i
          rw [claimVal_xor P h2, hcSeg_claims i g hi hgrp, hcHi_seg i g hi hgrp]
          grind
        rw [hpre, hc0_seg i g hi hgrp]
        grind
    | none =>
        rw [hc0_tab i hi hgrp]
        grind
  · rw [laneOf_xor h2]
    by_cases hu0 : u = 0
    · subst hu0
      rw [hc0_lane0]
      grind
    · have hu1 : 1 ≤ u := by omega
      have hpre : laneOf P.Yw P.e cPre u = tl u := by
        show laneOf P.Yw P.e (xorT cSeg cHi) u = tl u
        rw [laneOf_xor h2, hcHi_lane u hu1 hu]
        grind
      rw [hpre, hc0_lane_hi u hu1]
      grind

/-- `spine_simulator` with `JointSpans` discharged from `CheckedBlinding`. -/
theorem spine_simulator_checked (P : Pub F)
    (Wsc : Nat → (Nat → Nat → Bool) → Nat → Nat → F)
    (bankMsg : (Nat → Nat → Nat → F) → Nat → F)
    (rhoInv : Nat → F) (pinv : Nat → Nat → F)
    (AinvT AinvM : (Nat → F) → Nat → F)
    (h2 : (2 : F) = 0) (CB : CheckedBlinding P)
    (hadd : ∀ k a b, P.coord k (a + b) = P.coord k a + P.coord k b)
    (hm : P.ST.m = P.Yw) (hT : ∀ y, P.ST.T y = phiMap P.coord P.αr P.K (P.e y))
    (hAT : RightInverse P.ST AinvT) (hAM : RightInverse P.SM AinvM)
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
    let hspan := jointSpans_of_checked_regions h2 CB
    view P Wsc bankMsg d c =
        view P Wsc bankMsg d' (spineCoins P Wsc bankMsg rhoInv pinv AinvT AinvM hspan d d' c) ∧
      spineCoinsInv P Wsc bankMsg rhoInv pinv AinvT AinvM hspan d d'
        (spineCoins P Wsc bankMsg rhoInv pinv AinvT AinvM hspan d d' c) = c ∧
      ∀ c' : SCoins F, spineCoins P Wsc bankMsg rhoInv pinv AinvT AinvM hspan d d'
        (spineCoinsInv P Wsc bankMsg rhoInv pinv AinvT AinvM hspan d d' c') = c' :=
  spine_simulator P Wsc bankMsg rhoInv pinv AinvT AinvM h2 hadd hm hT hAT hAM
    (jointSpans_of_checked_regions h2 CB) hrho hpinv hdeg Rel cl fin hcons hbankQ d d' hd hd' c

end CheckedRegions

/-! ## Spine simulator with both `CheckedBlinding` and novel-basis Lemma 4.4 discharged -/

section CheckedNovel

open Dsig.Crypto.PadsInterpolation (subspacePt novelBasis affinePt novelBaseFold_right_inverse)

variable {F : Type} [Field F]

/-- **`spine_simulator` with both `JointSpans` and both BaseFold `RightInverse`s discharged**:
`CheckedBlinding` gives `JointSpans P`, and `novelBaseFold_right_inverse` gives `κ`-windowed right
inverses `AinvT` and `AinvM` on the concrete Lin–Chung–Han novel-basis affine domains. -/
theorem spine_simulator_of_checked_novel (P : Pub F) (h2 : (2 : F) = 0)
    (CB : CheckedBlinding P)
    (Wsc : Nat → (Nat → Nat → Bool) → Nat → Nat → F)
    (bankMsg : (Nat → Nat → Nat → F) → Nat → F) (rhoInv : Nat → F) (pinv : Nat → Nat → F)
    (βT βM : Nat → F) (lT d0T lM d0M : Nat) (qIdxT qIdxM : Nat → Nat)
    (hlT : lT ≤ d0T) (hκT : P.ST.κ ≤ 2 ^ lT) (hqT : P.ST.q ≤ P.ST.κ)
    (hinjT : ∀ u v, u < 2 ^ (d0T + 1) → v < 2 ^ (d0T + 1) → subspacePt βT u = subspacePt βT v → u = v)
    (hqIdxT : ∀ i, i < P.ST.q → qIdxT i < 2 ^ d0T)
    (hqDistT : ∀ i j, i < P.ST.q → j < P.ST.q → i ≠ j → qIdxT i ≠ qIdxT j)
    (hHT : ∀ j i, j < P.ST.κ → i < P.ST.q →
      P.ST.H j i = novelBasis βT (2 ^ lT + j) (affinePt βT d0T (qIdxT i)))
    (hlM : lM ≤ d0M) (hκM : P.SM.κ ≤ 2 ^ lM) (hqM : P.SM.q ≤ P.SM.κ)
    (hinjM : ∀ u v, u < 2 ^ (d0M + 1) → v < 2 ^ (d0M + 1) → subspacePt βM u = subspacePt βM v → u = v)
    (hqIdxM : ∀ i, i < P.SM.q → qIdxM i < 2 ^ d0M)
    (hqDistM : ∀ i j, i < P.SM.q → j < P.SM.q → i ≠ j → qIdxM i ≠ qIdxM j)
    (hHM : ∀ j i, j < P.SM.κ → i < P.SM.q →
      P.SM.H j i = novelBasis βM (2 ^ lM + j) (affinePt βM d0M (qIdxM i)))
    (hadd : ∀ k a b, P.coord k (a + b) = P.coord k a + P.coord k b)
    (hm : P.ST.m = P.Yw) (hT : ∀ y, P.ST.T y = phiMap P.coord P.αr P.K (P.e y))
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
    let hspan := jointSpans_of_checked_regions h2 CB
    ∃ AinvT AinvM : (Nat → F) → Nat → F,
      (∀ v j, P.ST.κ ≤ j → AinvT v j = 0) ∧
      (∀ v j, P.SM.κ ≤ j → AinvM v j = 0) ∧
      ∀ c : SCoins F,
        view P Wsc bankMsg d c =
            view P Wsc bankMsg d' (spineCoins P Wsc bankMsg rhoInv pinv AinvT AinvM hspan d d' c) ∧
          spineCoinsInv P Wsc bankMsg rhoInv pinv AinvT AinvM hspan d d'
            (spineCoins P Wsc bankMsg rhoInv pinv AinvT AinvM hspan d d' c) = c ∧
          ∀ c' : SCoins F, spineCoins P Wsc bankMsg rhoInv pinv AinvT AinvM hspan d d'
            (spineCoinsInv P Wsc bankMsg rhoInv pinv AinvT AinvM hspan d d' c') = c' := by
  intro hspan
  obtain ⟨AinvT, hAT, hwT⟩ := novelBaseFold_right_inverse P.ST βT lT d0T qIdxT hlT hκT hqT hinjT hqIdxT hqDistT hHT
  obtain ⟨AinvM, hAM, hwM⟩ := novelBaseFold_right_inverse P.SM βM lM d0M qIdxM hlM hκM hqM hinjM hqIdxM hqDistM hHM
  exact ⟨AinvT, AinvM, hwT, hwM, fun c => spine_simulator P Wsc bankMsg rhoInv pinv AinvT AinvM h2
    hadd hm hT hAT hAM hspan hrho hpinv hdeg Rel cl fin hcons hbankQ d d' hd hd' c⟩

end CheckedNovel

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

/-- **Why `check_regions` must forbid segment claims from weighing the blinding half.**
For any field `F`, any `Y`-word basis `e0` spanning `F`, and any `zb` with both `zb` and `1 + zb`
nonzero: let group `0` own the data-half region `y < Y, u = 0` with segment claim `0` spanning `F`
there (`Wc 0 y 0 = (1 + zb) * e0 y`), while lane `0` has `halfWeights` `(1 + zb) e0 ‖ zb e0`
(spanning `F` on the blinding half). Every condition of `CheckedBlinding` holds except `hBlindZero`:
claim `0` also weighs the blinding half with `zb * e0 y`. Then `claimVal P c 0 = laneOf P.Yw P.e c 0`
for every table `c`, so `JointSpans P` fails (`(tc 0 = 1, tl 0 = 0)` is unreachable). -/
theorem segment_claim_weighing_blinding_half_breaks_joint_spans {F : Type} [Field F]
    (Y : Nat) (e0 : Nat → F) (zb : F) :
    let P : Pub F := {
      Yw := Y + Y
      U := 1
      K := 0
      e := fun y => if y < Y then (1 + zb) * e0 y else zb * e0 (y - Y)
      β := fun _ => 1
      coord := fun _ _ => 0
      αr := 0
      nc := 1
      Wc := fun _ y u => if u = 0 then (if y < Y then (1 + zb) * e0 y else zb * e0 (y - Y)) else 0
      isRand := fun y u => decide (y < Y + Y ∧ u = 0)
      J := 0
      n := fun _ => 0
      deg := fun _ _ => 1
      r := fun _ _ => 0
      rho := fun _ => 1
      ST := ⟨0, 0, 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0⟩
      αT := 0
      SM := ⟨0, 0, 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0⟩
      αM := 0
    }
    ¬ JointSpans P := by
  intro P hspan
  obtain ⟨c, _, hc, hl⟩ := hspan (fun _ => 1) (fun _ => 0)
  have h1 := hc 0 (by dsimp [P]; omega)
  have h0 := hl 0 (by dsimp [P]; omega)
  have heq : claimVal P c 0 = laneOf P.Yw P.e c 0 := by
    unfold claimVal laneOf lin
    refine psum_congr P.Yw _ _ fun y _ => ?_
    simp [P, psum]
    grind
  rw [heq, h0] at h1
  exact Field.zero_ne_one h1

/-- **Why `check_regions` must forbid a segment claim from weighing another group's region.**
Let `Y = M + M` (`Yw = Y + Y`), with disjoint data-half regions `R_0 = [0, M) × {0}` and
`R_1 = [M, 2M) × {0}`, neither claim weighing the blinding half, and each claim spanning `F` on its
own region via `e0`. If claim `0` also weighs `R_1` with `e0` and claim `1` also weighs `R_0` with
`e0` (violating `hOtherZero`), then `claimVal P c 0 = claimVal P c 1` for every table `c`, so
`JointSpans P` fails (`(tc 0 = 1, tc 1 = 0)` is unreachable). -/
theorem segment_claim_weighing_other_region_breaks_joint_spans {F : Type} [Field F]
    (M : Nat) (e0 : Nat → F) :
    let Y := M + M
    let wData : Nat → F := fun y => if y < M then e0 y else if y < Y then e0 (y - M) else 0
    let P : Pub F := {
      Yw := Y + Y
      U := 1
      K := 0
      e := fun y => if y < Y then 0 else if y < Y + M then e0 (y - Y) else 0
      β := fun _ => 1
      coord := fun _ _ => 0
      αr := 0
      nc := 2
      Wc := fun _ y u => if u = 0 ∧ y < Y then wData y else 0
      isRand := fun y u => decide (y < Y + Y ∧ u = 0)
      J := 0
      n := fun _ => 0
      deg := fun _ _ => 1
      r := fun _ _ => 0
      rho := fun _ => 1
      ST := ⟨0, 0, 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0⟩
      αT := 0
      SM := ⟨0, 0, 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0⟩
      αM := 0
    }
    ¬ JointSpans P := by
  intro Y wData P hspan
  obtain ⟨c, _, hc, _⟩ := hspan (fun i => if i = 0 then 1 else 0) (fun _ => 0)
  have h0 := hc 0 (by dsimp [P]; omega)
  have h1 := hc 1 (by dsimp [P]; omega)
  simp only [↓reduceIte, show ¬ (1 : Nat) = 0 by decide] at h0 h1
  have heq : claimVal P c 0 = claimVal P c 1 := rfl
  rw [h0, h1] at heq
  exact Field.zero_ne_one heq.symm

end Dsig.Crypto.ZkSpine
