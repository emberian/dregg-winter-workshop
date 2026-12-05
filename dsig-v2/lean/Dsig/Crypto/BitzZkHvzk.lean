import Dsig.Crypto.BitzZkBridge
import Dsig.Crypto.BitzMaskedRound
import Dsig.Crypto.PadsInterpolation

/-!
# `Dsig.Crypto.BitzZkHvzk`

The zero-knowledge BitZ bridge's whole view, the masked integer round followed by everything after
it, against a simulator that is fixed before the witness and reads the statement only.

The prover's view is drawn as follows: the round masks `(b, e)` from the box of
`BitzMaskedRound` (`b i < 2^kb`, `e c < 2^ke`), the round message `t = realView mu b e = (hat, R)`,
and the randomness `ω = (ρ, c)` of everything after the round (`BitzZkBridge.Rand`, the opening's
`ZkBaseFold.Coins`) from the list `Ω` of every randomness on the coordinates the bridge draws
(`Supported`); the view is `(t, fullView (st b e) ω)`, where `st b e` is the prover's state after the
round. The simulator draws the round simulator's coins `(h, e)` from the same box and `ω` from `Ω`;
it outputs nothing when `BitzMaskedRound.refuseNegative` refuses the simulated message `t`, and
otherwise `(t, fullView (ref t) ω)`: the honest post-round prover run on a state `ref t` that is
honest for the outputs and query value `t` fixes. `ref` is an argument of `bridge_hvzk` that comes
before the witness, whose conditions (`hrefH`, `hrefC`, `hrefO`) mention `t` only, and the bound
holds for every witness with that one `ref`. Building `ref` from the bridge's public data (a GKR
witness honest for given outputs, tables, the packing) is not done here, and the simulator's
running time is not modelled.

`bridge_hvzk` bounds, for every test `D` on whole views, the difference of the two acceptance counts
by `|Ω| (n + m) / 2^s` of the coin space, the bound of
`BitzMaskedRound.bitz_masked_round_abort_distance` times `|Ω|`: the statistical distance of the
whole view is the round's.

The proof has two steps.
* `post_count_eq`: for two states that are honest for the same round message, the counts of every
  test of the post-round view over `Ω` are equal. The map `ω ↦ (mapRand ρ, phi c)` of
  `BitzZkBridge.bridge_zk_composition` sends one state's view to the other's, `mapRand_involutive`
  and `ZkBaseFold.phi_left_inverse`/`phi_right_inverse` give its inverse, and `mapRand_supported`,
  `phi_supported` keep it inside `Ω`, so it permutes `Ω` (`lsum_bij`).
* `round_then_post_distance`: with that equality the real count is, for each `ω`, the count of a
  Boolean test of the round message alone (`t ↦ D (t, fullView (ref t) ω)`), so the round's bound
  holds for each `ω` and sums over `Ω`.

Model and hypotheses:
* interactive, the verifier's coins after the round fixed (`C`, with inverses `I`), with the
  good-coin conditions `GoodCoins` and the spanning conditions `Spans` of the two blinding points.
  Over random verifier coins their failure is the bad event, and it adds its probability to the
  bound; that averaging is not stated here;
* ideal commitments: neither the salted Merkle roots and authentication paths nor Fiat–Shamir are
  modelled (as in `ZkBaseFold`);
* `hLemma44 : RightInverse S Ainv`, \[Dia25, Lemma 4.4\], and `hAinv`: its pads have `κ` entries —
  discharged for the concrete Lin–Chung–Han novel-basis affine domain by `bridge_hvzk_novel` (and on
  `BinExt320` by `bridge_hvzk_binExt`);
* `gkr_zk_uniform_mask_count_eq`: standalone finite-mask distributional counting theorem (`lsum_bij`)
  for multi-layer `BitzZkGkrCompose.fullGkrView`;
* the honest-prover couplings of `bridge_zk_composition` (`Honest` for both GKRs at the outputs the
  round message fixes, `LeafHonest`, the opening's query value), for the prover's states `st b e`
  and for the simulator's states `ref t`;
* `Windowed`: every state's data is `0` outside the coordinates the bridge uses (GKR children past
  the last layer, round polynomials outside their rounds and degrees, lanes past `U`, message
  entries past `m`);
* `Ω` lists every `Supported` randomness once (`hΩn`, `hΩ`): the uniform distribution of the
  prover's randomness after the round. `exists_post_round_space` builds one for every finite `F`;
* the abstract `Model` (as in `BitzZkBridge`): that the Rust leaf, packing, bank queries and the
  identification of the leaf's point with the GKRs' last coordinates instantiate it is checked by
  the Rust test on runs, not proved.

Falsifier: `falsifier_post_view_shows_witness` (a post-round view that shows the column sums, so `hpost`
fails, is accepted on every real draw and no simulated one, and the bound fails).

[Dia25] Diamond. Zero-knowledge polynomial commitment in binary fields. ePrint 2025/1015.
-/

namespace Dsig.Crypto.BitzZkHvzk

set_option autoImplicit false

open Lean.Grind
open Dsig.Crypto.ZkSumcheckChar2
open Dsig.Crypto.BitzZkGkr
open Dsig.Crypto.BitzZkGkrCompose (Honest shiftR shiftG)
open Dsig.Crypto.ZkBitPcs (Spans xorWith)
open Dsig.Crypto.BitzZkBridge
open Dsig.Crypto.BitzMaskedRound (wsum wsum_cons wsum_const wsum_congr_nat accepts realView simView
  statement refuseNegative bitz_masked_round_abort_distance sumTo_add)

/-! ## Sums over a list of outcomes -/

/-- `Σ_{a ∈ Ω} f a`, each entry of `Ω` an equally likely outcome. -/
def lsum {α : Type} (Ω : List α) (f : α → Nat) : Nat := (Ω.map f).sum

section Lsum

variable {α : Type}

theorem lsum_nil (f : α → Nat) : lsum [] f = 0 := rfl

theorem lsum_cons (a : α) (Ω : List α) (f : α → Nat) : lsum (a :: Ω) f = f a + lsum Ω f := by
  simp [lsum]

theorem lsum_le_lsum (Ω : List α) {f g : α → Nat} (h : ∀ a ∈ Ω, f a ≤ g a) :
    lsum Ω f ≤ lsum Ω g := by
  induction Ω with
  | nil => exact Nat.le_refl _
  | cons a Ω ih =>
    rw [lsum_cons, lsum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem lsum_congr (Ω : List α) {f g : α → Nat} (h : ∀ a ∈ Ω, f a = g a) : lsum Ω f = lsum Ω g :=
  Nat.le_antisymm (lsum_le_lsum Ω fun a ha => Nat.le_of_eq (h a ha))
    (lsum_le_lsum Ω fun a ha => Nat.le_of_eq (h a ha).symm)

theorem lsum_add (Ω : List α) (f g : α → Nat) :
    lsum Ω (fun a => f a + g a) = lsum Ω f + lsum Ω g := by
  induction Ω with
  | nil => rfl
  | cons a Ω ih => rw [lsum_cons, lsum_cons, lsum_cons, ih]; omega

theorem lsum_mul_right (Ω : List α) (f : α → Nat) (k : Nat) :
    lsum Ω (fun a => f a * k) = lsum Ω f * k := by
  induction Ω with
  | nil => simp [lsum_nil]
  | cons a Ω ih => rw [lsum_cons, lsum_cons, ih, Nat.add_mul]

theorem lsum_const (Ω : List α) (k : Nat) : lsum Ω (fun _ => k) = Ω.length * k := by
  induction Ω with
  | nil => simp [lsum_nil]
  | cons a Ω ih => rw [lsum_cons, ih, List.length_cons, Nat.succ_mul]; omega

theorem nodup_map_of_leftInv (g g' : α → α) :
    ∀ (Ω : List α), Ω.Nodup → (∀ a ∈ Ω, g' (g a) = a) → (Ω.map g).Nodup
  | [], _, _ => List.nodup_nil
  | a :: Ω, hn, hl => by
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_,
      nodup_map_of_leftInv g g' Ω hn.2 fun b hb => hl b (List.mem_cons_of_mem _ hb)⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    have h := congrArg g' he
    rw [hl b (List.mem_cons_of_mem _ hb), hl a List.mem_cons_self] at h
    exact hn.1 (h ▸ hb)

/-- **A bijection of `Ω` does not change a sum over `Ω`.** `g` and `g'` map `Ω` into itself and
are inverse on it. -/
theorem lsum_bij (Ω : List α) (hΩ : Ω.Nodup) (g g' : α → α)
    (hg : ∀ a ∈ Ω, g a ∈ Ω) (hg' : ∀ a ∈ Ω, g' a ∈ Ω)
    (hl : ∀ a ∈ Ω, g' (g a) = a) (hr : ∀ a ∈ Ω, g (g' a) = a) (f : α → Nat) :
    lsum Ω (fun a => f (g a)) = lsum Ω f := by
  have hp : (Ω.map g).Perm Ω := by
    refine (List.perm_ext_iff_of_nodup (nodup_map_of_leftInv g g' Ω hΩ hl) hΩ).2 fun a => ?_
    constructor
    · intro ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact hg b hb
    · intro ha
      exact List.mem_map.mpr ⟨g' a, hg' a ha, hr a ha⟩
  have := (hp.map f).sum_nat
  simp only [List.map_map] at this
  exact this

end Lsum

theorem wsum_add' (Ks : List Nat) (f g : List Int → Nat) :
    wsum Ks (fun t => f t + g t) = wsum Ks f + wsum Ks g := by
  induction Ks generalizing f g with
  | nil => rfl
  | cons K Ks ih =>
    rw [wsum_cons, wsum_cons, wsum_cons, ← sumTo_add]
    congr 1
    funext x
    exact ih _ _

theorem wsum_zero (Ks : List Nat) : wsum Ks (fun _ => 0) = 0 := by
  rw [wsum_const]; exact Nat.mul_zero _

/-- Sums over the mask box and over `Ω` commute. -/
theorem wsum_lsum {α : Type} (Ks : List Nat) (Ω : List α) (f : List Int → α → Nat) :
    wsum Ks (fun t => lsum Ω (f t)) = lsum Ω (fun a => wsum Ks (fun t => f t a)) := by
  induction Ω with
  | nil => exact wsum_zero Ks
  | cons a Ω ih =>
    simp only [lsum_cons]
    rw [wsum_add', ih]

/-! ## The round, then a view that depends on the round message only -/

section Generic

variable {St Ρ V : Type}

/-- The prover's whole view counted: masks `(b, e)` in the box, `ω ∈ Ω`, view
`(realView mu b e, post (st b e) ω)`. -/
def realCount (p : Nat) (M : List (List Nat)) (mu : List Int) (Kb Ke : List Nat)
    (st : List Int → List Int → St) (Ω : List Ρ) (post : St → Ρ → V)
    (D : Option (List Int × V) → Bool) : Nat :=
  wsum Kb fun b => wsum Ke fun e => lsum Ω fun ω =>
    (D (some (realView p M mu b e, post (st b e) ω))).toNat

/-- The simulator's whole view counted: coins `(h, e)` in the box, `ω ∈ Ω`; nothing when the
simulated message `t` is refused, else `(t, post (ref t) ω)`. Built from the statement `v`. -/
def simCount (p : Nat) (M : List (List Nat)) (v : List Int) (Kb Ke : List Nat)
    (ref : List Int → St) (Ω : List Ρ) (post : St → Ρ → V)
    (D : Option (List Int × V) → Bool) : Nat :=
  wsum Kb fun h => wsum Ke fun e => lsum Ω fun ω =>
    (D ((refuseNegative (simView p M v h e)).map fun t => (t, post (ref t) ω))).toNat

/-- **The round's distance carries over to the whole view.** If, for all nonnegative masks of the
box's lengths, the
post-round view of the prover's state and of the simulator's state for the same round message have
the same acceptance counts over `Ω` for every test (`hpost`), then for every test `D` of the whole
view the real and simulated counts differ by at most `|Ω| (n + m)` coin spaces over `2^s`. -/
theorem round_then_post_distance (p l1 l2 s : Nat) (hp : p ≤ 2 ^ 61)
    (M : List (List Nat)) (mu : List Int)
    (hM : ∀ row ∈ M, ∀ r ∈ row, r ≤ p)
    (hmu : ∀ x ∈ mu, 0 ≤ x ∧ x ≤ ((p * 2 ^ l1 : Nat) : Int))
    (hn : mu.length ≤ 2 ^ (l2 + 3))
    (st : List Int → List Int → St) (ref : List Int → St) (Ω : List Ρ) (post : St → Ρ → V)
    (hpost : ∀ b e : List Int, b.length = mu.length → e.length = M.length →
      (∀ z ∈ b, 0 ≤ z) → (∀ z ∈ e, 0 ≤ z) → ∀ T : V → Bool,
      lsum Ω (fun ω => (T (post (st b e) ω)).toNat) =
        lsum Ω (fun ω => (T (post (ref (realView p M mu b e)) ω)).toNat))
    (D : Option (List Int × V) → Bool) :
    let kb := 61 + l1 + s
    let ke := 64 + l1 + l2 + s
    let Kb := List.replicate mu.length (2 ^ kb)
    let Ke := List.replicate M.length (2 ^ ke)
    let total := (2 ^ kb) ^ mu.length * (2 ^ ke) ^ M.length
    let real := realCount p M mu Kb Ke st Ω post D
    let sim := simCount p M (statement p M mu) Kb Ke ref Ω post D
    real * 2 ^ s ≤ sim * 2 ^ s + Ω.length * ((mu.length + M.length) * total) ∧
    sim * 2 ^ s ≤ real * 2 ^ s + Ω.length * ((mu.length + M.length) * total) := by
  intro kb ke Kb Ke total real sim
  -- the test of the round message alone, for one `ω`
  let Dω : Ρ → Option (List Int) → Bool := fun ω o => D (o.map fun t => (t, post (ref t) ω))
  have hreal : real = lsum Ω fun ω => accepts Kb Ke (realView p M mu) (fun x => Dω ω (some x)) := by
    have h1 : real = wsum Kb fun b => wsum Ke fun e => lsum Ω fun ω =>
        (D (some (realView p M mu b e, post (ref (realView p M mu b e)) ω))).toNat :=
      wsum_congr_nat Kb fun b hbl hb => wsum_congr_nat Ke fun e hel he =>
        hpost b e (by simpa [Kb] using hbl) (by simpa [Ke] using hel) hb he
          fun x => D (some (realView p M mu b e, x))
    rw [h1]
    simp only [accepts]
    rw [← wsum_lsum]
    congr 1; funext b
    rw [← wsum_lsum]
    rfl
  have hsim : sim = lsum Ω fun ω =>
      accepts Kb Ke (simView p M (statement p M mu)) (fun x => Dω ω (refuseNegative x)) := by
    show (wsum Kb fun h => wsum Ke fun e => lsum Ω fun ω => _) = _
    simp only [accepts]
    rw [← wsum_lsum]
    congr 1; funext h
    rw [← wsum_lsum]
  have hω := fun ω => bitz_masked_round_abort_distance p l1 l2 s hp M mu hM hmu hn (Dω ω)
  have hconst : lsum Ω (fun _ => (mu.length + M.length) * total) =
      Ω.length * ((mu.length + M.length) * total) := lsum_const Ω _
  rw [hreal, hsim, ← lsum_mul_right, ← lsum_mul_right, ← hconst, ← lsum_add, ← lsum_add]
  exact ⟨lsum_le_lsum Ω fun ω _ => (hω ω).1, lsum_le_lsum Ω fun ω _ => (hω ω).2⟩

end Generic

/-! ## The coordinates the bridge draws -/

section Bridge

variable {F : Type} [CommRing F]

/-- The prover's randomness after the round is drawn on these coordinates and is `0` (`false`)
outside them: layer masks of the `L` layers, sumcheck masks within each round's degree, the
blinding bits of the `U` lanes below `Y`, and the leaf mask within its rounds and degrees. -/
structure RandSupported (C : BitzZkBridge.Coins F) (ρ : Rand F) : Prop where
  Rh : ∀ m, C.Lh ≤ m → ρ.Rh m = (0, 0, 0)
  Gh : ∀ m k c, ¬ (m < C.Lh ∧ k < C.hat.n m ∧ c ≤ C.hat.deg m k) → ρ.Gh m k c = 0
  Rc : ∀ m, C.Lc ≤ m → ρ.Rc m = (0, 0, 0)
  Gc : ∀ m k c, ¬ (m < C.Lc ∧ k < C.corr.n m ∧ c ≤ C.corr.deg m k) → ρ.Gc m k c = 0
  BD : ∀ u y, ¬ (u < C.U ∧ y < C.blD.Y) → ρ.BD u y = false
  BM : ∀ u y, ¬ (u < C.U ∧ y < C.blM.Y) → ρ.BM u y = false
  G : ∀ k c, ¬ (k < C.n ∧ c ≤ C.deg k) → ρ.G k c = 0

/-- The opening's pads (`κ` entries) and mask (`m` low, `κ` high entries). -/
structure CoinsSupported (S : ZkBaseFold.Shape F) (c : ZkBaseFold.Coins F) : Prop where
  p : ∀ j, S.κ ≤ j → c.p j = 0
  a : ∀ j, S.m ≤ j → c.a j = 0
  b : ∀ j, S.κ ≤ j → c.b j = 0

/-- The support of all the prover's randomness after the round. -/
def Supported (C : BitzZkBridge.Coins F) (S : ZkBaseFold.Shape F)
    (ω : Rand F × ZkBaseFold.Coins F) : Prop :=
  RandSupported C ω.1 ∧ CoinsSupported S ω.2

/-- Every state's data is `0` outside the coordinates the bridge uses: GKR children past the last
layer, honest round polynomials outside their rounds and degrees, lanes past `U`, committed
message entries past `m`. -/
structure Windowed {X : Type} (C : BitzZkBridge.Coins F) (M : Model F X) (S : ZkBaseFold.Shape F) :
    Prop where
  V0h : ∀ x m, C.Lh ≤ m → (M.wh x).V0 m = 0
  V1h : ∀ x m, C.Lh ≤ m → (M.wh x).V1 m = 0
  Wh : ∀ x R m k c, ¬ (m < C.Lh ∧ k < C.hat.n m ∧ c ≤ C.hat.deg m k) → (M.wh x).W R m k c = 0
  V0c : ∀ x m, C.Lc ≤ m → (M.wc x).V0 m = 0
  V1c : ∀ x m, C.Lc ≤ m → (M.wc x).V1 m = 0
  Wc : ∀ x R m k c, ¬ (m < C.Lc ∧ k < C.corr.n m ∧ c ≤ C.corr.deg m k) → (M.wc x).W R m k c = 0
  DD : ∀ x u, C.U ≤ u → M.DD x u = 0
  DM : ∀ x u, C.U ≤ u → M.DM x u = 0
  W : ∀ x Rh Rc BD BM k c, ¬ (k < C.n ∧ c ≤ C.deg k) → M.W x Rh Rc BD BM k c = 0
  pack : ∀ x ρ j, S.m ≤ j → M.pack x ρ j = 0

theorem psum_zero (n : Nat) : psum n (fun _ => (0 : F)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [psum, ih]; grind

theorem ev_zero (dg : Nat) (x : F) : ev dg (fun _ => (0 : F)) x = 0 := by
  unfold ev
  rw [psum_congr _ _ (fun _ => (0 : F)) fun c _ => by grind]
  exact psum_zero _

/-- A mask translation between round polynomials that agree everywhere is `0`. -/
theorem delta_agree (n : Nat) (deg : Nat → Nat) (r : Nat → F) (rhoInv : F) (pinv : Nat → F)
    (W W' : Nat → Nat → F) (h : ∀ k c, W k c = W' k c) (k c : Nat) :
    delta n deg r rhoInv pinv W W' k c = 0 := by
  have hD : ∀ k, Dc rhoInv W W' k = fun _ => 0 := fun k => funext fun c => by
    unfold Dc; rw [h k c]; grind
  unfold delta E
  rw [hD k, ev_zero]
  split <;> grind

/-- Outside the rounds and degrees, the mask translation between round polynomials that are `0`
there is `0`. -/
theorem delta_window (n : Nat) (deg : Nat → Nat) (r : Nat → F) (rhoInv : F) (pinv : Nat → F)
    (W W' : Nat → Nat → F) (hdeg : ∀ k, 1 ≤ deg k)
    (hW : ∀ k c, ¬ (k < n ∧ c ≤ deg k) → W k c = 0) (hW' : ∀ k c, ¬ (k < n ∧ c ≤ deg k) → W' k c = 0)
    (k c : Nat) (hkc : ¬ (k < n ∧ c ≤ deg k)) : delta n deg r rhoInv pinv W W' k c = 0 := by
  have hDc : Dc rhoInv W W' k c = 0 := by unfold Dc; rw [hW k c hkc, hW' k c hkc]; grind
  unfold delta
  rw [hDc]
  by_cases hk : k < n
  · have hc : c ≠ 1 := by have := hdeg k; omega
    simp only [hc, ite_false]; grind
  · unfold E
    have : ¬ (k + 1 < n) := by omega
    simp only [this, ite_false]; split <;> grind

variable (C : BitzZkBridge.Coins F) (I : Inverses F)

/-- **`mapRand` keeps the support.** -/
theorem mapRand_supported {X : Type} (M : Model F X) (S : ZkBaseFold.Shape F)
    (U : GoodCoins C I) (hw : Windowed C M S)
    (hspanD : Spans C.blD) (hspanM : Spans C.blM) (x x' : X) (ρ : Rand F)
    (hs : RandSupported C ρ) : RandSupported C (mapRand C M I hspanD hspanM x x' ρ) := by
  have hshift : ∀ (cc : BitzZkGkrCompose.Coins F) (L : Nat) (kinv sinv : Nat → F)
      (w w' : BitzZkGkrCompose.Witness F) (R : Nat → F × F × F),
      (∀ m, L ≤ m → w.V0 m = 0) → (∀ m, L ≤ m → w.V1 m = 0) →
      (∀ m, L ≤ m → w'.V0 m = 0) → (∀ m, L ≤ m → w'.V1 m = 0) →
      (∀ m, L ≤ m → R m = (0, 0, 0)) →
      ∀ m, L ≤ m → shiftR cc kinv sinv w w' R m = (0, 0, 0) := by
    intro cc L kinv sinv w w' R h0 h1 h0' h1' hR m hm
    simp only [shiftR, layerShift, hR m hm, h0 m hm, h1 m hm, h0' m hm, h1' m hm]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> grind
  have hG : ∀ (cc : BitzZkGkrCompose.Coins F) (L : Nat) (kinv sinv rhoInv : Nat → F)
      (pinv : Nat → Nat → F) (w w' : BitzZkGkrCompose.Witness F) (R : Nat → F × F × F)
      (G : Nat → Nat → Nat → F), (∀ m k, 1 ≤ cc.deg m k) →
      (∀ R m k c, ¬ (m < L ∧ k < cc.n m ∧ c ≤ cc.deg m k) → w.W R m k c = 0) →
      (∀ R m k c, ¬ (m < L ∧ k < cc.n m ∧ c ≤ cc.deg m k) → w'.W R m k c = 0) →
      (∀ m k c, ¬ (m < L ∧ k < cc.n m ∧ c ≤ cc.deg m k) → G m k c = 0) →
      ∀ m k c, ¬ (m < L ∧ k < cc.n m ∧ c ≤ cc.deg m k) →
        shiftG cc kinv sinv rhoInv pinv w w' R G m k c = 0 := by
    intro cc L kinv sinv rhoInv pinv w w' R G hdeg hW hW' hG0 m k c hkc
    simp only [shiftG, addMask]
    rw [hG0 m k c hkc]
    by_cases hm : m < L
    · rw [delta_window _ _ _ _ _ _ _ (hdeg m) (fun k c h => hW R m k c (fun h' => h ⟨h'.2.1, h'.2.2⟩))
        (fun k c h => hW' _ m k c (fun h' => h ⟨h'.2.1, h'.2.2⟩)) k c
        (fun h => hkc ⟨hm, h⟩)]
      grind
    · rw [delta_agree _ _ _ _ _ _ _ (fun k c => by
        rw [hW R m k c (fun h => hm h.1), hW' _ m k c (fun h => hm h.1)]) k c]
      grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hshift _ _ _ _ _ _ _ (hw.V0h x) (hw.V1h x) (hw.V0h x') (hw.V1h x') hs.Rh
  · exact hG _ _ _ _ _ _ _ _ _ _ U.hdegH (hw.Wh x) (hw.Wh x') hs.Gh
  · exact hshift _ _ _ _ _ _ _ (hw.V0c x) (hw.V1c x) (hw.V0c x') (hw.V1c x') hs.Rc
  · exact hG _ _ _ _ _ _ _ _ _ _ U.hdegC (hw.Wc x) (hw.Wc x') hs.Gc
  · intro u y h
    simp only [mapRand, xorWith, flipW, hs.BD u y h, Bool.false_xor]
    by_cases hu : u < C.U
    · have hy : ¬ y < C.blD.Y := fun hy => h ⟨hu, hy⟩
      simp [hy]
    · simp [hu]
  · intro u y h
    simp only [mapRand, xorWith, flipW, hs.BM u y h, Bool.false_xor]
    by_cases hu : u < C.U
    · have hy : ¬ y < C.blM.Y := fun hy => h ⟨hu, hy⟩
      simp [hy]
    · simp [hu]
  · intro k c h
    simp only [mapRand, addMask]
    rw [hs.G k c h, delta_window _ _ _ _ _ _ _ U.hdegL (hw.W x _ _ _ _) (hw.W x' _ _ _ _) k c h]
    grind

/-- **The opening's coin map keeps the support**, for messages with `m` entries and pads with `κ`
entries. -/
theorem phi_supported (S : ZkBaseFold.Shape F) (Ainv : (Nat → F) → Nat → F)
    (hAinv : ∀ v j, S.κ ≤ j → Ainv v j = 0) (α : F) (t₁ t₂ : Nat → F)
    (ht₁ : ∀ j, S.m ≤ j → t₁ j = 0) (ht₂ : ∀ j, S.m ≤ j → t₂ j = 0) (c : ZkBaseFold.Coins F)
    (hc : CoinsSupported S c) :
    CoinsSupported S (ZkBaseFold.phi S Ainv α t₁ t₂ c) ∧
      CoinsSupported S (ZkBaseFold.phiInv S Ainv α t₁ t₂ c) := by
  refine ⟨⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩, ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩⟩ <;>
    simp only [ZkBaseFold.phi, ZkBaseFold.phiInv]
  all_goals first
    | (rw [hc.p j hj, hAinv _ j hj]; grind)
    | (rw [hc.a j hj, ht₁ j hj, ht₂ j hj]; grind)
    | (rw [hc.b j hj, hAinv _ j hj]; grind)

/-- A model read through `f`. -/
def comapModel {X Y : Type} (M : Model F X) (f : Y → X) : Model F Y where
  wh y := M.wh (f y)
  wc y := M.wc (f y)
  DD y := M.DD (f y)
  DM y := M.DM (f y)
  W y := M.W (f y)
  leafClaim := M.leafClaim
  leafFinal := M.leafFinal
  pack y := M.pack (f y)

/-- **The post-round view's counts depend on the round message only.** Two states `s`, `r` whose
GKRs are honest for the same outputs and whose opening's query value is the same function of the
pre-opening view have, for every test `T` of the whole post-round view, the same number of
randomness choices in `Ω` on which `T` accepts. -/
theorem post_count_eq (h2 : (2 : F) = 0) (U : GoodCoins C I)
    (hspanD : Spans C.blD) (hspanM : Spans C.blM)
    (S : ZkBaseFold.Shape F) (Ainv : (Nat → F) → Nat → F) (hLemma44 : ZkBaseFold.RightInverse S Ainv)
    (hAinv : ∀ v j, S.κ ≤ j → Ainv v j = 0)
    {X : Type} (M : Model F X) (hw : Windowed C M S) (hleaf : LeafHonest C M)
    (s r : X) (outH outC : F)
    (hsH : Honest C.hat outH C.Lh (M.wh s)) (hrH : Honest C.hat outH C.Lh (M.wh r))
    (hsC : Honest C.corr outC C.Lc (M.wc s)) (hrC : Honest C.corr outC C.Lc (M.wc r))
    (openVal : PreView C → F)
    (hsO : ∀ ρ, ZkBaseFold.query S (M.pack s ρ) = openVal (preView C M s ρ))
    (hrO : ∀ ρ, ZkBaseFold.query S (M.pack r ρ) = openVal (preView C M r ρ))
    (Ω : List (Rand F × ZkBaseFold.Coins F)) (hΩn : Ω.Nodup) (hΩ : ∀ ω, ω ∈ Ω ↔ Supported C S ω)
    (T : PreView C × ZkBaseFold.View F → Bool) :
    lsum Ω (fun ω => (T (fullView C M S s ω.1 ω.2)).toNat) =
      lsum Ω (fun ω => (T (fullView C M S r ω.1 ω.2)).toNat) := by
  -- the two states as one model over `Bool`
  let f : Bool → X := fun b => cond b s r
  let M2 := comapModel M f
  have hwh : ∀ b, Honest C.hat outH C.Lh (M2.wh b) := fun b => by cases b <;> assumption
  have hwc : ∀ b, Honest C.corr outC C.Lc (M2.wc b) := fun b => by cases b <;> assumption
  have hleaf2 : LeafHonest C M2 := fun b => hleaf (f b)
  have hopen : ∀ b ρ, ZkBaseFold.query S (M2.pack b ρ) = openVal (preView C M2 b ρ) := fun b ρ => by
    cases b
    · exact hrO ρ
    · exact hsO ρ
  have hDD : ∀ b b' u, C.U ≤ u → M2.DD b u = M2.DD b' u := fun b b' u hu => by
    show M.DD (f b) u = M.DD (f b') u; rw [hw.DD (f b) u hu, hw.DD (f b') u hu]
  have hDM : ∀ b b' u, C.U ≤ u → M2.DM b u = M2.DM b' u := fun b b' u hu => by
    show M.DM (f b) u = M.DM (f b') u; rw [hw.DM (f b) u hu, hw.DM (f b') u hu]
  -- the randomness map and its inverse
  let g : Rand F × ZkBaseFold.Coins F → Rand F × ZkBaseFold.Coins F := fun ω =>
    (mapRand C M2 I hspanD hspanM true false ω.1,
     ZkBaseFold.phi S Ainv C.α (M.pack s ω.1) (M.pack r (mapRand C M2 I hspanD hspanM true false ω.1)) ω.2)
  let g' : Rand F × ZkBaseFold.Coins F → Rand F × ZkBaseFold.Coins F := fun ω =>
    (mapRand C M2 I hspanD hspanM false true ω.1,
     ZkBaseFold.phiInv S Ainv C.α (M.pack s (mapRand C M2 I hspanD hspanM false true ω.1)) (M.pack r ω.1) ω.2)
  have hview : ∀ ω, fullView C M S s ω.1 ω.2 = fullView C M S r (g ω).1 (g ω).2 := fun ω =>
    bridge_zk_composition C M2 I h2 U hspanD hspanM hDD hDM S Ainv hLemma44 outH outC hwh hwc hleaf2
      openVal hopen true false ω.1 ω.2
  have hinv : ∀ (b b' : Bool) ρ, mapRand C M2 I hspanD hspanM b' b (mapRand C M2 I hspanD hspanM b b' ρ) = ρ :=
    fun b b' ρ => mapRand_involutive C M2 I h2 U hspanD hspanM outH outC hwh hwc b b' ρ
  have hw2 : Windowed C M2 S :=
    ⟨fun b => hw.V0h (f b), fun b => hw.V1h (f b), fun b => hw.Wh (f b), fun b => hw.V0c (f b),
     fun b => hw.V1c (f b), fun b => hw.Wc (f b), fun b => hw.DD (f b), fun b => hw.DM (f b),
     fun b => hw.W (f b), fun b => hw.pack (f b)⟩
  have hsupp : ∀ (b b' : Bool) ω, Supported C S ω →
      RandSupported C (mapRand C M2 I hspanD hspanM b b' ω.1) := fun b b' ω h =>
    mapRand_supported C I M2 S U hw2 hspanD hspanM b b' ω.1 h.1
  have hg : ∀ ω ∈ Ω, g ω ∈ Ω := fun ω hω => by
    have h := (hΩ ω).1 hω
    refine (hΩ _).2 ⟨hsupp true false ω h, ?_⟩
    exact (phi_supported S Ainv hAinv C.α _ _ (hw.pack s ω.1) (hw.pack r _) ω.2 h.2).1
  have hg' : ∀ ω ∈ Ω, g' ω ∈ Ω := fun ω hω => by
    have h := (hΩ ω).1 hω
    refine (hΩ _).2 ⟨hsupp false true ω h, ?_⟩
    exact (phi_supported S Ainv hAinv C.α _ _ (hw.pack s _) (hw.pack r ω.1) ω.2 h.2).2
  have hl : ∀ ω ∈ Ω, g' (g ω) = ω := fun ω _ => by
    obtain ⟨ρ, c⟩ := ω
    show (mapRand C M2 I hspanD hspanM false true (mapRand C M2 I hspanD hspanM true false ρ), _) = _
    rw [hinv true false ρ]
    exact Prod.ext rfl (ZkBaseFold.phi_left_inverse S Ainv C.α _ _ c)
  have hr : ∀ ω ∈ Ω, g (g' ω) = ω := fun ω _ => by
    obtain ⟨ρ, c⟩ := ω
    show (mapRand C M2 I hspanD hspanM true false (mapRand C M2 I hspanD hspanM false true ρ), _) = _
    rw [hinv false true ρ]
    exact Prod.ext rfl (ZkBaseFold.phi_right_inverse S Ainv C.α _ _ c)
  calc lsum Ω (fun ω => (T (fullView C M S s ω.1 ω.2)).toNat)
      = lsum Ω (fun ω => (T (fullView C M S r (g ω).1 (g ω).2)).toNat) :=
        lsum_congr Ω fun ω _ => by rw [hview ω]
    _ = lsum Ω (fun ω => (T (fullView C M S r ω.1 ω.2)).toNat) :=
        lsum_bij Ω hΩn g g' hg hg' hl hr (fun ω => (T (fullView C M S r ω.1 ω.2)).toNat)

/-- **The whole view of the zero-knowledge BitZ bridge is simulated within the round's distance.**

Real: masks `(b, e)` in the round's box and `ω ∈ Ω`; the view is the round message
`t = realView mu b e` and the post-round view `fullView (st b e) ω` of the prover's state `st b e`.
Simulated: the round simulator's coins in the same box and `ω ∈ Ω`; nothing when the simulated
message is refused, else `(t, fullView (ref t) ω)`, from the statement and `ref` alone. `ref` and its
conditions come before the witness `(mu, st)`, so one simulator serves every witness.

For every test `D` of whole views the two counts differ by at most `|Ω| (n + m) / 2^s` of the coin
space, in the model and under the hypotheses of the module header: fixed good verifier coins
(`U`, `hspanD`, `hspanM`), ideal commitments, \[Dia25, Lemma 4.4\] (`hLemma44`) with `κ`-entry pads
(`hAinv`), the honest-prover couplings of the prover's states on nonnegative masks of the box's
lengths and of the simulator's states (`hrefH`, `hrefC`, `hrefO`) at the outputs and query value the
round message fixes, `hleaf`, data that is `0` off the bridge's coordinates (`hw`), and `Ω` the uniform
post-round randomness (`hΩn`, `hΩ`). -/
theorem bridge_hvzk (h2 : (2 : F) = 0) (U : GoodCoins C I)
    (hspanD : Spans C.blD) (hspanM : Spans C.blM)
    (S : ZkBaseFold.Shape F) (Ainv : (Nat → F) → Nat → F) (hLemma44 : ZkBaseFold.RightInverse S Ainv)
    (hAinv : ∀ v j, S.κ ≤ j → Ainv v j = 0)
    {St : Type} (M : Model F St) (hw : Windowed C M S) (hleaf : LeafHonest C M)
    (outH outC : List Int → F) (openVal : List Int → PreView C → F)
    (Ω : List (Rand F × ZkBaseFold.Coins F)) (hΩn : Ω.Nodup) (hΩ : ∀ ω, ω ∈ Ω ↔ Supported C S ω)
    (p l1 l2 s : Nat) (hp : p ≤ 2 ^ 61) (Mr : List (List Nat)) (hM : ∀ row ∈ Mr, ∀ r ∈ row, r ≤ p)
    -- the simulator's post-round state, fixed before the witness
    (ref : List Int → St)
    (hrefH : ∀ t, Honest C.hat (outH t) C.Lh (M.wh (ref t)))
    (hrefC : ∀ t, Honest C.corr (outC t) C.Lc (M.wc (ref t)))
    (hrefO : ∀ t ρ, ZkBaseFold.query S (M.pack (ref t) ρ) = openVal t (preView C M (ref t) ρ)) :
    -- every witness: column sums `mu` and the prover's state `st b e` after masks `b, e`
    ∀ (mu : List Int) (st : List Int → List Int → St),
    (∀ x ∈ mu, 0 ≤ x ∧ x ≤ ((p * 2 ^ l1 : Nat) : Int)) → mu.length ≤ 2 ^ (l2 + 3) →
    (∀ b e, b.length = mu.length → e.length = Mr.length → (∀ z ∈ b, 0 ≤ z) → (∀ z ∈ e, 0 ≤ z) →
      Honest C.hat (outH (realView p Mr mu b e)) C.Lh (M.wh (st b e)) ∧
      Honest C.corr (outC (realView p Mr mu b e)) C.Lc (M.wc (st b e)) ∧
      ∀ ρ, ZkBaseFold.query S (M.pack (st b e) ρ) =
        openVal (realView p Mr mu b e) (preView C M (st b e) ρ)) →
    ∀ D : Option (List Int × (PreView C × ZkBaseFold.View F)) → Bool,
    let kb := 61 + l1 + s
    let ke := 64 + l1 + l2 + s
    let Kb := List.replicate mu.length (2 ^ kb)
    let Ke := List.replicate Mr.length (2 ^ ke)
    let total := (2 ^ kb) ^ mu.length * (2 ^ ke) ^ Mr.length
    let post := fun (x : St) (ω : Rand F × ZkBaseFold.Coins F) => fullView C M S x ω.1 ω.2
    let real := realCount p Mr mu Kb Ke st Ω post D
    let sim := simCount p Mr (statement p Mr mu) Kb Ke ref Ω post D
    real * 2 ^ s ≤ sim * 2 ^ s + Ω.length * ((mu.length + Mr.length) * total) ∧
    sim * 2 ^ s ≤ real * 2 ^ s + Ω.length * ((mu.length + Mr.length) * total) := by
  intro mu st hmu hn hst D
  exact round_then_post_distance p l1 l2 s hp Mr mu hM hmu hn st ref Ω
    (fun x ω => fullView C M S x ω.1 ω.2)
    (fun b e hbl hel hb he T =>
      have h := hst b e hbl hel hb he
      post_count_eq C I h2 U hspanD hspanM S Ainv hLemma44 hAinv M hw hleaf
        (st b e) (ref (realView p Mr mu b e)) (outH (realView p Mr mu b e))
        (outC (realView p Mr mu b e)) h.1 (hrefH _) h.2.1 (hrefC _) (openVal (realView p Mr mu b e))
        h.2.2 (hrefO _) Ω hΩn hΩ T)
    D

end Bridge

/-! ## The uniform post-round randomness exists

When `F` is finite (`Fs` lists every element), there is a list `Ω` with every `Supported` randomness
exactly once: the hypotheses `hΩn`, `hΩ` of `bridge_hvzk` are satisfiable. -/

/-- Functions `κ → A` equal to `z` off the keys `ks`, one for each choice of values on `ks`. -/
def enumOn {κ A : Type} [DecidableEq κ] (z : A) (As : List A) : List κ → List (κ → A)
  | [] => [fun _ => z]
  | k :: ks => (enumOn z As ks).flatMap fun f => As.map fun a => fun j => if j = k then a else f j

theorem mem_enumOn {κ A : Type} [DecidableEq κ] (z : A) (As : List A) (hAs : ∀ a, a ∈ As) :
    ∀ (ks : List κ) (f : κ → A), f ∈ enumOn z As ks ↔ ∀ j, j ∉ ks → f j = z
  | [], f => by
    simp only [enumOn, List.mem_singleton, List.not_mem_nil, not_false_eq_true, forall_const]
    exact ⟨fun h j => by rw [h], fun h => funext h⟩
  | k :: ks, f => by
    simp only [enumOn, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨g, hg, a, _, rfl⟩ j hj
      have hjk : j ≠ k := fun h => hj (h ▸ List.mem_cons_self)
      have hjs : j ∉ ks := fun h => hj (List.mem_cons_of_mem _ h)
      simp only [hjk, ite_false]
      exact (mem_enumOn z As hAs ks g).1 hg j hjs
    · intro h
      refine ⟨fun j => if j = k then z else f j, (mem_enumOn z As hAs ks _).2 fun j hj => ?_, f k,
        hAs _, ?_⟩
      · by_cases hjk : j = k
        · simp [hjk]
        · simp only [hjk, ite_false]
          exact h j fun hm => (List.mem_cons.mp hm).elim hjk hj
      · funext j; by_cases hjk : j = k <;> simp [hjk]

/-- Every list has a duplicate-free list with the same members. -/
theorem exists_nodup_same_mem {α : Type} : ∀ (L : List α), ∃ L' : List α, L'.Nodup ∧ ∀ a, a ∈ L' ↔ a ∈ L
  | [] => ⟨[], List.nodup_nil, fun _ => Iff.rfl⟩
  | a :: L => by
    obtain ⟨L', hn, hm⟩ := exists_nodup_same_mem L
    classical
    by_cases ha : a ∈ L'
    · refine ⟨L', hn, fun b => ?_⟩
      rw [hm, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun e => e ▸ (hm a).1 ha) id⟩
    · refine ⟨a :: L', List.nodup_cons.mpr ⟨ha, hn⟩, fun b => ?_⟩
      rw [List.mem_cons, List.mem_cons, hm]

/-- Functions of one index, `z` from `L` on. -/
def enum1 {A : Type} (z : A) (As : List A) (L : Nat) : List (Nat → A) := enumOn z As (List.range L)

theorem mem_enum1 {A : Type} (z : A) (As : List A) (hAs : ∀ a, a ∈ As) (L : Nat) (f : Nat → A) :
    f ∈ enum1 z As L ↔ ∀ j, L ≤ j → f j = z := by
  rw [enum1, mem_enumOn z As hAs]
  exact ⟨fun h j hj => h j (by rw [List.mem_range]; omega),
    fun h j hj => h j (by rw [List.mem_range] at hj; omega)⟩

/-- Functions of two indices, `z` off `k < n ∧ c ≤ deg k`. -/
def enum2 {A : Type} (z : A) (As : List A) (P : Nat → Nat → Bool) (n : Nat) (B : Nat → Nat) :
    List (Nat → Nat → A) :=
  (enumOn z As ((List.range n).flatMap fun k => ((List.range (B k)).filter (P k)).map fun c => (k, c))).map
    fun g k c => g (k, c)

theorem mem_enum2 {A : Type} (z : A) (As : List A) (hAs : ∀ a, a ∈ As) (P : Nat → Nat → Bool)
    (n : Nat) (B : Nat → Nat) (f : Nat → Nat → A) :
    f ∈ enum2 z As P n B ↔ ∀ k c, ¬ (k < n ∧ c < B k ∧ P k c = true) → f k c = z := by
  have hk : ∀ k c, (k, c) ∈ ((List.range n).flatMap fun k =>
      ((List.range (B k)).filter (P k)).map fun c => (k, c)) ↔ (k < n ∧ c < B k ∧ P k c = true) := by
    intro k c
    simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨k', hk', c', ⟨hc', hp⟩, rfl, rfl⟩; exact ⟨hk', hc', hp⟩
    · rintro ⟨hk', hc', hp⟩; exact ⟨k, hk', c, ⟨hc', hp⟩, rfl, rfl⟩
  simp only [enum2, List.mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩ k c h
    exact (mem_enumOn z As hAs _ g).1 hg (k, c) fun hm => h ((hk k c).1 hm)
  · intro h
    refine ⟨fun t => f t.1 t.2, (mem_enumOn z As hAs _ _).2 fun t ht => ?_, rfl⟩
    exact h t.1 t.2 fun hw => ht ((hk t.1 t.2).2 hw)

/-- Functions of three indices, `0` off `m < L ∧ k < n m ∧ c ≤ deg m k`. -/
def enum3 {A : Type} (z : A) (As : List A) (L : Nat) (n : Nat → Nat) (deg : Nat → Nat → Nat) :
    List (Nat → Nat → Nat → A) :=
  (enumOn z As ((List.range L).flatMap fun m => (List.range (n m)).flatMap fun k =>
    (List.range (deg m k + 1)).map fun c => (m, k, c))).map fun g m k c => g (m, k, c)

theorem mem_enum3 {A : Type} (z : A) (As : List A) (hAs : ∀ a, a ∈ As) (L : Nat) (n : Nat → Nat)
    (deg : Nat → Nat → Nat) (f : Nat → Nat → Nat → A) :
    f ∈ enum3 z As L n deg ↔ ∀ m k c, ¬ (m < L ∧ k < n m ∧ c ≤ deg m k) → f m k c = z := by
  have hk : ∀ m k c, (m, k, c) ∈ ((List.range L).flatMap fun m => (List.range (n m)).flatMap fun k =>
      (List.range (deg m k + 1)).map fun c => (m, k, c)) ↔ (m < L ∧ k < n m ∧ c ≤ deg m k) := by
    intro m k c
    simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨m', hm', k', hk', c', hc', rfl, rfl, rfl⟩; exact ⟨hm', hk', by omega⟩
    · rintro ⟨hm', hk', hc'⟩; exact ⟨m, hm', k, hk', c, by omega, rfl, rfl, rfl⟩
  simp only [enum3, List.mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩ m k c h
    exact (mem_enumOn z As hAs _ g).1 hg (m, k, c) fun hm => h ((hk m k c).1 hm)
  · intro h
    refine ⟨fun t => f t.1 t.2.1 t.2.2, (mem_enumOn z As hAs _ _).2 fun t ht => ?_, rfl⟩
    exact h t.1 t.2.1 t.2.2 fun hw => ht ((hk t.1 t.2.1 t.2.2).2 hw)

section Exists

variable {F : Type} [CommRing F]

/-- **The uniform post-round randomness exists.** For a finite `F`, some duplicate-free list holds
exactly the `Supported` randomness. -/
theorem exists_post_round_space (C : BitzZkBridge.Coins F) (S : ZkBaseFold.Shape F) (Fs : List F)
    (hFs : ∀ a, a ∈ Fs) :
    ∃ Ω : List (Rand F × ZkBaseFold.Coins F), Ω.Nodup ∧ ∀ ω, ω ∈ Ω ↔ Supported C S ω := by
  let F3 : List (F × F × F) := Fs.flatMap fun a => Fs.flatMap fun b => Fs.map fun c => (a, b, c)
  have hF3 : ∀ t, t ∈ F3 := fun t => by
    simp only [F3, List.mem_flatMap, List.mem_map]
    exact ⟨t.1, hFs _, t.2.1, hFs _, t.2.2, hFs _, rfl⟩
  have hB : ∀ b : Bool, b ∈ [false, true] := fun b => by cases b <;> simp
  let all := fun (_ : Nat) (_ : Nat) => true
  let Ω0 : List (Rand F × ZkBaseFold.Coins F) :=
    (enum1 (0, 0, 0) F3 C.Lh).flatMap fun Rh =>
    (enum3 0 Fs C.Lh C.hat.n C.hat.deg).flatMap fun Gh =>
    (enum1 (0, 0, 0) F3 C.Lc).flatMap fun Rc =>
    (enum3 0 Fs C.Lc C.corr.n C.corr.deg).flatMap fun Gc =>
    (enum2 false [false, true] all C.U (fun _ => C.blD.Y)).flatMap fun BD =>
    (enum2 false [false, true] all C.U (fun _ => C.blM.Y)).flatMap fun BM =>
    (enum2 0 Fs all C.n (fun k => C.deg k + 1)).flatMap fun G =>
    (enum1 0 Fs S.κ).flatMap fun p =>
    (enum1 0 Fs S.m).flatMap fun a =>
    (enum1 0 Fs S.κ).map fun b =>
      (⟨Rh, Gh, Rc, Gc, BD, BM, G⟩, ⟨p, a, b⟩)
  obtain ⟨Ω, hn, hm⟩ := exists_nodup_same_mem Ω0
  refine ⟨Ω, hn, fun ω => ?_⟩
  rw [hm]
  obtain ⟨⟨Rh, Gh, Rc, Gc, BD, BM, G⟩, ⟨p, a, b⟩⟩ := ω
  have hw2 : ∀ (Y k c : Nat), (¬ (k < C.U ∧ c < Y ∧ all k c = true)) ↔ ¬ (k < C.U ∧ c < Y) := by
    intro Y k c; simp [all]
  have hwG : ∀ k c, (¬ (k < C.n ∧ c < C.deg k + 1 ∧ all k c = true)) ↔ ¬ (k < C.n ∧ c ≤ C.deg k) := by
    intro k c; simp only [all, and_true]; constructor <;> intro h h' <;> exact h ⟨h'.1, by omega⟩
  simp only [Ω0, List.mem_flatMap, List.mem_map, Prod.mk.injEq, Rand.mk.injEq,
    ZkBaseFold.Coins.mk.injEq]
  constructor
  · rintro ⟨Rh', hRh, Gh', hGh, Rc', hRc, Gc', hGc, BD', hBD, BM', hBM, G', hG, p', hp, a', ha, b',
      hb, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    refine ⟨⟨(mem_enum1 _ _ hF3 _ _).1 hRh, (mem_enum3 _ _ hFs _ _ _ _).1 hGh,
      (mem_enum1 _ _ hF3 _ _).1 hRc, (mem_enum3 _ _ hFs _ _ _ _).1 hGc,
      fun u y h => (mem_enum2 _ _ hB _ _ _ _).1 hBD u y ((hw2 _ u y).2 h),
      fun u y h => (mem_enum2 _ _ hB _ _ _ _).1 hBM u y ((hw2 _ u y).2 h),
      fun k c h => (mem_enum2 _ _ hFs _ _ _ _).1 hG k c ((hwG k c).2 h)⟩,
      ⟨(mem_enum1 _ _ hFs _ _).1 hp, (mem_enum1 _ _ hFs _ _).1 ha, (mem_enum1 _ _ hFs _ _).1 hb⟩⟩
  · rintro ⟨hr, hc⟩
    exact ⟨Rh, (mem_enum1 _ _ hF3 _ _).2 hr.Rh, Gh, (mem_enum3 _ _ hFs _ _ _ _).2 hr.Gh,
      Rc, (mem_enum1 _ _ hF3 _ _).2 hr.Rc, Gc, (mem_enum3 _ _ hFs _ _ _ _).2 hr.Gc,
      BD, (mem_enum2 _ _ hB _ _ _ _).2 fun u y h => hr.BD u y ((hw2 _ u y).1 h),
      BM, (mem_enum2 _ _ hB _ _ _ _).2 fun u y h => hr.BM u y ((hw2 _ u y).1 h),
      G, (mem_enum2 _ _ hFs _ _ _ _).2 fun k c h => hr.G k c ((hwG k c).1 h),
      p, (mem_enum1 _ _ hFs _ _).2 hc.p, a, (mem_enum1 _ _ hFs _ _).2 hc.a,
      b, (mem_enum1 _ _ hFs _ _).2 hc.b, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

end Exists

/-! ## Concrete novel-basis instantiation of `bridge_hvzk` and standalone GKR mask counting -/

section NovelAndGkrCounting

open Dsig.Crypto.PadsInterpolation (subspacePt novelBasis affinePt novelBaseFold_right_inverse
  binExtStdBasis binExt320_two_eq_zero binExtNovelBaseFold_right_inverse)
open Dsig.Crypto.BitzZkGkrCompose (fullGkrView gkr_zk_full_simulator_bijection)

/-- **`bridge_hvzk` with Lemma 4.4 (`hLemma44`) and pad windowing (`hAinv`) discharged** from the
concrete Lin–Chung–Han novel basis on the affine evaluation domain. -/
theorem bridge_hvzk_novel {F : Type} [Field F]
    (C : BitzZkBridge.Coins F) (I : Inverses F)
    (h2 : (2 : F) = 0) (U : GoodCoins C I)
    (hspanD : Spans C.blD) (hspanM : Spans C.blM)
    (S : ZkBaseFold.Shape F) (β : Nat → F) (l d0 : Nat) (qIdx : Nat → Nat)
    (hl : l ≤ d0) (hκ : S.κ ≤ 2 ^ l) (hq : S.q ≤ S.κ)
    (hinj : ∀ u v, u < 2 ^ (d0 + 1) → v < 2 ^ (d0 + 1) → subspacePt β u = subspacePt β v → u = v)
    (hqIdx : ∀ i, i < S.q → qIdx i < 2 ^ d0)
    (hqDist : ∀ i j, i < S.q → j < S.q → i ≠ j → qIdx i ≠ qIdx j)
    (hSH : ∀ j i, j < S.κ → i < S.q → S.H j i = novelBasis β (2 ^ l + j) (affinePt β d0 (qIdx i)))
    {St : Type} (M : Model F St) (hw : Windowed C M S) (hleaf : LeafHonest C M)
    (outH outC : List Int → F) (openVal : List Int → PreView C → F)
    (Ω : List (Rand F × ZkBaseFold.Coins F)) (hΩn : Ω.Nodup) (hΩ : ∀ ω, ω ∈ Ω ↔ Supported C S ω)
    (p l1 l2 s : Nat) (hp : p ≤ 2 ^ 61) (Mr : List (List Nat)) (hM : ∀ row ∈ Mr, ∀ r ∈ row, r ≤ p)
    (ref : List Int → St)
    (hrefH : ∀ t, Honest C.hat (outH t) C.Lh (M.wh (ref t)))
    (hrefC : ∀ t, Honest C.corr (outC t) C.Lc (M.wc (ref t)))
    (hrefO : ∀ t ρ, ZkBaseFold.query S (M.pack (ref t) ρ) = openVal t (preView C M (ref t) ρ)) :
    ∀ (mu : List Int) (st : List Int → List Int → St),
    (∀ x ∈ mu, 0 ≤ x ∧ x ≤ ((p * 2 ^ l1 : Nat) : Int)) → mu.length ≤ 2 ^ (l2 + 3) →
    (∀ b e, b.length = mu.length → e.length = Mr.length → (∀ z ∈ b, 0 ≤ z) → (∀ z ∈ e, 0 ≤ z) →
      Honest C.hat (outH (realView p Mr mu b e)) C.Lh (M.wh (st b e)) ∧
      Honest C.corr (outC (realView p Mr mu b e)) C.Lc (M.wc (st b e)) ∧
      ∀ ρ, ZkBaseFold.query S (M.pack (st b e) ρ) =
        openVal (realView p Mr mu b e) (preView C M (st b e) ρ)) →
    ∀ D : Option (List Int × (PreView C × ZkBaseFold.View F)) → Bool,
    let kb := 61 + l1 + s
    let ke := 64 + l1 + l2 + s
    let Kb := List.replicate mu.length (2 ^ kb)
    let Ke := List.replicate Mr.length (2 ^ ke)
    let total := (2 ^ kb) ^ mu.length * (2 ^ ke) ^ Mr.length
    let post := fun (x : St) (ω : Rand F × ZkBaseFold.Coins F) => fullView C M S x ω.1 ω.2
    let real := realCount p Mr mu Kb Ke st Ω post D
    let sim := simCount p Mr (statement p Mr mu) Kb Ke ref Ω post D
    real * 2 ^ s ≤ sim * 2 ^ s + Ω.length * ((mu.length + Mr.length) * total) ∧
    sim * 2 ^ s ≤ real * 2 ^ s + Ω.length * ((mu.length + Mr.length) * total) := by
  obtain ⟨Ainv, hLemma44, hAinv⟩ :=
    novelBaseFold_right_inverse S β l d0 qIdx hl hκ hq hinj hqIdx hqDist hSH
  exact bridge_hvzk C I h2 U hspanD hspanM S Ainv hLemma44 hAinv M hw hleaf outH outC openVal
    Ω hΩn hΩ p l1 l2 s hp Mr hM ref hrefH hrefC hrefO

/-- Concrete `BinExt320` instantiation of `bridge_hvzk_novel` with `binExtStdBasis` (`d0 < 64`). -/
theorem bridge_hvzk_binExt
    (C : BitzZkBridge.Coins Dsig.BinField.BinExt320)
    (I : Inverses Dsig.BinField.BinExt320)
    (U : GoodCoins C I) (hspanD : Spans C.blD) (hspanM : Spans C.blM)
    (S : ZkBaseFold.Shape Dsig.BinField.BinExt320) (l d0 : Nat) (qIdx : Nat → Nat)
    (hl : l ≤ d0) (hd0 : d0 < 64) (hκ : S.κ ≤ 2 ^ l) (hq : S.q ≤ S.κ)
    (hqIdx : ∀ i, i < S.q → qIdx i < 2 ^ d0)
    (hqDist : ∀ i j, i < S.q → j < S.q → i ≠ j → qIdx i ≠ qIdx j)
    (hSH : ∀ j i, j < S.κ → i < S.q →
      S.H j i = novelBasis binExtStdBasis (2 ^ l + j) (affinePt binExtStdBasis d0 (qIdx i)))
    {St : Type} (M : Model Dsig.BinField.BinExt320 St) (hw : Windowed C M S) (hleaf : LeafHonest C M)
    (outH outC : List Int → Dsig.BinField.BinExt320)
    (openVal : List Int → PreView C → Dsig.BinField.BinExt320)
    (Ω : List (Rand Dsig.BinField.BinExt320 × ZkBaseFold.Coins Dsig.BinField.BinExt320))
    (hΩn : Ω.Nodup) (hΩ : ∀ ω, ω ∈ Ω ↔ Supported C S ω)
    (p l1 l2 s : Nat) (hp : p ≤ 2 ^ 61) (Mr : List (List Nat)) (hM : ∀ row ∈ Mr, ∀ r ∈ row, r ≤ p)
    (ref : List Int → St)
    (hrefH : ∀ t, Honest C.hat (outH t) C.Lh (M.wh (ref t)))
    (hrefC : ∀ t, Honest C.corr (outC t) C.Lc (M.wc (ref t)))
    (hrefO : ∀ t ρ, ZkBaseFold.query S (M.pack (ref t) ρ) = openVal t (preView C M (ref t) ρ)) :
    ∀ (mu : List Int) (st : List Int → List Int → St),
    (∀ x ∈ mu, 0 ≤ x ∧ x ≤ ((p * 2 ^ l1 : Nat) : Int)) → mu.length ≤ 2 ^ (l2 + 3) →
    (∀ b e, b.length = mu.length → e.length = Mr.length → (∀ z ∈ b, 0 ≤ z) → (∀ z ∈ e, 0 ≤ z) →
      Honest C.hat (outH (realView p Mr mu b e)) C.Lh (M.wh (st b e)) ∧
      Honest C.corr (outC (realView p Mr mu b e)) C.Lc (M.wc (st b e)) ∧
      ∀ ρ, ZkBaseFold.query S (M.pack (st b e) ρ) =
        openVal (realView p Mr mu b e) (preView C M (st b e) ρ)) →
    ∀ D : Option (List Int × (PreView C × ZkBaseFold.View Dsig.BinField.BinExt320)) → Bool,
    let kb := 61 + l1 + s
    let ke := 64 + l1 + l2 + s
    let Kb := List.replicate mu.length (2 ^ kb)
    let Ke := List.replicate Mr.length (2 ^ ke)
    let total := (2 ^ kb) ^ mu.length * (2 ^ ke) ^ Mr.length
    let post := fun (x : St) (ω : Rand Dsig.BinField.BinExt320 × ZkBaseFold.Coins Dsig.BinField.BinExt320) =>
      fullView C M S x ω.1 ω.2
    let real := realCount p Mr mu Kb Ke st Ω post D
    let sim := simCount p Mr (statement p Mr mu) Kb Ke ref Ω post D
    real * 2 ^ s ≤ sim * 2 ^ s + Ω.length * ((mu.length + Mr.length) * total) ∧
    sim * 2 ^ s ≤ real * 2 ^ s + Ω.length * ((mu.length + Mr.length) * total) :=
  bridge_hvzk_novel C I binExt320_two_eq_zero U hspanD hspanM S binExtStdBasis l d0 qIdx
    hl hκ hq (Dsig.Crypto.PadsInterpolation.subspacePt_binExtStdBasis_inj hd0)
    hqIdx hqDist hSH M hw hleaf outH outC openVal Ω hΩn hΩ p l1 l2 s hp Mr hM ref hrefH hrefC hrefO

/-- Support of an `L`-layer `BitzZkGkrCompose` joint mask `(R, G)`. -/
structure GkrMaskSupported {F : Type} [CommRing F]
    (c : BitzZkGkrCompose.Coins F) (L : Nat)
    (μ : (Nat → F × F × F) × (Nat → Nat → Nat → F)) : Prop where
  R : ∀ m, L ≤ m → μ.1 m = (0, 0, 0)
  G : ∀ m k coeff, ¬ (m < L ∧ k < c.n m ∧ coeff ≤ c.deg m k) → μ.2 m k coeff = 0

/-- Windowing of an `L`-layer `BitzZkGkrCompose` witness (satisfied by `gpWitness_windowed`). -/
structure GkrWitnessWindowed {F : Type} [CommRing F]
    (c : BitzZkGkrCompose.Coins F) (L : Nat)
    (w : BitzZkGkrCompose.Witness F) : Prop where
  V0 : ∀ m, L ≤ m → w.V0 m = 0
  V1 : ∀ m, L ≤ m → w.V1 m = 0
  W : ∀ R m k coeff, ¬ (m < L ∧ k < c.n m ∧ coeff ≤ c.deg m k) → w.W R m k coeff = 0

/-- For any finite `F`, a duplicate-free list enumerates `GkrMaskSupported c L`. -/
theorem exists_gkr_mask_space {F : Type} [CommRing F]
    (c : BitzZkGkrCompose.Coins F) (L : Nat) (Fs : List F) (hFs : ∀ a, a ∈ Fs) :
    ∃ Ωgkr : List ((Nat → F × F × F) × (Nat → Nat → Nat → F)),
      Ωgkr.Nodup ∧ ∀ μ, μ ∈ Ωgkr ↔ GkrMaskSupported c L μ := by
  let F3 : List (F × F × F) := Fs.flatMap fun a => Fs.flatMap fun b => Fs.map fun d => (a, b, d)
  have hF3 : ∀ t, t ∈ F3 := fun t => by
    simp only [F3, List.mem_flatMap, List.mem_map]
    exact ⟨t.1, hFs _, t.2.1, hFs _, t.2.2, hFs _, rfl⟩
  let Ω0 : List ((Nat → F × F × F) × (Nat → Nat → Nat → F)) :=
    (enum1 (0, 0, 0) F3 L).flatMap fun R =>
    (enum3 0 Fs L c.n c.deg).map fun G => (R, G)
  obtain ⟨Ωgkr, hn, hm⟩ := exists_nodup_same_mem Ω0
  refine ⟨Ωgkr, hn, fun μ => ?_⟩
  rw [hm]
  obtain ⟨R, G⟩ := μ
  simp only [Ω0, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨R', hR, G', hG, rfl, rfl⟩
    exact ⟨(mem_enum1 _ _ hF3 _ _).1 hR, (mem_enum3 _ _ hFs _ _ _ _).1 hG⟩
  · rintro ⟨hR, hG⟩
    exact ⟨R, (mem_enum1 _ _ hF3 _ _).2 hR, G, (mem_enum3 _ _ hFs _ _ _ _).2 hG, rfl, rfl⟩

/-- **Standalone finite-mask distributional counting theorem for multi-layer `BitzZkGkrCompose`.**
Over any duplicate-free list `Ωgkr` enumerating the supported joint masks `(R, G)`, two windowed
honest witnesses for the same output claim induce identical acceptance counts for every Boolean
test `T` on `fullGkrView` (all `L` mask triples, all `L` sumcheck transcripts, and `ZkLeafClaim`). -/
theorem gkr_zk_uniform_mask_count_eq {F : Type} [CommRing F]
    (h2 : (2 : F) = 0) (L : Nat) (hL : 0 < L) (c : BitzZkGkrCompose.Coins F) (out : F)
    (kinv sinv rhoInv : Nat → F) (pinv : Nat → Nat → F)
    (hk : ∀ m, m < L → c.κ m * kinv m = 1) (hs : ∀ m, m < L → (c.xw m - c.yw m) * sinv m = 1)
    (hrho : ∀ m, m < L → c.rho m * rhoInv m = 1) (hdeg : ∀ m k, 1 ≤ c.deg m k)
    (hpinv : ∀ m k, m < L → k < c.n m → pre (c.r m) k * pinv m k = 1)
    (w w' : BitzZkGkrCompose.Witness F)
    (hw : Honest c out L w) (hw' : Honest c out L w')
    (hww : GkrWitnessWindowed c L w) (hww' : GkrWitnessWindowed c L w')
    (Ωgkr : List ((Nat → F × F × F) × (Nat → Nat → Nat → F)))
    (hΩn : Ωgkr.Nodup) (hΩ : ∀ μ, μ ∈ Ωgkr ↔ GkrMaskSupported c L μ)
    (T : (((Fin L → F × F × F) × ((m : Fin L) → Transcript F (c.n m))) × F) → Bool) :
    lsum Ωgkr (fun μ => (T (fullGkrView c L w μ.1 μ.2)).toNat) =
      lsum Ωgkr (fun μ => (T (fullGkrView c L w' μ.1 μ.2)).toNat) := by
  let g : ((Nat → F × F × F) × (Nat → Nat → Nat → F)) →
      ((Nat → F × F × F) × (Nat → Nat → Nat → F)) :=
    fun μ => (shiftR c kinv sinv w w' μ.1, shiftG c kinv sinv rhoInv pinv w w' μ.1 μ.2)
  let g' : ((Nat → F × F × F) × (Nat → Nat → Nat → F)) →
      ((Nat → F × F × F) × (Nat → Nat → Nat → F)) :=
    fun μ => (shiftR c kinv sinv w' w μ.1, shiftG c kinv sinv rhoInv pinv w' w μ.1 μ.2)
  have hbij1 := gkr_zk_full_simulator_bijection h2 L hL c out kinv sinv rhoInv pinv
    hk hs hrho hdeg hpinv w w' hw hw'
  have hbij2 := gkr_zk_full_simulator_bijection h2 L hL c out kinv sinv rhoInv pinv
    hk hs hrho hdeg hpinv w' w hw' hw
  have hsupp : ∀ (u u' : BitzZkGkrCompose.Witness F),
      GkrWitnessWindowed c L u → GkrWitnessWindowed c L u' →
      ∀ μ, GkrMaskSupported c L μ →
        GkrMaskSupported c L (shiftR c kinv sinv u u' μ.1, shiftG c kinv sinv rhoInv pinv u u' μ.1 μ.2) := by
    intro u u' hu hu' μ hμ
    refine ⟨fun m hm => ?_, fun m k coeff hkc => ?_⟩
    · simp only [shiftR, layerShift, hμ.R m hm, hu.V0 m hm, hu.V1 m hm, hu'.V0 m hm, hu'.V1 m hm]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> grind
    · simp only [shiftG, addMask]
      rw [hμ.G m k coeff hkc]
      by_cases hm : m < L
      · rw [delta_window _ _ _ _ _ _ _ (hdeg m)
          (fun k' c' h => hu.W μ.1 m k' c' (fun h' => h ⟨h'.2.1, h'.2.2⟩))
          (fun k' c' h => hu'.W _ m k' c' (fun h' => h ⟨h'.2.1, h'.2.2⟩)) k coeff
          (fun h => hkc ⟨hm, h⟩)]
        grind
      · rw [delta_agree _ _ _ _ _ _ _ (fun k' c' => by
          rw [hu.W μ.1 m k' c' (fun h => hm h.1), hu'.W _ m k' c' (fun h => hm h.1)]) k coeff]
        grind
  have hg : ∀ μ ∈ Ωgkr, g μ ∈ Ωgkr := fun μ hμ =>
    (hΩ _).2 (hsupp w w' hww hww' μ ((hΩ μ).1 hμ))
  have hg' : ∀ μ ∈ Ωgkr, g' μ ∈ Ωgkr := fun μ hμ =>
    (hΩ _).2 (hsupp w' w hww' hww μ ((hΩ μ).1 hμ))
  have hl : ∀ μ ∈ Ωgkr, g' (g μ) = μ := fun μ _ => by
    obtain ⟨h1, h2'⟩ := hbij1.2 μ.1 μ.2
    exact Prod.ext h1 h2'
  have hr : ∀ μ ∈ Ωgkr, g (g' μ) = μ := fun μ _ => by
    obtain ⟨h1, h2'⟩ := hbij2.2 μ.1 μ.2
    exact Prod.ext h1 h2'
  calc lsum Ωgkr (fun μ => (T (fullGkrView c L w μ.1 μ.2)).toNat)
      = lsum Ωgkr (fun μ => (T (fullGkrView c L w' (g μ).1 (g μ).2)).toNat) :=
        lsum_congr Ωgkr fun μ _ => by rw [hbij1.1 μ.1 μ.2]
    _ = lsum Ωgkr (fun μ => (T (fullGkrView c L w' μ.1 μ.2)).toNat) :=
        lsum_bij Ωgkr hΩn g g' hg hg' hl hr (fun μ => (T (fullGkrView c L w' μ.1 μ.2)).toNat)

end NovelAndGkrCounting

/-! ## Falsifiers -/

/-- The test "the post-round view is `[7]`". -/
def isSeven : Option (List Int × List Int) → Bool
  | some (_, v) => decide (v = [7])
  | none => false

/-- **`hpost` cannot be dropped.** A post-round view that shows the witness's column sums (`[7]`,
where the simulator's state shows `[0]`) is accepted on every real draw and on no simulated one, so
the real count exceeds the simulated count by more than the round's bound: the conclusion of
`round_then_post_distance` fails (here `p = 7`, one column sum, one correction row, `s = 2`). -/
theorem falsifier_post_view_shows_witness :
    let Kb := List.replicate 1 (2 ^ (61 + 0 + 2))
    let Ke := List.replicate 1 (2 ^ (64 + 0 + 0 + 2))
    let total := (2 ^ (61 + 0 + 2)) ^ 1 * (2 ^ (64 + 0 + 0 + 2)) ^ 1
    let real := realCount 7 [[1]] [7] Kb Ke (fun _ _ => [7]) [()] (fun x _ => x) isSeven
    let sim := simCount 7 [[1]] (statement 7 [[1]] [7]) Kb Ke (fun _ => [0]) [()] (fun x _ => x) isSeven
    ¬ (real * 2 ^ 2 ≤ sim * 2 ^ 2 + [()].length * ((([7] : List Int).length + [[1]].length) * total)) := by
  intro Kb Ke total real sim
  have hreal : real = total := by
    show (wsum Kb fun b => wsum Ke fun e => lsum [()] fun _ =>
      (isSeven (some (realView 7 [[1]] [7] b e, [7]))).toNat) = total
    simp only [lsum_cons, lsum_nil, isSeven, decide_true, Bool.toNat_true, Nat.add_zero]
    rw [wsum_const, wsum_const]
    simp [Kb, Ke, total, BitzMaskedRound.prod]
  have hsim : sim = 0 := by
    show (wsum Kb fun h => wsum Ke fun e => lsum [()] fun _ =>
      (isSeven ((refuseNegative (simView 7 [[1]] (statement 7 [[1]] [7]) h e)).map
        fun t => (t, [0]))).toNat) = 0
    have h0 : ∀ o : Option (List Int), (isSeven (o.map fun t => (t, ([0] : List Int)))).toNat = 0 := by
      intro o; cases o <;> simp [isSeven]
    simp only [lsum_cons, lsum_nil, h0, Nat.add_zero]
    rw [wsum_zero, wsum_zero]
  have hpos : 0 < total := Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by decide)))
    (Nat.pow_pos (Nat.pow_pos (by decide)))
  rw [hreal, hsim]
  simp only [List.length_cons, List.length_nil]
  omega

end Dsig.Crypto.BitzZkHvzk
