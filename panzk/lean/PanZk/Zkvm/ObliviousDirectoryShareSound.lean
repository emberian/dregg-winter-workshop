-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ObliviousDirectoryLookup

/-!
# What a seat's share proof establishes, and what the reader's rounding needs

`PanZk.Zkvm.ObliviousDirectoryLookup` proves that a reader who holds honest shares rounds to the
bit of the noiseless function (`Request.lookup_correct`). This module is about shares that are not
honest: the check a reader and a seat run on a share (`oblivious_naming::toprf::v4::share`, called by
`check_share` for a lookup and by `issuance::combined` for an issuance), over the same integer model
(`Request.Poly`, `Request.product`, `Request.inner`, modulus `2^64`).

In a quorum a seat answers with `y = ⟨B, K⟩ + E` for the sum `K` of the subset keys it owns there,
whose public key is `vk = Aᵀ K + e`. Its proof is a challenge `c` (23 signed positions) and
responses `s = m + c · (K, e, E)` within fixed limits; the verifier recomputes the commitment
`image(s) − c · (vk, y)` modulo `2^64` and hashes it, with the request, the quorum, the seat and
`y`, to the challenge. The hash is a parameter `chal` here and nothing is assumed of it.

* `share_complete`: an honest response within the limits is accepted.
* `accepted_challenge_is_derived`: one context, one share and one recomputed commitment have one
  challenge. `two_challenges_open`: responses to two challenges on one commitment give
  `image(s − s') ≡ (c − c') · (vk, y)`. `opening_and_key_differ_by_kernel`: against a key
  `vk ≡ Aᵀ K + e` the difference `(s_K − (c − c') K, s_e − (c − c') e)` is in the kernel of
  `(K, e) ↦ Aᵀ K + e` modulo `2^64`, and when it is zero `relaxed_share_relation` gives
  `(c − c') · (y − ⟨B, K⟩) ≡ s_E`. That is a statement about the product with `c − c'`, whose
  coefficients sum to an even number, and it does not bound `y − ⟨B, K⟩`:
* `tooth_moved_share_accepted`: for every hash, every request and every honest witness, the share
  with `2^63` added to every coefficient is accepted with the honest response, from the commitment
  moved by `2^63` in its last row. A challenge of 23 signed positions times the constant `2^63` is
  the constant `2^63` modulo `2^64` (`product_half`), so the move cancels in the recomputed
  commitment whatever the challenge is. `moved_share_does_not_open`: that share is not within the
  seat's noise of `⟨B, K⟩`.
* `roundBit_moved`, `clear_moved`: moving a coefficient by `2^63` flips the bit it rounds to and
  leaves the reader's guard as it was. So one seat of a quorum turns every bit of the reader's
  output and no check of `toprf::v4` refuses.
* `tooth_noise_above_the_radius_accepted`: with masks of zero, a share whose noise is `2^51` in
  absolute value is accepted, while the radius the reader's guard uses for the largest committee
  is below `2^34`.
* `ShareOpens` is what a check of a share has to establish: `y ≡ ⟨B, k⟩ + E` with `|E| ≤ 2^30`.
  `quorum_lookup_correct`: when every share of a quorum opens so against keys that sum to the
  committee's, a coefficient that the guard accepts rounds to the bit of the noiseless function,
  whoever made the shares. `no_equivocation`: two readers of one input, with any two quorums whose
  shares open, round alike. `two_keys_differ_by_kernel`: a proof that opens `vk` exactly opens the
  dealt key, or the difference of the two keys is a named vector of the kernel.

`moved_share_witness` inhabits the premises of the teeth together with concrete values.
The proof system that gives `ShareOpens` is not in this module.
-/

namespace PanZk.Zkvm.ObliviousDirectoryShareSound

open PanZk.Zkvm.ObliviousDirectoryLookup
open PanZk.Zkvm.ObliviousDirectoryLookup.Request

set_option autoImplicit false

/-! ## The map `(K, e, E) ↦ (Aᵀ K + e, ⟨B, K⟩ + E)` -/

/-- Key, key error and noise: the shape of a witness, of the masks and of the responses. -/
structure Parts where
  key : Vec
  err : Vec
  noise : Poly

def Parts.zero : Parts := ⟨fun _ _ => 0, fun _ _ => 0, fun _ => 0⟩

/-- `m + c · w` over the integers modulo `X^256 + 1`: the Rust `response`. -/
def respond (m : Parts) (c : Poly) (w : Parts) : Parts :=
  ⟨fun i => fun a => m.key i a + product c (w.key i) a,
   fun j => fun a => m.err j a + product c (w.err j) a,
   fun a => m.noise a + product c w.noise a⟩

def Parts.sub (s t : Parts) : Parts :=
  ⟨fun i a => s.key i a - t.key i a, fun j a => s.err j a - t.err j a,
   fun a => s.noise a - t.noise a⟩

/-- Column `j` of the matrix: the row of `Aᵀ`. -/
def col (A : Mat) (j : Fin 12) : Vec := fun i => A i j

/-- `⟨u, k⟩ + x`. -/
def row (u k : Vec) (x : Poly) : Poly := fun a => inner u k a + x a

theorem inner_add_right (u k k' : Vec) (a : Coeff) :
    inner u (fun i b => k i b + k' i b) a = inner u k a + inner u k' a := by
  show sumQuorum (List.finRange 12) (fun i => product (u i) (fun b => k i b + k' i b) a) =
    sumQuorum (List.finRange 12) (fun i => product (u i) (k i) a) +
      sumQuorum (List.finRange 12) (fun i => product (u i) (k' i) a)
  rw [← sumQuorum_add]
  exact sumQuorum_congr _ _ _ (fun i _ => product_add_right (u i) (k i) (k' i) a)

/-- A challenge passes through an inner product: `c · ⟨u, k⟩ = ⟨u, c · k⟩`. -/
theorem inner_scale (c : Poly) (u k : Vec) (a : Coeff) :
    product c (inner u k) a = inner u (fun i => product c (k i)) a := by
  have h1 := product_sum_right (List.finRange 12) c (fun i => product (u i) (k i)) a
  have h2 : sumQuorum (List.finRange 12) (fun i => product c (product (u i) (k i)) a) =
      sumQuorum (List.finRange 12) (fun i => product (u i) (product c (k i)) a) :=
    sumQuorum_congr _ _ _ (fun i _ =>
      (product_assoc c (u i) (k i) a).symm.trans (product_rotate c (u i) (k i) a))
  exact h1.trans h2

theorem row_add (u k k' : Vec) (x x' : Poly) (a : Coeff) :
    row u (fun i b => k i b + k' i b) (fun b => x b + x' b) a = row u k x a + row u k' x' a := by
  have h := inner_add_right u k k' a
  show inner u (fun i b => k i b + k' i b) a + (x a + x' a) =
    (inner u k a + x a) + (inner u k' a + x' a)
  omega

theorem row_sub (u k k' : Vec) (x x' : Poly) (a : Coeff) :
    row u (fun i b => k i b - k' i b) (fun b => x b - x' b) a = row u k x a - row u k' x' a := by
  have h : row u (fun i b => k i b - k' i b + k' i b) (fun b => x b - x' b + x' b) a =
      row u (fun i b => k i b - k' i b) (fun b => x b - x' b) a + row u k' x' a :=
    row_add u (fun i b => k i b - k' i b) k' (fun b => x b - x' b) x' a
  have ek : (fun i b => k i b - k' i b + k' i b) = k :=
    funext fun i => funext fun b => Int.sub_add_cancel _ _
  have ex : (fun b => x b - x' b + x' b) = x := funext fun b => Int.sub_add_cancel _ _
  rw [ek, ex] at h
  omega

theorem row_scale (c : Poly) (u k : Vec) (x : Poly) (a : Coeff) :
    product c (row u k x) a = row u (fun i => product c (k i)) (product c x) a := by
  have h := product_add_right c (inner u k) x a
  have h' := inner_scale c u k a
  show product c (fun b => inner u k b + x b) a =
    inner u (fun i => product c (k i)) a + product c x a
  omega

/-- A row of a response is the row of the mask plus the challenge times the row of the witness. -/
theorem row_respond (u mk wk : Vec) (mx wx : Poly) (c : Poly) (a : Coeff) :
    row u (fun i b => mk i b + product c (wk i) b) (fun b => mx b + product c wx b) a =
      row u mk mx a + product c (row u wk wx) a := by
  have h1 : row u (fun i b => mk i b + product c (wk i) b) (fun b => mx b + product c wx b) a =
      row u mk mx a + row u (fun i => product c (wk i)) (product c wx) a :=
    row_add u mk (fun i => product c (wk i)) mx (product c wx) a
  have h2 := row_scale c u wk wx a
  rw [h2]
  exact h1

theorem product_sub_left (c c' t : Poly) (a : Coeff) :
    product (fun b => c b - c' b) t a = product c t a - product c' t a := by
  have h : product (fun b => c b - c' b + c' b) t a =
      product (fun b => c b - c' b) t a + product c' t a :=
    product_add_left (fun b => c b - c' b) c' t a
  have e : (fun b => c b - c' b + c' b) = c := funext fun b => Int.sub_add_cancel _ _
  rw [e] at h
  omega

theorem product_sub_right (c t t' : Poly) (a : Coeff) :
    product c (fun b => t b - t' b) a = product c t a - product c t' a := by
  have h1 := product_comm c (fun b => t b - t' b) a
  have h2 := product_sub_left t t' c a
  have h3 := product_comm t c a
  have h4 := product_comm t' c a
  omega

/-- Twelve key rows and the share row: a commitment, or the public values `(vk, y)`. -/
structure Image where
  vk : Vec
  y : Poly

/-- `(Aᵀ K + e, ⟨B, K⟩ + E)` before reduction: the Rust `image`. -/
def image (A : Mat) (B : Vec) (x : Parts) : Image :=
  ⟨fun j => row (col A j) x.key (x.err j), row B x.key x.noise⟩

/-- The same residues modulo `2^64`. -/
def Image.same (s t : Image) : Prop :=
  (∀ j a, s.vk j a % (q : Int) = t.vk j a % (q : Int)) ∧ ∀ a, s.y a % (q : Int) = t.y a % (q : Int)

/-- The representatives that are hashed. -/
def Image.reduce (s : Image) : Image :=
  ⟨fun j a => s.vk j a % (q : Int), fun a => s.y a % (q : Int)⟩

theorem reduce_eq_of_same {s t : Image} (h : s.same t) : s.reduce = t.reduce := by
  have h1 : (fun j a => s.vk j a % (q : Int)) = fun j a => t.vk j a % (q : Int) :=
    funext fun j => funext fun a => h.1 j a
  have h2 : (fun a => s.y a % (q : Int)) = fun a => t.y a % (q : Int) := funext fun a => h.2 a
  show Image.mk (fun j a => s.vk j a % (q : Int)) (fun a => s.y a % (q : Int)) =
    Image.mk (fun j a => t.vk j a % (q : Int)) (fun a => t.y a % (q : Int))
  rw [h1, h2]

def Image.scale (c : Poly) (t : Image) : Image := ⟨fun j => product c (t.vk j), product c t.y⟩

def Image.sub (s t : Image) : Image := ⟨fun j a => s.vk j a - t.vk j a, fun a => s.y a - t.y a⟩

/-- What the verifier hashes: `image(s) − c · (vk, y)` modulo `2^64`. -/
def recommit (A : Mat) (B : Vec) (target : Image) (c : Poly) (s : Parts) : Image :=
  ((image A B s).sub (target.scale c)).reduce

/-! ## The verifier -/

/-- The limit of a key or key-error coefficient of a response, and of a noise coefficient. -/
structure Limits where
  key : Nat
  noise : Nat

/-- The Rust `bounds` as `in_range` uses them, for a seat that belongs to `n` subsets:
`n · (2^26 − 23)` and `2^56 − 23 · 2^30`. -/
def limits (n : Nat) : Limits := ⟨n * 67108841, 72057569341865984⟩

theorem limits_formula : 67108841 = 2 ^ 26 - 23 ∧ 72057569341865984 = 2 ^ 56 - 23 * 2 ^ 30 := by
  decide

def Parts.within (s : Parts) (l : Limits) : Prop :=
  (∀ i, short (s.key i) l.key) ∧ (∀ j, short (s.err j) l.key) ∧ short s.noise l.noise

/-- Coefficients in `{-1, 0, 1}`, 23 of them nonzero. -/
def challengeOk (c : Poly) : Prop := short c 1 ∧ weight c = 23

/-- The Rust `share::verify`. `chal` is the hash; `ctx` stands for the request, the quorum and the
seat, and the share `target.y` is hashed with them. -/
def accepts {Ctx : Type} (chal : Ctx → Poly → Image → Poly) (A : Mat) (B : Vec) (ctx : Ctx)
    (lim : Limits) (target : Image) (c : Poly) (s : Parts) : Prop :=
  s.within lim ∧ challengeOk c ∧ chal ctx target.y (recommit A B target c s) = c

/-! ## An honest response is accepted -/

theorem recommit_respond (A : Mat) (B : Vec) (target : Image) (m w : Parts) (c : Poly)
    (hw : target.same (image A B w)) :
    recommit A B target c (respond m c w) = (image A B m).reduce := by
  show ((image A B (respond m c w)).sub (target.scale c)).reduce = (image A B m).reduce
  apply reduce_eq_of_same
  refine ⟨fun j a => ?_, fun a => ?_⟩
  · have h1 := row_respond (col A j) m.key w.key (m.err j) (w.err j) c a
    have h2 := product_emod_right (q : Int) c (target.vk j) (row (col A j) w.key (w.err j))
      (hw.1 j) a
    show (row (col A j) (fun i b => m.key i b + product c (w.key i) b)
        (fun b => m.err j b + product c (w.err j) b) a - product c (target.vk j) a) % (q : Int) =
      row (col A j) m.key (m.err j) a % (q : Int)
    rw [h1]
    have hq : (q : Int) = ((2 ^ 64 : Nat) : Int) := rfl
    rw [hq] at h2 ⊢
    omega
  · have h1 := row_respond B m.key w.key m.noise w.noise c a
    have h2 := product_emod_right (q : Int) c target.y (row B w.key w.noise) hw.2 a
    show (row B (fun i b => m.key i b + product c (w.key i) b)
        (fun b => m.noise b + product c w.noise b) a - product c target.y a) % (q : Int) =
      row B m.key m.noise a % (q : Int)
    rw [h1]
    have hq : (q : Int) = ((2 ^ 64 : Nat) : Int) := rfl
    rw [hq] at h2 ⊢
    omega

/-- Completeness. The challenge is the hash of the masks' image, and the response `m + c · w` of a
witness of `(vk, y)` is accepted when it is within the limits. -/
theorem share_complete {Ctx : Type} (chal : Ctx → Poly → Image → Poly) (A : Mat) (B : Vec)
    (ctx : Ctx) (lim : Limits) (target : Image) (m w : Parts)
    (hw : target.same (image A B w))
    (hc : challengeOk (chal ctx target.y (image A B m).reduce))
    (hr : (respond m (chal ctx target.y (image A B m).reduce) w).within lim) :
    accepts chal A B ctx lim target (chal ctx target.y (image A B m).reduce)
      (respond m (chal ctx target.y (image A B m).reduce) w) := by
  refine ⟨hr, hc, ?_⟩
  rw [recommit_respond A B target m w _ hw]

/-! ## What two challenges on one commitment give -/

/-- One context, one share and one recomputed commitment have one challenge. -/
theorem accepted_challenge_is_derived {Ctx : Type} (chal : Ctx → Poly → Image → Poly) (A : Mat)
    (B : Vec) (ctx : Ctx) (lim : Limits) (target : Image) (c c' : Poly) (s s' : Parts)
    (h : accepts chal A B ctx lim target c s) (h' : accepts chal A B ctx lim target c' s')
    (same : recommit A B target c s = recommit A B target c' s') : c = c' :=
  h.2.2.symm.trans ((congrArg (chal ctx target.y) same).trans h'.2.2)

/-- Responses to two challenges with one recomputed commitment: their difference maps to the
difference of the challenges times `(vk, y)`. -/
theorem two_challenges_open (A : Mat) (B : Vec) (target : Image) (c c' : Poly) (s s' : Parts)
    (h : recommit A B target c s = recommit A B target c' s') :
    (image A B (s.sub s')).same (target.scale (fun a => c a - c' a)) := by
  have hv := congrArg Image.vk h
  have hy := congrArg Image.y h
  refine ⟨fun j a => ?_, fun a => ?_⟩
  · have e : (row (col A j) s.key (s.err j) a - product c (target.vk j) a) % (q : Int) =
        (row (col A j) s'.key (s'.err j) a - product c' (target.vk j) a) % (q : Int) :=
      congrFun (congrFun hv j) a
    have r := row_sub (col A j) s.key s'.key (s.err j) (s'.err j) a
    have p := product_sub_left c c' (target.vk j) a
    show row (col A j) (fun i b => s.key i b - s'.key i b) (fun b => s.err j b - s'.err j b) a %
        (q : Int) = product (fun b => c b - c' b) (target.vk j) a % (q : Int)
    rw [r, p]
    have hq : (q : Int) = ((2 ^ 64 : Nat) : Int) := rfl
    rw [hq] at e ⊢
    omega
  · have e : (row B s.key s.noise a - product c target.y a) % (q : Int) =
        (row B s'.key s'.noise a - product c' target.y a) % (q : Int) := congrFun hy a
    have r := row_sub B s.key s'.key s.noise s'.noise a
    have p := product_sub_left c c' target.y a
    show row B (fun i b => s.key i b - s'.key i b) (fun b => s.noise b - s'.noise b) a %
        (q : Int) = product (fun b => c b - c' b) target.y a % (q : Int)
    rw [r, p]
    have hq : (q : Int) = ((2 ^ 64 : Nat) : Int) := rfl
    rw [hq] at e ⊢
    omega

/-- The two responses of one honest prover to two challenges recompute one commitment, and their
difference is the difference of the challenges times the witness: the premise of
`two_challenges_open` and of `relaxed_share_relation` is met. -/
theorem honest_two_challenges (A : Mat) (B : Vec) (target : Image) (m w : Parts) (c c' : Poly)
    (hw : target.same (image A B w)) :
    recommit A B target c (respond m c w) = recommit A B target c' (respond m c' w) ∧
      ∀ i b, ((respond m c w).sub (respond m c' w)).key i b =
        product (fun a => c a - c' a) (w.key i) b := by
  refine ⟨(recommit_respond A B target m w c hw).trans
    (recommit_respond A B target m w c' hw).symm, fun i b => ?_⟩
  have p := product_sub_left c c' (w.key i) b
  show (m.key i b + product c (w.key i) b) - (m.key i b + product c' (w.key i) b) =
    product (fun a => c a - c' a) (w.key i) b
  omega

/-- `(dk, de)` is in the kernel of `(K, e) ↦ Aᵀ K + e` modulo `2^64`. -/
def Kernel (A : Mat) (dk de : Vec) : Prop :=
  ∀ j a, row (col A j) dk (de j) a % (q : Int) = 0

/-- An opening of `cbar · vk` and a key of `vk` differ, after the key is multiplied by `cbar`, by a
vector of the kernel. The vector is named; that it is zero when it is short is the hardness of
finding short vectors of that kernel and is not stated here. -/
theorem opening_and_key_differ_by_kernel (A : Mat) (vk : Vec) (cbar : Poly) (sk se K e : Vec)
    (hs : ∀ j a, row (col A j) sk (se j) a % (q : Int) = product cbar (vk j) a % (q : Int))
    (hk : ∀ j a, vk j a % (q : Int) = row (col A j) K (e j) a % (q : Int)) :
    Kernel A (fun i b => sk i b - product cbar (K i) b)
      (fun j b => se j b - product cbar (e j) b) := by
  intro j a
  have r : row (col A j) (fun i b => sk i b - product cbar (K i) b)
      (fun b => se j b - product cbar (e j) b) a =
      row (col A j) sk (se j) a - row (col A j) (fun i => product cbar (K i)) (product cbar (e j)) a :=
    row_sub (col A j) sk (fun i => product cbar (K i)) (se j) (product cbar (e j)) a
  have sc := row_scale cbar (col A j) K (e j) a
  have pe := product_emod_right (q : Int) cbar (vk j) (row (col A j) K (e j)) (hk j) a
  have h := hs j a
  show row (col A j) (fun i b => sk i b - product cbar (K i) b)
    (fun b => se j b - product cbar (e j) b) a % (q : Int) = 0
  rw [r]
  have hq : (q : Int) = ((2 ^ 64 : Nat) : Int) := rfl
  rw [hq] at pe h ⊢
  omega

/-- Two keys of one `vk` differ by a vector of the kernel. For a proof that opens `vk` exactly: the
key a seat proves its share with and the key that was dealt are equal, or their difference is a
named vector of the kernel as short as twice the keys' bound. -/
theorem two_keys_differ_by_kernel (A : Mat) (vk : Vec) (K e K' e' : Vec)
    (h : ∀ j a, vk j a % (q : Int) = row (col A j) K (e j) a % (q : Int))
    (h' : ∀ j a, vk j a % (q : Int) = row (col A j) K' (e' j) a % (q : Int)) :
    Kernel A (fun i b => K i b - K' i b) (fun j b => e j b - e' j b) := by
  intro j a
  have r := row_sub (col A j) K K' (e j) (e' j) a
  have h1 := h j a
  have h2 := h' j a
  show row (col A j) (fun i b => K i b - K' i b) (fun b => e j b - e' j b) a % (q : Int) = 0
  rw [r]
  have hq : (q : Int) = ((2 ^ 64 : Nat) : Int) := rfl
  rw [hq] at h1 h2 ⊢
  omega

/-- When the opened key is `cbar` times the seat's key, the share satisfies
`cbar · (y − ⟨B, K⟩) ≡ s_E`: a bound on the product with `cbar`. -/
theorem relaxed_share_relation (B : Vec) (y : Poly) (cbar : Poly) (sk : Vec) (sE : Poly) (K : Vec)
    (hs : ∀ a, row B sk sE a % (q : Int) = product cbar y a % (q : Int))
    (hK : ∀ i b, sk i b = product cbar (K i) b) :
    ∀ a, product cbar (fun b => y b - inner B K b) a % (q : Int) = sE a % (q : Int) := by
  intro a
  have ek : sk = fun i => product cbar (K i) := funext fun i => funext fun b => hK i b
  have h := hs a
  rw [ek] at h
  have h' : (inner B (fun i => product cbar (K i)) a + sE a) % (q : Int) =
      product cbar y a % (q : Int) := h
  have p := product_sub_right cbar y (inner B K) a
  have sc := inner_scale cbar B K a
  rw [p]
  have hq : (q : Int) = ((2 ^ 64 : Nat) : Int) := rfl
  rw [hq] at h' ⊢
  omega

/-! ## A share moved by `2^63` in every coefficient is accepted -/

/-- `2^63` in every coefficient. -/
def half : Poly := fun _ => 2 ^ 63

theorem twist_half (j a : Coeff) :
    twist half j a = if j.val ≤ a.val then 2 ^ 63 else -(2 ^ 63) := rfl

theorem weight_cast (K : Int) (p : Poly) : ∀ l : List Coeff,
    sumQuorum l (fun j => K * ((p j).natAbs : Int)) =
      K * ((l.foldr (fun j total => (p j).natAbs + total) 0 : Nat) : Int)
  | [] => by
    show (0 : Int) = K * ((0 : Nat) : Int)
    simp
  | j :: l => by
    show K * ((p j).natAbs : Int) + sumQuorum l (fun j => K * ((p j).natAbs : Int)) =
      K * (((p j).natAbs + l.foldr (fun j total => (p j).natAbs + total) 0 : Nat) : Int)
    rw [weight_cast K p l, Int.natCast_add, Int.mul_add]

/-- A challenge times the constant `2^63` is the constant `2^63` modulo `2^64` (`c · h ≡ 23 h ≡ h`
for `h = 2^63 (1 + X + … + X^255)`): each of its 23 signed positions contributes `±2^63`, which is
`2^63`, and 23 is odd. -/
theorem product_half (c : Poly) (hc : challengeOk c) (a : Coeff) :
    product c half a % (q : Int) = 2 ^ 63 := by
  have term : ∀ j ∈ List.finRange 256,
      (c j * twist half j a) % (q : Int) = ((2 : Int) ^ 63 * ((c j).natAbs : Int)) % (q : Int) := by
    intro j _
    have hs : (c j).natAbs ≤ 1 := hc.1 j
    have hq : (q : Int) = ((2 ^ 64 : Nat) : Int) := rfl
    rw [twist_half, hq]
    split <;> omega
  have total := sumQuorum_emod_congr (q : Int) (List.finRange 256)
    (fun j => c j * twist half j a) (fun j => (2 : Int) ^ 63 * ((c j).natAbs : Int)) term
  have cast := weight_cast ((2 : Int) ^ 63) c (List.finRange 256)
  have hw : ((List.finRange 256).foldr (fun j total => (c j).natAbs + total) 0 : Nat) = 23 := hc.2
  rw [hw] at cast
  show sumQuorum (List.finRange 256) (fun j => c j * twist half j a) % (q : Int) = 2 ^ 63
  rw [total, cast]
  have hq : (q : Int) = ((2 ^ 64 : Nat) : Int) := rfl
  rw [hq]
  omega

/-- The public values with the share moved by `2^63` in every coefficient. As a commitment: the
masks' image moved so in its last row. -/
def Image.moved (t : Image) : Image := ⟨t.vk, fun a => t.y a + half a⟩

theorem moved_share_recommits (A : Mat) (B : Vec) (target : Image) (m w : Parts) (c : Poly)
    (hw : target.same (image A B w)) (hc : challengeOk c) :
    recommit A B target.moved c (respond m c w) = ((image A B m).moved).reduce := by
  show ((image A B (respond m c w)).sub (target.moved.scale c)).reduce =
    ((image A B m).moved).reduce
  apply reduce_eq_of_same
  refine ⟨fun j a => ?_, fun a => ?_⟩
  · have h1 := row_respond (col A j) m.key w.key (m.err j) (w.err j) c a
    have h2 := product_emod_right (q : Int) c (target.vk j) (row (col A j) w.key (w.err j))
      (hw.1 j) a
    show (row (col A j) (fun i b => m.key i b + product c (w.key i) b)
        (fun b => m.err j b + product c (w.err j) b) a - product c (target.vk j) a) % (q : Int) =
      row (col A j) m.key (m.err j) a % (q : Int)
    rw [h1]
    have hq : (q : Int) = ((2 ^ 64 : Nat) : Int) := rfl
    rw [hq] at h2 ⊢
    omega
  · have h1 := row_respond B m.key w.key m.noise w.noise c a
    have h2 := product_emod_right (q : Int) c target.y (row B w.key w.noise) hw.2 a
    have h3 := product_add_right c target.y half a
    have h4 := product_half c hc a
    have hh : half a = 2 ^ 63 := rfl
    show (row B (fun i b => m.key i b + product c (w.key i) b)
        (fun b => m.noise b + product c w.noise b) a -
          product c (fun b => target.y b + half b) a) % (q : Int) =
      (row B m.key m.noise a + half a) % (q : Int)
    rw [h1, h3, hh]
    have hq : (q : Int) = ((2 ^ 64 : Nat) : Int) := rfl
    rw [hq] at h2 h4 ⊢
    omega

/-- For every hash, request and witness of `(vk, y)`: the share `y + 2^63` in every coefficient is
accepted with the honest response `m + c · w`, where `c` is the hash of the masks' image moved by
`2^63` in its last row. The seat needs nothing but its own key. -/
#tooth tooth_moved_share_accepted : ∀ {Ctx : Type} (chal : Ctx → Poly → Image → Poly) (A : Mat)
    (B : Vec) (ctx : Ctx) (lim : Limits) (target : Image) (m w : Parts),
    target.same (image A B w) →
    challengeOk (chal ctx target.moved.y ((image A B m).moved).reduce) →
    (respond m (chal ctx target.moved.y ((image A B m).moved).reduce) w).within lim →
    accepts chal A B ctx lim target.moved (chal ctx target.moved.y ((image A B m).moved).reduce)
      (respond m (chal ctx target.moved.y ((image A B m).moved).reduce) w) := by
  intro Ctx chal A B ctx lim target m w hw hc hr
  refine ⟨hr, hc, ?_⟩
  rw [moved_share_recommits A B target m w _ hw hc]

/-! ## What the move does to the reader -/

/-- Moving a coefficient by `2^63` flips the bit it rounds to. -/
theorem roundBit_moved (z : Nat) : roundBit (z + 2 ^ 63) = !roundBit z := by
  have key : (2 ^ 62 ≤ (z + 2 ^ 63) % 2 ^ 64 ∧ (z + 2 ^ 63) % 2 ^ 64 < 3 * 2 ^ 62) ↔
      ¬(2 ^ 62 ≤ z % 2 ^ 64 ∧ z % 2 ^ 64 < 3 * 2 ^ 62) := by
    constructor
    · intro h h'
      omega
    · intro h
      omega
  by_cases hP : (2 ^ 62 ≤ z % 2 ^ 64 ∧ z % 2 ^ 64 < 3 * 2 ^ 62)
  · have hn : ¬(2 ^ 62 ≤ (z + 2 ^ 63) % 2 ^ 64 ∧ (z + 2 ^ 63) % 2 ^ 64 < 3 * 2 ^ 62) :=
      fun h' => (key.mp h') hP
    have a : roundBit z = true := decide_eq_true hP
    have b : roundBit (z + 2 ^ 63) = false := decide_eq_false hn
    calc roundBit (z + 2 ^ 63) = false := b
      _ = !true := rfl
      _ = !roundBit z := by rw [a]
  · have hy := key.mpr hP
    have a : roundBit z = false := decide_eq_false hP
    have b : roundBit (z + 2 ^ 63) = true := decide_eq_true hy
    calc roundBit (z + 2 ^ 63) = true := b
      _ = !false := rfl
      _ = !roundBit z := by rw [a]

/-- The reader's guard does not see the move. -/
theorem clear_moved (z radius : Nat) : clear (z + 2 ^ 63) radius ↔ clear z radius := by
  constructor
  · intro h
    have hu := (clear_def _ _).mp h
    apply (clear_def _ _).mpr
    omega
  · intro h
    have hu := (clear_def _ _).mp h
    apply (clear_def _ _).mpr
    omega

/-! ## What a check of a share has to establish -/

/-- The share is `⟨B, k⟩` plus a noise within the seat's bound `2^30`, modulo `2^64`. -/
def ShareOpens (B k : Vec) (y : Poly) : Prop :=
  ∃ E : Poly, short E (2 ^ 30) ∧ ∀ a, y a % (q : Int) = (inner B k a + E a) % (q : Int)

/-- The moved share of an honest seat is not within the seat's noise of `⟨B, K⟩`. -/
theorem moved_share_does_not_open (A : Mat) (B : Vec) (target : Image) (w : Parts)
    (hw : target.same (image A B w)) (hn : short w.noise (2 ^ 30)) :
    ¬ShareOpens B w.key target.moved.y := by
  rintro ⟨E, hE, hy⟩
  have h1 : (target.y 0 + 2 ^ 63) % (q : Int) = (inner B w.key 0 + E 0) % (q : Int) := hy 0
  have h2 : target.y 0 % (q : Int) = (inner B w.key 0 + w.noise 0) % (q : Int) := hw.2 0
  have e1 : (E 0).natAbs ≤ 2 ^ 30 := hE 0
  have e2 : (w.noise 0).natAbs ≤ 2 ^ 30 := hn 0
  have hq : (q : Int) = ((2 ^ 64 : Nat) : Int) := rfl
  rw [hq] at h1 h2
  omega

theorem opened_sum (B : Vec) : ∀ seats : List (Vec × Poly),
    (∀ s ∈ seats, ShareOpens B s.1 s.2) →
    ∃ smudges : List Poly, smudges.length = seats.length ∧ (∀ p ∈ smudges, short p (2 ^ 30)) ∧
      ∀ a, (sumQuorum seats fun s => s.2 a) % (q : Int) =
        ((sumQuorum seats fun s => inner B s.1 a) + sumQuorum smudges fun p => p a) % (q : Int)
  | [], _ => ⟨[], rfl, fun _ hp => absurd hp List.not_mem_nil, fun _ => rfl⟩
  | s :: rest, h => by
    obtain ⟨E, hE, hy⟩ := h s List.mem_cons_self
    obtain ⟨sm, hl, hs, hsum⟩ := opened_sum B rest (fun t ht => h t (List.mem_cons_of_mem _ ht))
    refine ⟨E :: sm, by simp [hl], ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hE
      · exact hs p hp'
    · intro a
      have h1 := hy a
      have h2 := hsum a
      show (s.2 a + sumQuorum rest (fun s => s.2 a)) % (q : Int) =
        ((inner B s.1 a + sumQuorum rest (fun s => inner B s.1 a)) +
          (E a + sumQuorum sm (fun p => p a))) % (q : Int)
      have hq : (q : Int) = ((2 ^ 64 : Nat) : Int) := rfl
      rw [hq] at h1 h2 ⊢
      omega

/-- The lookup against seats that may not be honest. The reader holds a valid request. `seats` are
the quorum's shares with the key each seat answers for; those keys sum to the committee's key
(every subset is answered once), and every share opens. Then a coefficient that the guard accepts
rounds to the bit of the noiseless function. -/
theorem quorum_lookup_correct {X : Type} {A : Mat} {H : X → Vec} {B : Vec} {w : Opening X}
    (hw : valid A H B w) (ss : List Subshare) (pk : Vec)
    (hpk : ∀ j a, pk j a % (q : Int) =
      ((sumQuorum (List.finRange 12) fun i => product (A i j) (keySum ss i) a) +
        errSum ss j a) % (q : Int))
    (seats : List (Vec × Poly))
    (cover : ∀ i b, sumQuorum seats (fun s => s.1 i b) = keySum ss i b)
    (opened : ∀ s ∈ seats, ShareOpens B s.1 s.2)
    (a : Coeff) (u : Nat)
    (hu : (u : Int) = ((sumQuorum seats fun s => s.2 a) - inner w.r pk a) % (q : Int))
    (hc : clear u (radius ss.length seats.length)) :
    roundBit u = prf H (keySum ss) w.x a := by
  obtain ⟨smudges, hl, hs, hsum⟩ := opened_sum B seats opened
  have hk : (fun i b => sumQuorum seats (fun s => s.1 i b)) = keySum ss :=
    funext fun i => funext fun b => cover i b
  have hin : inner B (fun i b => sumQuorum seats (fun s => s.1 i b)) a =
      sumQuorum seats (fun s => inner B s.1 a) := inner_sum_right seats B (fun s => s.1) a
  rw [hk] at hin
  have h1 := hsum a
  rw [← hin] at h1
  rw [← hl] at hc
  apply lookup_correct hw ss smudges hs pk hpk a u ?_ hc
  have hq : (q : Int) = ((2 ^ 64 : Nat) : Int) := rfl
  rw [hq] at h1 hu ⊢
  omega

/-- Two readers of one input, each with a valid request of its own and a quorum whose shares open,
round every coefficient that both guards accept to the same bit. -/
theorem no_equivocation {X : Type} {A : Mat} {H : X → Vec} {B B' : Vec} {w w' : Opening X}
    (hw : valid A H B w) (hw' : valid A H B' w') (same : w.x = w'.x)
    (ss : List Subshare) (pk : Vec)
    (hpk : ∀ j a, pk j a % (q : Int) =
      ((sumQuorum (List.finRange 12) fun i => product (A i j) (keySum ss i) a) +
        errSum ss j a) % (q : Int))
    (seats seats' : List (Vec × Poly))
    (cover : ∀ i b, sumQuorum seats (fun s => s.1 i b) = keySum ss i b)
    (cover' : ∀ i b, sumQuorum seats' (fun s => s.1 i b) = keySum ss i b)
    (opened : ∀ s ∈ seats, ShareOpens B s.1 s.2)
    (opened' : ∀ s ∈ seats', ShareOpens B' s.1 s.2)
    (a : Coeff) (u u' : Nat)
    (hu : (u : Int) = ((sumQuorum seats fun s => s.2 a) - inner w.r pk a) % (q : Int))
    (hu' : (u' : Int) = ((sumQuorum seats' fun s => s.2 a) - inner w'.r pk a) % (q : Int))
    (hc : clear u (radius ss.length seats.length))
    (hc' : clear u' (radius ss.length seats'.length)) :
    roundBit u = roundBit u' := by
  have e := quorum_lookup_correct hw ss pk hpk seats cover opened a u hu hc
  have e' := quorum_lookup_correct hw' ss pk hpk seats' cover' opened' a u' hu' hc'
  rw [same] at e
  exact e.trans e'.symm

/-! ## The noise that is accepted, against the radius the guard uses -/

theorem product_weight_le (c E : Poly) {b : Nat} (hE : short E b) (a : Coeff) :
    (product c E a).natAbs ≤ weight c * b := by
  have aux : ∀ l : List Coeff,
      (sumQuorum l fun j => c j * twist E j a).natAbs ≤
        l.foldr (fun j total => (c j).natAbs + total) (0 : Nat) * b := by
    intro l
    induction l with
    | nil => simp [sumQuorum]
    | cons j l ih =>
      have hp := natAbs_mul_le (Nat.le_refl (c j).natAbs) (twist_short hE j a)
      have tri := Int.natAbs_add_le (c j * twist E j a) (sumQuorum l fun j => c j * twist E j a)
      show (c j * twist E j a + sumQuorum l (fun j => c j * twist E j a)).natAbs ≤
        ((c j).natAbs + l.foldr (fun j total => (c j).natAbs + total) (0 : Nat)) * b
      rw [Nat.add_mul]
      exact Nat.le_trans tri (Nat.add_le_add hp ih)
  exact aux _

/-- With masks of zero the response is the challenge times the witness, and it is within the
limits for keys within `n` and a noise within `2^51`. -/
theorem zero_respond_within (c : Poly) (hc : challengeOk c) (w : Parts) (n : Nat)
    (hk : ∀ i, short (w.key i) n) (he : ∀ j, short (w.err j) n) (hn : short w.noise (2 ^ 51)) :
    (respond Parts.zero c w).within (limits n) := by
  have wt : weight c = 23 := hc.2
  refine ⟨?_, ?_, ?_⟩
  · intro i a
    have h := product_weight_le c (w.key i) (hk i) a
    rw [wt] at h
    show (0 + product c (w.key i) a).natAbs ≤ n * 67108841
    rw [Int.zero_add]
    omega
  · intro j a
    have h := product_weight_le c (w.err j) (he j) a
    rw [wt] at h
    show (0 + product c (w.err j) a).natAbs ≤ n * 67108841
    rw [Int.zero_add]
    omega
  · intro a
    have h := product_weight_le c w.noise hn a
    rw [wt] at h
    show (0 + product c w.noise a).natAbs ≤ 72057569341865984
    rw [Int.zero_add]
    omega

/-- A share with keys within `n` and a noise of absolute value up to `2^51` is accepted (masks of
zero), and the radius of the reader's guard for the largest committee is below `2^34`. -/
#tooth tooth_noise_above_the_radius_accepted : ∀ {Ctx : Type} (chal : Ctx → Poly → Image → Poly)
    (A : Mat) (B : Vec) (ctx : Ctx) (n : Nat) (target : Image) (w : Parts),
    target.same (image A B w) →
    (∀ i, short (w.key i) n) → (∀ j, short (w.err j) n) → short w.noise (2 ^ 51) →
    challengeOk (chal ctx target.y (image A B Parts.zero).reduce) →
    accepts chal A B ctx (limits n) target (chal ctx target.y (image A B Parts.zero).reduce)
        (respond Parts.zero (chal ctx target.y (image A B Parts.zero).reduce) w) ∧
      radius 252 10 < 2 ^ 34 := by
  intro Ctx chal A B ctx n target w hw hk he hn hc
  exact ⟨share_complete chal A B ctx (limits n) target Parts.zero w hw hc
    (zero_respond_within _ hc w n hk he hn), by decide⟩

/-! ## One instance of the premises -/

/-- Twenty-three ones. -/
def firstOnes : Poly := fun j => if j.val < 23 then 1 else 0

theorem firstOnes_ok : challengeOk firstOnes := by
  refine ⟨?_, ?_⟩
  · intro j
    show (if j.val < 23 then (1 : Int) else 0).natAbs ≤ 1
    split <;> decide
  · decide +kernel

def zeroMat : Mat := fun _ _ _ => 0

def zeroVec : Vec := fun _ _ => 0

/-- The premises of `tooth_moved_share_accepted` and of `moved_share_does_not_open` hold together:
with the hash that returns `firstOnes`, the zero matrix, request, masks and witness, the moved
share is accepted and does not open. -/
theorem moved_share_witness :
    accepts (fun (_ : Unit) _ _ => firstOnes) zeroMat zeroVec () (limits 1)
        (image zeroMat zeroVec Parts.zero).moved firstOnes
        (respond Parts.zero firstOnes Parts.zero) ∧
      ¬ShareOpens zeroVec Parts.zero.key (image zeroMat zeroVec Parts.zero).moved.y := by
  have hsame : (image zeroMat zeroVec Parts.zero).same (image zeroMat zeroVec Parts.zero) :=
    ⟨fun _ _ => rfl, fun _ => rfl⟩
  have hr : (respond Parts.zero firstOnes Parts.zero).within (limits 1) :=
    zero_respond_within firstOnes firstOnes_ok Parts.zero 1
      (by intro i a; show (0 : Int).natAbs ≤ 1; simp)
      (by intro j a; show (0 : Int).natAbs ≤ 1; simp)
      (by intro a; show (0 : Int).natAbs ≤ 2 ^ 51; simp)
  exact ⟨tooth_moved_share_accepted (fun (_ : Unit) _ _ => firstOnes) zeroMat zeroVec ()
      (limits 1) (image zeroMat zeroVec Parts.zero) Parts.zero Parts.zero hsame firstOnes_ok hr,
    moved_share_does_not_open zeroMat zeroVec (image zeroMat zeroVec Parts.zero) Parts.zero hsame
      (by intro a; show (0 : Int).natAbs ≤ 2 ^ 30; simp)⟩

end PanZk.Zkvm.ObliviousDirectoryShareSound

#assert_std_axioms
  PanZk.Zkvm.ObliviousDirectoryShareSound.share_complete
  PanZk.Zkvm.ObliviousDirectoryShareSound.accepted_challenge_is_derived
  PanZk.Zkvm.ObliviousDirectoryShareSound.two_challenges_open
  PanZk.Zkvm.ObliviousDirectoryShareSound.honest_two_challenges
  PanZk.Zkvm.ObliviousDirectoryShareSound.opening_and_key_differ_by_kernel
  PanZk.Zkvm.ObliviousDirectoryShareSound.two_keys_differ_by_kernel
  PanZk.Zkvm.ObliviousDirectoryShareSound.relaxed_share_relation
  PanZk.Zkvm.ObliviousDirectoryShareSound.product_half
  PanZk.Zkvm.ObliviousDirectoryShareSound.tooth_moved_share_accepted
  PanZk.Zkvm.ObliviousDirectoryShareSound.roundBit_moved
  PanZk.Zkvm.ObliviousDirectoryShareSound.clear_moved
  PanZk.Zkvm.ObliviousDirectoryShareSound.moved_share_does_not_open
  PanZk.Zkvm.ObliviousDirectoryShareSound.quorum_lookup_correct
  PanZk.Zkvm.ObliviousDirectoryShareSound.no_equivocation
  PanZk.Zkvm.ObliviousDirectoryShareSound.tooth_noise_above_the_radius_accepted
  PanZk.Zkvm.ObliviousDirectoryShareSound.moved_share_witness
