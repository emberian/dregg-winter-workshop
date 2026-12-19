import Dsig.Verifier.ArxCSlots

/-! # The positions phase of `ArxCo`'s receiver, as a counted reduction

After the outer zerocheck (`Dsig.Compiler.ArxSkipSound.skipZerocheck`) the receiver
`Dsig.Verifier.ArxC.receive` holds, for every part `m`, values `fa_m`, `fb_m`, `fc_m` claimed to
be the extensions of the part's rows `A_m`, `B_m`, `C_m` at `(λ, r[..v_m])`. Its positions phase
reduces these claims to claims on the committed slot tables. This module states that phase as a
`Red` of `Dsig.Spine.IntMulSound` and proves it sound; `Dsig.Verifier.ArxCPosRun` proves that the
compiled receiver runs it.

## The rows of the zerocheck, from the slots

The rows of a part are determined by its instances' slots (`rowsOf`). Row `x = k' + 2^(kv-1) g`
holds constraints `2k'` and `2k' + 1` of the instances of group `g`: bit `j` is side `i` of
constraint `2k' + j / 64` at bit `(j % 64) % w` of instance `g 2^hv + (j % 64) / w`
(`hv = 1` when `w = 32`: two instances to a row). Constraint `k` is the advised op whose advice
index is `k`, or output `k - A` (`consSide`), its sides those of `ArxCSlots.sideB` and `outB`.

## The identity behind the phase

`tri_fin`: for such rows, `fa + γ fb + γ² fc` of a part is the extension over the instance
coordinates `r'` of `Σ_h f_h(slot of instance g 2^hv + h)`, `f_h` the weighed constraint sum
`ArxCSlots.fOf` at the bit weights of half `h` (`baseH`). With `ArxCSlots.fOf_affine` every
`f_h` is `f_h(0)` plus the slot's bits against the weights `Wt`, and `cube_eq` writes that as the
sum over the positions' cube of the products of the committed sub-slot tables' extensions in the
instance coordinates (`tA`, `tB`) with the weight tables (`wAt`, `wBt`).

## The reduction

`posRed c`, for a configuration `c` (program, slot positions, the parts' row variables, the
sub-slots' variables, the committed tables), from the outer phase's `(FinOut CF)`:

1. `gamRed`: one challenge `γ`; the `3M` claims `fa_m = A~`, `fb_m = B~`, `fc_m = C~` become
   one, `Σ_k γ^k (sent_k - true_k) = 0` (`ArxSkipSound.vpowRed`, `3M - 1` flips).
2. `tgtRed`: the target `Σ_m γ^(3m) (cst + fa_m + γ fb_m + γ² fc_m)` (`tgtC`); in characteristic
   two adding the constant `cst = Σ_h f_h(0)` is removing it, so the batched claim is the claim
   that the target is the positions sum (`gam_tgt`).
3. `posSc`: the sum-check of degree two over the `sa + hv` position variables of
   `Σ_m γ^(3m) (A~_m W_A + B~_m W_B)` (`scRed`, two flips a round).
4. `valRed`: the values `vA_m` (and `vB_m` when the slot is split) and the check
   `reduced + Σ_m vA_m (W_A~(ρ) γ^(3m)) + vB_m (W_B~(ρ) γ^(3m)) = 0`, with `W_A~(ρ)` and `W_B~(ρ)`
   as the receiver computes them (`wAS`, `wBS`, `zS`), leaving the claims `posOut`: `vA_m` is
   sub-slot A's table of part `m` at `ρ` and the instance coordinates, `vB_m` sub-slot B's at
   `ρ[..sbv + hv]` and the instance coordinates.

`posRed_sound`: sound from `posIn` (the outer phase's claims and that the rows are `rowsOf` of
the committed tables) to `posOut`. `fullRed_count`: `skipZerocheck` then `posRed`, counted from
committed tables whose rows violate the relation.
-/

namespace Dsig.Verifier.ArxCPos

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler
variable {CF : Dsig.BinField.ChallengeField}
-- `E`: the challenge field's elements.
set_option hygiene false in
local notation "E" => Dsig.BinField.ChallengeField.E CF
open Dsig.Compiler.ArxSkipSound (Rows FinOut Ctx finOut rv rowAt dotW lagW aLam bLam cLam vpowRed vpowIn
  vpowOut vpowRed_sound sound_mono add_self sub_eq_add rowOk regOk skipZerocheck skipZerocheck_sound
  skipZerocheck_N skipZerocheck_degSum evalTerms_range evalMle_range)
open Dsig.Spine.IntMulSound (Red Strat scRed scIn scOut scRed_sound)
open Dsig.Verifier.ArxCSlots
open Dsig.BinField (npow)

set_option autoImplicit false

/-! ## Sums -/

theorem sumTo_zero (n : Nat) : sumTo (fun _ => (zero : E)) n = zero := sumTo_eq_zero n fun _ _ => rfl

theorem sumTo_swap (f : Nat → Nat → E) (n : Nat) : ∀ m,
    sumTo (fun i => sumTo (fun j => f i j) n) m = sumTo (fun j => sumTo (fun i => f i j) m) n
  | 0 => (sumTo_zero n).symm
  | m + 1 => by
    show add (sumTo _ m) (sumTo (fun j => f m j) n) = _
    rw [sumTo_swap f n m, ← sumTo_add]
    rfl

theorem sumTo_mul_r (c : E) (f : Nat → E) (n : Nat) : sumTo (fun i => mul (f i) c) n = mul (sumTo f n) c := by
  rw [mul_comm, ← sumTo_mul_l]
  exact sumTo_congr _ fun i _ => mul_comm _ _

theorem sumTo_ite (P : Prop) [Decidable P] (f : Nat → E) (n : Nat) :
    sumTo (fun i => if P then f i else zero) n = if P then sumTo f n else zero := by
  by_cases h : P
  · simp only [h, ite_true]
  · simp only [h, ite_false]; exact sumTo_zero n

theorem sumTo_eqAt (f : Nat → E) (a K : Nat) :
    sumTo (fun k => if a = k then f k else zero) K = if a < K then f a else zero := by
  by_cases h : a < K
  · rw [if_pos h, sumTo_single K h (fun i _ hi => if_neg (fun e => hi e.symm)), if_pos rfl]
  · rw [if_neg h]
    exact sumTo_eq_zero K fun i hi => if_neg (by omega)

theorem tri_sum (γ : E) (f g k : Nat → E) : ∀ n,
    tri γ (sumTo f n) (sumTo g n) (sumTo k n) = sumTo (fun j => tri γ (f j) (g j) (k j)) n
  | 0 => by unfold tri; show add zero (add (mul γ zero) (mul (mul γ γ) zero)) = zero; field_alg
  | n + 1 => by
    show tri γ (add (sumTo f n) (f n)) (add (sumTo g n) (g n)) (add (sumTo k n) (k n)) = add (sumTo _ n) _
    rw [← tri_sum γ f g k n]
    unfold tri
    dsimp only
    field_alg

theorem mle_tri (γ : E) (a b c : Nat → E) (rs : List E) :
    mle (fun x => tri γ (a x) (b x) (c x)) rs = tri γ (mle a rs) (mle b rs) (mle c rs) := by
  unfold tri
  rw [mle_add, mle_add, mle_scale, mle_scale]

theorem div_mod_lo {K a g : Nat} (hK : 0 < K) (ha : a < K) : (a + K * g) / K = g ∧ (a + K * g) % K = a := by
  constructor
  · rw [Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt ha, Nat.zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem lt_mul_succ {w h H b : Nat} (hh : h < H) (hb : b < w) : b + w * h < w * H := by
  have := Nat.mul_le_mul_left w (show h + 1 ≤ H by omega)
  rw [Nat.mul_succ] at this
  omega

/-! ## The constraints of one instance -/

/-- `x_0 ⊕ … ⊕ x_(n-1)`. -/
def xorTo (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => xorTo f n ^^ f n

theorem bitVal_xorTo (f : Nat → Bool) : ∀ n, (bitVal (xorTo f n) : E) = sumTo (fun i => bitVal (f i)) n
  | 0 => rfl
  | n + 1 => by
    show (bitVal (xorTo f n ^^ f n) : E) = add _ _
    rw [bitVal_xor, bitVal_xorTo f n]

theorem bitVal_and (c e : Bool) : (bitVal (c && e) : E) = if c = true then bitVal e else zero := by
  cases c <;> rfl

section cons

variable {w : Nat} (p : Arx.Prog w) (pos : Nat → Nat → Nat)

/-- **Side `s` at bit `b` of constraint `k`** of the program on the slot `x`: the advised op
whose advice index is `k` (`k < A`), output `k - A` (`A ≤ k < A + Q`), nothing beyond. -/
def consSide (x : Nat → Bool) (k s b : Nat) : Bool :=
  xorTo (fun o => ((p.ops.getD o (.copy 0)).advised && decide (advAt p.ops o = k)) && sideB p pos x o s b)
      p.ops.length
    ^^ xorTo (fun q => decide (p.adviceWords + q = k) && outB p pos x q s b) p.outputs.length

theorem kSum_sumTo (base : Nat → Nat → E) (γ : E) (k : Nat) (F : Nat → Nat → Nat → E) : ∀ n,
    kSum (w := w) base γ k (fun i b => sumTo (fun o => F o i b) n) = sumTo (fun o => kSum (w := w) base γ k (F o)) n
  | 0 => by
    unfold kSum
    exact sumTo_eq_zero _ fun b _ => by unfold tri; show mul _ (add zero (add (mul γ zero) (mul (mul γ γ) zero))) = zero; field_alg
  | n + 1 => by
    show kSum (w := w) base γ k (fun i b => add (sumTo (fun o => F o i b) n) (F n i b)) = add (sumTo _ n) _
    rw [kSum_add, kSum_sumTo base γ k F n]

theorem kSum_zero (base : Nat → Nat → E) (γ : E) (k : Nat) :
    kSum (w := w) base γ k (fun _ _ => zero) = zero := by
  unfold kSum
  exact sumTo_eq_zero _ fun b _ => by unfold tri; show mul _ (add zero (add (mul γ zero) (mul (mul γ γ) zero))) = zero; field_alg

theorem kSum_ite (base : Nat → Nat → E) (γ : E) (k : Nat) (P : Prop) [Decidable P] (X : Nat → Nat → E) :
    kSum (w := w) base γ k (fun i b => if P then X i b else zero) = if P then kSum (w := w) base γ k X else zero := by
  by_cases h : P
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    unfold kSum
    exact sumTo_eq_zero _ fun b _ => by unfold tri; show mul _ (add zero (add (mul γ zero) (mul (mul γ γ) zero))) = zero; field_alg

theorem advAt_lt (o : Nat) (ho : o < p.ops.length) (ha : (p.ops.getD o (.copy 0)).advised = true) :
    advAt p.ops o < p.adviceWords := by
  have := advAt_le p.ops (show o + 1 ≤ p.ops.length by omega)
  rw [advAt_length, advAt_succ p.ops ho] at this
  simp only [ha, ite_true] at this
  omega

/-- **`f` as a sum over the constraints**: `fOf`, a sum over the advised ops and the outputs, is
`Σ_{k < K} eq(s, k ≫ 1) Σ_b base(k & 1, b) (A + γ B + γ² C)` of the constraints `consSide`, for any
`K ≥ A + Q`. -/
theorem fOf_cons (K : Nat) (hK : p.adviceWords + p.outputs.length ≤ K) (base : Nat → Nat → E) (γ : E)
    (s : List E) (x : Nat → Bool) :
    fOf p pos base γ s x = sumTo (fun k => mul (eqTab s (k / 2))
      (kSum (w := w) base γ k (fun i b => bitVal (consSide p pos x k i b)))) K := by
  have hk : ∀ k, mul (eqTab s (k / 2)) (kSum (w := w) base γ k (fun i b => bitVal (consSide p pos x k i b))) =
      add (sumTo (fun o => if (p.ops.getD o (.copy 0)).advised = true then
          (if advAt p.ops o = k then mul (eqTab s (k / 2)) (kSum (w := w) base γ k
            (fun i b => bitVal (sideB p pos x o i b))) else zero) else zero) p.ops.length)
        (sumTo (fun q => if p.adviceWords + q = k then mul (eqTab s (k / 2)) (kSum (w := w) base γ k
            (fun i b => bitVal (outB p pos x q i b))) else zero) p.outputs.length) := by
    intro k
    unfold consSide
    simp only [bitVal_xor, bitVal_xorTo, bitVal_and, Bool.and_eq_true, decide_eq_true_eq]
    rw [kSum_add, kSum_sumTo, kSum_sumTo, left_distrib, ← sumTo_mul_l, ← sumTo_mul_l]
    congr 1
    · refine sumTo_congr _ fun o _ => ?_
      by_cases h1 : (p.ops.getD o (.copy 0)).advised = true
      · by_cases h2 : advAt p.ops o = k
        · simp only [h1, h2, and_self, ite_true]
        · simp only [h1, h2, and_false, ite_false, ite_true]
          rw [kSum_zero, mul_zero]
      · rw [if_neg h1, show (fun i b => if (p.ops.getD o (.copy 0)).advised = true ∧ advAt p.ops o = k then
            bitVal (sideB p pos x o i b) else (zero : E)) = fun _ _ => zero from
            funext fun i => funext fun b => if_neg fun hh => h1 hh.1, kSum_zero, mul_zero]
    · refine sumTo_congr _ fun q _ => ?_
      by_cases h : p.adviceWords + q = k
      · simp only [h, ite_true]
      · simp only [h, ite_false]
        rw [kSum_zero, mul_zero]
  rw [sumTo_congr K fun k _ => hk k, sumTo_add, sumTo_swap _ p.ops.length K, sumTo_swap _ p.outputs.length K]
  unfold fOf fSum
  dsimp only
  congr 1
  · refine sumTo_congr _ fun o ho => ?_
    rw [sumTo_ite]
    by_cases h1 : (p.ops.getD o (.copy 0)).advised = true
    · rw [if_pos h1, if_pos h1, sumTo_eqAt (fun k => mul (eqTab s (k / 2)) (kSum (w := w) base γ k
        (fun i b => bitVal (sideB p pos x o i b)))), if_pos (by have := advAt_lt p o ho h1; omega)]
    · rw [if_neg h1, if_neg h1]
  · refine sumTo_congr _ fun q hq => ?_
    rw [sumTo_eqAt (fun k => mul (eqTab s (k / 2)) (kSum (w := w) base γ k
        (fun i b => bitVal (outB p pos x q i b)))), if_pos (by omega)]

/-! ## The rows of a part -/

/-- Bit `j` of row `x`, side `i`, of the rows of a part whose instance `n` has the slot `slot n`:
constraint `2 (x % 2^kv1) + j / 64` at bit `(j % 64) % w` of instance
`(x / 2^kv1) 2^hv + (j % 64) / w`. -/
def rowBit (kv1 hv : Nat) (slot : Nat → Nat → Bool) (i x j : Nat) : Bool :=
  consSide p pos (slot (x / 2 ^ kv1 * 2 ^ hv + j % 64 / w)) (2 * (x % 2 ^ kv1) + j / 64) i (j % 64 % w)

/-- **The zerocheck's rows of a part**, from its instances' slots. -/
def rowsOf (kv1 hv : Nat) (slot : Nat → Nat → Bool) : Rows :=
  ⟨rowBit p pos kv1 hv slot 0, rowBit p pos kv1 hv slot 1, rowBit p pos kv1 hv slot 2⟩

/-- The bit weights of half `h` of a row: `base(jj, b) = bw_(b + w h + 64 jj)`, `bw` the Lagrange
weights of the 128 bits at `λ`. -/
def baseH (w : Nat) (lam : E) (h jj b : Nat) : E := lagW 128 (b + w * h + 64 * jj) lam

theorem rowAt_tri (γ lam : E) (a b c : Nat → Bool) :
    tri γ (rowAt a lam) (rowAt b lam) (rowAt c lam) =
      sumTo (fun j => mul (lagW 128 j lam) (tri γ (bitVal (a j)) (bitVal (b j)) (bitVal (c j)))) 128 := by
  unfold rowAt dotW
  rw [tri_sum]
  refine sumTo_congr _ fun j _ => ?_
  dsimp only
  generalize lagW 128 j lam = L
  generalize (bitVal (a j) : E) = x
  generalize (bitVal (b j) : E) = y
  generalize (bitVal (c j) : E) = z
  unfold tri; field_alg

/-- **The finals of a part are its instances' `f`.** For rows `rowsOf` of the instances' slots,
`A~ + γ B~ + γ² C~` at `(λ, s ++ r')` (`s` the `kv - 1` constraint-pair coordinates, `r'` the
instance coordinates) is the extension at `r'` of `Σ_h f_h(slot of instance g 2^hv + h)`, `f_h` the
weighed constraint sum at the bit weights of half `h`. Needs `w 2^hv = 64` and `A + Q ≤ 2^kv`. -/
theorem tri_fin {hv : Nat} (hw : w * 2 ^ hv = 64) (kv1 : Nat) (slot : Nat → Nat → Bool) (lam γ : E)
    (s r' : List E) (hs : s.length = kv1) (hK : p.adviceWords + p.outputs.length ≤ 2 ^ (kv1 + 1)) :
    tri γ (mle (fun x => rowAt (rowBit p pos kv1 hv slot 0 x) lam) (s ++ r'))
        (mle (fun x => rowAt (rowBit p pos kv1 hv slot 1 x) lam) (s ++ r'))
        (mle (fun x => rowAt (rowBit p pos kv1 hv slot 2 x) lam) (s ++ r'))
      = mle (fun g => sumTo (fun h => fOf p pos (baseH w lam h) γ s (slot (g * 2 ^ hv + h))) (2 ^ hv)) r' := by
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [h, Nat.zero_mul] at hw; omega
    · exact h
  rw [← mle_tri, mle_append, hs]
  refine mle_congr _ fun g _ => ?_
  rw [← sum_eq_mul_eq_mle s, hs]
  simp only [rowAt_tri]
  -- the right side: `f_h` over the constraint pairs and their two constraints
  have hR : ∀ h, h < 2 ^ hv → fOf p pos (baseH w lam h) γ s (slot (g * 2 ^ hv + h)) =
      sumTo (fun k' => sumTo (fun jj => mul (eqTab s k') (sumTo (fun b => mul (baseH w lam h jj b)
        (tri γ (bitVal (consSide p pos (slot (g * 2 ^ hv + h)) (2 * k' + jj) 0 b))
          (bitVal (consSide p pos (slot (g * 2 ^ hv + h)) (2 * k' + jj) 1 b))
          (bitVal (consSide p pos (slot (g * 2 ^ hv + h)) (2 * k' + jj) 2 b)))) w)) 2) (2 ^ kv1) := by
    intro h _
    rw [fOf_cons p pos _ hK, show 2 ^ (kv1 + 1) = 2 * 2 ^ kv1 by rw [Nat.pow_succ, Nat.mul_comm],
      sumTo_mul_split]
    refine sumTo_congr _ fun k' _ => sumTo_congr _ fun jj hjj => ?_
    have e1 : (jj + 2 * k') / 2 = k' := by omega
    have e2 : (jj + 2 * k') % 2 = jj := by omega
    rw [e1, Nat.add_comm jj (2 * k')]
    unfold kSum
    rw [show (2 * k' + jj) % 2 = jj by omega]
  rw [sumTo_congr _ hR, sumTo_swap]
  refine sumTo_congr _ fun k' hk' => ?_
  rw [show (128 : Nat) = 64 * 2 from rfl, sumTo_mul_split, ← sumTo_mul_l, sumTo_swap]
  have h64 : ∀ f : Nat → E, sumTo f 64 = sumTo (fun hi => sumTo (fun lo => f (lo + w * hi)) w) (2 ^ hv) :=
    fun f => by rw [← sumTo_mul_split, hw]
  refine sumTo_congr _ fun jj hjj => ?_
  rw [h64, ← sumTo_mul_l]
  refine sumTo_congr _ fun h hh => congrArg (mul _) (sumTo_congr _ fun b hb => ?_)
  have hbh : b + w * h < 64 := hw ▸ lt_mul_succ hh hb
  obtain ⟨hx1, hx2⟩ := div_mod_lo (g := g) (Nat.two_pow_pos kv1) hk'
  have hj1 : (b + w * h + 64 * jj) / 64 = jj := (div_mod_lo (g := jj) (by omega) hbh).1
  have hj2 : (b + w * h + 64 * jj) % 64 = b + w * h := (div_mod_lo (g := jj) (by omega) hbh).2
  have hh1 : (b + w * h) / w = h := (div_mod_lo (g := h) hw0 hb).1
  have hh2 : (b + w * h) % w = b := (div_mod_lo (g := h) hw0 hb).2
  unfold rowBit baseH
  rw [hx1, hx2, hj1, hj2, hh1, hh2]

end cons

/-! ## The positions' cube -/

/-- What the positions phase is about: the program `p` (width `w`), its slot positions `pos`,
the zerocheck's row variables `V` and the parts' `vs`, the constraint-pair variables `kv1`, the
half variable `hv`, sub-slot A's variables `sa`, sub-slot B's `sbv` (when the slot is split,
`sp`), and the committed tables: bit `i` of part `m`'s sub-slot A table is `A m i`, of its
sub-slot B table `B m i`. -/
structure Cfg (CF : Dsig.BinField.ChallengeField) where
  /-- The challenge field's pinned skip coordinates. -/
  pins : Dsig.Compiler.ArxPinned.Pinned CF
  w : Nat
  p : Arx.Prog w
  pos : Nat → Nat → Nat
  V : Nat
  vs : List Nat
  kv1 : Nat
  hv : Nat
  sa : Nat
  sbv : Nat
  sp : Bool
  A : Nat → Nat → Bool
  B : Nat → Nat → Bool

section cube

variable (c : (Cfg CF))

/-- The values per part: sub-slot A's, then B's when the slot is split. -/
def per : Nat := if c.sp then 2 else 1

/-- Sub-slot B's positions: `2^sbv` when the slot is split. -/
def nB : Nat := if c.sp then 2 ^ c.sbv else 0

/-- Instance `i`'s slot from its part's committed tables: position `P < 2^sa` at
`P + 2^sa i` of sub-slot A's table, `2^sa + l` (`l < 2^sbv`, split slot) at `l + 2^sbv i` of
sub-slot B's. -/
def slotOf (A B : Nat → Bool) (i P : Nat) : Bool :=
  if P < 2 ^ c.sa then A (P + 2 ^ c.sa * i)
  else if c.sp = true ∧ P - 2 ^ c.sa < 2 ^ c.sbv then B (P - 2 ^ c.sa + 2 ^ c.sbv * i) else false

/-- The rows of part `m`. -/
def tabC (m : Nat) : Rows := rowsOf c.p c.pos c.kv1 c.hv (slotOf c (c.A m) (c.B m))

/-- Part `m`'s instance coordinates in the row point `r`: `r[kv1 .. v_m]`. -/
def instPt (r : List E) (m : Nat) : List E := (r.take (rv c.vs m)).drop c.kv1

/-- The weight of position `P` for half `h`: `Wt` at half `h`'s bit weights. -/
def WfC (lam γ : E) (s : List E) (h P : Nat) : E := Wt c.p c.pos (baseH c.w lam h) γ s P

/-- Sub-slot A's table at a position `y < 2^(sa + hv)` of the cube, extended in the instance
coordinates `r'`. -/
def tA (A : Nat → Bool) (r' : List E) (y : Nat) : E := mle (fun g => bitVal (A (y + 2 ^ (c.sa + c.hv) * g))) r'

/-- Sub-slot B's, on the first `2^(sbv + hv)` positions of the cube, zero above. -/
def tB (B : Nat → Bool) (r' : List E) (y : Nat) : E :=
  if y < 2 ^ (c.sbv + c.hv) then mle (fun g => bitVal (B (y + 2 ^ (c.sbv + c.hv) * g))) r' else zero

/-- Sub-slot A's weights on the cube: position `y % 2^sa` of half `y / 2^sa`. -/
def wAt (Wf : Nat → Nat → E) (y : Nat) : E := Wf (y / 2 ^ c.sa) (y % 2 ^ c.sa)

/-- Sub-slot B's: position `2^sa + y % 2^sbv` of half `y / 2^sbv`, zero above `2^(sbv + hv)`. -/
def wBt (Wf : Nat → Nat → E) (y : Nat) : E :=
  if y < 2 ^ (c.sbv + c.hv) then Wf (y / 2 ^ c.sbv) (2 ^ c.sa + y % 2 ^ c.sbv) else zero

/-- `γ³`, the batching of the parts. -/
def g3 (γ : E) : E := mul (mul γ γ) γ

/-- **The positions summand**: `Σ_m γ^(3m) (A~_m W_A + B~_m W_B)` over the `sa + hv` position
variables, `r' m` part `m`'s instance coordinates. -/
def posTerms (M : Nat) (γ : E) (r' : Nat → List E) (Wf : Nat → Nat → E) : List (Term E) :=
  (List.range M).map (fun m => (npow (g3 γ) m, [Factor.full (tA c (c.A m) (r' m)), Factor.full (wAt c Wf)])) ++
    (if c.sp then (List.range M).map (fun m => (npow (g3 γ) m, [Factor.full (tB c (c.B m) (r' m)),
      Factor.full (wBt c Wf)])) else [])

theorem evalTerms_app (a b : List (Term E)) (x : Nat) :
    evalTerms (a ++ b) x = add (evalTerms a x) (evalTerms b x) := by
  induction a with
  | nil => exact (zero_add _).symm
  | cons t a ih => show add _ (evalTerms (a ++ b) x) = add (add _ (evalTerms a x)) _; rw [ih, add_assoc]

theorem sumTo_lo_hi (f : Nat → E) (a b : Nat) :
    sumTo f (2 ^ (a + b)) = sumTo (fun h => sumTo (fun l => f (l + 2 ^ a * h)) (2 ^ a)) (2 ^ b) := by
  rw [Nat.pow_add, sumTo_mul_split]

/-- **The positions' cube sum.** Over the `sa + hv` position variables the summand sums to
`Σ_m γ^(3m)` times the extension in the instance coordinates of
`Σ_h Σ_{P < 2^sa + nB} slot_P Wf(h, P)`, the slot of instance `g 2^hv + h`. -/
theorem cube_eq (M : Nat) (γ : E) (r' : Nat → List E) (Wf : Nat → Nat → E) (hsb : c.sbv ≤ c.sa) :
    cubeSum (posTerms c M γ r' Wf) (c.sa + c.hv) =
      sumTo (fun m => mul (npow (g3 γ) m) (mle (fun g => sumTo (fun h => sumTo (fun P =>
        mul (bitVal (slotOf c (c.A m) (c.B m) (g * 2 ^ c.hv + h) P)) (Wf h P)) (2 ^ c.sa + nB c)) (2 ^ c.hv)) (r' m))) M := by
  -- sub-slot A's part of one part
  have hA : ∀ m, sumTo (fun y => mul (tA c (c.A m) (r' m) y) (wAt c Wf y)) (2 ^ (c.sa + c.hv)) =
      mle (fun g => sumTo (fun h => sumTo (fun P => mul (bitVal (slotOf c (c.A m) (c.B m) (g * 2 ^ c.hv + h) P))
        (Wf h P)) (2 ^ c.sa)) (2 ^ c.hv)) (r' m) := by
    intro m
    rw [sumTo_lo_hi, mle_sumTo]
    refine sumTo_congr _ fun h _ => ?_
    rw [mle_sumTo]
    refine sumTo_congr _ fun P hP => ?_
    obtain ⟨e1, e2⟩ := div_mod_lo (g := h) (Nat.two_pow_pos c.sa) hP
    unfold tA wAt
    rw [e1, e2, ← mle_scale_right]
    refine mle_congr _ fun g _ => ?_
    unfold slotOf
    rw [if_pos hP]
    congr 3
    rw [Nat.pow_add, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc, Nat.mul_comm (2 ^ c.hv) g,
      Nat.add_comm (2 ^ c.sa * h)]
  -- sub-slot B's part of one part
  have hB : ∀ m, sumTo (fun y => mul (tB c (c.B m) (r' m) y) (wBt c Wf y)) (2 ^ (c.sa + c.hv)) =
      mle (fun g => sumTo (fun h => sumTo (fun l => mul (bitVal (slotOf c (c.A m) (c.B m) (g * 2 ^ c.hv + h)
        (2 ^ c.sa + l))) (Wf h (2 ^ c.sa + l))) (nB c)) (2 ^ c.hv)) (r' m) ∨ c.sp = false := by
    intro m
    cases hsp : c.sp
    · exact Or.inr rfl
    left
    have hle : 2 ^ (c.sbv + c.hv) ≤ 2 ^ (c.sa + c.hv) := Nat.pow_le_pow_right (by omega) (by omega)
    obtain ⟨e, he⟩ : ∃ e, 2 ^ (c.sa + c.hv) = 2 ^ (c.sbv + c.hv) + e := ⟨_, (Nat.add_sub_cancel' hle).symm⟩
    rw [he, sumTo_extend _ (fun y hy => by unfold tB; rw [if_neg (by omega), zero_mul])]
    rw [sumTo_lo_hi, mle_sumTo]
    refine sumTo_congr _ fun h hh => ?_
    rw [mle_sumTo]
    unfold nB
    rw [hsp, if_pos rfl]
    refine sumTo_congr _ fun l hl => ?_
    have hlt : l + 2 ^ c.sbv * h < 2 ^ (c.sbv + c.hv) := by
      rw [Nat.pow_add]; exact Nat.lt_of_lt_of_le (by have := lt_mul_succ (w := 2 ^ c.sbv) hh hl; omega) (Nat.le_refl _)
    obtain ⟨e1, e2⟩ := div_mod_lo (g := h) (Nat.two_pow_pos c.sbv) hl
    unfold tB wBt
    rw [if_pos hlt, if_pos hlt, e1, e2, ← mle_scale_right]
    refine mle_congr _ fun g _ => ?_
    unfold slotOf
    rw [if_neg (by omega), if_pos ⟨hsp, by omega⟩, Nat.add_sub_cancel_left]
    congr 3
    rw [Nat.pow_add, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc, Nat.mul_comm (2 ^ c.hv) g,
      Nat.add_comm (2 ^ c.sbv * h)]
  unfold cubeSum posTerms
  show sumTo (fun y => evalTerms _ y) _ = _
  unfold nB
  cases hsp : c.sp
  · simp only [Bool.false_eq_true, ite_false, Nat.add_zero, List.append_nil, evalTerms_range]
    rw [sumTo_swap]
    refine sumTo_congr _ fun m _ => ?_
    rw [sumTo_mul_l]
    simp only [prodAt, Factor.full, mul_one]
    rw [hA m]
  · simp only [ite_true, evalTerms_app, evalTerms_range]
    rw [sumTo_add (R := E), sumTo_swap _ M (2 ^ (c.sa + c.hv)), sumTo_swap _ M (2 ^ (c.sa + c.hv)), ← sumTo_add]
    refine sumTo_congr _ fun m _ => ?_
    rw [sumTo_mul_l, sumTo_mul_l, ← left_distrib]
    simp only [prodAt, Factor.full, mul_one]
    rw [hA m]
    rcases hB m with h | h
    · rw [h, ← mle_add]
      unfold nB at h ⊢
      rw [hsp] at h ⊢
      simp only [ite_true] at h ⊢
      refine congrArg (mul _) (mle_congr _ fun g _ => ?_)
      rw [← sumTo_add]
      exact sumTo_congr _ fun h _ => (sumTo_add_len _ _ _).symm
    · rw [hsp] at h; cases h

/-! ### The weights at a point -/

/-- The bit weights at the half point `e`: `Σ_h eq(e, h) base_h`. -/
def baseAt (lam : E) (e : List E) (jj b : Nat) : E :=
  sumTo (fun h => mul (eqTab e h) (baseH c.w lam h jj b)) (2 ^ c.hv)

/-- **`W_A~(ρ)`** as the receiver computes it: `Σ_{P < 2^sa} eq(ρ[..sa], P) Wt(P)` at the bit
weights at `ρ[sa .. sa + hv]`. -/
def wAS (lam γ : E) (s ρ : List E) : E :=
  sumTo (fun P => mul (eqTab (ρ.take c.sa) P) (Wt c.p c.pos (baseAt c lam ((ρ.drop c.sa).take c.hv)) γ s P)) (2 ^ c.sa)

/-- `W_B~(ρ[..sbv + hv])`: sub-slot B's positions `2^sa + P`, at `ρ[..sbv]` and the bit weights at
`ρ[sbv .. sbv + hv]`. -/
def wBS (lam γ : E) (s ρ : List E) : E :=
  sumTo (fun P => mul (eqTab (ρ.take c.sbv) P)
    (Wt c.p c.pos (baseAt c lam ((ρ.drop c.sbv).take c.hv)) γ s (2 ^ c.sa + P))) (2 ^ c.sbv)

/-- `z = Π_{sbv + hv ≤ q} (1 + ρ_q)`: the zero extension of sub-slot B to A's variables. -/
def zS (ρ : List E) : E := eqTab (ρ.drop (c.sbv + c.hv)) 0

theorem kSum_lin (k : Nat) (e : Nat → E) (bs : Nat → Nat → Nat → E) (γ : E) (side : Nat → Nat → E) (n : Nat) :
    kSum (w := c.w) (fun jj b => sumTo (fun h => mul (e h) (bs h jj b)) n) γ k side =
      sumTo (fun h => mul (e h) (kSum (w := c.w) (bs h) γ k side)) n := by
  unfold kSum
  rw [sumTo_congr _ fun b _ => (sumTo_mul_r _ _ n).symm, sumTo_swap]
  exact sumTo_congr _ fun h _ => by
    rw [← sumTo_mul_l]; exact sumTo_congr _ fun b _ => by rw [mul_assoc]

theorem fOf_lin (e : Nat → E) (bs : Nat → Nat → Nat → E) (γ : E) (s : List E) (x : Nat → Bool) (n : Nat) :
    fOf c.p c.pos (fun jj b => sumTo (fun h => mul (e h) (bs h jj b)) n) γ s x =
      sumTo (fun h => mul (e h) (fOf c.p c.pos (bs h) γ s x)) n := by
  unfold fOf fSum
  simp only [kSum_lin]
  rw [sumTo_congr _ fun h _ => left_distrib _ _ _, sumTo_add]
  congr 1
  · rw [sumTo_congr _ fun o _ => show (if (c.p.ops.getD o (.copy 0)).advised = true then
        mul (eqTab s (advAt c.p.ops o / 2)) (sumTo (fun h => mul (e h)
          (kSum (w := c.w) (bs h) γ (advAt c.p.ops o) (fun i b => bitVal (sideB c.p c.pos x o i b)))) n) else zero)
        = sumTo (fun h => mul (e h) (if (c.p.ops.getD o (.copy 0)).advised = true then
          mul (eqTab s (advAt c.p.ops o / 2)) (kSum (w := c.w) (bs h) γ (advAt c.p.ops o)
            (fun i b => bitVal (sideB c.p c.pos x o i b))) else zero)) n from by
        split
        · rw [← sumTo_mul_l]; exact sumTo_congr _ fun h _ => by field_alg
        · exact (sumTo_eq_zero n fun h _ => mul_zero _).symm, sumTo_swap]
    exact sumTo_congr _ fun h _ => (sumTo_mul_l _ _ _)
  · rw [sumTo_congr _ fun q _ => show mul (eqTab s ((c.p.adviceWords + q) / 2)) (sumTo (fun h => mul (e h)
          (kSum (w := c.w) (bs h) γ (c.p.adviceWords + q) (fun i b => bitVal (outB c.p c.pos x q i b)))) n)
        = sumTo (fun h => mul (e h) (mul (eqTab s ((c.p.adviceWords + q) / 2)) (kSum (w := c.w) (bs h) γ
          (c.p.adviceWords + q) (fun i b => bitVal (outB c.p c.pos x q i b))))) n from by
        rw [← sumTo_mul_l]; exact sumTo_congr _ fun h _ => by field_alg, sumTo_swap]
    exact sumTo_congr _ fun h _ => (sumTo_mul_l _ _ _)

/-- **`Wt` is linear in the bit weights.** -/
theorem Wt_lin (e : Nat → E) (bs : Nat → Nat → Nat → E) (γ : E) (s : List E) (P n : Nat) :
    Wt c.p c.pos (fun jj b => sumTo (fun h => mul (e h) (bs h jj b)) n) γ s P =
      sumTo (fun h => mul (e h) (Wt c.p c.pos (bs h) γ s P)) n := by
  unfold Wt
  rw [fOf_lin, fOf_lin, ← sumTo_add]
  exact sumTo_congr _ fun h _ => (left_distrib _ _ _).symm

/-- A weight table on the cube of `sb + hv` variables (position `off + y % 2^sb` of half
`y / 2^sb`) at a point: the receiver's weighed sum at the bit weights at the half coordinates. -/
theorem mle_wgt (lam γ : E) (s : List E) (sb off : Nat) (ρ1 : List E) (h1 : ρ1.length = sb + c.hv) :
    mle (fun y => WfC c lam γ s (y / 2 ^ sb) (off + y % 2 ^ sb)) ρ1 =
      sumTo (fun P => mul (eqTab (ρ1.take sb) P) (Wt c.p c.pos (baseAt c lam (ρ1.drop sb)) γ s (off + P))) (2 ^ sb) := by
  have hl : (ρ1.take sb).length = sb := by rw [List.length_take]; omega
  have hd : (ρ1.drop sb).length = c.hv := by rw [List.length_drop]; omega
  conv => lhs; rw [← List.take_append_drop sb ρ1]
  rw [mle_append, hl]
  rw [mle_congr (w := fun h => mle (fun P => WfC c lam γ s h (off + P)) (ρ1.take sb)) _ fun h _ =>
    mle_congr _ fun P hP => by
      rw [hl] at hP
      obtain ⟨e1, e2⟩ := div_mod_lo (g := h) (Nat.two_pow_pos sb) hP
      rw [e1, e2]]
  rw [← sum_eq_mul_eq_mle, hd]
  simp only [← sum_eq_mul_eq_mle (ρ1.take sb), hl]
  unfold baseAt WfC
  simp only [Wt_lin, ← sumTo_mul_l]
  rw [sumTo_swap]
  exact sumTo_congr _ fun P _ => sumTo_congr _ fun h _ => by field_alg

/-- The cube's zero extension at a point: a table zero from `2^a` on is its extension at the
first `a` coordinates times `eq(ρ[a..], 0)`. -/
theorem mle_zext (a : Nat) (T : Nat → E) (ρ : List E) (ha : a ≤ ρ.length) :
    mle (fun y => if y < 2 ^ a then T y else zero) ρ = mul (mle T (ρ.take a)) (eqTab (ρ.drop a) 0) := by
  have hl : (ρ.take a).length = a := by rw [List.length_take]; omega
  conv => lhs; rw [← List.take_append_drop a ρ]
  rw [mle_append, hl]
  rw [mle_congr (w := fun hi => if hi = 0 then mle T (ρ.take a) else zero) _ fun hi _ => by
    cases hi with
    | zero => rw [if_pos rfl]; exact mle_congr _ fun lo hlo => by rw [hl] at hlo; rw [Nat.mul_zero, Nat.add_zero, if_pos hlo]
    | succ k =>
      rw [if_neg (by omega)]
      rw [mle_congr (w := fun _ => zero) _ fun lo _ => if_neg (by
        have := Nat.mul_le_mul_left (2 ^ a) (show 1 ≤ k + 1 by omega); omega), mle_const]]
  rw [← sum_eq_mul_eq_mle, sumTo_single (k := 0) _ (Nat.two_pow_pos _) (fun i _ hi => by rw [if_neg hi, mul_zero]),
    if_pos rfl, mul_comm]

end cube

/-! ## The reduction -/

/-- What the positions phase leaves: the outer phase's `(FinOut CF)`, `γ`, the positions point `ρ`
and the values `vA_m`, `vB_m`. -/
structure PosOut (CF : Dsig.BinField.ChallengeField) where
  o : (FinOut CF)
  γ : E
  rho : List E
  vA : Nat → E
  vB : Nat → E

section red

variable (c : (Cfg CF))

/-- `cst = Σ_h f_h(0)`, the constant of every part's finals (`cstSum`). -/
def cstC (lam γ : E) (s : List E) : E :=
  sumTo (fun h => fOf c.p c.pos (baseH c.w lam h) γ s (fun _ => false)) (2 ^ c.hv)

/-- Sent value `k = 3m + i` of the finals: `fa_m`, `fb_m`, `fc_m`. -/
def sentAt (o : (FinOut CF)) (k : Nat) : E :=
  if k % 3 = 0 then o.fa (k / 3) else if k % 3 = 1 then o.fb (k / 3) else o.fc (k / 3)

/-- Its true value: the part's rows' extension at `(λ, r[..v_m])`. -/
def trueAt (o : (FinOut CF)) (k : Nat) : E :=
  if k % 3 = 0 then mle (aLam o.c (k / 3)) (o.r.take (rv c.vs (k / 3)))
  else if k % 3 = 1 then mle (bLam o.c (k / 3)) (o.r.take (rv c.vs (k / 3)))
  else mle (cLam o.c (k / 3)) (o.r.take (rv c.vs (k / 3)))

/-- The claims carried along: the rows are the committed tables' `tabC`, `r` has `V` entries,
`ρ` its `V - d`. -/
noncomputable def okC (o : (FinOut CF)) : Bool :=
  @decide (o.c.t = tabC c) (Classical.propDecidable _) && decide (o.r.length = c.V) && rowOk c.pins c.V o.c

/-- What `γ` batches: `sent_k - true_k`. -/
def csC (o : (FinOut CF)) (_ k : Nat) : E := sub (sentAt o k) (trueAt c o k)

/-- **1. `γ`.** -/
noncomputable def gamRed : Red E (FinOut CF) (FinOut CF × E) := vpowRed 1 (3 * c.vs.length) (csC c) (okC c)

/-- The receiver's target, `Σ_m γ^(3m) cst + Σ_m (fa_m + fb_m γ + fc_m γ²) γ^(3m)`. -/
def tgtC (o : (FinOut CF)) (γ : E) : E :=
  add (sumTo (fun m => mul (npow (g3 γ) m) (cstC c o.c.lam γ (o.r.take c.kv1))) c.vs.length)
    (sumTo (fun m => mul (add (add (o.fa m) (mul (o.fb m) γ)) (mul (o.fc m) (mul γ γ))) (npow (g3 γ) m)) c.vs.length)

/-- The positions summand of a claim. -/
def termsC (a : (FinOut CF) × E) : List (Term E) :=
  posTerms c c.vs.length a.2 (fun m => instPt c a.1.r m) (WfC c a.1.c.lam a.2 (a.1.r.take c.kv1))

/-- **2. The target**, no challenge. -/
noncomputable def tgtRed : Red E (FinOut CF × E) ((FinOut CF × E) × E) :=
  Red.step 0 (fun a _ => some (a, tgtC c a.1 a.2)) (vpowOut 1 (3 * c.vs.length) (csC c) (okC c))

/-- **3. The positions sum-check**, degree two (messages of step `4`). -/
noncomputable def posSc : Red E ((FinOut CF × E) × E) ((FinOut CF × E) × List E × E) :=
  scRed 4 (c.sa + c.hv) (fun _ => 2) (termsC c) (fun a => okC c a.1)

/-- The last check against the values (message of step `5`). -/
def vCheck (a : (FinOut CF × E) × List E × E) (msg : List E) : Option (PosOut CF) :=
  if msg.length = per c * c.vs.length ∧
      add a.2.2 (sumTo (fun m => add (mul (msg.getD (per c * m) zero)
          (mul (wAS c a.1.1.c.lam a.1.2 (a.1.1.r.take c.kv1) a.2.1) (npow (g3 a.1.2) m)))
        (if c.sp then mul (msg.getD (per c * m + 1) zero) (mul (mul (mul (zS c a.2.1) (zS c a.2.1))
          (wBS c a.1.1.c.lam a.1.2 (a.1.1.r.take c.kv1) a.2.1)) (npow (g3 a.1.2) m)) else zero)) c.vs.length) = zero then
    some ⟨a.1.1, a.1.2, a.2.1, fun m => msg.getD (per c * m) zero, fun m => msg.getD (per c * m + 1) zero⟩
  else none

/-- **4. The values.** -/
noncomputable def valRed : Red E ((FinOut CF × E) × List E × E) (PosOut CF) :=
  Red.step 5 (vCheck c) (scOut (c.sa + c.hv) (termsC c) (fun a => okC c a.1))

/-- **The positions phase.** -/
noncomputable def posRed : Red E (FinOut CF) (PosOut CF) :=
  (gamRed c).comp ((tgtRed c).comp ((posSc c).comp (valRed c)))

/-- Its input claim: the outer phase's (`finOut`) for the rows of the committed tables. -/
noncomputable def posIn (o : (FinOut CF)) : Bool :=
  finOut c.pins c.V c.vs o && @decide (o.c.t = tabC c) (Classical.propDecidable _)

/-- **Its output claim**: the values are the committed tables' extensions, sub-slot A's of part
`m` at `ρ` and part `m`'s instance coordinates, sub-slot B's (split slot) at `ρ[..sbv + hv]`. -/
noncomputable def posOut (q : (PosOut CF)) : Bool :=
  okC c q.o && decide (q.rho.length = c.sa + c.hv) && (List.range c.vs.length).all fun m =>
    decide (q.vA m = mle (fun i => bitVal (c.A m i)) (q.rho ++ instPt c q.o.r m)) &&
      (!c.sp || decide (q.vB m = mle (fun i => bitVal (c.B m i)) (q.rho.take (c.sbv + c.hv) ++ instPt c q.o.r m)))

/-- The facts about the statement the phase's soundness rests on. `pWF`: the program is well
formed; `hw`: `w 2^hv = 64` (one or two instances to a row); `hK`: the constraints fit `2^kv`;
`hkv`: every part has the constraint-pair variables, `hvV`: and at most `V`; `hsb`: sub-slot B is
no larger than A;
`hpos`: every slot bit sits below `2^sa + nB`. -/
structure Cfg.WF : Prop where
  pWF : c.p.WF
  hw : c.w * 2 ^ c.hv = 64
  hK : c.p.adviceWords + c.p.outputs.length ≤ 2 ^ (c.kv1 + 1)
  hkv : ∀ m, m < c.vs.length → c.kv1 ≤ rv c.vs m
  hsb : c.sbv ≤ c.sa
  hvV : ∀ m, m < c.vs.length → rv c.vs m ≤ c.V
  hpos : ∀ k b, k < c.p.inputs + c.p.adviceWords + c.p.outputs.length → b < c.w → c.pos k b < 2 ^ c.sa + nB c


/-! ### Soundness of the steps -/

theorem sumTo_sub' (f g : Nat → E) : ∀ n, sub (sumTo f n) (sumTo g n) = sumTo (fun i => sub (f i) (g i)) n
  | 0 => by show sub zero zero = zero; field_alg
  | n + 1 => by
    show sub (add (sumTo f n) (f n)) (add (sumTo g n) (g n)) = add (sumTo _ n) (sub (f n) (g n))
    rw [← sumTo_sub' f g n]
    field_alg

theorem npow_split (γ : E) (lo hi : Nat) : npow γ (lo + 3 * hi) = mul (npow γ lo) (npow (g3 γ) hi) := by
  rw [Dsig.BinField.npow_add, ← Dsig.Spine.IntMulExponent.npow_npow]
  congr 2
  show mul γ (mul γ (mul γ one)) = mul (mul γ γ) γ
  field_alg

/-- `Σ_{k < 3M} γ^k f_k = Σ_m γ^(3m) (f_(3m) + γ f_(3m+1) + γ² f_(3m+2))`. -/
theorem sum3 (f : Nat → E) (γ : E) (M : Nat) :
    sumTo (fun k => mul (npow γ k) (f k)) (3 * M) =
      sumTo (fun m => mul (npow (g3 γ) m) (tri γ (f (3 * m)) (f (3 * m + 1)) (f (3 * m + 2)))) M := by
  rw [sumTo_mul_split]
  refine sumTo_congr _ fun m _ => ?_
  show add (add (add zero _) _) _ = _
  simp only [npow_split]
  simp only [Nat.zero_add, Nat.add_comm 1 (3 * m), Nat.add_comm 2 (3 * m)]
  generalize npow (g3 γ) m = q
  generalize f (3 * m) = a
  generalize f (3 * m + 1) = b
  generalize f (3 * m + 2) = d
  show add (add (add zero (mul (mul one q) a)) (mul (mul (mul γ one) q) b)) (mul (mul (mul γ (mul γ one)) q) d) = _
  unfold tri
  field_alg

theorem take_take_le (r : List E) {a b : Nat} (h : a ≤ b) : (r.take b).take a = r.take a := by
  rw [List.take_take, Nat.min_eq_left h]

variable {c} in
/-- **A part's cube sum is its finals' true values plus the constant**: for the rows of the
committed tables, the positions summand of part `m` sums to `γ^(3m) (A~ + γ B~ + γ² C~ + cst)`. -/
theorem cube_true (hc : c.WF) (o : (FinOut CF)) (γ : E) (ht : o.c.t = tabC c) (hr : o.r.length = c.V) :
    cubeSum (termsC c (o, γ)) (c.sa + c.hv) =
      sumTo (fun m => mul (npow (g3 γ) m) (add (tri γ (trueAt c o (3 * m)) (trueAt c o (3 * m + 1)) (trueAt c o (3 * m + 2)))
        (cstC c o.c.lam γ (o.r.take c.kv1)))) c.vs.length := by
  unfold termsC
  rw [cube_eq c _ _ _ _ hc.hsb]
  refine sumTo_congr _ fun m hm => congrArg (mul _) ?_
  have hkv := hc.hkv m hm
  have hvV := hc.hvV m hm
  -- the slot sums are `f_h` less `f_h(0)`
  have hS : ∀ g h, sumTo (fun P => mul (bitVal (slotOf c (c.A m) (c.B m) (g * 2 ^ c.hv + h) P))
      (WfC c o.c.lam γ (o.r.take c.kv1) h P)) (2 ^ c.sa + nB c) =
      add (fOf c.p c.pos (baseH c.w o.c.lam h) γ (o.r.take c.kv1) (slotOf c (c.A m) (c.B m) (g * 2 ^ c.hv + h)))
        (fOf c.p c.pos (baseH c.w o.c.lam h) γ (o.r.take c.kv1) fun _ => false) := by
    intro g h
    rw [fOf_affine c.p c.pos _ γ _ hc.pWF _ hc.hpos, add_comm, ← add_assoc, add_self, zero_add]
    rfl
  rw [mle_congr _ fun g _ => (sumTo_congr _ fun h _ => hS g h).trans (sumTo_add _ _ _), mle_add, mle_const]
  unfold cstC
  congr 1
  -- the finals' true values
  have e3 : ∀ i, i < 3 → (3 * m + i) % 3 = i ∧ (3 * m + i) / 3 = m := fun i hi => ⟨by omega, by omega⟩
  unfold trueAt
  rw [show 3 * m = 3 * m + 0 from rfl, (e3 0 (by omega)).1, (e3 0 (by omega)).2, (e3 1 (by omega)).1, (e3 1 (by omega)).2,
    (e3 2 (by omega)).1, (e3 2 (by omega)).2]
  simp only [ite_true, show (1 : Nat) ≠ 0 from by omega, show (2 : Nat) ≠ 0 from by omega, show (2 : Nat) ≠ 1 from by omega,
    ite_false]
  have hsplit : o.r.take (rv c.vs m) = (o.r.take (rv c.vs m)).take c.kv1 ++ instPt c o.r m := (List.take_append_drop _ _).symm
  have hs : ((o.r.take (rv c.vs m)).take c.kv1).length = c.kv1 := by
    rw [List.length_take, List.length_take]; omega
  unfold aLam bLam cLam
  rw [ht, hsplit]
  unfold tabC rowsOf
  dsimp only
  rw [tri_fin c.p c.pos hc.hw c.kv1 _ o.c.lam γ _ _ hs hc.hK, take_take_le _ hkv]

variable {c} in
theorem gam_tgt (hc : c.WF) (o : (FinOut CF)) (γ : E) (ht : o.c.t = tabC c) (hr : o.r.length = c.V) :
    sumTo (fun k => mul (npow γ k) (csC c o 0 k)) (3 * c.vs.length) =
      sub (tgtC c o γ) (cubeSum (termsC c (o, γ)) (c.sa + c.hv)) := by
  rw [sum3, cube_true hc o γ ht hr]
  unfold tgtC
  rw [← sumTo_add, sumTo_sub']
  refine sumTo_congr _ fun m _ => ?_
  unfold csC sentAt
  have e3 : ∀ i, i < 3 → (3 * m + i) % 3 = i ∧ (3 * m + i) / 3 = m := fun i hi => ⟨by omega, by omega⟩
  rw [show 3 * m = 3 * m + 0 from rfl, (e3 0 (by omega)).1, (e3 0 (by omega)).2, (e3 1 (by omega)).1, (e3 1 (by omega)).2,
    (e3 2 (by omega)).1, (e3 2 (by omega)).2]
  simp only [ite_true, show (1 : Nat) ≠ 0 from by omega, show (2 : Nat) ≠ 0 from by omega, show (2 : Nat) ≠ 1 from by omega,
    ite_false]
  generalize npow (g3 γ) m = q
  generalize cstC c o.c.lam γ (o.r.take c.kv1) = k
  generalize trueAt c o (3 * m + 0) = a
  generalize trueAt c o (3 * m + 1) = b
  generalize trueAt c o (3 * m + 2) = d
  unfold tri
  field_alg

theorem okC_true (o : (FinOut CF)) (h : okC c o = true) : o.c.t = tabC c ∧ o.r.length = c.V ∧ rowOk c.pins c.V o.c = true := by
  simp only [okC, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem gamRed_sound : (gamRed c).Sound (posIn c) (vpowOut 1 (3 * c.vs.length) (csC c) (okC c)) :=
  (vpowRed_sound 1 (3 * c.vs.length) (csC c) (okC c)).weaken (fun o h => by
    simp only [vpowIn, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    obtain ⟨hok, hz⟩ := h
    obtain ⟨ht, hr, hrow⟩ := okC_true c o hok
    have hk : ∀ k, k < 3 * c.vs.length → sentAt o k = trueAt c o k := fun k hk =>
      eq_of_sub_eq_zero (hz 0 (by omega) k hk)
    have e3 : ∀ m i, i < 3 → (3 * m + i) % 3 = i ∧ (3 * m + i) / 3 = m := fun m i hi => ⟨by omega, by omega⟩
    simp only [posIn, finOut, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨hrow, hr⟩, fun m hm => ⟨⟨?_, ?_⟩, ?_⟩⟩, ht⟩
    · have := hk (3 * m + 0) (by omega)
      unfold sentAt trueAt at this
      rwa [(e3 m 0 (by omega)).1, (e3 m 0 (by omega)).2, if_pos rfl, if_pos rfl] at this
    · have := hk (3 * m + 1) (by omega)
      unfold sentAt trueAt at this
      rwa [(e3 m 1 (by omega)).1, (e3 m 1 (by omega)).2, if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos rfl] at this
    · have := hk (3 * m + 2) (by omega)
      unfold sentAt trueAt at this
      rwa [(e3 m 2 (by omega)).1, (e3 m 2 (by omega)).2, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)] at this) (fun _ h => h)

variable {c} in
theorem tgtRed_sound (hc : c.WF) :
    (tgtRed c).Sound (vpowOut 1 (3 * c.vs.length) (csC c) (okC c)) (scIn (c.sa + c.hv) (termsC c) (fun a => okC c a.1)) :=
  Red.step_sound 0 _ _ _ fun a _ b hb hin => by
    cases hb
    simp only [scIn, Bool.and_eq_true, decide_eq_true_eq] at hin
    obtain ⟨hok, htg⟩ := hin
    obtain ⟨ht, hr, _⟩ := okC_true c a.1 hok
    simp only [vpowOut, hok, Bool.true_and, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro j hj
    obtain rfl : j = 0 := by omega
    rw [gam_tgt hc a.1 a.2 ht hr, htg, sub_self]

theorem posSc_sound :
    (posSc c).Sound (scIn (c.sa + c.hv) (termsC c) (fun a => okC c a.1))
      (scOut (c.sa + c.hv) (termsC c) (fun a => okC c a.1)) :=
  scRed_sound 4 _ _ _ _
    (fun a t ht f hf => by
      unfold termsC posTerms at ht
      simp only [List.mem_append, List.mem_map, List.mem_range] at ht
      rcases ht with ⟨m, _, rfl⟩ | ht
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
        rcases hf with rfl | rfl <;> exact Factor.full_valid _
      · split at ht
        · simp only [List.mem_map, List.mem_range] at ht
          obtain ⟨m, _, rfl⟩ := ht
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
          rcases hf with rfl | rfl <;> exact Factor.full_valid _
        · simp at ht)
    (fun a t ht i => by
      unfold termsC posTerms at ht
      simp only [List.mem_append, List.mem_map, List.mem_range] at ht
      rcases ht with ⟨m, _, rfl⟩ | ht
      · simp [termDeg, Factor.full]
      · split at ht
        · simp only [List.mem_map, List.mem_range] at ht
          obtain ⟨m, _, rfl⟩ := ht
          simp [termDeg, Factor.full]
        · simp at ht)

theorem mle_bits_ext (A : Nat → Bool) (r' ρ : List E) (n : Nat) (h : ρ.length = n) :
    mle (fun y => mle (fun g => bitVal (A (y + 2 ^ n * g))) r') ρ = mle (fun i => bitVal (A i)) (ρ ++ r') := by
  rw [mle_append, h]
  exact mle_swap (fun y g => bitVal (A (y + 2 ^ n * g))) ρ r'

theorem mle_tA (A : Nat → Bool) (r' ρ : List E) (h : ρ.length = c.sa + c.hv) :
    mle (tA c A r') ρ = mle (fun i => bitVal (A i)) (ρ ++ r') :=
  mle_bits_ext A r' ρ _ h

theorem mle_tB (B : Nat → Bool) (r' ρ : List E) (h : ρ.length = c.sa + c.hv) (hsb : c.sbv ≤ c.sa) :
    mle (tB c B r') ρ = mul (mle (fun i => bitVal (B i)) (ρ.take (c.sbv + c.hv) ++ r')) (zS c ρ) := by
  unfold tB zS
  rw [mle_zext _ _ _ (by omega), mle_bits_ext B r' _ _ (by rw [List.length_take]; omega)]

theorem mle_wAt (lam γ : E) (s ρ : List E) (h : ρ.length = c.sa + c.hv) :
    mle (wAt c (WfC c lam γ s)) ρ = wAS c lam γ s ρ := by
  have e := mle_wgt c lam γ s c.sa 0 ρ h
  simp only [Nat.zero_add] at e
  unfold wAt wAS
  rw [e, List.take_of_length_le (l := ρ.drop c.sa) (by rw [List.length_drop]; omega)]

theorem mle_wBt (lam γ : E) (s ρ : List E) (h : ρ.length = c.sa + c.hv) (hsb : c.sbv ≤ c.sa) :
    mle (wBt c (WfC c lam γ s)) ρ = mul (wBS c lam γ s ρ) (zS c ρ) := by
  unfold wBt zS
  rw [mle_zext _ _ _ (by omega), mle_wgt c lam γ s c.sbv (2 ^ c.sa) _ (by rw [List.length_take]; omega),
    take_take_le _ (by omega), List.drop_take, Nat.add_sub_cancel_left]
  rfl

variable {c} in
theorem valRed_sound (hc : c.WF) :
    (valRed c).Sound (scOut (c.sa + c.hv) (termsC c) (fun a => okC c a.1)) (posOut c) :=
  Red.step_sound 5 _ _ _ fun a msg q hq hout => by
    have key : ∀ (P : Prop) [Decidable P] (x : (PosOut CF)), (if P then some x else none) = some q → P ∧ x = q := by
      intro P _ x h
      by_cases hP : P
      · rw [if_pos hP] at h; exact ⟨hP, Option.some.inj h⟩
      · rw [if_neg hP] at h; cases h
    unfold vCheck at hq
    obtain ⟨hchk, rfl⟩ := key _ _ hq
    · simp only [posOut, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true'] at hout
      obtain ⟨⟨hok, hρ⟩, hv⟩ := hout
      simp only [scOut, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hok, hρ⟩, ?_⟩
      rw [ArxSkipSound.eq_of_add_eq_zero hchk.2]
      unfold termsC posTerms
      rw [evalMle_append, evalMle_range]
      cases hsp : c.sp
      · simp only [Bool.false_eq_true, ite_false]
        show _ = add _ zero
        rw [add_zero]
        refine sumTo_congr _ fun m hm => ?_
        simp only [prodMle, Factor.full, mul_one]
        rw [mle_tA c _ _ _ hρ, mle_wAt c _ _ _ _ hρ, ← (hv m hm).1, add_zero]
        field_alg
      · simp only [ite_true]
        rw [evalMle_range, ← sumTo_add]
        refine sumTo_congr _ fun m hm => ?_
        simp only [prodMle, Factor.full, mul_one]
        rw [mle_tA c _ _ _ hρ, mle_wAt c _ _ _ _ hρ, mle_tB c _ _ _ hρ hc.hsb, mle_wBt c _ _ _ _ hρ hc.hsb,
          ← (hv m hm).1, ← ((hv m hm).2.resolve_left (by rw [hsp]; decide))]
        generalize npow (g3 a.1.2) m = q
        field_alg

/-- **The positions phase is sound**: from the outer phase's claims on the rows of the committed
tables to the claims on the committed tables, for statements meeting `Cfg.WF`. -/
theorem posRed_sound (hc : c.WF) : (posRed c).Sound (posIn c) (posOut c) :=
  Red.comp_sound (gamRed_sound c) (Red.comp_sound (tgtRed_sound hc) (Red.comp_sound (posSc_sound c) (valRed_sound hc)))

theorem posRed_N : (posRed c).N = 1 + (c.sa + c.hv) := by
  show 1 + (0 + ((c.sa + c.hv) + 0)) = _
  omega

theorem posRed_degSum : degSum (posRed c).deg 0 (posRed c).N = (3 * c.vs.length - 1) + 2 * (c.sa + c.hv) := by
  unfold posRed
  rw [Red.comp_degSum, Red.comp_degSum, Red.comp_degSum]
  show degSum (fun _ => 3 * c.vs.length - 1) 0 1 + (degSum (fun _ => 0) 0 0 +
    (degSum (fun _ => 2) 0 (c.sa + c.hv) + degSum (fun _ => 0) 0 0)) = _
  simp only [ArxSkipSound.degSum_const]
  omega

/-! ## The whole receiver's reduction, counted -/

/-- The outer zerocheck, then the positions phase. -/
noncomputable def fullRed : Red E (Nat → Rows) (PosOut CF) := (skipZerocheck c.pins c.V c.vs).comp (posRed c)

theorem fullRed_sound (hc : c.WF) : (fullRed c).Sound (regOk c.vs) (posOut c) :=
  Red.comp_sound' (skipZerocheck_sound c.pins c.V c.vs hc.hvV) (posRed_sound c hc) fun b h => by
    simp only [posIn, Bool.and_eq_true] at h
    exact h.1

theorem fullRed_N : (fullRed c).N = ((c.V - min c.pins.count c.V) + 1 + 1 + c.V) + (1 + (c.sa + c.hv)) := by
  show (skipZerocheck c.pins c.V c.vs).N + (posRed c).N = _
  rw [skipZerocheck_N, posRed_N]

theorem fullRed_degSum : degSum (fullRed c).deg 0 (fullRed c).N =
    ((c.V - min c.pins.count c.V) + (c.vs.length - 1) + 255 + 3 * c.V) + ((3 * c.vs.length - 1) + 2 * (c.sa + c.hv)) := by
  unfold fullRed
  rw [Red.comp_degSum, skipZerocheck_degSum, posRed_degSum]

/-- **The receiver's whole reduction, counted.** For committed tables whose rows (`tabC`) do not
all satisfy `A ∧ B = C` and any prover strategy, among the challenge tuples from a duplicate-free
`S`, those on which the outer zerocheck and the positions phase accept and leave true claims on
the committed tables are at most a `((V - d) + (M - 1) + 255 + 3V + (3M - 1) + 2 (sa + hv)) / |S|`
fraction. -/
theorem fullRed_count (hc : c.WF) (S : List E) (hS : S.Nodup) (P : Strat E) (ht : regOk c.vs (tabC c) = false) :
    ((tuples S (fullRed c).N).filter ((fullRed c).accepts (posOut c) P (tabC c))).length * S.length ≤
      (((c.V - min c.pins.count c.V) + (c.vs.length - 1) + 255 + 3 * c.V) + ((3 * c.vs.length - 1) + 2 * (c.sa + c.hv))) *
        S.length ^ (fullRed c).N := by
  have h := Red.count (fullRed_sound c hc) S hS P (tabC c) ht
  rwa [fullRed_degSum] at h

end red

#assert_std_axioms sumTo_swap tri_sum fOf_cons tri_fin cube_eq Wt_lin mle_wgt mle_zext sum3 cube_true gam_tgt
  gamRed_sound tgtRed_sound posSc_sound valRed_sound posRed_sound fullRed_sound fullRed_count

end Dsig.Verifier.ArxCPos
