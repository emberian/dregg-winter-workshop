import Dsig.Sidecar.SuccinctChain
import Dsig.Sidecar.Secp256k1
import Dsig.BinField.GF2_128

/-!
# `Dsig.Sidecar.ParityLinkSound` — the parity link's linear claim on `V_D`, end to end

`Dsig.Sidecar.ParityLink.BitRep.link_sound` takes the prime proof's check as `hcheck`: a
`γ`-combination of `primeSum_{r,c}(x) - S_{r,c}` is zero in a field `K` of characteristic `P`.
The sidecar verifier does not check that equation: it checks one linear claim on the committed
vector `V_D` (`parity_link::claim`, batched with the GKR's claim in `linked.rs`). This module proves
that the claim the verifier checks is `hcheck`, and composes the link from the opening to
`Secp256k1.Linked`.

## The claim

`parity_link::claim` draws `γ_0 .. γ_{128 R - 1}` after the revealed sums and asks
`⟨W, V_D⟩ = Σ_m γ_m S_m` (`linkValue`), with `W` (`linkWeights`) the sum over repetitions `r` of
`chain_term`: a `ChainBlock` per region of `InputLayout`, row `liftRow β_{r,0} (γ_{128 r + ·})`.
`linked.rs` adds it to the GKR's claim under a fresh `γ'`: the opening proves
`⟨w_G + γ' W, V_D⟩ = c_G + γ' Σ_m γ_m S_m`.

* `regions`: `InputLayout::new`'s regions (one per set bit `e ≤ lb` of the input size, slots
  `lo .. lo + 2^e` from the sum of the larger digits, stacked down from `2^L`); `region_ok` gives
  the alignment `chainBlock_weight` asks for, and `regions_cover` that the regions' slots are
  `0 .. inSize` once each.
* `block_sum`: one region's block against `V_D` is the sum, over copies `c < n` and the region's
  linked slots, of the lift's weight times the committed slot (`chainBlock_weight`,
  `chainBlock_outside`).
* `rep_sum`: one repetition's chain term against `V_D` is `Σ_c γ_c primeSum_c(x)` when `V_D` holds
  the bits `x` at the copies' linked slots.
* `claim_hcheck`: the verifier's claim `⟨W, V_D⟩ = linkValue` is `link_sound`'s `hcheck`.
* `opening_split`: the opening's `γ'`-batched equation gives the link's claim, unless `γ'` is the
  one root of a line fixed before it.
* `link_claim_sound`: the whole link from the opening: equal bits, or a challenge in one of the
  three counted sets.
* `secp256k1_link_sound`: for the secp256k1 sidecar (`lb = 11`, linked slots `1 .. 1281`), the
  opening and the verifier's checks give `Secp256k1.Linked`, except on the counted sets; with the
  group law, `Secp256k1.linked_ecrecover` turns `Linked` into `ecrecover` of the binary side's
  integers.
* `primeField`: `Fin p` as a `Lean.Grind.Field` for a prime `p` (inverse `a^(p-2)`), so the link's
  counting lemmas apply to the sidecar's own field.
* `gf128BitRep`: the bit representation of the MAC's field `GF(2^128)` (`Dsig.BinField.GF2_128`,
  bit `c` the coefficient of `z^c`), so `link_sound`'s binary-field hypotheses hold for the field
  the Rust computes in; `secp256k1_link_sound_gf128` is `secp256k1_link_sound` there, with all
  `2^128` elements as the challenge set and the bounds in numbers.

## What the Rust computes and this module states

* `regions` is the closed form of `InputLayout::new`'s loop: the region of bit `e` starts at
  `inSize / 2^(e+1) · 2^(e+1)` (the larger digits) and its base is `2^L - inSize / 2^e · 2^(e+lc)`
  (the regions of the digits `≥ e`, stacked down). The Rust lists them largest first, as
  `regions` does; the claim sums over them.
* `chainBlock` (`Dsig.Sidecar.SuccinctChain`) is `chain_term`'s block, with `dyadic` and
  `cubeDigits` transcribed from `parity_link::dyadic` and `cube_digits`; a region with no linked
  slot gets an empty low list and weighs `0`, where the Rust skips it. This correspondence is by
  reading; `parity_link`'s test `chain_term_materializes_the_lift_and_folds_in_closed_form`
  compares the Rust's weights with the lift position by position.
* The verifier evaluates `W` only through `LinearForm::fold_eval` (`ChainTerm::fold_into`), whose
  two branches are `SuccinctChain.foldAll_block_ge` and `foldAll_block_lt`. The prover's
  `ChainTerm::materialize_into` computes the same weights with its shift-digit shortcut; that
  shortcut is the prover's (an error there makes the honest prover's opening fail, not a claim
  pass), and is not stated here.
* `linkValue` casts `S_m` into the field; the Rust's `from_u128` computes the same element for
  `S_m < 2^128` (and `S_m ≤ bound k < 2^105`).
-/

namespace Dsig.Sidecar.ParityLinkSound

open Dsig.Sidecar.Succinct Dsig.Sidecar.SuccinctChain
open Dsig.Sidecar.ParityLink (BitRep fsum linComb bound prodN allReps repAgree macL secpP
  bound_lt_secpP filter_le_one affine_root_unique mem_prodN_length mem_prodN_mem mem_prodN_cons)

set_option autoImplicit false

attribute [local instance] Lean.Grind.Semiring.natCast

/-! ## Sums -/

section sums

variable {F : Type} [Lean.Grind.CommRing F]

theorem lsum_range_add (f : Nat → F) (a : Nat) : ∀ b : Nat,
    lsum (List.range (a + b)) f = lsum (List.range a) f + lsum (List.range b) fun i => f (a + i)
  | 0 => by simp only [Nat.add_zero, List.range_zero, lsum_nil]; grind
  | b + 1 => by
    rw [← Nat.add_assoc, lsum_range_succ, lsum_range_add f a b, lsum_range_succ]
    grind

/-- Indices `j + a q` for `q < b`, `j < a`. -/
theorem lsum_range_mul (f : Nat → F) (a : Nat) : ∀ b : Nat,
    lsum (List.range (a * b)) f = lsum (List.range b) fun q => lsum (List.range a) fun j => f (j + a * q)
  | 0 => by simp only [Nat.mul_zero, List.range_zero, lsum_nil]
  | b + 1 => by
    rw [Nat.mul_succ, lsum_range_add, lsum_range_mul f a b, lsum_range_succ]
    congr 1
    exact lsum_congr _ _ _ fun j _ => by rw [Nat.add_comm]

theorem lsum_range_lt (g : Nat → F) (n N : Nat) (h : n ≤ N) :
    lsum (List.range N) (fun c => if c < n then g c else 0) = lsum (List.range n) g := by
  obtain ⟨d, rfl⟩ : ∃ d, N = n + d := ⟨N - n, by omega⟩
  rw [lsum_range_add, lsum_congr (fun c => if c < n then g c else 0) g _ fun c hc => by
      simp only [List.mem_range.1 hc, ↓reduceIte],
    lsum_congr (fun i => if n + i < n then g (n + i) else 0) (fun _ => (0 : F)) _ fun c _ => by
      simp only [show ¬ (n + c < n) by omega, ↓reduceIte],
    lsum_zero]
  grind

theorem lsum_sub {α : Type} (f g : α → F) :
    ∀ ts : List α, lsum ts (fun t => f t - g t) = lsum ts f - lsum ts g
  | [] => by simp only [lsum_nil]; grind
  | t :: ts => by simp only [lsum_cons, lsum_sub f g ts]; grind

theorem lsum_reverse {α : Type} (f : α → F) : ∀ ts : List α, lsum ts.reverse f = lsum ts f
  | [] => rfl
  | t :: ts => by
    rw [List.reverse_cons, lsum_append, lsum_reverse f ts, lsum_cons, lsum_cons, lsum_nil]
    grind

theorem lsum_filter {α : Type} (P : α → Bool) (f : α → F) :
    ∀ ts : List α, lsum (ts.filter P) f = lsum ts fun t => if P t then f t else 0
  | [] => rfl
  | t :: ts => by
    rw [List.filter_cons, lsum_cons]
    cases P t <;> simp only [↓reduceIte, Bool.false_eq_true, lsum_cons, lsum_filter P f ts] <;> grind

theorem fsum_eq_lsum (f : Nat → F) : ∀ n, fsum n f = lsum (List.range n) f
  | 0 => rfl
  | n + 1 => by simp only [fsum]; rw [lsum_range_succ, fsum_eq_lsum f n]

end sums

/-! ## `InputLayout`'s regions -/

/-- A region of `InputLayout` (`sidecar.rs`, `Region`): slots `lo .. lo + 2^e` of every copy, copy
`c`'s slot `lo + u` at committed index `base + u + 2^e c`. -/
structure Region where
  lo : Nat
  e : Nat
  base : Nat

/-- **`InputLayout::new(inSize, lb, lc, L)`'s regions**, largest first: one per set bit `e ≤ lb`
of `inSize`, its slots after those of the larger digits, its base below theirs. -/
def regions (inSize lb lc L : Nat) : List Region :=
  ((List.range (lb + 1)).reverse.filter fun e => inSize.testBit e).map fun e =>
    ⟨inSize / 2 ^ (e + 1) * 2 ^ (e + 1), e, 2 ^ L - inSize / 2 ^ e * 2 ^ (e + lc)⟩

/-- **Every region is aligned** as `chainBlock_weight` asks, when the regions lie above slot `0`
of `2^L` (`inSize 2^lc < 2^L`; `InputLayout::new` checks `≤`, and `Sidecar::build` puts the pads
and masks below the regions). -/
theorem region_ok {inSize lb lc L : Nat} (hfit : inSize * 2 ^ lc < 2 ^ L)
    {ρ : Region} (hρ : ρ ∈ regions inSize lb lc L) :
    ρ.e ≤ lb ∧ ρ.lo % 2 ^ ρ.e = 0 ∧ ρ.lo + 2 ^ ρ.e ≤ inSize ∧ ρ.base % 2 ^ (ρ.e + lc) = 0 ∧
      ρ.base < 2 ^ L ∧ ρ.e + lc < L := by
  obtain ⟨e, he, hb, rfl⟩ : ∃ e, e < lb + 1 ∧ inSize.testBit e = true ∧
      ρ = ⟨inSize / 2 ^ (e + 1) * 2 ^ (e + 1), e, 2 ^ L - inSize / 2 ^ e * 2 ^ (e + lc)⟩ := by
    simp only [regions, List.mem_map, List.mem_filter, List.mem_reverse, List.mem_range] at hρ
    obtain ⟨e, ⟨he, hb⟩, rfl⟩ := hρ
    exact ⟨e, he, hb, rfl⟩
  simp only
  have hbit : inSize / 2 ^ e % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hb
    simpa using hb
  generalize hQ : inSize / 2 ^ (e + 1) = Q
  have hq : inSize / 2 ^ e = 2 * Q + 1 := by
    rw [← hQ, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    omega
  have hE := Nat.two_pow_pos e
  have hdm : inSize / 2 ^ e * 2 ^ e ≤ inSize := Nat.div_mul_le_self _ _
  rw [hq] at hdm
  have hlo : Q * 2 ^ (e + 1) = 2 * Q * 2 ^ e := by rw [Nat.pow_succ]; grind
  have hlo2 : (2 * Q + 1) * 2 ^ e = 2 * Q * 2 ^ e + 2 ^ e := by grind
  have hpow : 2 ^ (e + lc) = 2 ^ e * 2 ^ lc := Nat.pow_add 2 e lc
  have hM : (2 * Q + 1) * 2 ^ (e + lc) ≤ inSize * 2 ^ lc := by
    rw [hpow, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hdm
  have hEi : 2 ^ e ≤ inSize := by
    have : 2 ^ e ≤ (2 * Q + 1) * 2 ^ e := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hEL : 2 ^ (e + lc) < 2 ^ L := by
    rw [hpow]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hEi) hfit
  have heL : e + lc < L := (Nat.pow_lt_pow_iff_right (by decide)).1 hEL
  have h2L : 2 ^ L = 2 ^ (L - (e + lc)) * 2 ^ (e + lc) := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt heL)]
  have hM1 : 2 ^ (e + lc) ≤ (2 * Q + 1) * 2 ^ (e + lc) := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨by omega, ?_, ?_, ?_, ?_, heL⟩
  · rw [hlo, Nat.mul_mod_left]
  · omega
  · rw [hq, h2L, ← Nat.sub_mul, Nat.mul_mod_left]
  · rw [hq]
    generalize (2 * Q + 1) * 2 ^ (e + lc) = X at hM hM1 ⊢
    have := Nat.two_pow_pos (e + lc)
    omega

/-- **The digits of `N < 2^m` cover `0 .. N` once**: digit `e`'s block of `2^e` slots from
`N / 2^(e+1) · 2^(e+1)`, for every set digit. -/
theorem digits_cover {F : Type} [Lean.Grind.CommRing F] (f : Nat → F) : ∀ (m N a : Nat), N < 2 ^ m →
    lsum (List.range m) (fun e => if N.testBit e then
        lsum (List.range (2 ^ e)) (fun u => f (a + N / 2 ^ (e + 1) * 2 ^ (e + 1) + u)) else 0) =
      lsum (List.range N) fun s => f (a + s)
  | 0, N, a, h => by
    have : N = 0 := by simpa using h
    subst this
    simp only [List.range_zero, lsum_nil]
  | m + 1, N, a, h => by
    rw [lsum_range_succ]
    by_cases hN : N < 2 ^ m
    · rw [digits_cover f m N a hN, Nat.testBit_lt_two_pow hN]
      simp only [Bool.false_eq_true, ↓reduceIte]
      grind
    · obtain ⟨N', rfl⟩ : ∃ N', N = 2 ^ m + N' := ⟨N - 2 ^ m, by omega⟩
      have hN' : N' < 2 ^ m := by rw [Nat.pow_succ] at h; omega
      have htop : (2 ^ m + N').testBit m = true := by
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hN']; rfl
      have htd : (2 ^ m + N') / 2 ^ (m + 1) = 0 := Nat.div_eq_of_lt (by rw [Nat.pow_succ]; omega)
      have hlow : ∀ e, e < m →
          (if (2 ^ m + N').testBit e then
            lsum (List.range (2 ^ e)) (fun u => f (a + (2 ^ m + N') / 2 ^ (e + 1) * 2 ^ (e + 1) + u)) else 0) =
          (if N'.testBit e then
            lsum (List.range (2 ^ e)) (fun u => f ((a + 2 ^ m) + N' / 2 ^ (e + 1) * 2 ^ (e + 1) + u)) else 0) := by
        intro e he
        rw [Nat.testBit_two_pow_add_gt he N']
        have hsplit : 2 ^ m = 2 ^ (e + 1) * 2 ^ (m - (e + 1)) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' he]
        have hd : (2 ^ m + N') / 2 ^ (e + 1) * 2 ^ (e + 1) = 2 ^ m + N' / 2 ^ (e + 1) * 2 ^ (e + 1) := by
          rw [hsplit, Nat.mul_add_div (Nat.two_pow_pos _), Nat.add_mul, Nat.mul_comm (2 ^ (m - (e + 1)))]
        rw [hd]
        cases N'.testBit e
        · rfl
        · simp only [↓reduceIte]
          exact lsum_congr _ _ _ fun u _ => by congr 1; omega
      rw [lsum_congr _ _ _ fun e he => hlow e (List.mem_range.1 he), digits_cover f m N' (a + 2 ^ m) hN',
        lsum_range_add, htop, htd]
      simp only [↓reduceIte, Nat.zero_mul, Nat.add_zero]
      rw [lsum_congr (fun s => f (a + 2 ^ m + s)) (fun i => f (a + (2 ^ m + i))) _ fun s _ => by
        rw [Nat.add_assoc]]
      grind

/-- **The regions hold slots `0 .. inSize` once each.** -/
theorem regions_cover {F : Type} [Lean.Grind.CommRing F] (f : Nat → F) (inSize lb lc L : Nat)
    (hin : inSize < 2 ^ (lb + 1)) :
    lsum (regions inSize lb lc L) (fun ρ => lsum (List.range (2 ^ ρ.e)) fun u => f (ρ.lo + u)) =
      lsum (List.range inSize) f := by
  unfold regions
  rw [lsum_map, lsum_filter, lsum_reverse]
  have := digits_cover f (lb + 1) inSize 0 hin
  simp only [Nat.zero_add] at this
  exact this

/-! ## One region's block against `V_D` -/

section block

variable {F : Type} [Lean.Grind.CommRing F] {G : Type} [Lean.Grind.Field G] (R : BitRep G)

/-- The link's weight on position `p`: `Σ_c γ_c lift β_0 βs p c`. -/
def liftW (β0 : G) (βs : List G) (γ : Nat → F) (p : Nat) : F :=
  lsum (List.range 128) fun c => γ c * ((R.lift β0 βs p c : Nat) : F)

/-- **One region's block against `V_D`**: the sum over every committed index is the sum over the
copies `c < n` and the region's linked slots `lo + u` of the lift's weight on position
`2^lb c + lo + u` times the committed slot `base + u + 2^e c`. -/
theorem block_sum (β0 : G) (βs : List G) (γ : Nat → F) (V : Nat → F) (L lb lc n ls le lo e base : Nat)
    (hk : lb + lc = 7 + βs.length) (he : e ≤ lb) (hlo : lo % 2 ^ e = 0) (hlob : lo + 2 ^ e ≤ 2 ^ lb)
    (hbase : base % 2 ^ (e + lc) = 0) (hbL : base < 2 ^ L) (hL : e + lc < L) (hn : n ≤ 2 ^ lc) :
    lsum (List.range (2 ^ L)) (fun i =>
        blockVal (liftRow R β0 γ) (chainBlock R βs L lb lc n ls le lo e base) i * V i) =
      lsum (List.range n) fun c => lsum (List.range (2 ^ e)) fun u =>
        if ls ≤ lo + u ∧ lo + u < le then liftW R β0 βs γ (2 ^ lb * c + lo + u) * V (base + u + 2 ^ e * c)
        else 0 := by
  let f : Nat → F := fun i => blockVal (liftRow R β0 γ) (chainBlock R βs L lb lc n ls le lo e base) i * V i
  have hQ : base = 2 ^ (e + lc) * (base / 2 ^ (e + lc)) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hbase)).symm
  have hQL : base / 2 ^ (e + lc) < 2 ^ (L - (e + lc)) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hL)]; exact hbL
  have h2L : 2 ^ (e + lc) * 2 ^ (L - (e + lc)) = 2 ^ L := by rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hL)]
  have s1 := lsum_range_mul f (2 ^ (e + lc)) (2 ^ (L - (e + lc)))
  rw [h2L] at s1
  have s2 : ∀ q, q < 2 ^ (L - (e + lc)) →
      lsum (List.range (2 ^ (e + lc))) (fun j => f (j + 2 ^ (e + lc) * q)) =
        if q = base / 2 ^ (e + lc) then lsum (List.range (2 ^ (e + lc))) (fun j => f (j + base)) else 0 := by
    intro q _
    by_cases hq : q = base / 2 ^ (e + lc)
    · rw [ite_eq_left hq, hq, ← hQ]
    · rw [ite_eq_right hq]
      refine Eq.trans (lsum_congr _ (fun _ => (0 : F)) _ fun j hj => ?_) (lsum_zero _)
      have hj' := List.mem_range.1 hj
      have hd : (j + 2 ^ (e + lc) * q) / 2 ^ (e + lc) = q := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hj', Nat.zero_add]
      show blockVal _ _ _ * _ = 0
      rw [chainBlock_outside R β0 βs γ L lb lc n ls le lo e base _ hbL (Nat.le_of_lt hL) (by omega) (by rw [hd]; exact hq)]
      grind
  rw [s1, lsum_congr _ _ _ fun q hq => s2 q (List.mem_range.1 hq), lsum_range_ite _ _ _, ite_eq_left hQL]
  have s3 := lsum_range_mul (fun j => f (j + base)) (2 ^ e) (2 ^ lc)
  rw [← Nat.pow_add] at s3
  rw [s3]
  have s4 : ∀ c, c < 2 ^ lc →
      lsum (List.range (2 ^ e)) (fun u => f (u + 2 ^ e * c + base)) =
        if c < n then lsum (List.range (2 ^ e)) (fun u =>
          if ls ≤ lo + u ∧ lo + u < le then liftW R β0 βs γ (2 ^ lb * c + lo + u) * V (base + u + 2 ^ e * c)
          else 0) else 0 := by
    intro c hc
    have hw : ∀ u, u < 2 ^ e → f (u + 2 ^ e * c + base) =
        if c < n ∧ ls ≤ lo + u ∧ lo + u < le then
          liftW R β0 βs γ (2 ^ lb * c + lo + u) * V (base + u + 2 ^ e * c) else 0 := by
      intro u hu
      show blockVal _ _ _ * _ = _
      rw [show u + 2 ^ e * c + base = base + u + 2 ^ e * c by omega,
        chainBlock_weight R β0 βs γ L lb lc n ls le lo e base u c hk he hlo hlob hbase hbL (Nat.le_of_lt hL)
          (by omega) hn hu hc]
      unfold liftW
      split <;> grind
    rw [lsum_congr _ _ _ fun u hu => hw u (List.mem_range.1 hu)]
    by_cases hcn : c < n
    · simp only [hcn, true_and, ↓reduceIte]
    · simp only [hcn, false_and, ↓reduceIte]
      exact lsum_zero _
  rw [lsum_congr _ _ _ fun c hc => s4 c (List.mem_range.1 hc), lsum_range_lt _ _ _ hn]

end block

/-! ## One repetition and the whole claim -/

section claim

variable {F : Type} [Lean.Grind.CommRing F] {G : Type} [Lean.Grind.Field G] (R : BitRep G)

/-- Position `p = 2^lb c + s` is linked: copy `c < n`, slot `ls ≤ s < le`. -/
def LinkedPos (lb n ls le p : Nat) : Prop := p / 2 ^ lb < n ∧ ls ≤ p % 2 ^ lb ∧ p % 2 ^ lb < le

/-- `V_D` holds the bit `x p` at the committed slot of every linked position. -/
def Placed (inSize lb lc L n ls le : Nat) (V : Nat → F) (x : Nat → Nat) : Prop :=
  ∀ ρ ∈ regions inSize lb lc L, ∀ c u, c < n → u < 2 ^ ρ.e → ls ≤ ρ.lo + u → ρ.lo + u < le →
    V (ρ.base + u + 2 ^ ρ.e * c) = ((x (2 ^ lb * c + (ρ.lo + u)) : Nat) : F)

/-- **One repetition's chain term against `V_D`.** If `V_D` holds `x` at the linked slots and `x`
vanishes off them, the chain term of every region, against `V_D`, is `Σ_c γ_c primeSum_c(x)`. -/
theorem rep_sum (β0 : G) (βs : List G) (γ : Nat → F) (V : Nat → F) (x : Nat → Nat)
    (inSize lb lc L n ls le : Nat) (hk : lb + lc = 7 + βs.length) (hin : inSize ≤ 2 ^ lb)
    (hfit : inSize * 2 ^ lc < 2 ^ L) (hn : n ≤ 2 ^ lc) (hle : le ≤ inSize)
    (hV : Placed inSize lb lc L n ls le V x) (hx0 : ∀ p, ¬ LinkedPos lb n ls le p → x p = 0) :
    lsum (List.range (2 ^ L)) (fun i => chainVal (liftRow R β0 γ)
        ((regions inSize lb lc L).map fun ρ => chainBlock R βs L lb lc n ls le ρ.lo ρ.e ρ.base) i * V i) =
      lsum (List.range 128) fun c => γ c * ((R.primeSum β0 βs x c : Nat) : F) := by
  -- the blocks one by one
  have a1 : lsum (List.range (2 ^ L)) (fun i => chainVal (liftRow R β0 γ)
        ((regions inSize lb lc L).map fun ρ => chainBlock R βs L lb lc n ls le ρ.lo ρ.e ρ.base) i * V i) =
      lsum (regions inSize lb lc L) fun ρ => lsum (List.range (2 ^ L)) fun i =>
        blockVal (liftRow R β0 γ) (chainBlock R βs L lb lc n ls le ρ.lo ρ.e ρ.base) i * V i := by
    simp only [chainVal, lsum_mul_right, lsum_map]
    exact lsum_comm _ _ _
  -- each block by `block_sum`, then the committed bits
  let h : Nat → Nat → F := fun c s =>
    if ls ≤ s ∧ s < le then liftW R β0 βs γ (2 ^ lb * c + s) * ((x (2 ^ lb * c + s) : Nat) : F) else 0
  have a2 : ∀ ρ ∈ regions inSize lb lc L, lsum (List.range (2 ^ L)) (fun i =>
        blockVal (liftRow R β0 γ) (chainBlock R βs L lb lc n ls le ρ.lo ρ.e ρ.base) i * V i) =
      lsum (List.range n) fun c => lsum (List.range (2 ^ ρ.e)) fun u => h c (ρ.lo + u) := by
    intro ρ hρ
    obtain ⟨he, hlo, hlos, hbase, hbL, hL⟩ := region_ok hfit hρ
    rw [block_sum R β0 βs γ V L lb lc n ls le ρ.lo ρ.e ρ.base hk he hlo (by omega) hbase hbL hL hn]
    refine lsum_congr _ _ _ fun c hc => lsum_congr _ _ _ fun u hu => ?_
    simp only [h]
    by_cases hP : ls ≤ ρ.lo + u ∧ ρ.lo + u < le
    · rw [ite_eq_left hP, ite_eq_left hP, hV ρ hρ c u (List.mem_range.1 hc) (List.mem_range.1 hu) hP.1 hP.2,
        Nat.add_assoc]
    · rw [ite_eq_right hP, ite_eq_right hP]
  rw [a1, lsum_congr _ _ _ a2, lsum_comm]
  -- the regions cover the slots
  have a3 : ∀ c, lsum (regions inSize lb lc L) (fun ρ => lsum (List.range (2 ^ ρ.e)) fun u => h c (ρ.lo + u)) =
      lsum (List.range (2 ^ lb)) (h c) := by
    intro c
    rw [regions_cover (h c) inSize lb lc L (by have := Nat.two_pow_pos lb; rw [Nat.pow_succ]; omega)]
    obtain ⟨d, hd⟩ : ∃ d, 2 ^ lb = inSize + d := ⟨2 ^ lb - inSize, by omega⟩
    rw [hd, lsum_range_add, lsum_congr (fun s => h c (inSize + s)) (fun _ => (0 : F)) (List.range d) fun s _ => by
      simp only [h, show ¬ (ls ≤ inSize + s ∧ inSize + s < le) by omega, ↓reduceIte], lsum_zero]
    grind
  rw [lsum_congr _ _ _ fun c _ => a3 c]
  -- the copies as positions
  let k' : Nat → F := fun p => liftW R β0 βs γ p * ((x p : Nat) : F)
  have a4 : ∀ c, c < 2 ^ lc → lsum (List.range (2 ^ lb)) (fun s => k' (s + 2 ^ lb * c)) =
      if c < n then lsum (List.range (2 ^ lb)) (h c) else 0 := by
    intro c _
    have hks : ∀ s, s < 2 ^ lb → k' (s + 2 ^ lb * c) = if c < n then h c s else 0 := by
      intro s hs
      have hd : (s + 2 ^ lb * c) / 2 ^ lb = c := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hs, Nat.zero_add]
      have hm : (s + 2 ^ lb * c) % 2 ^ lb = s := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
      simp only [k', h]
      by_cases hl : c < n ∧ ls ≤ s ∧ s < le
      · rw [ite_eq_left hl.1, ite_eq_left hl.2, Nat.add_comm s]
      · have hx : x (s + 2 ^ lb * c) = 0 := hx0 _ fun hp => hl (by
          unfold LinkedPos at hp; rw [hd, hm] at hp; exact hp)
        rw [hx]
        by_cases hc : c < n
        · rw [ite_eq_left hc, ite_eq_right (fun h' => hl ⟨hc, h'⟩)]
          show _ * ((0 : Nat) : F) = 0
          rw [Lean.Grind.Semiring.natCast_zero]; grind
        · rw [ite_eq_right hc]
          show _ * ((0 : Nat) : F) = 0
          rw [Lean.Grind.Semiring.natCast_zero]; grind
    rw [lsum_congr _ _ _ fun s hs => hks s (List.mem_range.1 hs)]
    by_cases hc : c < n
    · simp only [hc, ↓reduceIte]
    · simp only [hc, ↓reduceIte]; exact lsum_zero _
  have a5 := lsum_range_mul k' (2 ^ lb) (2 ^ lc)
  rw [← Nat.pow_add, hk, lsum_congr _ _ _ fun c hc => a4 c (List.mem_range.1 hc), lsum_range_lt _ _ _ hn] at a5
  rw [← a5]
  -- `Σ_p liftW p x p = Σ_c γ_c primeSum_c`
  simp only [k', liftW, BitRep.primeSum, natCast_fsum, lsum_mul_right, lsum_mul_left]
  rw [lsum_comm]
  refine lsum_congr _ _ _ fun c _ => lsum_congr _ _ _ fun p _ => ?_
  rw [Lean.Grind.Semiring.natCast_mul]
  grind

/-- **The parity link's weights on `V_D`** (`parity_link::claim`'s form): over the `Rn`
repetitions, the chain term of every region with row `liftRow β_{r,0} (γ_{128 r + ·})` and the
multiplications of `β_{r,1} .. β_{r,k}`. -/
def linkWeights (A : List (List G)) (γ : List F) (inSize lb lc L n ls le Rn : Nat) (i : Nat) : F :=
  lsum (List.range Rn) fun r =>
    chainVal (liftRow R ((A.getD r []).headD 0) fun c => γ.getD (128 * r + c) 0)
      ((regions inSize lb lc L).map fun ρ => chainBlock R (A.getD r []).tail L lb lc n ls le ρ.lo ρ.e ρ.base) i

/-- **The claim's value** (`parity_link::claim`): `Σ_m γ_m S_m`, `S_{128 r + c} = S r c`. -/
def linkValue (γ : List F) (S : Nat → Nat → Nat) (Rn : Nat) : F :=
  lsum (List.range (128 * Rn)) fun m => γ.getD m 0 * ((S (m / 128) (m % 128) : Nat) : F)

/-- The prime side's integer for MAC bit `m = 128 r + c`. -/
def primeSumM (A : List (List G)) (x : Nat → Nat) (m : Nat) : Nat :=
  R.primeSum ((A.getD (m / 128) []).headD 0) (A.getD (m / 128) []).tail x (m % 128)

/-- **The weights against `V_D` are the combined integers**: `⟨linkWeights, V_D⟩ =
Σ_m γ_m primeSum_m(x)`. -/
theorem weights_sum (A : List (List G)) (γ : List F) (V : Nat → F) (x : Nat → Nat)
    (inSize lb lc L n ls le k Rn : Nat) (hA : ∀ r, r < Rn → (A.getD r []).tail.length = k)
    (hk : lb + lc = 7 + k) (hin : inSize ≤ 2 ^ lb) (hfit : inSize * 2 ^ lc < 2 ^ L) (hn : n ≤ 2 ^ lc)
    (hle : le ≤ inSize) (hV : Placed inSize lb lc L n ls le V x)
    (hx0 : ∀ p, ¬ LinkedPos lb n ls le p → x p = 0) :
    lsum (List.range (2 ^ L)) (fun i => linkWeights R A γ inSize lb lc L n ls le Rn i * V i) =
      lsum (List.range (128 * Rn)) fun m => γ.getD m 0 * ((primeSumM R A x m : Nat) : F) := by
  simp only [linkWeights, lsum_mul_right]
  rw [lsum_comm, lsum_range_mul]
  refine lsum_congr _ _ _ fun r hr => ?_
  rw [rep_sum R _ _ _ V x inSize lb lc L n ls le (by rw [hA r (List.mem_range.1 hr)]; exact hk) hin hfit hn hle hV hx0]
  refine lsum_congr _ _ _ fun c hc => ?_
  have hc' := List.mem_range.1 hc
  have hd : (128 * r + c) / 128 = r := by omega
  have hm : (128 * r + c) % 128 = c := by omega
  simp only [primeSumM, show c + 128 * r = 128 * r + c from Nat.add_comm _ _, hd, hm]

/-- **The verifier's claim is `link_sound`'s `hcheck`.** If `V_D` holds the bits `x` at the linked
slots and `⟨linkWeights, V_D⟩ = linkValue`, the `γ`-combination of the equations
`primeSum_m(x) = S_m` vanishes. -/
theorem claim_hcheck {K : Type} [Lean.Grind.Field K] (A : List (List G)) (γ : List K) (V : Nat → K) (x : Nat → Nat) (S : Nat → Nat → Nat)
    (inSize lb lc L n ls le k Rn : Nat) (hA : ∀ r, r < Rn → (A.getD r []).tail.length = k)
    (hk : lb + lc = 7 + k) (hin : inSize ≤ 2 ^ lb) (hfit : inSize * 2 ^ lc < 2 ^ L) (hn : n ≤ 2 ^ lc)
    (hle : le ≤ inSize) (hV : Placed inSize lb lc L n ls le V x)
    (hx0 : ∀ p, ¬ LinkedPos lb n ls le p → x p = 0)
    (hclaim : lsum (List.range (2 ^ L)) (fun i => linkWeights R A γ inSize lb lc L n ls le Rn i * V i) =
      linkValue γ S Rn) :
    linComb (primeSumM R A x) (fun m => S (m / 128) (m % 128)) (128 * Rn) γ = 0 := by
  rw [weights_sum R A γ V x inSize lb lc L n ls le k Rn hA hk hin hfit hn hle hV hx0] at hclaim
  unfold linComb linkValue at *
  rw [fsum_eq_lsum, lsum_congr _ (fun m => γ.getD m 0 * ((primeSumM R A x m : Nat) : K) -
      γ.getD m 0 * ((S (m / 128) (m % 128) : Nat) : K)) _ fun m _ => by grind, lsum_sub, hclaim]
  grind

end claim

/-! ## The opening's batching -/

/-- **The `γ'`-batched opening gives the link's claim**: if `a + γ' b = 0` with `a`, `b` fixed
before `γ'` (the GKR's claim and the link's, each as `⟨w, V_D⟩ - value`), then `b = 0`, or `γ'` is
the one root of that line in `univK`. -/
theorem opening_split {K : Type} [Lean.Grind.Field K] [DecidableEq K] (univK : List K)
    (hnd : univK.Nodup) (a b γ' : K) (hγ' : γ' ∈ univK) (h : a + γ' * b = 0) :
    b = 0 ∨ (γ' ∈ univK.filter (fun g => decide (a + g * b = 0)) ∧
      (univK.filter fun g => decide (a + g * b = 0)).length ≤ 1) := by
  by_cases hb : b = 0
  · exact Or.inl hb
  · refine Or.inr ⟨List.mem_filter.2 ⟨hγ', decide_eq_true h⟩, filter_le_one univK hnd _ ?_⟩
    intro g _ g' _ hne hg hg'
    simp only [decide_eq_true_eq] at hg hg'
    exact hne (affine_root_unique hb hg hg')

/-! ## The link from the opening -/

section sound

variable {G : Type} [Lean.Grind.Field G] [DecidableEq G] [Lean.Grind.IsCharP G 2] (R : BitRep G)

/-- The `R`-repetition challenges on which the MACs of two block strings agree
(`ParityLink.mac_reps_count`). -/
def macAgree (univ : List G) (k Rn : Nat) (X X' : Nat → G) : List (List (List G)) :=
  (prodN (prodN univ (k + 1)) Rn).filter fun A => allReps (repAgree X X' (fun _ => 0) (fun _ => 0)) A 0

/-- The `γ` on which a combination of the equations `a m = b m` vanishes (`ParityLink.lin_modP`). -/
def linAgree {K : Type} [Lean.Grind.Field K] [DecidableEq K] (univK : List K) (M : Nat) (a b : Nat → Nat) :
    List (List K) :=
  (prodN univK M).filter fun γ => decide (linComb a b M γ = 0)

/-- **The parity link, from the opening.** The prime side commits `V_D`, holding the bits `x` at
the copies' linked slots; the binary side commits the bits `x'`; the link challenge `A`
(`β_{r,0} .. β_{r,k}` per repetition) is drawn after both, the sums `S` revealed, then `γ`, then
`γ'`. If the verifier's checks pass and the opening proves the `γ'`-batched claim
`⟨w_G + γ' linkWeights, V_D⟩ = c_G + γ' linkValue`, then the two bit strings agree at every
position below `2^(7+k)`, or `A` lies in `macAgree` (at most `((k+1) |univ|^k)^R` of
`|univ|^((k+1) R)`), or `γ` lies in `linAgree` (at most `|univK|^(128 R - 1)` of `|univK|^(128 R)`,
and the equations do not all hold modulo `P`), or `γ'` is the one root of a line fixed before it.

Who discharges each hypothesis:
* `hA`, `hγ`, `hγ'`: the transcript draws the challenges from these sets, in this order.
* `hk`, `hin`, `hfit`, `hn`, `hle`: the shape the verifier computes (`ParityShape::new`,
  `InputLayout::new` and `Sidecar::build`'s check that the pads and masks fit below the regions).
* `hV`: `x` is read off `V_D` at the copies' linked slots (`InputLayout::slot`); `hx0`: positions
  off the linked slots are `0` on both sides (`ParityShape::blocks`).
* `hx`: the circuit's bit checks (`Secp256k1.slotBit_le_one`); `hx'`: the binary side's bits.
* `hS`, `hμ`: the verifier's checks of the revealed sums (`parity_link::check_sums`: each at
  most `bound k`, and their parities the MACs the binary side's verifier holds).
* `hP`: `bound_lt_secpP` for `k ≤ 17`, or the field's characteristic above the bound.
* `hopen`: the opening of `V_D` (BaseFold, with the GKR's claim `w_G`, `c_G`). -/
theorem link_claim_sound {K : Type} [Lean.Grind.Field K] [DecidableEq K] {P : Nat} [Lean.Grind.IsCharP K P]
    (univ : List G) (hnd : univ.Nodup) (univK : List K) (hndK : univK.Nodup) (k Rn : Nat)
    (A : List (List G)) (hA : A ∈ prodN (prodN univ (k + 1)) Rn)
    (γ : List K) (hγ : γ ∈ prodN univK (128 * Rn)) (γ' : K) (hγ' : γ' ∈ univK)
    (inSize lb lc L n ls le : Nat) (hk : lb + lc = 7 + k) (hin : inSize ≤ 2 ^ lb)
    (hfit : inSize * 2 ^ lc < 2 ^ L) (hn : n ≤ 2 ^ lc) (hle : le ≤ inSize)
    (V : Nat → K) (x x' : Nat → Nat) (hV : Placed inSize lb lc L n ls le V x)
    (hx0 : ∀ p, ¬ LinkedPos lb n ls le p → x p = 0)
    (hx : ∀ p, p < 2 ^ (7 + k) → x p ≤ 1) (hx' : ∀ p, p < 2 ^ (7 + k) → x' p ≤ 1)
    (hP : bound k < P) (S : Nat → Nat → Nat)
    (hS : ∀ r c, r < Rn → c < 128 → S r c ≤ bound k)
    (hμ : ∀ r c, r < Rn → c < 128 → S r c % 2 = (R.bit (macL (A.getD r []) (R.blocks x') 0) c).toNat)
    (wG : Nat → K) (cG : K)
    (hopen : lsum (List.range (2 ^ L)) (fun i => (wG i + γ' * linkWeights R A γ inSize lb lc L n ls le Rn i) * V i) =
      cG + γ' * linkValue γ S Rn) :
    (∀ p, p < 2 ^ (7 + k) → x p = x' p) ∨
      (A ∈ macAgree univ k Rn (R.blocks x) (R.blocks x') ∧
        (macAgree univ k Rn (R.blocks x) (R.blocks x')).length ≤ ((k + 1) * univ.length ^ k) ^ Rn) ∨
      (γ ∈ linAgree univK (128 * Rn) (primeSumM R A x) (fun m => S (m / 128) (m % 128)) ∧
        (∃ m, m < 128 * Rn ∧ ¬ primeSumM R A x m % P = S (m / 128) (m % 128) % P) ∧
        (linAgree univK (128 * Rn) (primeSumM R A x) (fun m => S (m / 128) (m % 128))).length ≤
          univK.length ^ (128 * Rn - 1)) ∨
      (γ' ∈ univK.filter (fun g => decide (
          (lsum (List.range (2 ^ L)) (fun i => wG i * V i) - cG) +
            g * (lsum (List.range (2 ^ L)) (fun i => linkWeights R A γ inSize lb lc L n ls le Rn i * V i) -
              linkValue γ S Rn) = 0)) ∧
        (univK.filter fun g => decide (
          (lsum (List.range (2 ^ L)) (fun i => wG i * V i) - cG) +
            g * (lsum (List.range (2 ^ L)) (fun i => linkWeights R A γ inSize lb lc L n ls le Rn i * V i) -
              linkValue γ S Rn) = 0)).length ≤ 1) := by
  have hA' : ∀ r, r < Rn → (A.getD r []).tail.length = k := by
    intro r hr
    have hl := mem_prodN_length _ _ _ hA
    have hg : A.getD r [] = A[r]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have hm := mem_prodN_mem _ _ _ hA (A.getD r []) (by rw [hg]; exact List.getElem_mem _)
    obtain ⟨β0, βs, he, _, hβs⟩ := mem_prodN_cons _ _ _ hm
    rw [he]
    exact mem_prodN_length _ _ _ hβs
  have hab : (lsum (List.range (2 ^ L)) (fun i => wG i * V i) - cG) +
      γ' * (lsum (List.range (2 ^ L)) (fun i => linkWeights R A γ inSize lb lc L n ls le Rn i * V i) -
        linkValue γ S Rn) = 0 := by
    have e : lsum (List.range (2 ^ L)) (fun i => (wG i + γ' * linkWeights R A γ inSize lb lc L n ls le Rn i) * V i) =
        lsum (List.range (2 ^ L)) (fun i => wG i * V i) +
          γ' * lsum (List.range (2 ^ L)) (fun i => linkWeights R A γ inSize lb lc L n ls le Rn i * V i) := by
      rw [lsum_mul_left, ← lsum_add]
      exact lsum_congr _ _ _ fun i _ => by grind
    rw [e] at hopen
    grind
  rcases opening_split univK hndK _ _ γ' hγ' hab with hb | hr
  · have hclaim : lsum (List.range (2 ^ L)) (fun i => linkWeights R A γ inSize lb lc L n ls le Rn i * V i) =
        linkValue γ S Rn := by grind
    have hcheck := claim_hcheck R A γ V x S inSize lb lc L n ls le k Rn hA' hk hin hfit hn hle hV hx0 hclaim
    rcases R.link_sound univ hnd univK hndK k Rn A hA γ hγ x x' hx hx' hP S hS hμ hcheck with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨List.mem_filter.2 ⟨hA, h2.1⟩, h2.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨List.mem_filter.2 ⟨hγ, decide_eq_true hcheck⟩, h3.1, h3.2⟩))
  · exact Or.inr (Or.inr (Or.inr hr))

end sound

/-! ## `Fin p` as a field -/

section primeField

open Dsig.Sidecar.Prime

variable {p : Nat} [NeZero p]

/-- `a^(p-2)`, and `0⁻¹ = 0`. -/
def finInv (a : Fin p) : Fin p :=
  if a = 0 then 0 else ⟨a.val ^ (p - 2) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩

/-- Integer powers through `finInv`. -/
def finZpow (a : Fin p) : Int → Fin p
  | .ofNat n => a ^ n
  | .negSucc n => finInv (a ^ (n + 1))

theorem fin_one_val (h : 2 ≤ p) : (1 : Fin p).val = 1 := by
  show 1 % p = 1
  exact Nat.mod_eq_of_lt (by omega)

theorem finInv_mul (hp : IsPrime p) {a : Fin p} (ha : a ≠ 0) : a * finInv a = 1 := by
  have h2 := hp.two_le
  have hnd : ¬ p ∣ a.val := fun hd =>
    ha (Fin.ext (by rw [Fin.val_zero]; exact Nat.eq_zero_of_dvd_of_lt hd a.isLt))
  have hf := hp.fermat hnd
  apply Fin.ext
  rw [Fin.val_mul, fin_one_val h2, finInv, ite_eq_right ha]
  show a.val * (a.val ^ (p - 2) % p) % p = 1
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_succ', show (p - 2).succ = p - 1 by omega, hf]

theorem finInv_zero : finInv (0 : Fin p) = 0 := ite_eq_left rfl

theorem fin_zero_ne_one (h : 2 ≤ p) : (0 : Fin p) ≠ 1 := fun e => by
  have := congrArg Fin.val e
  rw [Fin.val_zero, fin_one_val h] at this
  omega

theorem finInv_ne_zero (hp : IsPrime p) {a : Fin p} (ha : a ≠ 0) : finInv a ≠ 0 := fun h => by
  have := finInv_mul hp ha
  rw [h] at this
  exact fin_zero_ne_one hp.two_le (by rw [← this]; grind)

theorem finInv_inv (hp : IsPrime p) (a : Fin p) : finInv (finInv a) = a := by
  by_cases ha : a = 0
  · subst ha; rw [finInv_zero, finInv_zero]
  · have h1 := finInv_mul hp ha
    have h2 := finInv_mul hp (finInv_ne_zero hp ha)
    calc finInv (finInv a) = (a * finInv a) * finInv (finInv a) := by rw [h1]; grind
      _ = a * (finInv a * finInv (finInv a)) := by grind
      _ = a := by rw [h2]; grind

theorem finInv_one (hp : IsPrime p) : finInv (1 : Fin p) = 1 := by
  have := finInv_mul hp (Ne.symm (fin_zero_ne_one hp.two_le))
  rw [← this]; grind

/-- **`Fin p` is a field for a prime `p`**, on the ring operations of `Lean.Grind`'s `Fin`
instance, with inverse `a^(p-2)` (Fermat, `IsPrime.fermat`). -/
abbrev primeField (hp : IsPrime p) : Lean.Grind.Field (Fin p) :=
  { (inferInstance : Lean.Grind.CommRing (Fin p)) with
    inv := finInv
    div := fun a b => a * finInv b
    zpow := ⟨finZpow⟩
    div_eq_mul_inv := fun _ _ => rfl
    zero_ne_one := fin_zero_ne_one hp.two_le
    inv_zero := finInv_zero
    mul_inv_cancel := finInv_mul hp
    zpow_zero := fun a => Lean.Grind.Semiring.pow_zero a
    zpow_succ := fun a n => Lean.Grind.Semiring.pow_succ a n
    zpow_neg := fun a i => by
      show finZpow a (-i) = finInv (finZpow a i)
      match i with
      | .ofNat 0 =>
        show finZpow a 0 = finInv (a ^ 0)
        rw [Lean.Grind.Semiring.pow_zero, finInv_one hp]
        exact Lean.Grind.Semiring.pow_zero a
      | .ofNat (n + 1) => rfl
      | .negSucc n => exact (finInv_inv hp _).symm }

theorem natCast_val (v : Fin p) : ((v.val : Nat) : Fin p) = v := by
  apply Fin.ext
  show v.val % p = v.val
  exact Nat.mod_eq_of_lt v.isLt

end primeField

/-! ## The secp256k1 sidecar -/

section secp

open Dsig.Sidecar.Secp256k1 Dsig.Curves.Secp256k1 Dsig.Emit.P256

variable {G : Type} [Lean.Grind.Field G] [DecidableEq G] [Lean.Grind.IsCharP G 2] (R : BitRep G)

/-- secp256k1's base field as a `Lean.Grind.Field` (`primeField`). -/
abbrev secpField : Lean.Grind.Field K := primeField p_prime

attribute [local instance] secpField

/-- The secp256k1 sidecar's `V_D` holds copy `c`'s slot `s` (`1 ≤ s ≤ 1281`, the linked slots) at
the committed index of `InputLayout::slot(c, s)`: the GKR reads its input layer through the same
layout (`Succinct.chunk_weight_placed`). -/
def SecpPlaced (lc L n : Nat) (V : Nat → K) (input : Nat → K) : Prop :=
  ∀ ρ ∈ regions inSize 11 lc L, ∀ c u, c < n → u < 2 ^ ρ.e → 1 ≤ ρ.lo + u → ρ.lo + u < 1282 →
    V (ρ.base + u + 2 ^ ρ.e * c) = sblock circuit circuit.lgStride c input (ρ.lo + u)

theorem p_eq_secpP : p = secpP := by decide

/-- **The secp256k1 sidecar's parity link, from the opening**: `n` copies at link positions
`2^11 c + s`, `2^lc` copy blocks (`k = lc + 4 ≤ 17`: the revealed sums fit in 128 bits, `bound_lt_two128`), in `2^L` committed slots. If the batch holds
with every copy's slot `0` one, `V_D` holds the copies' slots, the verifier's checks pass and the
opening proves the `γ'`-batched claim, then the copies are `Linked` to the binary side's
integers `vals`, or a challenge lies in one of the counted sets of `link_claim_sound`.

Who discharges each hypothesis: `h`, `hones` the GKR and the slot-0 pins
(`secp256k1Sidecar_batch_sound`); `hV` the layout through which the GKR reads `V_D`; `hlc`,
`hfit`, `hn` the shape (`ParityShape::new`, `InputLayout::new`, `Sidecar::build`); the rest as in
`link_claim_sound`, with the binary side's bits `linkBit vals n`. -/
theorem secp256k1_link_sound (univ : List G) (hnd : univ.Nodup) (univK : List K) (hndK : univK.Nodup)
    (lc L n Rn : Nat) (hlc : lc ≤ 13) (hfit : inSize * 2 ^ lc < 2 ^ L) (hn0 : 0 < n) (hn : n ≤ 2 ^ lc)
    (A : List (List G)) (hA : A ∈ prodN (prodN univ (lc + 4 + 1)) Rn)
    (γ : List K) (hγ : γ ∈ prodN univK (128 * Rn)) (γ' : K) (hγ' : γ' ∈ univK)
    {input : Nat → K} (h : (stack n circuit circuit.lgStride).Holds input)
    (hones : ∀ i, i < n → input (stackIdx (circuit.lgStride 0) i 0) = 1)
    (V : Nat → K) (hV : SecpPlaced lc L n V input) (vals : Nat → LinkVals)
    (S : Nat → Nat → Nat) (hS : ∀ r c, r < Rn → c < 128 → S r c ≤ bound (lc + 4))
    (hμ : ∀ r c, r < Rn → c < 128 →
      S r c % 2 = (R.bit (macL (A.getD r []) (R.blocks (linkBit vals n)) 0) c).toNat)
    (wG : Nat → K) (cG : K)
    (hopen : lsum (List.range (2 ^ L)) (fun i =>
        (wG i + γ' * linkWeights R A γ inSize 11 lc L n 1 1282 Rn i) * V i) =
      cG + γ' * linkValue γ S Rn) :
    Linked n input vals ∨
      (A ∈ macAgree univ (lc + 4) Rn (R.blocks (slotBit n input)) (R.blocks (linkBit vals n)) ∧
        (macAgree univ (lc + 4) Rn (R.blocks (slotBit n input)) (R.blocks (linkBit vals n))).length ≤
          ((lc + 4 + 1) * univ.length ^ (lc + 4)) ^ Rn) ∨
      (γ ∈ linAgree univK (128 * Rn) (primeSumM R A (slotBit n input)) (fun m => S (m / 128) (m % 128)) ∧
        (linAgree univK (128 * Rn) (primeSumM R A (slotBit n input)) (fun m => S (m / 128) (m % 128))).length ≤
          univK.length ^ (128 * Rn - 1)) ∨
      (γ' ∈ univK.filter (fun g => decide (
          (lsum (List.range (2 ^ L)) (fun i => wG i * V i) - cG) +
            g * (lsum (List.range (2 ^ L)) (fun i => linkWeights R A γ inSize 11 lc L n 1 1282 Rn i * V i) -
              linkValue γ S Rn) = 0)) ∧
        (univK.filter fun g => decide (
          (lsum (List.range (2 ^ L)) (fun i => wG i * V i) - cG) +
            g * (lsum (List.range (2 ^ L)) (fun i => linkWeights R A γ inSize 11 lc L n 1 1282 Rn i * V i) -
              linkValue γ S Rn) = 0)).length ≤ 1) := by
  have hin : inSize = 1943 := by decide
  have hpos : ∀ c s, s < 2 ^ 11 → (2 ^ 11 * c + s) / 2 ^ 11 = c ∧ (2 ^ 11 * c + s) % 2 ^ 11 = s := by
    intro c s hs; omega
  have hVx : Placed inSize 11 lc L n 1 1282 V (slotBit n input) := by
    intro ρ hρ c u hc hu h1 h2
    have hs : ρ.lo + u < 2 ^ 11 := by omega
    obtain ⟨hd, hm⟩ := hpos c (ρ.lo + u) hs
    rw [hV ρ hρ c u hc hu h1 h2]
    unfold slotBit
    rw [hd, hm, ite_eq_left ⟨hc, h1, by omega⟩, natCast_val]
  have hx0 : ∀ q, ¬ LinkedPos 11 n 1 1282 q → slotBit n input q = 0 := by
    intro q hq
    unfold slotBit
    rw [ite_eq_right (fun hl => hq ⟨hl.1, hl.2.1, by omega⟩)]
  have hx : ∀ q, q < 2 ^ (7 + (lc + 4)) → slotBit n input q ≤ 1 := fun q _ => slotBit_le_one hn0 h hones q
  have hx' : ∀ q, q < 2 ^ (7 + (lc + 4)) → linkBit vals n q ≤ 1 := by
    intro q _
    unfold linkBit
    split
    · exact Bool.toNat_le _
    · exact Nat.zero_le _
  have hP : bound (lc + 4) < p := by rw [p_eq_secpP]; exact bound_lt_secpP (by omega)
  rcases link_claim_sound R univ hnd univK hndK (lc + 4) Rn A hA γ hγ γ' hγ' inSize 11 lc L n 1 1282
      (by omega) (by rw [hin]; decide) hfit hn (by rw [hin]; decide) V (slotBit n input) (linkBit vals n)
      hVx hx0 hx hx' hP S hS hμ wG cG hopen with h1 | h2 | h3 | h4
  · refine Or.inl (linked_of_bits_eq fun q hq => h1 q ?_)
    have : 2 ^ 11 * n ≤ 2 ^ 11 * 2 ^ lc := Nat.mul_le_mul_left _ hn
    rw [← Nat.pow_add] at this
    rw [show 7 + (lc + 4) = 11 + lc by omega]
    omega
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl ⟨h3.1, h3.2.2⟩))
  · exact Or.inr (Or.inr (Or.inr h4))

end secp

/-! ## The deployed field `GF(2^128)` -/

section gf128

open Dsig.BinField Dsig.Piop CommRingOps

theorem gf128_len (x : GF2_128) : x.1.length = 128 := x.2.trans GF2_128.m128_length

/-- Bit `c` of `y ∈ GF(2^128)`: the coefficient of `z^c`, bit `c` of the Rust `u128`. -/
def gf128Bit (y : GF2_128) (c : Nat) : Bool := GF2.toBool (coeff y.1 c)

theorem gf128_coeff_basis (a c : Nat) :
    coeff (GF2_128.ofNat (2 ^ a)).1 c = GF2.ofBool (decide (c < 128) && decide (a = c)) := by
  show coeff (Words.toVec 128 (2 ^ a)) c = _
  rw [Words.coeff_toVec, Nat.testBit_two_pow]

theorem gf128_coeff_sum (y : GF2_128) (i : Nat) (hi : i < 128) : ∀ n,
    coeff (fsum n fun a => if gf128Bit y a then GF2_128.ofNat (2 ^ a) else 0).1 i =
      GF2.ofBool (decide (i < n) && gf128Bit y i)
  | 0 => by
    show coeff (0 : GF2_128).1 i = _
    rw [GF2_128.zero_def, K.zero_val, coeff_replicate_zero]
    rfl
  | n + 1 => by
    show coeff (_ + _ : GF2_128).1 i = _
    rw [GF2_128.add_def, K.add_val, coeff_padd, gf128_coeff_sum y i hi n]
    by_cases hb : gf128Bit y n
    · simp only [hb, ↓reduceIte]
      rw [gf128_coeff_basis, GF2.add_ofBool]
      apply congrArg GF2.ofBool
      by_cases hn : n = i
      · subst hn; simp [hb, hi]
      · have : ¬ i = n := fun h => hn h.symm
        by_cases hlt : i < n
        · simp [hlt, hn, show i < n + 1 by omega]
        · simp [hlt, hn, show ¬ i < n + 1 by omega]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [GF2_128.zero_def, K.zero_val, coeff_replicate_zero, GF2.zero_eq, GF2.add_ofBool]
      apply congrArg GF2.ofBool
      by_cases hn : n = i
      · subst hn; simp [hb]
      · by_cases hlt : i < n
        · simp [hlt, show i < n + 1 by omega]
        · simp [hlt, show ¬ i < n + 1 by omega]

/-- **The bit representation of `GF(2^128) = GF(2)[z] / (z^128 + z^7 + z^2 + z + 1)`**: bit `c`
the coefficient of `z^c`, `basis a = z^a`. With it `link_sound`, `link_claim_sound` and
`secp256k1_link_sound` hold for the field the Rust computes its MACs in. -/
def gf128BitRep : BitRep GF2_128 where
  bit := gf128Bit
  basis a := GF2_128.ofNat (2 ^ a)
  bit_add x y c := by
    show GF2.toBool (coeff (x + y : GF2_128).1 c) = _
    rw [GF2_128.add_def, K.add_val, coeff_padd]
    rfl
  decomp y := by
    apply K.ext
    refine Words.vec_ext (w := 128) (gf128_len _) (gf128_len _) fun i hi => ?_
    rw [gf128_coeff_sum y i hi 128, show decide (i < 128) = true from decide_eq_true hi, Bool.true_and]
    rfl
  bit_basis a c ha := by
    show GF2.toBool (coeff (GF2_128.ofNat (2 ^ a)).1 c) = _
    rw [gf128_coeff_basis]
    by_cases h : a = c
    · subst h; simp [ha]; rfl
    · simp only [h, decide_false, Bool.and_false]
      rw [show (a == c) = false from by simp [h]]
      rfl
  bit_high y c hc := by
    show GF2.toBool (coeff y.1 c) = false
    rw [coeff_of_length_le y.1 c (by rw [y.2, GF2_128.m128_length]; exact hc)]
    rfl

end gf128

section gf128secp

open Dsig.Sidecar.Secp256k1 Dsig.Curves.Secp256k1 Dsig.Emit.P256
open Dsig.BinField (GF2_128)

attribute [local instance] secpField

/-- **The secp256k1 sidecar's parity link in the deployed field.** `secp256k1_link_sound` with
the MAC over `GF(2^128)` (`gf128BitRep`) and its challenges drawn from all `2^128` elements: the
copies are `Linked` to the binary side's integers, or the MAC challenge lies in a set of at most
`((k+1) 2^(128 k))^R` of the `2^(128 (k+1) R)` (`k = lc + 4`), or `γ` or `γ'` in the counted sets of
`link_claim_sound`. Who discharges each hypothesis: as in `secp256k1_link_sound`. -/
theorem secp256k1_link_sound_gf128 (univK : List K) (hndK : univK.Nodup)
    (lc L n Rn : Nat) (hlc : lc ≤ 13) (hfit : inSize * 2 ^ lc < 2 ^ L) (hn0 : 0 < n) (hn : n ≤ 2 ^ lc)
    (A : List (List GF2_128)) (hA : A ∈ prodN (prodN GF2_128.elems (lc + 4 + 1)) Rn)
    (γ : List K) (hγ : γ ∈ prodN univK (128 * Rn)) (γ' : K) (hγ' : γ' ∈ univK)
    {input : Nat → K} (h : (stack n circuit circuit.lgStride).Holds input)
    (hones : ∀ i, i < n → input (stackIdx (circuit.lgStride 0) i 0) = 1)
    (V : Nat → K) (hV : SecpPlaced lc L n V input) (vals : Nat → LinkVals)
    (S : Nat → Nat → Nat) (hS : ∀ r c, r < Rn → c < 128 → S r c ≤ bound (lc + 4))
    (hμ : ∀ r c, r < Rn → c < 128 →
      S r c % 2 = (gf128Bit (macL (A.getD r []) (gf128BitRep.blocks (linkBit vals n)) 0) c).toNat)
    (wG : Nat → K) (cG : K)
    (hopen : lsum (List.range (2 ^ L)) (fun i =>
        (wG i + γ' * linkWeights gf128BitRep A γ inSize 11 lc L n 1 1282 Rn i) * V i) =
      cG + γ' * linkValue γ S Rn) :
    Linked n input vals ∨
      (A ∈ macAgree GF2_128.elems (lc + 4) Rn (gf128BitRep.blocks (slotBit n input))
          (gf128BitRep.blocks (linkBit vals n)) ∧
        (macAgree GF2_128.elems (lc + 4) Rn (gf128BitRep.blocks (slotBit n input))
          (gf128BitRep.blocks (linkBit vals n))).length ≤ ((lc + 4 + 1) * 2 ^ (128 * (lc + 4))) ^ Rn) ∨
      (γ ∈ linAgree univK (128 * Rn) (primeSumM gf128BitRep A (slotBit n input)) (fun m => S (m / 128) (m % 128)) ∧
        (linAgree univK (128 * Rn) (primeSumM gf128BitRep A (slotBit n input))
          (fun m => S (m / 128) (m % 128))).length ≤ univK.length ^ (128 * Rn - 1)) ∨
      (γ' ∈ univK.filter (fun g => decide (
          (lsum (List.range (2 ^ L)) (fun i => wG i * V i) - cG) +
            g * (lsum (List.range (2 ^ L)) (fun i => linkWeights gf128BitRep A γ inSize 11 lc L n 1 1282 Rn i * V i) -
              linkValue γ S Rn) = 0)) ∧
        (univK.filter fun g => decide (
          (lsum (List.range (2 ^ L)) (fun i => wG i * V i) - cG) +
            g * (lsum (List.range (2 ^ L)) (fun i => linkWeights gf128BitRep A γ inSize 11 lc L n 1 1282 Rn i * V i) -
              linkValue γ S Rn) = 0)).length ≤ 1) := by
  have := secp256k1_link_sound gf128BitRep GF2_128.elems GF2_128.nodup_elems univK hndK lc L n Rn hlc hfit hn0 hn
    A hA γ hγ γ' hγ' h hones V hV vals S hS hμ wG cG hopen
  rwa [GF2_128.length_elems, ← Nat.pow_mul] at this

end gf128secp

end Dsig.Sidecar.ParityLinkSound
