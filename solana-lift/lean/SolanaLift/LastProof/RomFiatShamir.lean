-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.OpeningRbr
import Dsig.ConcreteSecurity.Frac
import Dsig.Tooth

/-!
# `SolanaLift.LastProof.RomFiatShamir` — Classical Hash-Chain Fiat–Shamir Soundness in the Random Oracle Model

For a fixed start and a prefix-decodable chain, one random digest per phase,
`HashChainProtocol.rom_fiat_shamir_sound` bounds success by
`(Q+R) ε + (Q+R)(Q+R+1)/2^257` on a finite domain containing all frames.
The logged version only needs the adversary's queries in the domain.

`field_phase_digest_bound` counts preimages of six 40-bit limbs modulo
`2013265921`. An event of field mass at most `2^-128` has digest mass at
most `2^-127`. The instance `lastproof_whir_rom_bound` concerns
`Opening.accepts` with a fixed claim. It assumes the corresponding bound for
the one-digest query map (`DigestCoinOk`). The emitted verifier makes several
calls in a query phase and chooses its claim from the front transcript.
-/

namespace SolanaLift.LastProof.RomFiatShamir

open SolanaLift.LastProof SolanaLift.LastProof.Opening SolanaLift.LastProof.OpeningRbr
open Dsig.LastProof.Ext (Ext ofWords coeff_ofWords)
open Dsig.ConcreteSecurity (Frac)
open Dsig.Piop (CommRingOps)

set_option autoImplicit false
attribute [local irreducible] List.finRange List.range
set_option maxRecDepth 2000
set_option exponentiation.threshold 300
set_option maxHeartbeats 400000

/-! ## 1. Exact 40-bit mod-`p` preimage count for `Ext` challenges -/

/-- Extract an `Ext` element from six consecutive 40-bit little-endian chunks of a 256-bit digest
(matching `Transcript.coinAt` / `OracleView.coinOf`, reading bytes `5*i .. 5*i+4` mod `p`). -/
def extractExt (y : Nat) : Ext :=
  ofWords fun i => (y / 2 ^ (40 * i)) % 2 ^ 40

private theorem countP_mod_block (modulus r : Nat) (hr : r < modulus) (k : Nat) :
    ((List.range modulus).map (k * modulus + ·)).countP (fun x => decide (x % modulus = r)) = 1 := by
  rw [List.countP_map]
  have hfn : ((fun x => decide (x % modulus = r)) ∘ (k * modulus + ·)) = fun i => decide (i % modulus = r) := by
    funext i
    simp only [Function.comp_apply]
    rw [Nat.add_comm, Nat.mul_comm k modulus, Nat.add_mul_mod_self_left]
  rw [hfn]
  have aux (p r : Nat) (hr : r < p) :
      (List.range p).countP (fun i => decide (i % p = r)) = 1 := by
    have he : (List.range p).filter (fun i => decide (i % p = r)) = [r] := by
      have hmem (x : Nat) : x ∈ (List.range p).filter (fun i => decide (i % p = r)) ↔ x = r := by
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨fun ⟨h, e⟩ => (Nat.mod_eq_of_lt h).symm.trans e, by rintro rfl; exact ⟨hr, Nat.mod_eq_of_lt hr⟩⟩
      have nd := List.Pairwise.filter (fun i => decide (i % p = r)) (List.nodup_range (n := p))
      generalize (List.range p).filter _ = l at hmem nd ⊢
      cases l with
      | nil => exact absurd ((hmem r).mpr rfl) (by simp)
      | cons a l =>
        have ha := (hmem a).mp List.mem_cons_self
        subst a
        cases l with
        | nil => rfl
        | cons b l =>
          have hb := (hmem b).mp (List.mem_cons_of_mem _ List.mem_cons_self)
          subst b
          exact absurd List.mem_cons_self (List.nodup_cons.mp nd).1
    rw [List.countP_eq_length_filter, he]; rfl
  exact aux modulus r hr

theorem countP_mod_mul (modulus r : Nat) (hr : r < modulus) : ∀ m : Nat,
    (List.range (m * modulus)).countP (fun x => decide (x % modulus = r)) = m
  | 0 => by simp
  | m + 1 => by
    rw [Nat.succ_mul, List.range_add, List.countP_append, countP_mod_mul modulus r hr m,
      countP_mod_block modulus r hr m]

/-- Each residue modulo `p = 2013265921` has at most `547` preimages in `[0, 2^40)`. -/
theorem countP_40bit_mod_prime_le (r : Nat) (hr : r < prime) :
    (List.range (2 ^ 40)).countP (fun x => decide (x % prime = r)) ≤ 547 := by
  have hle : 2 ^ 40 ≤ 547 * prime := by decide +kernel
  have hsub : List.range (547 * prime) = List.range (2 ^ 40) ++
      (List.range (547 * prime - 2 ^ 40)).map (2 ^ 40 + ·) := by
    have heq : 547 * prime = 2 ^ 40 + (547 * prime - 2 ^ 40) := by omega
    conv => lhs; rw [heq, List.range_add]
  have htot := countP_mod_mul prime r hr 547
  rw [hsub, List.countP_append] at htot
  omega

private theorem countP_range_mul (A B : Nat) (P : Nat → Bool) :
    (List.range (A * B)).countP P =
      ((List.range B).map fun q => (List.range A).countP fun r => P (r + A * q)).sum := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Nat.mul_succ, List.range_add, List.countP_append, ih, List.range_succ, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton, List.countP_map]
    congr 1
    apply List.countP_congr
    intro r _
    simp only [Function.comp_apply, Nat.add_comm]

private theorem countP_chunk_step (R : Nat) (Q : Nat → Bool) (r : Nat) (hr : r < prime)
    (C : Nat) (hQ : (List.range R).countP Q ≤ C) :
    (List.range (2 ^ 40 * R)).countP (fun y => decide ((y % 2 ^ 40) % prime = r) && Q (y / 2 ^ 40)) ≤
      547 * C := by
  have hA : 0 < 2 ^ 40 := Nat.two_pow_pos 40
  rw [countP_range_mul (2 ^ 40) R]
  have hterm : ∀ q, q < R →
      (List.range (2 ^ 40)).countP (fun x =>
        decide (((x + 2 ^ 40 * q) % 2 ^ 40) % prime = r) && Q ((x + 2 ^ 40 * q) / 2 ^ 40)) ≤
      if Q q then 547 else 0 := by
    intro q _
    cases hQq : Q q with
    | false =>
      have hz : (List.range (2 ^ 40)).countP (fun x =>
          decide (((x + 2 ^ 40 * q) % 2 ^ 40) % prime = r) && Q ((x + 2 ^ 40 * q) / 2 ^ 40)) = 0 := by
        rw [List.countP_eq_zero]; intro x hx
        have hx' := List.mem_range.mp hx
        have hdiv : (x + 2 ^ 40 * q) / 2 ^ 40 = q := by
          rw [Nat.mul_comm, Nat.add_mul_div_right _ _ hA, Nat.div_eq_of_lt hx', Nat.zero_add]
        rw [hdiv, hQq]; simp
      rw [hz]; exact Nat.le_refl 0
    | true =>
      simp only [↓reduceIte]
      refine Nat.le_trans (List.countP_mono_left fun x hx h => ?_) (countP_40bit_mod_prime_le r hr)
      have hx' := List.mem_range.mp hx
      have hmod : (x + 2 ^ 40 * q) % 2 ^ 40 = x := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx']
      simp only [Bool.and_eq_true, hmod] at h
      exact h.1
  have hsumLe : ((List.range R).map fun q => (List.range (2 ^ 40)).countP (fun x =>
      decide (((x + 2 ^ 40 * q) % 2 ^ 40) % prime = r) && Q ((x + 2 ^ 40 * q) / 2 ^ 40))).sum ≤
      ((List.range R).map fun q => if Q q then 547 else 0).sum := by
    have aux : ∀ (l : List Nat) (f g : Nat → Nat), (∀ x ∈ l, f x ≤ g x) →
        (l.map f).sum ≤ (l.map g).sum := by
      intro l f g hfg
      induction l with
      | nil => simp
      | cons a l ihl =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (hfg a List.mem_cons_self) (ihl fun x hx => hfg x (List.mem_cons_of_mem a hx))
    exact aux (List.range R) _ _ fun q hq => hterm q (List.mem_range.mp hq)
  have hiteSum : ∀ (l : List Nat), (l.map fun q => if Q q then 547 else 0).sum = 547 * l.countP Q := by
    intro l
    induction l with
    | nil => simp
    | cons a l ihl =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons, ihl]
      cases Q a <;> simp [Nat.mul_succ]; omega
  rw [hiteSum] at hsumLe
  exact Nat.le_trans hsumLe (Nat.mul_le_mul_left 547 hQ)

/-- **Exact preimage bound for `extractExt`**: every element `e : Ext` has at most `547^6 · 2^16`
preimages among all `2^256` 256-bit digests. -/
theorem card_extractExt_preimage_le (e : Ext) :
    (List.range (2 ^ 256)).countP (fun y => decide (extractExt y = e)) ≤ 547 ^ 6 * 2 ^ 16 := by
  have h256 : 2 ^ 256 = 2 ^ 40 * (2 ^ 40 * (2 ^ 40 * (2 ^ 40 * (2 ^ 40 * (2 ^ 40 * 2 ^ 16))))) := by
    simp only [← Nat.pow_add]
  have hsub : ∀ y, decide (extractExt y = e) = true →
      (decide ((y % 2 ^ 40) % prime = e.c0.val) &&
      (decide (((y / 2 ^ 40) % 2 ^ 40) % prime = e.c1.val) &&
      (decide ((((y / 2 ^ 40) / 2 ^ 40) % 2 ^ 40) % prime = e.c2.val) &&
      (decide (((((y / 2 ^ 40) / 2 ^ 40) / 2 ^ 40) % 2 ^ 40) % prime = e.c3.val) &&
      (decide ((((((y / 2 ^ 40) / 2 ^ 40) / 2 ^ 40) / 2 ^ 40) % 2 ^ 40) % prime = e.c4.val) &&
       decide (((((((y / 2 ^ 40) / 2 ^ 40) / 2 ^ 40) / 2 ^ 40) / 2 ^ 40) % 2 ^ 40) % prime = e.c5.val)))))) = true := by
    intro y hy
    have heq := of_decide_eq_true hy
    have hc (k : Nat) (hk : k < 6) : ((y / 2 ^ (40 * k)) % 2 ^ 40) % prime = (e.coeff k).val := by
      have h := congrArg (fun a : Ext => (a.coeff k).val) heq
      unfold extractExt at h
      rw [coeff_ofWords _ k hk] at h
      exact h
    have hd1 : y / 2 ^ 40 = y / 2 ^ (40 * 1) := rfl
    have hd2 : (y / 2 ^ 40) / 2 ^ 40 = y / 2 ^ (40 * 2) := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
    have hd3 : ((y / 2 ^ 40) / 2 ^ 40) / 2 ^ 40 = y / 2 ^ (40 * 3) := by
      rw [hd2, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    have hd4 : (((y / 2 ^ 40) / 2 ^ 40) / 2 ^ 40) / 2 ^ 40 = y / 2 ^ (40 * 4) := by
      rw [hd3, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    have hd5 : ((((y / 2 ^ 40) / 2 ^ 40) / 2 ^ 40) / 2 ^ 40) / 2 ^ 40 = y / 2 ^ (40 * 5) := by
      rw [hd4, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    have h0 := hc 0 (by decide)
    have h1 := hc 1 (by decide)
    have h2 := hc 2 (by decide)
    have h3 := hc 3 (by decide)
    have h4 := hc 4 (by decide)
    have h5 := hc 5 (by decide)
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Ext.coeff] at h0
    simp only [Ext.coeff] at h1 h2 h3 h4 h5
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [hd5, hd4, hd3, hd2, hd1]
    exact ⟨h0, h1, h2, h3, h4, h5⟩
  have h5 : (List.range (2 ^ 40 * 2 ^ 16)).countP (fun z => decide ((z % 2 ^ 40) % prime = e.c5.val) && true) ≤
      547 * 2 ^ 16 :=
    countP_chunk_step (2 ^ 16) (fun _ => true) e.c5.val e.c5.isLt (2 ^ 16)
      (by simp)
  have h4 := countP_chunk_step (2 ^ 40 * 2 ^ 16)
    (fun z => decide ((z % 2 ^ 40) % prime = e.c5.val) && true) e.c4.val e.c4.isLt (547 * 2 ^ 16) h5
  have h3 := countP_chunk_step _
    _ e.c3.val e.c3.isLt _ h4
  have h2 := countP_chunk_step _
    _ e.c2.val e.c2.isLt _ h3
  have h1 := countP_chunk_step _
    _ e.c1.val e.c1.isLt _ h2
  have h0 := countP_chunk_step _
    _ e.c0.val e.c0.isLt _ h1
  rw [h256]
  refine Nat.le_trans (List.countP_mono_left fun y _ hy => ?_) (Nat.le_trans h0 (Nat.le_of_eq (by
    change 547 * (547 * (547 * (547 * (547 * (547 * 2 ^ 16))))) = 547 ^ 6 * 2 ^ 16
    decide +kernel)))
  have h' := hsub y hy
  simpa only [Bool.and_true] using h'

private theorem countP_or_le' {α : Type} (L : List α) (a b : α → Bool) :
    L.countP (fun x => a x || b x) ≤ L.countP a + L.countP b := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.countP_cons]
    cases a x <;> cases b x <;> simp <;> omega

private theorem nodup_sub_len_le' {α : Type} [DecidableEq α] : ∀ (L₁ L₂ : List α),
    L₁.Nodup → (∀ x ∈ L₁, x ∈ L₂) → L₁.length ≤ L₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: L₁, L₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ L₂ := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ L₁, x ∈ L₂.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun he => hnd.1 (by rw [← he]; exact hx))).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hih := nodup_sub_len_le' L₁ (L₂.erase a) hnd.2 hsub'
    have hlen : (L₂.erase a).length = L₂.length - 1 := List.length_erase_of_mem ha
    have hpos : 0 < L₂.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-- Any predicate `bad : Ext → Bool` pulled back along `extractExt` hits at most
`alphabet.countP bad * (547^6 · 2^16)` of the `2^256` digests. -/
theorem extractExt_bad_le (bad : Ext → Bool) :
    (List.range (2 ^ 256)).countP (fun y => bad (extractExt y)) ≤
      Opening.alphabet.countP bad * (547 ^ 6 * 2 ^ 16) := by
  have hsum : ∀ (L : List Ext),
      (List.range (2 ^ 256)).countP (fun y => L.any fun e => decide (extractExt y = e)) ≤
        L.length * (547 ^ 6 * 2 ^ 16) := by
    intro L
    induction L with
    | nil => simp
    | cons e L ih =>
      rw [List.length_cons, Nat.succ_mul]
      have hor := countP_or_le' (List.range (2 ^ 256))
        (fun y => decide (extractExt y = e)) (fun y => L.any fun e' => decide (extractExt y = e'))
      have he := card_extractExt_preimage_le e
      conv => rhs; rw [Nat.add_comm]
      exact Nat.le_trans hor (Nat.add_le_add he ih)
  have hmono : (List.range (2 ^ 256)).countP (fun y => bad (extractExt y)) ≤
      (List.range (2 ^ 256)).countP (fun y => (Opening.alphabet.filter bad).any fun e => decide (extractExt y = e)) := by
    apply List.countP_mono_left
    intro y _ hy
    rw [List.any_eq_true]
    exact ⟨extractExt y, List.mem_filter.mpr ⟨Opening.mem_alphabet _, hy⟩, decide_eq_true rfl⟩
  have h := hsum (Opening.alphabet.filter bad)
  rw [← List.countP_eq_length_filter] at h
  exact Nat.le_trans hmono h

/-- Exact 40-bit mod-`p` bias factor: `(547 · p)^6 · 2^16 ≤ 2 · 2^256`,
so any `2^-128`-bounded field phase over `Ext` is unconditionally `≤ 2^-127` over uniform 256-bit
digests. -/
theorem mod_p_bias_factor : (547 ^ 6 * 2 ^ 16) * prime ^ 6 ≤ 2 * 2 ^ 256 := by decide +kernel

theorem field_phase_digest_bound (bad : Ext → Bool)
    (h128 : 2 ^ 128 * Opening.alphabet.countP bad ≤ Opening.alphabet.length) :
    2 ^ 127 * (List.range (2 ^ 256)).countP (fun y => bad (extractExt y)) ≤ 2 ^ 256 := by
  rw [Opening.alphabet_length] at h128
  have h1 := extractExt_bad_le bad
  have h2 : 2 ^ 128 * ((List.range (2 ^ 256)).countP (fun y => bad (extractExt y))) ≤
      2 * 2 ^ 256 := by
    calc 2 ^ 128 * (List.range (2 ^ 256)).countP (fun y => bad (extractExt y))
        ≤ 2 ^ 128 * (Opening.alphabet.countP bad * (547 ^ 6 * 2 ^ 16)) :=
            Nat.mul_le_mul_left _ h1
      _ = (2 ^ 128 * Opening.alphabet.countP bad) * (547 ^ 6 * 2 ^ 16) := (Nat.mul_assoc _ _ _).symm
      _ ≤ prime ^ 6 * (547 ^ 6 * 2 ^ 16) := Nat.mul_le_mul_right _ h128
      _ = (547 ^ 6 * 2 ^ 16) * prime ^ 6 := Nat.mul_comm _ _
      _ ≤ 2 * 2 ^ 256 := mod_p_bias_factor
  have hpow : 2 ^ 128 = 2 * 2 ^ 127 := by decide
  rw [hpow, Nat.mul_assoc] at h2
  exact Nat.le_of_mul_le_mul_left h2 (by decide)

/-! ## 2. Exact finite-counting uniform random oracle & lazy-sampling equivalence -/

/-- A 256-bit random oracle output. -/
abbrev Digest := Fin (2 ^ 256)

/-- Adaptive strategy querying a 256-bit random oracle on byte strings. -/
inductive RomStrategy (α : Type) where
  | done (a : α)
  | query (x : List UInt8) (k : Digest → RomStrategy α)

namespace RomStrategy

variable {α : Type}

/-- Strategy makes at most `Q` oracle queries on every execution path. -/
def Within : Nat → RomStrategy α → Prop
  | _, done _ => True
  | 0, query _ _ => False
  | Q + 1, query _ k => ∀ y, Within Q (k y)

/-- All oracle queries of `A` lie inside the finite domain `Dom`. -/
def InDom (Dom : List (List UInt8)) : RomStrategy α → Prop
  | done _ => True
  | query x k => x ∈ Dom ∧ ∀ y, InDom Dom (k y)

/-- Run strategy against oracle `h`: returns output and query log `(x, h x)` (newest last). -/
def run (h : List UInt8 → Digest) : RomStrategy α → α × List (List UInt8 × Digest)
  | done a => (a, [])
  | query x k =>
    let r := run h (k (h x))
    (r.1, (x, h x) :: r.2)

theorem length_run_le (h : List UInt8 → Digest) :
    ∀ (A : RomStrategy α) (Q : Nat), A.Within Q → (A.run h).2.length ≤ Q
  | done _, _, _ => Nat.zero_le _
  | query _ _, 0, hw => absurd hw id
  | query x k, Q + 1, hw => by
    simp only [run, List.length_cons]
    exact Nat.succ_le_succ (length_run_le h (k (h x)) Q (hw _))

end RomStrategy

/-- Oracle table represented by a partial assignment `env : List (List UInt8 × Digest)`. -/
def oracleOf (env : List (List UInt8 × Digest)) (x : List UInt8) : Digest :=
  match env.find? fun e => e.1 == x with
  | some e => e.2
  | none => ⟨0, Nat.two_pow_pos 256⟩

theorem oracleOf_cons_eq (x : List UInt8) (y : Digest) (env : List (List UInt8 × Digest)) :
    oracleOf ((x, y) :: env) x = y := by
  simp [oracleOf]

theorem oracleOf_cons_ne {x z : List UInt8} (hne : x ≠ z) (y : Digest) (env : List (List UInt8 × Digest)) :
    oracleOf ((x, y) :: env) z = oracleOf env z := by
  simp [oracleOf, beq_eq_false_iff_ne.mpr hne]

theorem oracleOf_swap {x₁ x₂ : List UInt8} (hne : x₁ ≠ x₂) (y₁ y₂ : Digest)
    (env : List (List UInt8 × Digest)) :
    oracleOf ((x₁, y₁) :: (x₂, y₂) :: env) = oracleOf ((x₂, y₂) :: (x₁, y₁) :: env) := by
  funext z
  by_cases h1 : x₁ = z
  · subst h1
    rw [oracleOf_cons_eq, oracleOf_cons_ne (Ne.symm hne), oracleOf_cons_eq]
  · by_cases h2 : x₂ = z
    · subst h2
      rw [oracleOf_cons_ne h1, oracleOf_cons_eq, oracleOf_cons_eq]
    · rw [oracleOf_cons_ne h1, oracleOf_cons_ne h2, oracleOf_cons_ne h2, oracleOf_cons_ne h1]

open Classical in
/-- Exact count of completions of `env` on the remaining unqueried domain `rest` satisfying `P`. -/
noncomputable def countTables : List (List UInt8) → List (List UInt8 × Digest) →
    ((List UInt8 → Digest) → Prop) → Nat
  | [], env, P => if P (oracleOf env) then 1 else 0
  | x :: xs, env, P => ((List.finRange (2 ^ 256)).map fun y => countTables xs ((x, y) :: env) P).sum

open Classical in
/-- **Exact uniform random-oracle fraction** over all `(2^256)^|Dom|` functions `Dom → Digest`. -/
noncomputable def romFrac (Dom : List (List UInt8)) (E : (List UInt8 → Digest) → Prop) : Frac :=
  Frac.ofDiv (countTables Dom [] E) ((2 ^ 256) ^ Dom.length)

private theorem sum_map_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, ih]; omega

private theorem sum_map_comm {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Nat) :
    (l₁.map fun a => (l₂.map fun b => f a b).sum).sum =
      (l₂.map fun b => (l₁.map fun a => f a b).sum).sum := by
  induction l₁ with
  | nil => simp [sum_map_const]
  | cons a l₁ ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← sum_map_add]

theorem countTables_le (rest : List (List UInt8)) (env : List (List UInt8 × Digest))
    (P : (List UInt8 → Digest) → Prop) :
    countTables rest env P ≤ (2 ^ 256) ^ rest.length := by
  induction rest generalizing env with
  | nil => unfold countTables; split <;> simp
  | cons x xs ih =>
    unfold countTables
    have h1 := sum_map_le (List.finRange (2 ^ 256))
      (fun y => countTables xs ((x, y) :: env) P) (fun _ => (2 ^ 256) ^ xs.length)
      (fun y _ => ih ((x, y) :: env))
    rw [sum_map_const, List.length_finRange] at h1
    conv => rhs; rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]
    exact h1

theorem countTables_mono (rest : List (List UInt8)) (env : List (List UInt8 × Digest))
    (P Q : (List UInt8 → Digest) → Prop) (h : ∀ h', P h' → Q h') :
    countTables rest env P ≤ countTables rest env Q := by
  induction rest generalizing env with
  | nil =>
    unfold countTables
    split
    · rename_i hp; rw [ite_eq_left (h _ hp)]; exact Nat.le_refl _
    · exact Nat.zero_le _
  | cons x xs ih =>
    unfold countTables
    exact sum_map_le _ _ _ fun y _ => ih ((x, y) :: env)

theorem countTables_or (rest : List (List UInt8)) (env : List (List UInt8 × Digest))
    (P Q : (List UInt8 → Digest) → Prop) :
    countTables rest env (fun h => P h ∨ Q h) ≤ countTables rest env P + countTables rest env Q := by
  induction rest generalizing env with
  | nil =>
    unfold countTables
    by_cases hP : P (oracleOf env) <;> by_cases hQ : Q (oracleOf env) <;> simp [hP, hQ]
  | cons x xs ih =>
    unfold countTables
    rw [← sum_map_add]
    exact sum_map_le _ _ _ fun y _ => ih ((x, y) :: env)

theorem countTables_congr_env (rest : List (List UInt8)) {env₁ env₂ : List (List UInt8 × Digest)}
    (heq : oracleOf env₁ = oracleOf env₂) (P : (List UInt8 → Digest) → Prop) :
    countTables rest env₁ P = countTables rest env₂ P := by
  induction rest generalizing env₁ env₂ with
  | nil => unfold countTables; rw [heq]
  | cons x xs ih =>
    unfold countTables
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    apply ih
    funext z
    by_cases hxz : x = z
    · subst hxz; simp [oracleOf_cons_eq]
    · rw [oracleOf_cons_ne hxz, oracleOf_cons_ne hxz, heq]

theorem countTables_swap {x₁ x₂ : List UInt8} (hne : x₁ ≠ x₂) (xs : List (List UInt8))
    (env : List (List UInt8 × Digest)) (P : (List UInt8 → Digest) → Prop) :
    countTables (x₁ :: x₂ :: xs) env P = countTables (x₂ :: x₁ :: xs) env P := by
  simp only [countTables]
  rw [sum_map_comm]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y₂ _
  apply congrArg List.sum
  apply List.map_congr_left
  intro y₁ _
  exact countTables_congr_env xs (oracleOf_swap hne y₁ y₂ env).symm P

/-- **Exact lazy-sampling equivalence (`countTables_pull`)**:
pulling any unqueried element `x ∈ rest` (`rest.Nodup`) to the head splits the uniform oracle count
into the exact sum over all `2^256` uniformly sampled replies `y : Digest` on `rest.erase x`. -/
theorem countTables_pull : ∀ (rest : List (List UInt8)) (x : List UInt8),
    rest.Nodup → x ∈ rest → ∀ (env : List (List UInt8 × Digest)) (P : (List UInt8 → Digest) → Prop),
      countTables rest env P =
        ((List.finRange (2 ^ 256)).map fun y => countTables (rest.erase x) ((x, y) :: env) P).sum
  | [], _, _, hmem, _, _ => by cases hmem
  | a :: xs, x, hnd, hmem, env, P => by
    by_cases hax : a = x
    · subst hax
      simp [List.erase_cons_head, countTables]
    · have hnd' := List.pairwise_cons.mp hnd
      have hxMem : x ∈ xs := by
        simp only [List.mem_cons] at hmem
        exact hmem.resolve_left (Ne.symm hax)
      have herase : (a :: xs).erase x = a :: xs.erase x := by
        simp [beq_eq_false_iff_ne.mpr hax]
      rw [herase]
      have h1 : countTables (a :: xs) env P =
          ((List.finRange (2 ^ 256)).map fun ya =>
            ((List.finRange (2 ^ 256)).map fun yx =>
              countTables (xs.erase x) ((x, yx) :: (a, ya) :: env) P).sum).sum := by
        rw [countTables]
        apply congrArg List.sum
        apply List.map_congr_left
        intro ya _
        exact countTables_pull xs x hnd'.2 hxMem ((a, ya) :: env) P
      rw [h1, sum_map_comm]
      apply congrArg List.sum
      apply List.map_congr_left
      intro yx _
      simp only [countTables]
      apply congrArg List.sum
      apply List.map_congr_left
      intro ya _
      exact countTables_congr_env (xs.erase x) (oracleOf_swap (Ne.symm hax) yx ya env) P

theorem countTables_restrict (rest : List (List UInt8)) (env : List (List UInt8 × Digest))
    (P Q : (List UInt8 → Digest) → Prop)
    (h : ∀ h', (∀ e ∈ env, h' e.1 = e.2) → (P h' → Q h'))
    (hdisj : ∀ x ∈ rest, ∀ e ∈ env, x ≠ e.1)
    (hnd : rest.Nodup) (henvNd : (env.map Prod.fst).Nodup) :
    countTables rest env P ≤ countTables rest env Q := by
  induction rest generalizing env with
  | nil =>
    unfold countTables
    split
    · rename_i hp
      have hag : ∀ e ∈ env, oracleOf env e.1 = e.2 := by
        clear h hp hdisj
        intro e he
        induction env with
        | nil => cases he
        | cons p env' ih =>
          rw [List.map_cons, List.nodup_cons] at henvNd
          rcases List.mem_cons.mp he with rfl | he'
          · exact oracleOf_cons_eq _ _ _
          · have hne : p.1 ≠ e.1 := fun hEq =>
              henvNd.1 (List.mem_map.mpr ⟨e, he', hEq.symm⟩)
            rw [oracleOf_cons_ne hne]
            exact ih henvNd.2 he'
      rw [ite_eq_left (h _ hag hp)]; exact Nat.le_refl _
    · exact Nat.zero_le _
  | cons x xs ih =>
    unfold countTables
    have hnd' := List.pairwise_cons.mp hnd
    apply sum_map_le
    intro y _
    apply ih ((x, y) :: env)
    · intro h' hag
      exact h h' fun e he => hag e (List.mem_cons_of_mem _ he)
    · intro z hz e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact fun hEq => hnd'.1 z hz hEq.symm
      · exact hdisj z (List.mem_cons_of_mem x hz) e he'
    · exact hnd'.2
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hk => ?_, henvNd⟩
      obtain ⟨e, he, eq⟩ := List.mem_map.mp hk
      exact hdisj x List.mem_cons_self e he eq.symm

theorem countTables_env_hit (rest : List (List UInt8)) (env : List (List UInt8 × Digest))
    (x : List UInt8) (y : Digest) (hmem : (x, y) ∈ env) (henvNd : (env.map Prod.fst).Nodup)
    (hdisj : ∀ z ∈ rest, ∀ e ∈ env, z ≠ e.1) (hnd : rest.Nodup)
    (P : Digest → (List UInt8 → Digest) → Prop) :
    countTables rest env (fun h => P (h x) h) ≤ countTables rest env (fun h => P y h) :=
  countTables_restrict rest env _ _ (fun h hag hp => by rw [hag (x, y) hmem] at hp; exact hp)
    hdisj hnd henvNd

/-! ## 3. Exact `T (T + 1) / 2^257` Hash-Chain Random Oracle Fiat–Shamir Theorem -/

section HashChainRom

variable {M : Type}

open Classical in
/-- A hash-chain protocol over a 256-bit random oracle:
* `d0`: public initial digest before round `0`;
* `rounds`: number of rounds `R`;
* `frame d msg`: injective byte encoding of `(d, msg)` with inverse prefix decoder `framePrefix`;
* `Live`: round-by-round state function on transcripts `List (M × Digest)`. -/
structure HashChainProtocol (M : Type) where
  d0 : Digest
  rounds : Nat
  frame : Digest → M → List UInt8
  framePrefix : List UInt8 → Option Digest
  frameMsg : List UInt8 → Option M
  frame_prefix : ∀ d m, framePrefix (frame d m) = some d
  frame_msg : ∀ d m, frameMsg (frame d m) = some m
  Live : List (M × Digest) → Prop
  eps : Frac
  doomed_init : ¬ Live []
  flip_bound : ∀ (pre : List (M × Digest)) (m : M),
    pre.length < rounds → ¬ Live pre →
    ((List.finRange (2 ^ 256)).countP fun y => decide (Live (pre ++ [(m, y)]))) * eps.den ≤
      eps.num * 2 ^ 256

/-- Syntactic output-length bound on a strategy: every leaf `done msgs` has `msgs.length ≤ B`. -/
def RomStrategy.OutputsLe (B : Nat) : RomStrategy (List M) → Prop
  | .done msgs => msgs.length ≤ B
  | .query _ k => ∀ y, OutputsLe B (k y)

namespace HashChainProtocol

variable (P : HashChainProtocol M)

theorem frame_inj {d₁ d₂ : Digest} {m₁ m₂ : M} (h : P.frame d₁ m₁ = P.frame d₂ m₂) :
    d₁ = d₂ ∧ m₁ = m₂ := by
  have hp := congrArg P.framePrefix h
  have hm := congrArg P.frameMsg h
  rw [P.frame_prefix, P.frame_prefix, Option.some.injEq] at hp
  rw [P.frame_msg, P.frame_msg, Option.some.injEq] at hm
  exact ⟨hp, hm⟩

/-- Run the hash chain from digest `d` over prover messages `msgs` using oracle `h`. -/
def chainRun (h : List UInt8 → Digest) : Digest → List M → List (M × Digest)
  | _, [] => []
  | d, m :: ms =>
    let y := h (P.frame d m)
    (m, y) :: chainRun h y ms

/-- Final digest of a transcript prefix starting at `d0`. -/
def lastDig (d0 : Digest) : List (M × Digest) → Digest
  | [] => d0
  | x :: xs => ((x :: xs).getLast (List.cons_ne_nil _ _)).2

/-- Tracked lazy state: all linked digests reached so far (`reached : List (Digest × List (M × Digest))`)
and all forbidden target digests (`targets : List Digest`).
Every fresh query grows `targets` by at most `1`:
* if `framePrefix x` is already in `reached`, it is a linked query — we add `y` to `targets` and
  `(y, pre ++ [(m, y)])` to `reached` (checking whether `Live` flips!);
* otherwise it is an unlinked query — we add `framePrefix x` (if any) to `targets`, so no future
  linked query can output `framePrefix x` without hitting `targets`. -/
structure LazyState (M : Type) where
  reached : List (Digest × List (M × Digest))
  targets : List Digest
  env : List (List UInt8 × Digest)

def LazyState.init (P : HashChainProtocol M) : LazyState M :=
  ⟨[(P.d0, [])], [P.d0], []⟩

/-- Whether a transcript `tr` is completely logged in `env` from `d`. -/
def InEnv (env : List (List UInt8 × Digest)) : Digest → List (M × Digest) → Prop
  | _, [] => True
  | d, (m, y) :: rest => (P.frame d m, y) ∈ env ∧ InEnv env y rest

/-- Whether fresh reply `y` at query `x` flips `Live` on the unique linked prefix of `st`. -/
def isFlip (st : LazyState M) (x : List UInt8) (y : Digest) : Prop :=
  match P.framePrefix x, P.frameMsg x with
  | some d, some m =>
    match st.reached.find? fun pair => pair.1 == d with
    | some (_, pre) => pre.length < P.rounds ∧ P.Live (pre ++ [(m, y)])
    | none => False
  | _, _ => False

theorem inEnv_append_inv (env : List (List UInt8 × Digest)) (d : Digest) :
    ∀ (tr : List (M × Digest)) (m : M) (y : Digest),
      P.InEnv env d (tr ++ [(m, y)]) ↔
        P.InEnv env d tr ∧ (P.frame (match tr.getLast? with | some p => p.2 | none => d) m, y) ∈ env
  | [], m, y => by simp [InEnv]
  | (m0, y0) :: tr, m, y => by
    simp only [List.cons_append, InEnv, inEnv_append_inv env y0 tr m y, and_assoc]
    cases tr with
    | nil => simp
    | cons a l => simp only [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil a l)]

/-- Clean bounded-length `GoodStateB`: tracks all reachable chains of length `≤ P.rounds` with
unique digest keys (`reachedKeysUnique`) and `targets.length ≤ 1 + env.length`. -/
structure GoodStateB (st : LazyState M) : Prop where
  targetsLen : st.targets.length ≤ 1 + st.env.length
  envNd : (st.env.map Prod.fst).Nodup
  d0In : P.d0 ∈ st.targets
  reachedOk : ∀ pair ∈ st.reached, pair.1 ∈ st.targets ∧ ¬ P.Live pair.2
  reachedKeysUnique : ∀ d p₁ p₂, (d, p₁) ∈ st.reached → (d, p₂) ∈ st.reached → p₁ = p₂
  prefixCovered : ∀ e ∈ st.env, ∀ d, P.framePrefix e.1 = some d → d ∈ st.targets
  chainUnique : ∀ tr, tr.length ≤ P.rounds → P.InEnv st.env P.d0 tr →
    ((match tr.getLast? with | some p => p.2 | none => P.d0), tr) ∈ st.reached

theorem goodStateB_init : P.GoodStateB (LazyState.init P) := by
  refine ⟨by simp [LazyState.init], by simp [LazyState.init], by simp [LazyState.init],
    fun pair hp => ?_, fun d p₁ p₂ h1 h2 => ?_, fun _ h => (by cases h), fun tr _ htr => ?_⟩
  · simp only [LazyState.init, List.mem_singleton] at hp; subst hp
    exact ⟨by simp [LazyState.init], P.doomed_init⟩
  · simp only [LazyState.init, List.mem_singleton, Prod.mk.injEq] at h1 h2
    exact h1.2.trans h2.2.symm
  · cases tr with
    | nil => simp [LazyState.init]
    | cons p _ => obtain ⟨_, _⟩ := p; simp [LazyState.init, InEnv] at htr

/-- Deterministic state update on one fresh query `(x, y)`. -/
def stepStateB (st : LazyState M) (x : List UInt8) (y : Digest) : LazyState M :=
  match P.framePrefix x, P.frameMsg x with
  | some d, some m =>
    match st.reached.find? fun pair => pair.1 == d with
    | some (_, pre) =>
      if pre.length < P.rounds then
        ⟨(y, pre ++ [(m, y)]) :: st.reached, y :: st.targets, (x, y) :: st.env⟩
      else
        ⟨st.reached, y :: st.targets, (x, y) :: st.env⟩
    | none =>
      ⟨st.reached, d :: st.targets, (x, y) :: st.env⟩
  | some d, none => ⟨st.reached, d :: st.targets, (x, y) :: st.env⟩
  | none, _ => ⟨st.reached, st.targets, (x, y) :: st.env⟩

theorem stepStateB_env (st : LazyState M) (x : List UInt8) (y : Digest) :
    (P.stepStateB st x y).env = (x, y) :: st.env := by
  unfold stepStateB
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

/-- Adding a fresh query `(x, y)` with `y ∉ st.targets` and `¬ isFlip st x y` preserves `GoodStateB`. -/
theorem goodStateB_step {st : LazyState M} (hg : P.GoodStateB st) {x : List UInt8}
    (hxNew : x ∉ st.env.map Prod.fst) {y : Digest}
    (hnoHit : y ∉ st.targets) (hnoFlip : ¬ P.isFlip st x y) :
    P.GoodStateB (P.stepStateB st x y) := by
  have hstepIn : ∀ (l : List (M × Digest)), l.length ≤ P.rounds →
      P.InEnv ((x, y) :: st.env) P.d0 l →
      (P.InEnv st.env P.d0 l ∨
        ∃ l1 m0, l = l1 ++ [(m0, y)] ∧ P.InEnv st.env P.d0 l1 ∧
          P.frame (match l1.getLast? with | some p => p.2 | none => P.d0) m0 = x) := by
    intro l
    rw [← List.reverse_reverse l]
    generalize l.reverse = t
    induction t with
    | nil => intro _ _; exact .inl trivial
    | cons p t ih =>
      rw [List.reverse_cons]
      generalize t.reverse = l0 at ih ⊢
      intro hl hin'
      obtain ⟨m', y'⟩ := p
      rw [P.inEnv_append_inv] at hin'
      rcases ih (by simp at hl; omega) hin'.1 with h0 | ⟨l1, m0, rfl, hl1, hxEq⟩
      · rcases List.mem_cons.mp hin'.2 with hEq | hOld
        · obtain ⟨hxE, hyE⟩ := Prod.mk.inj hEq
          subst hyE
          exact .inr ⟨l0, m', rfl, h0, hxE⟩
        · exact .inl ((P.inEnv_append_inv st.env P.d0 l0 m' y').mpr ⟨h0, hOld⟩)
      · exfalso
        simp only [List.getLast?_append, List.getLast?_singleton] at hin'
        rcases List.mem_cons.mp hin'.2 with hEq | hOld
        · have hx2 := (Prod.mk.inj hEq).1
          have hp1 := congrArg P.framePrefix hx2
          have hp2 := congrArg P.framePrefix hxEq
          rw [P.frame_prefix] at hp1 hp2
          have hdy : (match l1.getLast? with | some p => p.2 | none => P.d0) = y :=
            Option.some.inj (hp2.trans hp1.symm)
          have hmem := hg.chainUnique l1 (by simp at hl; omega) hl1
          rw [hdy] at hmem
          exact hnoHit (hg.reachedOk _ hmem).1
        · exact hnoHit (hg.prefixCovered _ hOld y (P.frame_prefix y m'))
  have hchainClass : ∀ (tr : List (M × Digest)), tr.length ≤ P.rounds →
      P.InEnv ((x, y) :: st.env) P.d0 tr →
      P.InEnv st.env P.d0 tr ∨
        ∃ l1 m0, tr = l1 ++ [(m0, y)] ∧ l1.length < P.rounds ∧ P.InEnv st.env P.d0 l1 ∧
          P.frame (match l1.getLast? with | some p => p.2 | none => P.d0) m0 = x := by
    intro tr hlen hin
    rcases hstepIn tr hlen hin with h0 | ⟨l1, m0, rfl, hl1, hxEq⟩
    · exact .inl h0
    · exact .inr ⟨l1, m0, rfl, by simp at hlen; omega, hl1, hxEq⟩
  unfold stepStateB
  cases hpx : P.framePrefix x with
  | none =>
    refine ⟨by simp; have := hg.targetsLen; omega, by simp [hg.envNd, hxNew], hg.d0In,
      hg.reachedOk, hg.reachedKeysUnique, fun e he d hd => ?_, fun tr hlen hin => ?_⟩
    · rcases List.mem_cons.mp he with rfl | he'
      · rw [hpx] at hd; cases hd
      · exact hg.prefixCovered e he' d hd
    · rcases hchainClass tr hlen hin with hOld | ⟨l1, m0, rfl, _, _, hxEq⟩
      · exact hg.chainUnique tr hlen hOld
      · rw [← hxEq, P.frame_prefix] at hpx; cases hpx
  | some d =>
    cases hmx : P.frameMsg x with
    | none =>
      refine ⟨by simp; have := hg.targetsLen; omega, by simp [hg.envNd, hxNew],
        List.mem_cons_of_mem d hg.d0In,
        fun pair hp => ⟨List.mem_cons_of_mem d (hg.reachedOk pair hp).1, (hg.reachedOk pair hp).2⟩,
        hg.reachedKeysUnique, fun e he d' hd' => ?_, fun tr hlen hin => ?_⟩
      · rcases List.mem_cons.mp he with rfl | he'
        · rw [hpx, Option.some.injEq] at hd'; subst hd'; exact List.mem_cons_self
        · exact List.mem_cons_of_mem d (hg.prefixCovered e he' d' hd')
      · rcases hchainClass tr hlen hin with hOld | ⟨l1, m0, rfl, _, _, hxEq⟩
        · exact hg.chainUnique tr hlen hOld
        · rw [← hxEq, P.frame_msg] at hmx; cases hmx
    | some m =>
      simp only []
      cases hfind : st.reached.find? (fun pair => pair.1 == d) with
      | none =>
        refine ⟨by simp; have := hg.targetsLen; omega, by simp [hg.envNd, hxNew],
          List.mem_cons_of_mem d hg.d0In,
          fun pair hp => ⟨List.mem_cons_of_mem d (hg.reachedOk pair hp).1, (hg.reachedOk pair hp).2⟩,
          hg.reachedKeysUnique, fun e he d' hd' => ?_, fun tr hlen hin => ?_⟩
        · rcases List.mem_cons.mp he with rfl | he'
          · rw [hpx, Option.some.injEq] at hd'; subst hd'; exact List.mem_cons_self
          · exact List.mem_cons_of_mem d (hg.prefixCovered e he' d' hd')
        · rcases hchainClass tr hlen hin with hOld | ⟨l1, m0, rfl, hl1Len, hl1Old, hxEq⟩
          · exact hg.chainUnique tr hlen hOld
          · exfalso
            have hmem := hg.chainUnique l1 (by omega) hl1Old
            have hdEq : (match l1.getLast? with | some p => p.2 | none => P.d0) = d := by
              have hp := congrArg P.framePrefix hxEq
              rw [P.frame_prefix, hpx, Option.some.injEq] at hp; exact hp
            rw [hdEq] at hmem
            have hnone := List.find?_eq_none.mp hfind (d, l1) hmem
            simp at hnone
      | some pair =>
        obtain ⟨d', pre⟩ := pair
        have hd' : d' = d := by simpa using List.find?_some hfind
        subst d'
        have hpreMem : (d, pre) ∈ st.reached := List.mem_of_find?_eq_some hfind
        have hdIn : d ∈ st.targets := (hg.reachedOk (d, pre) hpreMem).1
        have huniqStep : ∀ l1 m0, l1.length < P.rounds → P.InEnv st.env P.d0 l1 →
            P.frame (match l1.getLast? with | some p => p.2 | none => P.d0) m0 = x →
            l1 = pre ∧ m0 = m := by
          intro l1 m0 hl1Len hl1Old hxEq
          have hdEq : (match l1.getLast? with | some p => p.2 | none => P.d0) = d := by
            have hp := congrArg P.framePrefix hxEq
            rw [P.frame_prefix, hpx, Option.some.injEq] at hp; exact hp
          have hmEq : m0 = m := by
            have hm := congrArg P.frameMsg hxEq
            rw [P.frame_msg, hmx, Option.some.injEq] at hm; exact hm
          have hmem := hg.chainUnique l1 (by omega) hl1Old
          rw [hdEq] at hmem
          exact ⟨hg.reachedKeysUnique d l1 pre hmem hpreMem, hmEq⟩
        by_cases hlt : pre.length < P.rounds
        · simp only [hlt, ↓reduceIte]
          have hnotLiveNew : ¬ P.Live (pre ++ [(m, y)]) := fun hl => by
            apply hnoFlip
            simp only [isFlip, hpx, hmx, hfind]
            exact ⟨hlt, hl⟩
          refine ⟨by simp; have := hg.targetsLen; omega, by simp [hg.envNd, hxNew],
            List.mem_cons_of_mem y hg.d0In, fun p' hp' => ?_, fun d2 p₁ p₂ h1 h2 => ?_,
            fun e he d2 hd2 => ?_, fun tr hlen hin => ?_⟩
          · rcases List.mem_cons.mp hp' with rfl | hpOld
            · exact ⟨List.mem_cons_self, hnotLiveNew⟩
            · exact ⟨List.mem_cons_of_mem y (hg.reachedOk p' hpOld).1, (hg.reachedOk p' hpOld).2⟩
          · rcases List.mem_cons.mp h1 with h1' | h1Old <;> rcases List.mem_cons.mp h2 with h2' | h2Old
            · exact (Prod.mk.inj h1').2.trans (Prod.mk.inj h2').2.symm
            · exfalso
              have := (Prod.mk.inj h1').1; subst this
              exact hnoHit (hg.reachedOk _ h2Old).1
            · exfalso
              have := (Prod.mk.inj h2').1; subst this
              exact hnoHit (hg.reachedOk _ h1Old).1
            · exact hg.reachedKeysUnique d2 p₁ p₂ h1Old h2Old
          · rcases List.mem_cons.mp he with rfl | he'
            · rw [hpx, Option.some.injEq] at hd2; subst hd2; exact List.mem_cons_of_mem y hdIn
            · exact List.mem_cons_of_mem y (hg.prefixCovered e he' d2 hd2)
          · rcases hchainClass tr hlen hin with hOld | ⟨l1, m0, rfl, hl1Len, hl1Old, hxEq⟩
            · exact List.mem_cons_of_mem _ (hg.chainUnique tr hlen hOld)
            · obtain ⟨rfl, rfl⟩ := huniqStep l1 m0 hl1Len hl1Old hxEq
              simp only [List.getLast?_append, List.getLast?_singleton]
              exact List.mem_cons_self
        · simp only [hlt, ↓reduceIte]
          refine ⟨by simp; have := hg.targetsLen; omega, by simp [hg.envNd, hxNew],
            List.mem_cons_of_mem y hg.d0In,
            fun p' hp' => ⟨List.mem_cons_of_mem y (hg.reachedOk p' hp').1, (hg.reachedOk p' hp').2⟩,
            hg.reachedKeysUnique, fun e he d2 hd2 => ?_, fun tr hlen hin => ?_⟩
          · rcases List.mem_cons.mp he with rfl | he'
            · rw [hpx, Option.some.injEq] at hd2; subst hd2; exact List.mem_cons_of_mem y hdIn
            · exact List.mem_cons_of_mem y (hg.prefixCovered e he' d2 hd2)
          · rcases hchainClass tr hlen hin with hOld | ⟨l1, m0, rfl, hl1Len, hl1Old, hxEq⟩
            · exact hg.chainUnique tr hlen hOld
            · obtain ⟨rfl, rfl⟩ := huniqStep l1 m0 hl1Len hl1Old hxEq
              omega

open Classical in
/-- Count of `y : Digest` hitting `st.targets` or flipping `Live` at query `x`. -/
theorem countP_hit_or_flip {st : LazyState M} (hg : P.GoodStateB st) (x : List UInt8) :
    ((List.finRange (2 ^ 256)).countP fun y => decide (y ∈ st.targets ∨ P.isFlip st x y)) * P.eps.den ≤
      st.targets.length * P.eps.den + P.eps.num * 2 ^ 256 := by
  have h1 : ((List.finRange (2 ^ 256)).countP fun y => decide (y ∈ st.targets ∨ P.isFlip st x y)) ≤
      (List.finRange (2 ^ 256)).countP (fun y => decide (y ∈ st.targets)) +
      (List.finRange (2 ^ 256)).countP (fun y => decide (P.isFlip st x y)) := by
    refine Nat.le_trans (List.countP_mono_left fun y _ hy => ?_)
      (countP_or_le' (List.finRange (2 ^ 256)) (fun y => decide (y ∈ st.targets))
        (fun y => decide (P.isFlip st x y)))
    simpa [Bool.or_eq_true] using hy
  have hhit : (List.finRange (2 ^ 256)).countP (fun y => decide (y ∈ st.targets)) ≤ st.targets.length := by
    rw [List.countP_eq_length_filter]
    exact nodup_sub_len_le' _ st.targets
      (List.Pairwise.filter _ (List.nodup_finRange (2 ^ 256)))
      fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2
  have hflip : ((List.finRange (2 ^ 256)).countP fun y => decide (P.isFlip st x y)) * P.eps.den ≤
      P.eps.num * 2 ^ 256 := by
    have noFlip (hn : ∀ y, ¬ P.isFlip st x y) :
        ((List.finRange (2^256)).countP fun y => decide (P.isFlip st x y)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro y _
      simp [hn]
    cases hpx : P.framePrefix x with
    | none => rw [noFlip (by simp [isFlip, hpx]), Nat.zero_mul]; exact Nat.zero_le _
    | some d =>
      cases hmx : P.frameMsg x with
      | none => rw [noFlip (by simp [isFlip, hpx, hmx]), Nat.zero_mul]; exact Nat.zero_le _
      | some m =>
        cases hfind : st.reached.find? (fun pair => pair.1 == d) with
        | none =>
          rw [noFlip (by simp [isFlip, hpx, hmx, hfind]), Nat.zero_mul]
          exact Nat.zero_le _
        | some pair =>
          obtain ⟨d', pre⟩ := pair
          have hf (y : Digest) : P.isFlip st x y ↔
              pre.length < P.rounds ∧ P.Live (pre ++ [(m,y)]) := by
            simp only [isFlip, hpx, hmx, hfind]
          by_cases hlt : pre.length < P.rounds
          · have hnotL : ¬ P.Live pre := (hg.reachedOk (d', pre) (List.mem_of_find?_eq_some hfind)).2
            have hb := P.flip_bound pre m hlt hnotL
            refine Nat.le_trans (Nat.mul_le_mul_right _ (List.countP_mono_left fun y _ hy => ?_)) hb
            exact decide_eq_true ((hf y).mp (of_decide_eq_true hy)).2
          · rw [noFlip (fun y h => hlt ((hf y).mp h).1), Nat.zero_mul]
            exact Nat.zero_le _
  calc _ ≤ ((List.finRange (2 ^ 256)).countP (fun y => decide (y ∈ st.targets)) +
            (List.finRange (2 ^ 256)).countP (fun y => decide (P.isFlip st x y))) * P.eps.den :=
          Nat.mul_le_mul_right _ h1
    _ = _ := Nat.add_mul _ _ _
    _ ≤ st.targets.length * P.eps.den + P.eps.num * 2 ^ 256 :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hhit) hflip

theorem chain_length (h : List UInt8 → Digest) (d : Digest) (msgs : List M) :
    (P.chainRun h d msgs).length = msgs.length := by
  induction msgs generalizing d with
  | nil => rfl
  | cons m ms ih => simp [chainRun, ih]

/-- Auxiliary induction bounding cheating counts starting from any `GoodStateB st` with remaining
query budget `Q`:
`countTables rest st.env (CheatInLog A) * P.eps.den * 2^256 ≤ (Q * P.eps.num * 2^256 + hitsSum * P.eps.den) * (2^256)^rest.length`,
where `hitsSum = ∑_{k=0}^{Q-1} (1 + st.env.length + k) = Q * (1 + st.env.length) + Q * (Q - 1) / 2`.
We write `2 * hitsSum = Q * (2 * st.env.length + Q + 1)` to avoid division completely. -/
theorem countTables_rom_inLog_aux (P : HashChainProtocol M) :
    ∀ (Q : Nat) (rest : List (List UInt8)) (st : LazyState M) (A : RomStrategy (List M)),
      rest.Nodup → (∀ x ∈ rest, ∀ e ∈ st.env, x ≠ e.1) →
      P.GoodStateB st → A.Within Q →
      A.InDom (rest ++ st.env.map Prod.fst) →
      countTables rest st.env (fun h =>
        let res := A.run h
        res.1.length = P.rounds ∧
        P.InEnv (res.2 ++ st.env) P.d0 (P.chainRun h P.d0 res.1) ∧
        P.Live (P.chainRun h P.d0 res.1)) * (2 * P.eps.den * 2 ^ 256) ≤
        (2 * Q * P.eps.num * 2 ^ 256 + Q * (2 * st.env.length + Q + 1) * P.eps.den) *
          (2 ^ 256) ^ rest.length
  | _, rest, st, .done msgs, _, _, hg, _, _ => by
    -- Base case: `res.2 = []`, so `P.InEnv st.env P.d0 (P.chainRun h P.d0 msgs)` implies
    -- `(lastDig, chainRun) ∈ st.reached`, contradicting `P.Live (chainRun ...)`.
    have hzero : countTables rest st.env (fun h =>
        let res := (RomStrategy.done msgs).run h
        res.1.length = P.rounds ∧
        P.InEnv (res.2 ++ st.env) P.d0 (P.chainRun h P.d0 res.1) ∧
        P.Live (P.chainRun h P.d0 res.1)) = 0 := by
      have hfalse : ∀ h, ¬ (msgs.length = P.rounds ∧
          P.InEnv st.env P.d0 (P.chainRun h P.d0 msgs) ∧
          P.Live (P.chainRun h P.d0 msgs)) := by
        intro h ⟨hlen, hin, hlive⟩
        have hcrLen := P.chain_length h P.d0 msgs
        have hmem := hg.chainUnique (P.chainRun h P.d0 msgs) (by omega) hin
        exact (hg.reachedOk _ hmem).2 hlive
      have hle := countTables_mono rest st.env (fun h => msgs.length = P.rounds ∧
          P.InEnv st.env P.d0 (P.chainRun h P.d0 msgs) ∧ P.Live (P.chainRun h P.d0 msgs))
        (fun _ => False) (fun h hp => hfalse h hp)
      have hz : ∀ (r : List (List UInt8)) (e : List (List UInt8 × Digest)), countTables r e (fun _ => False) = 0 := by
        intro r
        induction r with
        | nil => intro e; simp [countTables]
        | cons a r ihr =>
          intro e; unfold countTables
          have : ((List.finRange (2 ^ 256)).map fun y => countTables r ((a, y) :: e) (fun _ => False)) =
              (List.finRange (2 ^ 256)).map fun _ => 0 := by
            apply List.map_congr_left; intro y _; exact ihr _
          rw [this, sum_map_const, Nat.mul_zero]
      rw [hz] at hle; exact Nat.eq_zero_of_le_zero hle
    rw [hzero, Nat.zero_mul]; exact Nat.zero_le _
  | 0, _, _, .query _ _, _, _, _, hw, _ => absurd hw id
  | Q + 1, rest, st, .query x k, hnd, hdisj, hg, hw, hindom => by
    classical
    obtain ⟨hxDom, hkDom⟩ := hindom
    by_cases hxOld : x ∈ st.env.map Prod.fst
    · -- Repeat query: already answered in `st.env`.
      obtain ⟨e, heMem, rfl⟩ := List.mem_map.mp hxOld
      have hred : countTables rest st.env (fun h =>
          let res := (RomStrategy.query e.1 k).run h
          res.1.length = P.rounds ∧
          P.InEnv (res.2 ++ st.env) P.d0 (P.chainRun h P.d0 res.1) ∧
          P.Live (P.chainRun h P.d0 res.1)) ≤
        countTables rest st.env (fun h =>
          let res := (k e.2).run h
          res.1.length = P.rounds ∧
          P.InEnv (res.2 ++ st.env) P.d0 (P.chainRun h P.d0 res.1) ∧
          P.Live (P.chainRun h P.d0 res.1)) := by
        refine countTables_restrict rest st.env _ _ (fun h hag hp => ?_) hdisj hnd hg.envNd
        have hhe : h e.1 = e.2 := hag e heMem
        simp only [RomStrategy.run, hhe] at hp
        refine ⟨hp.1, ?_, hp.2.2⟩
        -- `(e.1, e.2) :: r.2 ++ st.env` has the same entries as `r.2 ++ st.env` since `e ∈ st.env`.
        have hmemSub : ∀ (d : Digest) (tr : List (M × Digest)),
            P.InEnv ((e.1, e.2) :: (((k e.2).run h).2 ++ st.env)) d tr →
            P.InEnv (((k e.2).run h).2 ++ st.env) d tr := by
          intro d tr
          induction tr generalizing d with
          | nil => intro _; trivial
          | cons p tr' iht =>
            intro ⟨hp1, hp2⟩
            refine ⟨?_, iht _ hp2⟩
            rcases List.mem_cons.mp hp1 with hEq | hIn
            · rw [hEq]; exact List.mem_append_right _ heMem
            · exact hIn
        exact hmemSub P.d0 _ hp.2.1
      have hih := countTables_rom_inLog_aux P Q rest st (k e.2) hnd hdisj hg (hw e.2) (hkDom e.2)
      refine Nat.le_trans (Nat.mul_le_mul_right _ hred) (Nat.le_trans hih ?_)
      apply Nat.mul_le_mul_right
      apply Nat.add_le_add
      · apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; omega
      · apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul (by omega) (by omega)
    · -- Fresh query `x ∈ rest`: pull `x` out of `rest` via `countTables_pull`.
      have hxRest : x ∈ rest := (List.mem_append.mp hxDom).resolve_right hxOld
      rw [countTables_pull rest x hnd hxRest]
      have hrestLen : rest.length = (rest.erase x).length + 1 := by
        have := List.length_erase_of_mem hxRest
        have hpos : 0 < rest.length := List.length_pos_of_mem hxRest
        omega
      have hndErase : (rest.erase x).Nodup := List.Nodup.erase x hnd
      have hdisjErase : ∀ z ∈ rest.erase x, ∀ y : Digest, ∀ e ∈ (x, y) :: st.env, z ≠ e.1 := by
        intro z hz y e he
        rcases List.mem_cons.mp he with rfl | heOld
        · exact fun hEq => by
            change z = x at hEq
            subst z
            exact (List.Nodup.not_mem_erase hnd) hz
        · exact hdisj z (List.mem_of_mem_erase hz) e heOld
      let badY : Digest → Bool := fun y => decide (y ∈ st.targets ∨ P.isFlip st x y)
      have hterm : ∀ y : Digest,
          countTables (rest.erase x) ((x, y) :: st.env) (fun h =>
            let res := (RomStrategy.query x k).run h
            res.1.length = P.rounds ∧
            P.InEnv (res.2 ++ st.env) P.d0 (P.chainRun h P.d0 res.1) ∧
            P.Live (P.chainRun h P.d0 res.1)) * (2 * P.eps.den * 2 ^ 256) ≤
          (if badY y then (2 * P.eps.den * 2 ^ 256) * (2 ^ 256) ^ (rest.erase x).length
           else (2 * Q * P.eps.num * 2 ^ 256 + Q * (2 * (st.env.length + 1) + Q + 1) * P.eps.den) *
                  (2 ^ 256) ^ (rest.erase x).length) := by
        intro y
        by_cases hby : badY y = true
        · simp only [hby, ↓reduceIte]
          rw [Nat.mul_comm]
          exact Nat.mul_le_mul_left _ (countTables_le _ _ _)
        · have hbyF : badY y = false := Bool.eq_false_iff.mpr hby
          simp only [hbyF, Bool.false_eq_true, ↓reduceIte]
          have hnotOr : ¬ (y ∈ st.targets ∨ P.isFlip st x y) := of_decide_eq_false hbyF
          have hg' : P.GoodStateB (P.stepStateB st x y) :=
            P.goodStateB_step hg hxOld (fun h => hnotOr (.inl h)) (fun h => hnotOr (.inr h))
          have henvEq : (P.stepStateB st x y).env = (x, y) :: st.env := P.stepStateB_env st x y
          have hstepLe : countTables (rest.erase x) ((x, y) :: st.env) (fun h =>
              let res := (RomStrategy.query x k).run h
              res.1.length = P.rounds ∧
              P.InEnv (res.2 ++ st.env) P.d0 (P.chainRun h P.d0 res.1) ∧
              P.Live (P.chainRun h P.d0 res.1)) ≤
            countTables (rest.erase x) (P.stepStateB st x y).env (fun h =>
              let res := (k y).run h
              res.1.length = P.rounds ∧
              P.InEnv (res.2 ++ (P.stepStateB st x y).env) P.d0 (P.chainRun h P.d0 res.1) ∧
              P.Live (P.chainRun h P.d0 res.1)) := by
            rw [henvEq]
            refine countTables_restrict (rest.erase x) ((x, y) :: st.env) _ _ (fun h hag hp => ?_)
              (fun z hz e he => hdisjErase z hz y e he) hndErase (by simp [hg.envNd, hxOld])
            have hhy : h x = y := hag (x, y) List.mem_cons_self
            simp only [RomStrategy.run, hhy] at hp
            refine ⟨hp.1, ?_, hp.2.2⟩
            have hperm : ∀ (d : Digest) (tr : List (M × Digest)),
                P.InEnv ((x, y) :: (((k y).run h).2 ++ st.env)) d tr →
                P.InEnv (((k y).run h).2 ++ (x, y) :: st.env) d tr := by
              intro d tr
              induction tr generalizing d with
              | nil => intro _; trivial
              | cons p tr' iht =>
                intro ⟨hp1, hp2⟩
                refine ⟨?_, iht _ hp2⟩
                rcases List.mem_cons.mp hp1 with hEq | hIn
                · rw [hEq]; exact List.mem_append_right _ List.mem_cons_self
                · rcases List.mem_append.mp hIn with hL | hR
                  · exact List.mem_append_left _ hL
                  · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)
            exact hperm P.d0 _ hp.2.1
          have hdom' : (k y).InDom (rest.erase x ++ (P.stepStateB st x y).env.map Prod.fst) := by
            have hsub : ∀ z ∈ rest ++ st.env.map Prod.fst,
                z ∈ rest.erase x ++ (P.stepStateB st x y).env.map Prod.fst := by
              intro z hz
              rw [henvEq, List.map_cons]
              by_cases hzx : z = x
              · subst hzx; exact List.mem_append_right _ List.mem_cons_self
              · rcases List.mem_append.mp hz with hR | hE
                · exact List.mem_append_left _ ((List.mem_erase_of_ne hzx).mpr hR)
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ hE)
            have hmonoDom : ∀ (s : RomStrategy (List M)) (D₁ D₂ : List (List UInt8)),
                (∀ z ∈ D₁, z ∈ D₂) → s.InDom D₁ → s.InDom D₂ := by
              intro s
              induction s with
              | done _ => intro _ _ _ _; trivial
              | query z kz ihz =>
                intro D₁ D₂ hs ⟨hz, hkz⟩
                exact ⟨hs z hz, fun y' => ihz y' D₁ D₂ hs (hkz y')⟩
            exact hmonoDom (k y) _ _ hsub (hkDom y)
          have hih := countTables_rom_inLog_aux P Q (rest.erase x) (P.stepStateB st x y) (k y)
            hndErase (fun z hz e he => by rw [henvEq] at he; exact hdisjErase z hz y e he)
            hg' (hw y) hdom'
          rw [henvEq] at hstepLe
          rw [henvEq, List.length_cons] at hih
          exact Nat.le_trans (Nat.mul_le_mul_right _ hstepLe) hih
      -- Sum `hterm` over all `2^256` values of `y : Digest`:
      have hmulSum : ∀ (l : List Digest) (f : Digest → Nat) (c : Nat),
          (l.map f).sum * c = (l.map fun y => f y * c).sum := fun l f c => by
        induction l with
        | nil => simp
        | cons a l ih => simp only [List.map_cons, List.sum_cons, Nat.add_mul, ih]
      rw [hmulSum]
      have hsumLe := sum_map_le (List.finRange (2 ^ 256)) _ _ fun y _ => hterm y
      have hsplitIte : ∀ (l : List Digest) (A B : Nat),
          (l.map fun y => if badY y then A else B).sum ≤ l.countP badY * A + l.length * B := by
        intro l A B
        induction l with
        | nil => simp
        | cons a l ih =>
          simp only [List.map_cons, List.sum_cons, List.countP_cons, List.length_cons, Nat.succ_mul]
          cases badY a <;> simp [Nat.add_mul] <;> omega
      have hbound := Nat.le_trans hsumLe (hsplitIte (List.finRange (2 ^ 256)) _ _)
      rw [List.length_finRange] at hbound
      have hhf := P.countP_hit_or_flip hg x
      have htl := hg.targetsLen
      have hbadMul : (List.finRange (2 ^ 256)).countP badY * (2 * P.eps.den * 2 ^ 256) ≤
          (2 * P.eps.num * 2 ^ 256 + 2 * (1 + st.env.length) * P.eps.den) * 2 ^ 256 := by
        calc (List.finRange (2 ^ 256)).countP badY * (2 * P.eps.den * 2 ^ 256)
            = ((List.finRange (2 ^ 256)).countP badY * P.eps.den) * (2 * 2 ^ 256) := by ac_rfl
          _ ≤ (st.targets.length * P.eps.den + P.eps.num * 2 ^ 256) * (2 * 2 ^ 256) :=
                Nat.mul_le_mul_right _ hhf
          _ ≤ ((1 + st.env.length) * P.eps.den + P.eps.num * 2 ^ 256) * (2 * 2 ^ 256) :=
                Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ htl) _)
          _ = (2 * P.eps.num * 2 ^ 256 + 2 * (1 + st.env.length) * P.eps.den) * 2 ^ 256 := by
                simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
      have hpowEq : 2 ^ 256 * (2 ^ 256) ^ (rest.erase x).length = (2 ^ 256) ^ rest.length := by
        rw [hrestLen, Nat.pow_succ (2 ^ 256), Nat.mul_comm]
      have harith : 2 * P.eps.num * 2 ^ 256 + 2 * (1 + st.env.length) * P.eps.den +
          (2 * Q * P.eps.num * 2 ^ 256 + Q * (2 * (st.env.length + 1) + Q + 1) * P.eps.den) =
          2 * (Q + 1) * P.eps.num * 2 ^ 256 + (Q + 1) * (2 * st.env.length + (Q + 1) + 1) * P.eps.den := by
        have h1 : 2 * (1 + st.env.length) + Q * (2 * (st.env.length + 1) + Q + 1) =
            (Q + 1) * (2 * st.env.length + (Q + 1) + 1) := by
          simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
          omega
        have h2 : 2 * P.eps.num * 2 ^ 256 + 2 * Q * P.eps.num * 2 ^ 256 =
            2 * (Q + 1) * P.eps.num * 2 ^ 256 := by
          simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
          ac_rfl
        have h3 : 2 * (1 + st.env.length) * P.eps.den + Q * (2 * (st.env.length + 1) + Q + 1) * P.eps.den =
            (Q + 1) * (2 * st.env.length + (Q + 1) + 1) * P.eps.den := by
          rw [← Nat.add_mul, h1]
        rw [← h2, ← h3]
        ac_rfl
      calc _ ≤ (List.finRange (2 ^ 256)).countP badY * (2 * P.eps.den * 2 ^ 256) *
                  (2 ^ 256) ^ (rest.erase x).length +
               2 ^ 256 * ((2 * Q * P.eps.num * 2 ^ 256 + Q * (2 * (st.env.length + 1) + Q + 1) * P.eps.den) *
                  (2 ^ 256) ^ (rest.erase x).length) := by
              simpa only [Nat.mul_assoc] using hbound
        _ ≤ ((2 * P.eps.num * 2 ^ 256 + 2 * (1 + st.env.length) * P.eps.den) * 2 ^ 256) *
                  (2 ^ 256) ^ (rest.erase x).length +
            (2 * Q * P.eps.num * 2 ^ 256 + Q * (2 * (st.env.length + 1) + Q + 1) * P.eps.den) *
                  (2 ^ 256 * (2 ^ 256) ^ (rest.erase x).length) := by
              apply Nat.add_le_add (Nat.mul_le_mul_right _ hbadMul)
              exact Nat.le_of_eq (by ac_rfl)
        _ = (2 * P.eps.num * 2 ^ 256 + 2 * (1 + st.env.length) * P.eps.den +
              (2 * Q * P.eps.num * 2 ^ 256 + Q * (2 * (st.env.length + 1) + Q + 1) * P.eps.den)) *
              (2 ^ 256) ^ rest.length := by
              rw [Nat.mul_assoc _ (2 ^ 256), hpowEq, ← Nat.add_mul]
        _ = _ := by rw [harith]

/-- **Exact `Q · ε + Q (Q + 1) / 2^257` ROM Fiat–Shamir soundness (when verifier queries are in `A`'s log).** -/
theorem rom_fiat_shamir_sound_inLog (P : HashChainProtocol M)
    (Dom : List (List UInt8)) (hDom : Dom.Nodup) (Q : Nat)
    (A : RomStrategy (List M)) (hW : A.Within Q) (hIn : A.InDom Dom) :
    romFrac Dom (fun h =>
      let res := A.run h
      res.1.length = P.rounds ∧
      P.InEnv res.2 P.d0 (P.chainRun h P.d0 res.1) ∧
      P.Live (P.chainRun h P.d0 res.1)) ≤
    ⟨Q, 1, Nat.one_pos⟩ * P.eps + ⟨Q * (Q + 1), 2 ^ 257, Nat.two_pow_pos 257⟩ := by
  have haux := countTables_rom_inLog_aux P Q Dom (LazyState.init P) A hDom
    (fun _ _ _ h => by cases h) P.goodStateB_init hW
    (by simpa [LazyState.init] using hIn)
  simp only [LazyState.init, List.append_nil, List.length_nil, Nat.mul_zero, Nat.zero_add] at haux
  unfold romFrac Frac.ofDiv
  have hDomPos : 0 < (2 ^ 256) ^ Dom.length := Nat.pow_pos (Nat.two_pow_pos 256)
  rw [dite_eq_left hDomPos]
  show countTables Dom [] _ * ((1 * P.eps.den) * 2 ^ 257) ≤
    (Q * P.eps.num * 2 ^ 257 + Q * (Q + 1) * (1 * P.eps.den)) * (2 ^ 256) ^ Dom.length
  have h257 : 2 ^ 257 = 2 * 2 ^ 256 := by decide
  rw [Nat.one_mul, h257]
  have h1 : countTables Dom [] (fun h =>
        let res := A.run h
        res.1.length = P.rounds ∧ P.InEnv res.2 P.d0 (P.chainRun h P.d0 res.1) ∧
        P.Live (P.chainRun h P.d0 res.1)) * (P.eps.den * (2 * 2 ^ 256)) =
      countTables Dom [] (fun h =>
        let res := A.run h
        res.1.length = P.rounds ∧ P.InEnv res.2 P.d0 (P.chainRun h P.d0 res.1) ∧
        P.Live (P.chainRun h P.d0 res.1)) * (2 * P.eps.den * 2 ^ 256) := by ac_rfl
  rw [h1]
  refine Nat.le_trans haux (Nat.le_of_eq ?_)
  apply congrArg (fun t => t * (2 ^ 256) ^ Dom.length)
  apply congrArg (fun t => t + Q * (Q + 1) * P.eps.den)
  ac_rfl

/-- Verifier completion wrapper: queries the remaining hash-chain steps of `msgs` after `A` halts. -/
def finishChain (P : HashChainProtocol M) (orig : List M) : Digest → List M → RomStrategy (List M)
  | _, [] => .done orig
  | d, m :: ms => .query (P.frame d m) fun y => finishChain P orig y ms

def appendChain (P : HashChainProtocol M) : RomStrategy (List M) → RomStrategy (List M)
  | .done msgs => finishChain P msgs P.d0 msgs
  | .query x k => .query x fun y => appendChain P (k y)

theorem finishChain_within (P : HashChainProtocol M) (orig : List M) (d : Digest) (ms : List M) :
    (finishChain P orig d ms).Within ms.length := by
  induction ms generalizing d with
  | nil => trivial
  | cons m ms ih => intro y; exact ih y

theorem within_mono : ∀ (n m : Nat) (t : RomStrategy (List M)), n ≤ m → t.Within n → t.Within m
  | 0, m, .done _, _, _ => by cases m <;> trivial
  | 0, _, .query _ _, _, h => absurd h id
  | _ + 1, 0, _, hnm, _ => by omega
  | _ + 1, _ + 1, .done _, _, _ => trivial
  | n + 1, m + 1, .query _ k, hnm, h => fun y => within_mono n m (k y) (by omega) (h y)

theorem appendChain_within_clean (P : HashChainProtocol M) :
    ∀ (Q : Nat) (A : RomStrategy (List M)), A.Within Q → A.OutputsLe P.rounds →
      (appendChain P A).Within (Q + P.rounds)
  | Q, .done msgs, _, hlen =>
    within_mono msgs.length _ _ (by change msgs.length ≤ P.rounds at hlen; omega) (finishChain_within P msgs P.d0 msgs)
  | 0, .query _ _, hw, _ => absurd hw id
  | Q + 1, .query x k, hw, hlen => by
    rw [show Q + 1 + P.rounds = (Q + P.rounds) + 1 by omega]
    intro y
    exact appendChain_within_clean P Q (k y) (hw y) (hlen y)

theorem finishChain_run (P : HashChainProtocol M) (orig : List M) (h : List UInt8 → Digest) :
    ∀ (d : Digest) (ms : List M),
      ((finishChain P orig d ms).run h).1 = orig ∧
      P.InEnv ((finishChain P orig d ms).run h).2 d (P.chainRun h d ms)
  | _, [] => ⟨rfl, trivial⟩
  | d, m :: ms => by
    obtain ⟨h1, h2⟩ := finishChain_run P orig h (h (P.frame d m)) ms
    refine ⟨h1, List.mem_cons_self, ?_⟩
    have hsub : ∀ (d' : Digest) (tr : List (M × Digest)),
        P.InEnv ((finishChain P orig (h (P.frame d m)) ms).run h).2 d' tr →
        P.InEnv ((P.frame d m, h (P.frame d m)) :: ((finishChain P orig (h (P.frame d m)) ms).run h).2) d' tr := by
      intro d' tr
      induction tr generalizing d' with
      | nil => intro _; trivial
      | cons p tr' ih => intro ⟨a, b⟩; exact ⟨List.mem_cons_of_mem _ a, ih _ b⟩
    exact hsub _ _ h2

theorem appendChain_run (P : HashChainProtocol M) (h : List UInt8 → Digest) (A : RomStrategy (List M)) :
    ((appendChain P A).run h).1 = (A.run h).1 ∧
    P.InEnv ((appendChain P A).run h).2 P.d0 (P.chainRun h P.d0 (A.run h).1) := by
  induction A with
  | done msgs => exact finishChain_run P msgs h P.d0 msgs
  | query x k ih =>
    obtain ⟨h1, h2⟩ := ih (h x)
    refine ⟨h1, ?_⟩
    have hsub : ∀ (d' : Digest) (tr : List (M × Digest)),
        P.InEnv ((appendChain P (k (h x))).run h).2 d' tr →
        P.InEnv ((x, h x) :: ((appendChain P (k (h x))).run h).2) d' tr := by
      intro d' tr
      induction tr generalizing d' with
      | nil => intro _; trivial
      | cons p tr' iht => intro ⟨a, b⟩; exact ⟨List.mem_cons_of_mem _ a, iht _ b⟩
    exact hsub _ _ h2

theorem finishChain_inDom (P : HashChainProtocol M) (Dom : List (List UInt8)) (orig : List M)
    (hframe : ∀ d m, P.frame d m ∈ Dom) :
    ∀ (d : Digest) (ms : List M), (finishChain P orig d ms).InDom Dom
  | _, [] => trivial
  | d, m :: ms => ⟨hframe d m, fun y => finishChain_inDom P Dom orig hframe y ms⟩

theorem appendChain_inDom (P : HashChainProtocol M) (Dom : List (List UInt8))
    (hframe : ∀ d m, P.frame d m ∈ Dom) (A : RomStrategy (List M)) (hIn : A.InDom Dom) :
    (appendChain P A).InDom Dom := by
  induction A with
  | done msgs => exact finishChain_inDom P Dom msgs hframe P.d0 msgs
  | query x k ih => exact ⟨hIn.1, fun y => ih y (hIn.2 y)⟩

/-- Classical ROM bound with verifier completion.
For any `R`-round hash-chain protocol `P` with round-by-round digest error `≤ P.eps`, any
`Q`-query adaptive adversary `A` (`A.Within Q`, `A.OutputsLe P.rounds`, `A.InDom Dom`, with
all chain frames inside `Dom`):
```
romFrac Dom (fun h => (A.run h).1.length = P.rounds ∧ P.Live (P.chainRun h P.d0 (A.run h).1))
  ≤ (Q + R) * P.eps + (Q + R) * (Q + R + 1) / 2^257
```
The count uses the flip bound and frame inverses in `HashChainProtocol`. -/
theorem rom_fiat_shamir_sound (P : HashChainProtocol M)
    (Dom : List (List UInt8)) (hDom : Dom.Nodup)
    (hframe : ∀ d m, P.frame d m ∈ Dom)
    (Q : Nat) (A : RomStrategy (List M)) (hW : A.Within Q) (hLen : A.OutputsLe P.rounds)
    (hIn : A.InDom Dom) :
    romFrac Dom (fun h =>
      (A.run h).1.length = P.rounds ∧ P.Live (P.chainRun h P.d0 (A.run h).1)) ≤
    ⟨Q + P.rounds, 1, Nat.one_pos⟩ * P.eps +
      ⟨(Q + P.rounds) * (Q + P.rounds + 1), 2 ^ 257, Nat.two_pow_pos 257⟩ := by
  have h1 := rom_fiat_shamir_sound_inLog P Dom hDom (Q + P.rounds) (appendChain P A)
    (appendChain_within_clean P Q A hW hLen) (appendChain_inDom P Dom hframe A hIn)
  refine Frac.le_trans ?_ h1
  unfold romFrac Frac.ofDiv
  have hDomPos : 0 < (2 ^ 256) ^ Dom.length := Nat.pow_pos (Nat.two_pow_pos 256)
  rw [dite_eq_left hDomPos, dite_eq_left hDomPos]
  apply Nat.mul_le_mul_right
  apply countTables_mono
  intro h ⟨hlen, hlive⟩
  obtain ⟨hOut, hEnv⟩ := appendChain_run P h A
  dsimp only
  rw [hOut]
  exact ⟨hlen, hEnv, hlive⟩

end HashChainProtocol
end HashChainRom

/-! ## 4. Fixed-claim WHIR with one digest per phase -/

section WhirRom

variable {M : Type}

/-- Convert a hash-chain transcript `List (M × Digest)` into an `Opening` transcript
`List (Msg Ext × Coin Ext)` starting at phase offset `off`. -/
def toOpeningTx (decodeMsg : M → Opening.Msg Ext) (coinOf : Nat → Digest → Opening.Coin Ext) :
    Nat → List (M × Digest) → List (Opening.Msg Ext × Opening.Coin Ext)
  | _, [] => []
  | off, (m, y) :: rest => (decodeMsg m, coinOf off y) :: toOpeningTx decodeMsg coinOf (off + 1) rest

theorem toOpeningTx_length (decodeMsg : M → Opening.Msg Ext) (coinOf : Nat → Digest → Opening.Coin Ext) :
    ∀ (off : Nat) (tr : List (M × Digest)), (toOpeningTx decodeMsg coinOf off tr).length = tr.length
  | _, [] => rfl
  | off, _ :: rest => by simp [toOpeningTx, toOpeningTx_length decodeMsg coinOf (off + 1) rest]

theorem toOpeningTx_append (decodeMsg : M → Opening.Msg Ext) (coinOf : Nat → Digest → Opening.Coin Ext) :
    ∀ (off : Nat) (a b : List (M × Digest)),
      toOpeningTx decodeMsg coinOf off (a ++ b) =
        toOpeningTx decodeMsg coinOf off a ++ toOpeningTx decodeMsg coinOf (off + a.length) b
  | _, [], _ => by simp [toOpeningTx]
  | off, x :: a, b => by
    simp only [List.cons_append, toOpeningTx, List.length_cons]
    rw [toOpeningTx_append decodeMsg coinOf (off + 1) a b, show off + 1 + a.length = off + (a.length + 1) by omega]

theorem toOpeningTx_take (decodeMsg : M → Opening.Msg Ext) (coinOf : Nat → Digest → Opening.Coin Ext) :
    ∀ (off k : Nat) (tr : List (M × Digest)),
      (toOpeningTx decodeMsg coinOf off tr).take k = toOpeningTx decodeMsg coinOf off (tr.take k)
  | _, 0, _ => rfl
  | _, _ + 1, [] => rfl
  | off, k + 1, _ :: rest => by
    simp [toOpeningTx, toOpeningTx_take decodeMsg coinOf (off + 1) k rest]

theorem toOpeningTx_getElem (decodeMsg : M → Opening.Msg Ext) (coinOf : Nat → Digest → Opening.Coin Ext) :
    ∀ (off k : Nat) (tr : List (M × Digest)) (hk : k < tr.length),
      (toOpeningTx decodeMsg coinOf off tr)[k]'(by rw [toOpeningTx_length]; exact hk) =
        (decodeMsg (tr[k]'hk).1, coinOf (off + k) (tr[k]'hk).2)
  | _, _, [], hk => by simp at hk
  | off, 0, _ :: _, _ => by simp [toOpeningTx]
  | off, k + 1, _ :: rest, hk => by
    simp only [toOpeningTx, List.getElem_cons_succ]
    rw [toOpeningTx_getElem decodeMsg coinOf (off + 1) k rest (by simpa using hk),
      show off + 1 + k = off + (k + 1) by omega]

/-- A digest-to-coin extractor `coinOf` respects `Opening.PhaseBound` at `2^-127`:
* on every field phase (`.fold`, `.ood`, `.gam`, `.fin`), it uses `Coin.fe (extractExt y.val)`
  (whose `≤ 2^-127` bound is proved unconditionally by `field_phase_digest_bound`);
* on every `.query i` phase, any `PhaseBound`-satisfying query bad set pulls back to at most
  `2^-127` of `Fin (2^256)`. -/
def DigestCoinOk (p : Plan) (coinOf : Nat → Digest → Opening.Coin Ext) : Prop :=
  (∀ i, i < (Opening.phases p).length →
    match (Opening.phases p)[i]! with
    | .query _ =>
      ∀ bad : Opening.Coin Ext → Bool,
        Opening.PhaseBound p Opening.alphabet (Opening.msOf p) ((Opening.phases p)[i]!) bad →
        2 ^ 127 * ((List.finRange (2 ^ 256)).countP fun y => bad (coinOf i y)) ≤ 2 ^ 256
    | _ => ∀ y : Digest, coinOf i y = Opening.Coin.fe (extractExt y.val))

private theorem map_val_finRange : ∀ n : Nat, (List.finRange n).map Fin.val = List.range n
  | 0 => by unfold List.finRange List.range; rfl
  | n + 1 => by
    rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton, List.range_succ]
    have hcomp : (Fin.val ∘ Fin.castSucc : Fin n → Nat) = Fin.val := funext fun _ => rfl
    rw [hcomp, map_val_finRange n]
    rfl

theorem countP_finRange_eq_range (n : Nat) (f : Nat → Bool) :
    (List.finRange n).countP (fun y : Fin n => f y.val) = (List.range n).countP f := by
  rw [← map_val_finRange n, List.countP_map]
  rfl

/-- Pullback of any `PhaseBound`-satisfying predicate across `coinOf` hits at most `2^-127` of
`Fin (2^256)` — proved unconditionally on all field phases via `field_phase_digest_bound` and
`Opening.phase_count`. -/
theorem phase_digest_bound_127 (p : Plan) (hp : p ∈ plans)
    (coinOf : Nat → Digest → Opening.Coin Ext) (hcoin : DigestCoinOk p coinOf)
    (i : Nat) (hi : i < (Opening.phases p).length) (bad : Opening.Coin Ext → Bool)
    (hb : Opening.PhaseBound p Opening.alphabet (Opening.msOf p) ((Opening.phases p)[i]!) bad) :
    ((List.finRange (2 ^ 256)).countP fun y => bad (coinOf i y)) * 2 ^ 127 ≤ 2 ^ 256 := by
  have hci := hcoin i hi
  have hmem : (Opening.phases p)[i]! ∈ Opening.phases p := by
    rw [getElem!_def, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  have hpc := Opening.phase_count p hp ((Opening.phases p)[i]!) hmem bad hb
  cases hph : (Opening.phases p)[i]! with
  | query r =>
    rw [hph] at hci
    rw [Nat.mul_comm]
    exact hci bad (by rwa [← hph])
  | fold _ _ | ood _ | gam _ | fin _ =>
    rw [hph] at hci hpc
    simp only [Opening.coinsOf, List.countP_map, List.length_map] at hpc
    have hfun : (fun y : Digest => bad (coinOf i y)) = fun y : Digest => (bad ∘ Opening.Coin.fe) (extractExt y.val) := by
      funext y; simp [hci y]
    rw [hfun, countP_finRange_eq_range _ (fun n => (bad ∘ Opening.Coin.fe) (extractExt n)), Nat.mul_comm]
    exact field_phase_digest_bound (bad ∘ Opening.Coin.fe) hpc

open Classical in
/-- Build the `HashChainProtocol` instance for `SolanaLift.LastProof.Opening` on a false statement
`(f0, W, v)` using our proved `OpeningRbr.plans_openingSound_of_lineMca`. -/
noncomputable def whirHashChainProtocol (p : Plan) (hp : p ∈ plans)
    (hmca : ∀ i, i < p.rounds.length →
      DktLineMca Opening.alphabet (OracleView.roots (p.rounds[i]!).D)
        (p.rounds[i]!).D (roundDim p i) (Opening.msOf p i))
    (f0 : Nat → List Ext) (W : Nat → Ext) (v : Ext)
    (d0 : Digest) (frame : Digest → M → List UInt8)
    (framePrefix : List UInt8 → Option Digest) (frameMsg : List UInt8 → Option M)
    (hfp : ∀ d m, framePrefix (frame d m) = some d) (hfm : ∀ d m, frameMsg (frame d m) = some m)
    (decodeMsg : M → Opening.Msg Ext) (coinOf : Nat → Digest → Opening.Coin Ext)
    (hcoin : DigestCoinOk p coinOf) : HashChainProtocol M :=
  let bad := Classical.choose (plans_openingSound_of_lineMca p hp hmca id f0 W v)
  { d0 := d0
    rounds := (Opening.phases p).length
    frame := frame
    framePrefix := framePrefix
    frameMsg := frameMsg
    frame_prefix := hfp
    frame_msg := hfm
    Live := fun tr => ∃ k, ∃ hk : k < tr.length,
      let otx := toOpeningTx decodeMsg coinOf 0 tr
      bad k (otx.take k) (otx[k]'(by rw [toOpeningTx_length]; exact hk)).1
        (otx[k]'(by rw [toOpeningTx_length]; exact hk)).2 = true
    eps := Frac.twoNeg 127
    doomed_init := by rintro ⟨k, hk, _⟩; simp at hk
    flip_bound := fun pre m hlt hdead => by
      have hbadBound := (Classical.choose_spec (plans_openingSound_of_lineMca p hp hmca id f0 W v)).2
        pre.length (toOpeningTx decodeMsg coinOf 0 pre) (decodeMsg m) hlt
      have hsub : ∀ y : Digest,
          (∃ k, ∃ hk : k < (pre ++ [(m, y)]).length,
            let otx := toOpeningTx decodeMsg coinOf 0 (pre ++ [(m, y)])
            bad k (otx.take k) (otx[k]'(by rw [toOpeningTx_length]; exact hk)).1
              (otx[k]'(by rw [toOpeningTx_length]; exact hk)).2 = true) →
          bad pre.length (toOpeningTx decodeMsg coinOf 0 pre) (decodeMsg m) (coinOf pre.length y) = true := by
        intro y ⟨k, hk, hbk⟩
        dsimp only at hbk
        simp only [List.length_append, List.length_singleton] at hk
        by_cases hkLt : k < pre.length
        · exfalso
          apply hdead
          refine ⟨k, hkLt, ?_⟩
          have htake : (toOpeningTx decodeMsg coinOf 0 (pre ++ [(m, y)])).take k =
              (toOpeningTx decodeMsg coinOf 0 pre).take k := by
            rw [toOpeningTx_take, toOpeningTx_take, List.take_append_of_le_length (Nat.le_of_lt hkLt)]
          have hget : (toOpeningTx decodeMsg coinOf 0 (pre ++ [(m, y)]))[k]'(by rw [toOpeningTx_length]; simp; omega) =
              (toOpeningTx decodeMsg coinOf 0 pre)[k]'(by rw [toOpeningTx_length]; exact hkLt) := by
            rw [toOpeningTx_getElem decodeMsg coinOf 0 k _ (by simp; omega),
              toOpeningTx_getElem decodeMsg coinOf 0 k pre hkLt, List.getElem_append_left hkLt]
          rw [htake, hget] at hbk
          exact hbk
        · have hkEq : k = pre.length := by omega
          subst hkEq
          have htake : (toOpeningTx decodeMsg coinOf 0 (pre ++ [(m, y)])).take pre.length =
              toOpeningTx decodeMsg coinOf 0 pre := by
            rw [toOpeningTx_take, List.take_left]
          have hget : (toOpeningTx decodeMsg coinOf 0 (pre ++ [(m, y)]))[pre.length]'(by rw [toOpeningTx_length]; simp) =
              (decodeMsg m, coinOf pre.length y) := by
            rw [toOpeningTx_getElem decodeMsg coinOf 0 pre.length _ (by simp)]
            simp
          rw [htake, hget] at hbk
          exact hbk
      have h127 := phase_digest_bound_127 p hp coinOf hcoin pre.length hlt _ hbadBound
      refine Nat.le_trans (Nat.mul_le_mul_right (2 ^ 127) ?_)
        (Nat.le_trans h127 (Nat.le_of_eq (Nat.one_mul _).symm))
      exact List.countP_mono_left fun y _ hy => hsub y (@of_decide_eq_true _ (Classical.propDecidable _) hy) }

/-- For a fixed false opening claim and a one-digest-per-phase hash chain,
the cost is the sum of the per-draw bound and a term for repeated or
anticipated digests. The query extractor must satisfy `DigestCoinOk`. -/
theorem lastproof_whir_rom_bound (p : Plan) (hp : p ∈ plans)
    (hmca : ∀ i, i < p.rounds.length →
      DktLineMca Opening.alphabet (OracleView.roots (p.rounds[i]!).D)
        (p.rounds[i]!).D (roundDim p i) (Opening.msOf p i))
    (f0 : Nat → List Ext) (W : Nat → Ext) (v : Ext)
    (hfalse : ¬ ∃ T, Opening.Close p OracleView.roots (Opening.msOf p 0) f0 T ∧
      Dsig.LastProof.wsum W T (2 ^ p.n) = v)
    (d0 : Digest) (frame : Digest → M → List UInt8)
    (framePrefix : List UInt8 → Option Digest) (frameMsg : List UInt8 → Option M)
    (hfp : ∀ d m, framePrefix (frame d m) = some d) (hfm : ∀ d m, frameMsg (frame d m) = some m)
    (decodeMsg : M → Opening.Msg Ext) (coinOf : Nat → Digest → Opening.Coin Ext)
    (hcoin : DigestCoinOk p coinOf)
    (Dom : List (List UInt8)) (hDom : Dom.Nodup) (hframe : ∀ d m, frame d m ∈ Dom)
    (Q : Nat) (A : RomStrategy (List M)) (hW : A.Within Q)
    (hLen : A.OutputsLe (Opening.phases p).length) (hIn : A.InDom Dom) :
    let P := whirHashChainProtocol p hp hmca f0 W v d0 frame framePrefix frameMsg hfp hfm decodeMsg coinOf hcoin
    romFrac Dom (fun h =>
      Opening.accepts p OracleView.roots f0 W v (toOpeningTx decodeMsg coinOf 0 (P.chainRun h d0 (A.run h).1)) = true) ≤
    ⟨Q + (Opening.phases p).length, 1, Nat.one_pos⟩ * Frac.twoNeg 127 +
      ⟨(Q + (Opening.phases p).length) * (Q + (Opening.phases p).length + 1), 2 ^ 257, Nat.two_pow_pos 257⟩ := by
  intro P
  have hrom := P.rom_fiat_shamir_sound Dom hDom hframe Q A hW hLen hIn
  refine Frac.le_trans ?_ hrom
  unfold romFrac Frac.ofDiv
  have hDomPos : 0 < (2 ^ 256) ^ Dom.length := Nat.pow_pos (Nat.two_pow_pos 256)
  rw [dite_eq_left hDomPos, dite_eq_left hDomPos]
  apply Nat.mul_le_mul_right
  apply countTables_mono
  intro h hacc
  have hlenOtx : (toOpeningTx decodeMsg coinOf 0 (P.chainRun h d0 (A.run h).1)).length = (Opening.phases p).length := by
    unfold Opening.accepts at hacc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
    exact hacc.1.1.2
  have hcrLen : ∀ (d : Digest) (ms : List M), (P.chainRun h d ms).length = ms.length := by
    intro d ms; induction ms generalizing d with | nil => rfl | cons _ _ ih => simp [HashChainProtocol.chainRun, ih]
  have hlenA : (A.run h).1.length = (Opening.phases p).length := by
    rw [toOpeningTx_length, hcrLen] at hlenOtx; exact hlenOtx
  have hspec := (Classical.choose_spec (plans_openingSound_of_lineMca p hp hmca id f0 W v)).1
    (toOpeningTx decodeMsg coinOf 0 (P.chainRun h d0 (A.run h).1)) hacc
  rcases hspec with hexT | ⟨k, hk, hbk⟩
  · exact (hfalse hexT).elim
  · refine ⟨hlenA, k, by rw [← toOpeningTx_length decodeMsg coinOf 0]; exact hk, hbk⟩

/-- **In-log variant of `lastproof_whir_rom_bound`**: when `Q` counts all hash queries (including
the verifier's `R` transcript hashes), the collision term is literally `Q (Q + 1) / 2^257`. -/
theorem lastproof_whir_rom_bound_inLog (p : Plan) (hp : p ∈ plans)
    (hmca : ∀ i, i < p.rounds.length →
      DktLineMca Opening.alphabet (OracleView.roots (p.rounds[i]!).D)
        (p.rounds[i]!).D (roundDim p i) (Opening.msOf p i))
    (f0 : Nat → List Ext) (W : Nat → Ext) (v : Ext)
    (hfalse : ¬ ∃ T, Opening.Close p OracleView.roots (Opening.msOf p 0) f0 T ∧
      Dsig.LastProof.wsum W T (2 ^ p.n) = v)
    (d0 : Digest) (frame : Digest → M → List UInt8)
    (framePrefix : List UInt8 → Option Digest) (frameMsg : List UInt8 → Option M)
    (hfp : ∀ d m, framePrefix (frame d m) = some d) (hfm : ∀ d m, frameMsg (frame d m) = some m)
    (decodeMsg : M → Opening.Msg Ext) (coinOf : Nat → Digest → Opening.Coin Ext)
    (hcoin : DigestCoinOk p coinOf)
    (Dom : List (List UInt8)) (hDom : Dom.Nodup)
    (Q : Nat) (A : RomStrategy (List M)) (hW : A.Within Q) (hIn : A.InDom Dom) :
    let P := whirHashChainProtocol p hp hmca f0 W v d0 frame framePrefix frameMsg hfp hfm decodeMsg coinOf hcoin
    romFrac Dom (fun h =>
      P.InEnv (A.run h).2 d0 (P.chainRun h d0 (A.run h).1) ∧
      Opening.accepts p OracleView.roots f0 W v (toOpeningTx decodeMsg coinOf 0 (P.chainRun h d0 (A.run h).1)) = true) ≤
    ⟨Q, 1, Nat.one_pos⟩ * Frac.twoNeg 127 + ⟨Q * (Q + 1), 2 ^ 257, Nat.two_pow_pos 257⟩ := by
  intro P
  have hrom := P.rom_fiat_shamir_sound_inLog Dom hDom Q A hW hIn
  refine Frac.le_trans ?_ hrom
  unfold romFrac Frac.ofDiv
  have hDomPos : 0 < (2 ^ 256) ^ Dom.length := Nat.pow_pos (Nat.two_pow_pos 256)
  rw [dite_eq_left hDomPos, dite_eq_left hDomPos]
  apply Nat.mul_le_mul_right
  apply countTables_mono
  intro h ⟨henv, hacc⟩
  have hlenOtx : (toOpeningTx decodeMsg coinOf 0 (P.chainRun h d0 (A.run h).1)).length = (Opening.phases p).length := by
    unfold Opening.accepts at hacc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
    exact hacc.1.1.2
  have hcrLen : ∀ (d : Digest) (ms : List M), (P.chainRun h d ms).length = ms.length := by
    intro d ms; induction ms generalizing d with | nil => rfl | cons _ _ ih => simp [HashChainProtocol.chainRun, ih]
  have hlenA : (A.run h).1.length = (Opening.phases p).length := by
    rw [toOpeningTx_length, hcrLen] at hlenOtx; exact hlenOtx
  have hspec := (Classical.choose_spec (plans_openingSound_of_lineMca p hp hmca id f0 W v)).1
    (toOpeningTx decodeMsg coinOf 0 (P.chainRun h d0 (A.run h).1)) hacc
  rcases hspec with hexT | ⟨k, hk, hbk⟩
  · exact (hfalse hexT).elim
  · refine ⟨hlenA, henv, k, by rw [← toOpeningTx_length decodeMsg coinOf 0]; exact hk, hbk⟩

end WhirRom

/-- Non-trivial witnesses establishing `RomStrategy.{Within, InDom, OutputsLe}`. -/
theorem romStrategy_query_witness (x : List UInt8) (Dom : List (List UInt8)) (hx : x ∈ Dom) (m : List UInt8) :
    let A : RomStrategy (List (List UInt8)) := .query x fun _ => .done [m]
    A.Within 1 ∧ A.InDom Dom ∧ A.OutputsLe 1 :=
  ⟨fun _ => trivial, ⟨hx, fun _ => trivial⟩, fun _ => Nat.le_refl 1⟩

/-- Two distinct limb encodings collapse after reduction modulo the prime. -/
#tooth tooth_extraction_not_injective : extractExt 0 = extractExt prime ∧ (0 : Nat) ≠ prime := by
  decide +kernel

end SolanaLift.LastProof.RomFiatShamir

#assert_std_axioms
  SolanaLift.LastProof.RomFiatShamir.countP_40bit_mod_prime_le
  SolanaLift.LastProof.RomFiatShamir.card_extractExt_preimage_le
  SolanaLift.LastProof.RomFiatShamir.extractExt_bad_le
  SolanaLift.LastProof.RomFiatShamir.mod_p_bias_factor
  SolanaLift.LastProof.RomFiatShamir.field_phase_digest_bound
  SolanaLift.LastProof.RomFiatShamir.countTables_pull
  SolanaLift.LastProof.RomFiatShamir.HashChainProtocol.rom_fiat_shamir_sound_inLog
  SolanaLift.LastProof.RomFiatShamir.HashChainProtocol.rom_fiat_shamir_sound
  SolanaLift.LastProof.RomFiatShamir.phase_digest_bound_127
  SolanaLift.LastProof.RomFiatShamir.lastproof_whir_rom_bound
  SolanaLift.LastProof.RomFiatShamir.lastproof_whir_rom_bound_inLog
  SolanaLift.LastProof.RomFiatShamir.tooth_extraction_not_injective

