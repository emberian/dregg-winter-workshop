-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ObliviousDirectoryLookup

/-!
# A verifier that fixes the encrypted product before requesting a projection

The reference vector consists of both reconstructed masks followed by every
encrypted output. A certificate or proof must bind the query, shape, archive,
coins and four dots of the *reference* vector. The phone retains the received
vector and discloses the coins only after this. These counting games idealize
the XOF by independent uniform coordinates. Signature and commitment binding,
and the packed key-dependent RLWE assumption, are separate hypotheses.
-/

namespace PanZk.Pool.SublinearVerifiedPir
open PanZk.Zkvm.ObliviousDirectoryLookup
open Dsig.Prelude.CountingGame
open Dsig.Prelude.ProbabilisticRelationalHoare (qsum_perm)
set_option autoImplicit false

def qStream : Nat := 288230373735792641

/-- The worst case includes downward truncation of every digit, all CBD errors
and both public masks. For larger k the query keeps one more bit per doubling. -/
def budget (k bits : Nat) : Nat :=
  4096 * 4096 * 8 * 128 * (256 + 2 ^ (58 - 45)) +
  k * 64 * (256 + 2 ^ (58 - bits)) + 2 * 4096 * 8 * 2 ^ (58 - 29) + 2 ^ (58 - 18) + 2 ^ 28

theorem rounding_room {k : Nat} (hk : k ≤ 4096) :
    budget k 29 < 2 ^ 49 ∧ 65 * 2 ^ 50 < qStream / 2 := by
  constructor
  · unfold budget
    omega
  · decide +kernel

/-- One additional retained bit on each doubling, through k = 2^20. -/
theorem rounding_room_scaled {k d : Nat} (hd : d ≤ 8) (hk : k ≤ 4096 * 2^d) :
    budget k (29+d) < 2^49 := by
  have e : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
  rcases e with h|h|h|h|h|h|h|h|h <;> subst d <;> unfold budget <;> omega

theorem recover_symbol (m e : Int) (lo : -(2^49) < e) (hi : e < 2^49) :
    (m * 2^50 + e + 2^49) / 2^50 = m := by omega

def changed (p : Nat) (v d : List Nat) := List.zipWith (fun a b => (a+b)%p) v d

private theorem projected (p : Nat) (r v d : List Nat) (len : v.length = d.length) :
    dotModQ p r (changed p v d) = (dotModQ p r v + dotModQ p r d) % p := by
  induction r generalizing v d with
  | nil => simp [dotModQ]
  | cons x xs ih =>
    cases v <;> cases d <;> simp at len
    · simp [changed, dotModQ]
    · rename_i a as b bs
      change (x*((a+b)%p)+dotModQ p xs (changed p as bs))%p =
        ((x*a+dotModQ p xs as)%p+(x*b+dotModQ p xs bs)%p)%p
      rw [ih as bs len, ← Nat.add_mod, Nat.add_mod (x*((a+b)%p)) _ p,
          Nat.mul_mod_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mul_add]
      congr 1
      omega

/-- The server can choose its error as a function of the entire query. It
cannot choose it as a function of the phone's as yet unreleased challenges. -/
theorem active_exact {p : Nat} (hp : 1 < p)
    (field : ∀ a : Nat, 0 < a → a < p → ∃ b, a*b % p = 1 % p)
    (v d : List Nat) (len : v.length = d.length)
    (canonical : ∀ a ∈ d, a < p) (wrong : ∃ a ∈ d, a ≠ 0) :
    p^4 * vpirTupleMass p v.length 4 (vpirAllPass fun r =>
      dotModQ p r (changed p v d) == dotModQ p r v) =
    vpirTupleMass p v.length 4 (fun _ => 1) := by
  have pass : (fun r => dotModQ p r (changed p v d) == dotModQ p r v) =
      (fun r => dotModQ p r d == 0) := by
    funext r
    rw [projected p r v d len]
    have hx := vpir_dot_lt p (by omega) r v
    have hy := vpir_dot_lt p (by omega) r d
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    by_cases h : dotModQ p r v + dotModQ p r d < p
    · rw [Nat.mod_eq_of_lt h]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  rw [pass, len]
  exact vpir_independent_probes_exact hp field d canonical wrong 4

/-- Translation occurs before discarding low bits. -/
def offset (p : Nat) (msg pad : List Nat) : List Nat :=
  List.zipWith (fun a b => (a + b) % p) msg pad

private theorem translation (p : Nat) (hp : 0 < p) (msg : List Nat)
    (f : List Nat → Nat) :
    vpirProbeMass p msg.length (fun pad => f (offset p msg pad)) =
    vpirProbeMass p msg.length f := by
  induction msg generalizing f with
  | nil => rfl
  | cons m ms ih =>
    let shift : Fin p → Fin p := fun x => ⟨(m+x.val)%p, Nat.mod_lt _ hp⟩
    have inj : Function.Injective shift := by
      intro i j eq
      have h : (m+i.val)%p = (m+j.val)%p := congrArg Fin.val eq
      rw [Nat.add_mod, Nat.mod_eq_of_lt i.isLt, Nat.add_mod m j.val, Nat.mod_eq_of_lt j.isLt] at h
      have hm := Nat.mod_lt m hp
      apply Fin.ext
      have wrap (x : Fin p) : (m%p+x.val)%p =
          if m%p+x.val < p then m%p+x.val else m%p+x.val-p := by
        split
        · exact Nat.mod_eq_of_lt (by omega)
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [wrap, wrap] at h
      split at h <;> split at h <;> omega
    rw [List.length_cons, vpirProbeMass, vpirProbeMass]
    refine Eq.trans ?_ (ih (fun tail => qsum p fun i => f (i.val :: tail)))
    apply congrArg (vpirProbeMass p ms.length)
    funext tail
    exact qsum_perm p (fun i => f (i.val :: offset p ms tail)) shift inj

/-- The ideal pad is independent of the evaluation key. The distinguisher
may include truncation, packing, a malicious reply and the pre-decrypt
verdict. Its real-to-ideal bounds are the two joint KDM-RLWE game hops,
scaled to a common denominator. No claim of unconditional RLWE privacy. -/
theorem query_ind_cpa {p n keys eps : Nat} (hp : 0 < p)
    (m₀ m₁ : List Nat) (l₀ : m₀.length = n) (l₁ : m₁.length = n)
    (view : Fin keys → List Nat → Bool) (real : List Nat → Nat)
    (hop : ∀ m ∈ [m₀, m₁], natAbsDiff (real m)
      (qsum keys fun k => vpirProbeMass p n fun pad =>
        if view k (offset p m pad) then 1 else 0) ≤ eps) :
    natAbsDiff (real m₀) (real m₁) ≤ 2 * eps := by
  let ideal := qsum keys fun k => vpirProbeMass p n fun pad => if view k pad then 1 else 0
  have bound (m : List Nat) (hm : m ∈ [m₀,m₁]) (hl : m.length = n) :
      natAbsDiff (real m) ideal ≤ eps := by
    have eq : (qsum keys fun k => vpirProbeMass p n fun pad =>
        if view k (offset p m pad) then 1 else 0) = ideal := by
      unfold ideal
      rw [← hl]
      exact qsum_congr fun k => translation p hp m (fun pad => if view k pad then 1 else 0)
    exact eq ▸ hop m hm
  have h := natAbsDiff_triangle (real m₀) ideal (real m₁)
  rw [natAbsDiff_comm ideal] at h
  have a := bound m₀ (by simp) l₀
  have b := bound m₁ (by simp) l₁
  omega

#assert_std_axioms rounding_room rounding_room_scaled recover_symbol active_exact query_ind_cpa
end PanZk.Pool.SublinearVerifiedPir
