-- SPDX-License-Identifier: Apache-2.0 OR MIT
import PanZk.Passkey.Sha256
import Dreggference.Tactics

/-! Solana program addresses for public seeds. The hash preimage and
descending search match consensus/src/delta.rs::pda. The compressed-Y
test follows curve25519-dalek 4.1.3, edwards::decompress::step_1 and
field::sqrt_ratio_i. This test deliberately differs from signature-key
validation. It neither enforces canonical field encoding nor tests order. -/
namespace Dreggference.Finality.Address
open PanZk.Passkey (sha256 beBytes digestBytes)
open Dreggference.Tactics (decodeLeBytes)
set_option autoImplicit false

abbrev Bytes := List UInt8
def prime : Nat := 2^255 - 19
def d : Nat := 37095705934669439343138083508754565189542113879843219016388785533085940283555

theorem d_value : d < prime ∧ (121666 * d + 121665) % prime = 0 := by decide

/-- Square-and-multiply on public field elements. -/
def power (x e : Nat) : Nat :=
  if e = 0 then 1
  else
    let half := power x (e / 2)
    (half * half * (if e % 2 = 0 then 1 else x)) % prime
termination_by e
decreasing_by omega

theorem power_eq (x e : Nat) : power x e = x^e % prime := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    rw [power]
    split
    · next zero => subst e; rw [Nat.pow_zero]; rfl
    · next nz =>
      rw [ih (e / 2) (by omega)]
      have splitPower : x^e = x^(e/2) * x^(e/2) * x^(e%2) := by
        rw [← Nat.pow_add, ← Nat.pow_add, show e/2 + e/2 + e%2 = e by omega]
      rw [splitPower, ← Nat.mod_mul_mod, ← Nat.mul_mod, Nat.mod_mul_mod]
      split
      · next even => rw [even, Nat.pow_zero]
      · next odd => rw [show e%2 = 1 by omega, Nat.pow_one]

/-- The high bit selects the sign of X after decompression. It has no
effect on whether there exists a point. Reduce the low 255 bits mod p. -/
def yCoord (raw : Bytes) := decodeLeBytes raw % (2^255) % prime

def ratioX (u v : Nat) : Nat :=
  let v3 := v * v * v % prime
  let v7 := v3 * v3 * v % prime
  u * v3 * power (u * v7 % prime) ((prime - 5) / 8) % prime

def acceptsRatio (u v : Nat) : Bool :=
  let r := ratioX u v
  let check := v * r * r % prime
  decide (check = u ∨ check = (prime - u) % prime)

def onCurve (raw : Bytes) : Bool :=
  if raw.length != 32 then false else
    let y := yCoord raw
    let yy := y * y % prime
    acceptsRatio ((yy + prime - 1) % prime) ((d * yy + 1) % prime)

/-- Candidate bytes include no seed-length separators. The order and
boundaries of a protocol's seeds are supplied by that protocol. -/
def candidate (program : Bytes) (seeds : List Bytes) (bump : Nat) : Bytes :=
  sha256 (seeds.flatten ++ [bump.toUInt8] ++ program ++ "ProgramDerivedAddress".toUTF8.toList)

def search (hash : Nat → Bytes) : Nat → Option (Bytes × Nat)
  | 0 => none
  | n + 1 =>
    let key := hash n
    if onCurve key then search hash n else some (key, n)

def permitted (program : Bytes) (seeds : List Bytes) : Bool :=
  program.length == 32 && seeds.length < 16 && seeds.all (fun seed => seed.length ≤ 32)

def find (program : Bytes) (seeds : List Bytes) : Option (Bytes × Nat) :=
  if permitted program seeds then search (candidate program seeds) 256 else none

def pda (program : Bytes) (seeds : List Bytes) : Option Bytes :=
  (find program seeds).map Prod.fst


/-- The selected candidate is valid and every larger in-range bump was
rejected. Distinct bumps need not be assumed to hash to distinct bytes. -/
theorem search_exact {hash : Nat → Bytes} {n bump : Nat} {key : Bytes} :
    search hash n = some (key,bump) ↔
      bump < n ∧ key = hash bump ∧ onCurve key = false ∧
      ∀ j, bump < j → j < n → onCurve (hash j) = true := by
  induction n with
  | zero => simp [search]
  | succ n ih =>
    rw [search]
    simp only
    split
    · next skip =>
      rw [ih]
      constructor
      · rintro ⟨lt,eq,off,h⟩
        refine ⟨by omega,eq,off,?_⟩
        intro j gt bound
        by_cases same : j = n
        · exact same ▸ skip
        · exact h j gt (by omega)
      · rintro ⟨lt,rfl,off,h⟩
        have ne : bump ≠ n := by
          intro same
          rw [same,skip] at off
          contradiction
        exact ⟨by omega,rfl,off,fun j gt bound => h j gt (by omega)⟩
    · next take =>
      have off := Bool.eq_false_iff.mpr take
      constructor
      · intro found
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj found)
        exact ⟨by omega,rfl,off,by intros; omega⟩
      · rintro ⟨lt,rfl,_,h⟩
        have eq : bump = n := by
          by_cases same : bump = n
          · exact same
          · exact False.elim (take (h n (by omega) (by omega)))
        rw [eq]

theorem search_none {hash : Nat → Bytes} {n : Nat} :
    search hash n = none ↔ ∀ j, j < n → onCurve (hash j) = true := by
  induction n with
  | zero => simp [search]
  | succ n ih =>
    rw [search]
    simp only
    split
    · next skip =>
      rw [ih]
      constructor
      · intro h j bound
        by_cases same : j = n
        · exact same ▸ skip
        · exact h j (by omega)
      · exact fun h j bound => h j (by omega)
    · next take =>
      exact ⟨by intro h; contradiction, fun h => False.elim (take (h n (by omega)))⟩

theorem permitted_iff {program : Bytes} {seeds : List Bytes} :
    permitted program seeds = true ↔
      program.length = 32 ∧ seeds.length < 16 ∧ ∀ s ∈ seeds, s.length ≤ 32 := by
  simp [permitted, and_assoc]

private theorem beBytes_len (n x : Nat) : (beBytes n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [beBytes, ih]

theorem candidate_length (program : Bytes) (seeds : List Bytes) (bump : Nat) :
    (candidate program seeds bump).length = 32 := by
  simp only [candidate,sha256,digestBytes,List.length_flatMap,beBytes_len]
  decide

theorem find_exact {program : Bytes} {seeds : List Bytes} {key : Bytes} {bump : Nat} :
    find program seeds = some (key,bump) ↔
      permitted program seeds = true ∧ bump < 256 ∧
      key = candidate program seeds bump ∧ onCurve key = false ∧
      ∀ j, bump < j → j < 256 → onCurve (candidate program seeds j) = true := by
  unfold find
  split
  · next ok => simp only [ok, true_and, search_exact]
  · next miss => simp [miss]

theorem pda_exact {program : Bytes} {seeds : List Bytes} {key : Bytes} :
    pda program seeds = some key ↔
      program.length = 32 ∧ seeds.length < 16 ∧ (∀ s ∈ seeds, s.length ≤ 32) ∧
      key.length = 32 ∧ onCurve key = false ∧
      ∃ bump, bump < 256 ∧ key = candidate program seeds bump ∧
        ∀ j, bump < j → j < 256 → onCurve (candidate program seeds j) = true := by
  constructor
  · intro someKey
    obtain ⟨⟨_,b⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp someKey
    obtain ⟨ok,lt,rfl,off,high⟩ := find_exact.mp hit
    obtain ⟨width,count,sizes⟩ := permitted_iff.mp ok
    exact ⟨width,count,sizes,candidate_length _ _ _,off,b,lt,rfl,high⟩
  · rintro ⟨width,count,sizes,_,off,b,lt,eq,high⟩
    have ok := permitted_iff.mpr ⟨width,count,sizes⟩
    exact Option.map_eq_some_iff.mpr ⟨(key,b),find_exact.mpr ⟨ok,lt,eq,off,high⟩,rfl⟩

theorem pda_none {program : Bytes} {seeds : List Bytes} :
    pda program seeds = none ↔
      permitted program seeds = false ∨ ∀ j, j < 256 → onCurve (candidate program seeds j) = true := by
  cases ok : permitted program seeds <;> simp [pda, find, ok, search_none]


/- A witness for rows the selector skips. As in dalek's sqrt_ratio_i,
multiply by sqrt(-1) only when the check gives the opposite sign. -/
def sqrtM1 : Nat :=
  19681161376707505956807079304988542015446066515923890162744021073123829784752

theorem sqrtM1_value : (sqrtM1 * sqrtM1) % prime = prime - 1 := by decide

private theorem twice_neg (u p : Nat) (lt : u < p) :
    ((p-u)%p * (p-1))%p = u := by
  have eq : (p-u)*(p-1) = (p-u-1)*p + u := by
    have a : (p-u-1 + 1)*(p-1) = (p-u-1)*(p-1) + (p-1) := Nat.succ_mul _ _
    have b : (p-u-1)*(p-1 + 1) = (p-u-1)*(p-1) + (p-u-1) := Nat.mul_succ _ _
    rw [show p-u-1+1=p-u by omega] at a
    rw [show p-1+1=p by omega] at b
    omega
  rw [Nat.mod_mul_mod,eq,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lt]

theorem ratio_witness {u v : Nat} (bound : u < prime) (yes : acceptsRatio u v = true) :
    ∃ x, x < prime ∧ (v * x * x) % prime = u := by
  unfold acceptsRatio at yes
  simp only [decide_eq_true_eq] at yes
  have pos : 0 < prime := by decide
  let r := ratioX u v
  rcases yes with h | h
  · exact ⟨r, Nat.mod_lt _ pos, h⟩
  · refine ⟨(r * sqrtM1) % prime, Nat.mod_lt _ pos, ?_⟩
    calc
      _ = v * (r * sqrtM1) * (r * sqrtM1) % prime := by
        rw [Nat.mul_mod_mod, ← Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mod_mul_mod]
      _ = (v * r * r) * (sqrtM1 * sqrtM1) % prime := by
        congr 1
        ac_rfl
      _ = u := by
        rw [Nat.mul_mod, sqrtM1_value, show v * r * r % prime = _ from h, twice_neg u prime bound]

/-- A positive decompression decision provides an X satisfying the
cross-multiplied twisted Edwards equation with the decoded Y. -/
theorem onCurve_witness {raw : Bytes} (accepted : onCurve raw = true) :
    raw.length = 32 ∧
    let yy := yCoord raw * yCoord raw % prime
    ∃ x, x < prime ∧ ((d * yy + 1) * x * x) % prime = (yy + prime - 1) % prime := by
  unfold onCurve at accepted
  split at accepted
  · contradiction
  · next len =>
    obtain ⟨x, bound, eq⟩ := ratio_witness (Nat.mod_lt _ (by decide)) accepted
    refine ⟨by simpa using len, x, bound, ?_⟩
    simpa only [Nat.mul_assoc,Nat.mod_mul_mod] using eq

end Dreggference.Finality.Address
