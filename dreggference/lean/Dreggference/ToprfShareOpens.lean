-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.ToprfShareSound
import PanZk.Zkvm.ObliviousDirectoryShareProjection

/-!
# `Dreggference.ToprfShareOpens`: what a satisfied share circuit says of the share

`toprfShareCircuit_sound` gives, for a satisfying witness of the emitted circuit, codes in range,
their commitment and one equation over the public words. This module joins it to the integer model
of the directory function (`PanZk.Zkvm.ObliviousDirectoryShareProjection`):

`toprfShare_opens_or_challenge_is_rare`: when the public words `λ`, `μ`, `ρ` are those the verifier
derives from the committee's matrix, the seat's public key `vk` and the share `y`
(`Derived`: `μ = Mᵀ λ`, `ρ = Σ_i λ_i (rhs_i + offset_i + 2^82) + 128 Σ_j μ_j` modulo `2^192`,
as `oblivious_naming::toprf::v4::share::SharePublic::derive` computes them), a satisfying witness
holds a salt and codes whose commitment is the public `C`, and for those codes

* either every one of the 3,328 rows holds modulo `2^64`: the opened key and key error
  `(KC - 128, XC - 128)` satisfy `vk ≡ Aᵀ K + e`, the share is `⟨B, K⟩` plus a noise within `2^30`
  (`ShareOpens`, the premise of `quorum_lookup_correct` and `no_equivocation`), and the difference
  to any dealt key within 126 is a vector of the kernel with every coefficient within 254
  (`Opens`),
* or some row fails, and the challenge `λ` of the public words is one of the challenges that
  satisfy the projection for these codes (`RareChallenge`).

The challenge is a vector of 3,328 numbers below `2^128` (`lamOf_lt`): the space has
`(2^128)^3328` elements. For codes with a failing row at most `(2^128)^3328 / 2^128` of them
satisfy the projection, a fraction `2^-128`, and that set is fixed by the codes and the statement.

Taken as given, and not proved here: that `λ` is drawn after the codes are fixed (it is
`TurboSHAKE256` of the statement and of the commitment `C` to the salt and the codes; opening `C`
to other codes is a collision of the hash), and the soundness of the proof system that shows the
circuit satisfied. That a satisfying witness exists is run for a small instance of the circuit in
`Dreggference.ToprfShareCircuit` and for the emitted one by the tests of
`oblivious_naming::toprf::v4`; the other premises are inhabited together by
`ObliviousDirectoryShareProjection.share_opens_zero`.
-/

namespace Dreggference.ToprfShare

open Dreggference.ToprfRequest (lamOf muOfN rhoOf lamAt)
open PanZk.Zkvm.ObliviousDirectoryLookup.Request (Mat Vec Poly short q)
open PanZk.Zkvm.ObliviousDirectoryShareSound (col row)
open PanZk.Zkvm.ObliviousDirectoryShareProjection (sumN Derived Decoded Opens RareChallenge
  share_opens_or_challenge_is_rare)

set_option autoImplicit false

/-- A challenge of the public words is below `2^128`. -/
theorem lamOf_lt (pub : List (BitVec 64)) (i : Nat) : lamOf pub i < 2 ^ 128 := by
  have h0 := (pub.getD (lamAt i 0) 0#64).isLt
  have h1 := (pub.getD (lamAt i 1) 0#64).isLt
  unfold lamOf
  omega

/-- The circuit's sum over the rows, as a sum over their indices. -/
theorem rowSum_eq (pub : List (BitVec 64)) (xc tc : Nat → BitVec 64) :
    ∀ n, rowSum pub xc tc n =
      sumN n (fun i => lamOf pub i * ((xc i).toNat + 2 ^ 64 * (tc i).toNat))
  | 0 => rfl
  | n + 1 => by
    have ih := rowSum_eq pub xc tc n
    have st := rowSum_succ pub xc tc n
    show rowSum pub xc tc (n + 1) =
      sumN n (fun i => lamOf pub i * ((xc i).toNat + 2 ^ 64 * (tc i).toNat)) +
        lamOf pub n * ((xc n).toNat + 2 ^ 64 * (tc n).toNat)
    omega

/-- The circuit's sum over the key coordinates, as a sum over their indices. -/
theorem keySum_eq (rows : Nat) (pub : List (BitVec 64)) (kc : Nat → BitVec 64) :
    ∀ n, keySum rows pub kc n = sumN n (fun j => muOfN rows pub j * (kc j).toNat)
  | 0 => rfl
  | n + 1 => by
    have ih := keySum_eq rows pub kc n
    have st := keySum_succ rows pub kc n
    show keySum rows pub kc (n + 1) =
      sumN n (fun j => muOfN rows pub j * (kc j).toNat) + muOfN rows pub n * (kc n).toNat
    omega

/-- **The share proof, end to end.** A satisfying witness of the share circuit on public words
derived from the committee's values holds a salt and codes under the public commitment for which
either every row holds modulo `2^64` and the share opens, or a row fails and the challenge is one
of the at most `(2^128)^3328 / 2^128` that satisfy the projection for these codes. -/
theorem toprfShare_opens_or_challenge_is_rare {pub : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : toprfShareCircuit.Sat pub w)
    {A : Mat} {B vk : Vec} {y : Poly} {m : Nat → Nat → Nat} {rhs : Nat → Nat}
    (st : Derived A B vk y m rhs (lamOf pub) (muOfN 3328 pub) (rhoOf pub))
    (Kd ed : Vec) (hKd : ∀ i, short (Kd i) 126) (hed : ∀ j, short (ed j) 126)
    (dealt : ∀ j a, vk j a % (q : Int) = row (col A j) Kd (ed j) a % (q : Int)) :
    ∃ (salt : List (BitVec 64)) (kc xc tc : Nat → BitVec 64),
      salt.length = 4 ∧ pub.take 4 = shareCommit salt kc xc tc ∧
      (∀ i, lamOf pub i < 2 ^ 128) ∧
      (Opens A B vk y m rhs (fun j => (kc j).toNat) (fun i => (xc i).toNat) Kd ed ∨
        RareChallenge m rhs (fun j => (kc j).toNat) (fun i => (xc i).toNat)
          (fun i => (tc i).toNat) ((List.range 3328).map (lamOf pub))) := by
  obtain ⟨salt, kc, xc, tc, hlen, -, hkx, hn, -, hc, hsum⟩ := toprfShareCircuit_sound hsat
  have op : Decoded (lamOf pub) (muOfN 3328 pub) (rhoOf pub) (fun j => (kc j).toNat)
      (fun i => (xc i).toNat) (fun i => (tc i).toNat) :=
    { key := fun j hj => (hkx j hj).1
      err := fun j hj => (hkx j hj).2
      noise := fun c hc' => hn c hc'
      sum := by
        have e0 : shareTermSum pub kc xc tc =
            rowSum pub xc tc 3328 + keySum 3328 pub kc 3072 := rfl
        have e1 := rowSum_eq pub xc tc 3328
        have e2 := keySum_eq 3328 pub kc 3072
        show (sumN 3328 (fun i => lamOf pub i * ((xc i).toNat + 2 ^ 64 * (tc i).toNat)) +
          sumN 3072 (fun j => muOfN 3328 pub j * (kc j).toNat)) % 2 ^ 192 = rhoOf pub % 2 ^ 192
        omega }
  exact ⟨salt, kc, xc, tc, hlen, hc, lamOf_lt pub,
    share_opens_or_challenge_is_rare st op Kd ed hKd hed dealt⟩

#assert_std_axioms lamOf_lt rowSum_eq keySum_eq toprfShare_opens_or_challenge_is_rare

end Dreggference.ToprfShare
