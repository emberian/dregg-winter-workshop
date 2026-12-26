-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.QAxWiring
import Dsig.Piop.KeccakGkrSound
import Dsig.Emit.KeccakStateBits

/-!
# The Keccak-GKR bounds a certificate table that is not `KeccakRows`

`Solana.QAxWiring.CertTableSound` asks of the table an extractor finds in a certificate proof that every
output row is the scheme's permutation of its input row (`KeccakRows`). `Solana.QAxWiring` says that the
Keccak-GKR discharges it and leaves it there. `Dsig.Piop.KeccakGkrSound.keccakGkr_sound_rcs` is that
protocol's soundness, stated over bit tables and round constants; here it is said of `KeccakRows`.

* `Hash.rcsGkr`: the round constants of the scheme's permutation in the GKR's order, the last round's
  first: `keccakRCgkr` for Keccak-256, the reverse of `rc12` for TurboSHAKE256.
* `Hash.perm_bits`: the permutation on a state's 1600 bits is the GKR's trace from them
  (`gkrState h.rcsGkr · 0`), by `stateBit_keccakRound` round by round.
* `gkr_diff_of_not_keccakRows`: a table that is not `KeccakRows` has a row and a bit at which the output
  is not that trace of the input, which is the premise of the GKR's soundness.
* `keccakRows_or_gkr_bound`: so for every prover strategy, the challenge tuples on which the GKR verifier
  (`verifyGkr`, in packs of `2^p` with `2^(p + Y)` instances covering the table's rows) accepts and both
  its boundary claims are true of the table are at most a `gkrErr p Y L / |S|` fraction, `L` the number
  of rounds.

What this does not give: `KeccakRows` itself. The bound is over the verifier's coins; that the two
boundary claims are true of the committed table is the opening of that table (`BinPcs`), and that the
coins are the transcript's is Fiat-Shamir. Both are outside this statement, and so is the wiring
sumcheck that `CallsEqsHold` stands for, of which there is no Lean model: `Dsig.Spine.Wiring` treats
copies and constants of single bits, and the equations of a chained block (`blockInfo`, `chain`) have
three terms.
-/

namespace Solana.QAx

open Dsig.Emit (KeccakState stateBit getLaneKs keccakF1600 keccakP12 rc12 keccakP12Bits stateBit_keccakRound
  roundB_congr foldl_roundB_congr)
open Dsig.Emit.MlDsa (roundB ofBits laneBit laneBit_ofBits keccakRC)
open Dsig.Crypto.BinaryGkrDovetail (gkrState keccakRCgkr)
open Dsig.Piop.KeccakGkrSound (acceptsGkr gkrLen gkrErr keccakGkr_sound_rcs)
open Dsig.Piop.KeccakGkrRound (bitT)
open Dsig.Piop.Twist (tuples)
open Dsig.Piop (LawfulIntegralDomain)
open Dsig.Piop.CommRingOps

set_option autoImplicit false

/-! ## A state by its bits -/

/-- The state with the lanes of `a`. -/
def stateOfArray (a : Array UInt64) : KeccakState :=
  { a00 := a.getD 0 0, a01 := a.getD 1 0, a02 := a.getD 2 0, a03 := a.getD 3 0, a04 := a.getD 4 0,
    a05 := a.getD 5 0, a06 := a.getD 6 0, a07 := a.getD 7 0, a08 := a.getD 8 0, a09 := a.getD 9 0,
    a10 := a.getD 10 0, a11 := a.getD 11 0, a12 := a.getD 12 0, a13 := a.getD 13 0, a14 := a.getD 14 0,
    a15 := a.getD 15 0, a16 := a.getD 16 0, a17 := a.getD 17 0, a18 := a.getD 18 0, a19 := a.getD 19 0,
    a20 := a.getD 20 0, a21 := a.getD 21 0, a22 := a.getD 22 0, a23 := a.getD 23 0, a24 := a.getD 24 0 }

theorem getLaneKs_stateOfArray (a : Array UInt64) (l : Nat) (hl : l < 25) : getLaneKs (stateOfArray a) l = a.getD l 0 := by
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _
  | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ => rfl
  | _ + 25, h => omega

/-- The state whose 1600 bits are `f`. -/
def stateOfBits (f : Nat → Bool) : KeccakState := stateOfArray (ofBits f)

theorem stateBit_stateOfBits (f : Nat → Bool) (n : Nat) (hn : n < 1600) : stateBit (stateOfBits f) n = f n := by
  rw [← laneBit_ofBits f n hn]
  unfold stateBit laneBit stateOfBits
  rw [getLaneKs_stateOfArray (ofBits f) (n / 64) (by omega)]
  rfl

/-! ## The permutations on bits -/

/-- A list of rounds on a state is the same rounds on its bits. -/
theorem stateBit_foldl_keccakRound : ∀ (rcs : List UInt64) (s : KeccakState) (n : Nat), n < 1600 →
    stateBit (rcs.foldl Dsig.Emit.keccakRound s) n = rcs.foldl (fun acc rc => roundB acc rc) (stateBit s) n
  | [], _, _, _ => rfl
  | rc :: rest, s, n, hn => by
    rw [List.foldl_cons, List.foldl_cons, stateBit_foldl_keccakRound rest (Dsig.Emit.keccakRound s rc) n hn]
    exact foldl_roundB_congr rest (fun m hm => stateBit_keccakRound s rc m hm) n hn

theorem foldr_roundB_congr : ∀ (rcs : List UInt64) {f g : Nat → Bool}, (∀ n < 1600, f n = g n) →
    ∀ n < 1600, rcs.foldr (fun rc acc => roundB acc rc) f n = rcs.foldr (fun rc acc => roundB acc rc) g n
  | [], _, _, h, n, hn => h n hn
  | rc :: rest, _, _, h, n, hn => by
    rw [List.foldr_cons, List.foldr_cons]
    exact roundB_congr (fun m hm => foldr_roundB_congr rest h m hm) rc n hn

/-- The GKR's trace from two inputs with the same 1600 bits has the same 1600 bits. -/
theorem gkrState_congr (rcs : List UInt64) {f g : Nat → Bool} (h : ∀ n < 1600, f n = g n) (n : Nat) (hn : n < 1600) :
    gkrState rcs f 0 n = gkrState rcs g 0 n := by
  unfold gkrState
  exact foldr_roundB_congr _ h n hn

/-- The round constants of the scheme's permutation in the GKR's order: the last round's first. -/
def Hash.rcsGkr : Hash → List UInt64
  | .keccak256 => keccakRCgkr
  | .turboShake256 => rc12.reverse

/-- The scheme's permutation is its rounds, in the order they run. -/
theorem Hash.perm_rounds (h : Hash) (s : KeccakState) : h.perm s = h.rcsGkr.reverse.foldl Dsig.Emit.keccakRound s := by
  cases h
  · show keccakF1600 s = keccakRCgkr.reverse.foldl Dsig.Emit.keccakRound s
    unfold keccakRCgkr
    rw [List.reverse_reverse]
    rfl
  · show keccakP12 s = rc12.reverse.reverse.foldl Dsig.Emit.keccakRound s
    rw [List.reverse_reverse]
    rfl

/-- **The scheme's permutation on a state's bits is the GKR's trace from them.** -/
theorem Hash.perm_bits (h : Hash) (s : KeccakState) (n : Nat) (hn : n < 1600) :
    stateBit (h.perm s) n = gkrState h.rcsGkr (stateBit s) 0 n := by
  rw [Hash.perm_rounds, stateBit_foldl_keccakRound _ _ _ hn]
  unfold gkrState
  rw [List.drop_zero, List.foldl_reverse]

/-! ## The bound -/

/-- **A table that is not `KeccakRows` has a row whose output is not the GKR's trace of its input**: the
premise of `keccakGkr_sound_rcs`. -/
theorem gkr_diff_of_not_keccakRows (h : Hash) {perms : Nat} {tin tout : Nat → Nat → Bool}
    (hno : ¬ KeccakRows h.perm perms tin tout) :
    ∃ x j, x < perms ∧ j < 1600 ∧ gkrState h.rcsGkr (tin x) 0 j ≠ tout x j := by
  apply Classical.byContradiction
  intro hall
  apply hno
  intro p hp
  refine ⟨stateOfBits (tin p), fun n hn => (stateBit_stateOfBits _ n hn).symm, fun n hn => ?_⟩
  have heq : gkrState h.rcsGkr (tin p) 0 n = tout p n :=
    Classical.byContradiction fun hne => hall ⟨p, n, hp, hn, hne⟩
  rw [Hash.perm_bits h _ n hn, ← heq]
  exact (gkrState_congr h.rcsGkr (fun m hm => stateBit_stateOfBits (tin p) m hm) n hn).symm

/-- A table whose rows are the bits of states and of the permutation of those states is `KeccakRows`: the
table of a prover that ran the permutation. -/
theorem keccakRows_of_states (F : KeccakState → KeccakState) (perms : Nat) (st : Nat → KeccakState) :
    KeccakRows F perms (fun p n => stateBit (st p) n) (fun p n => stateBit (F (st p)) n) :=
  fun p _ => ⟨st p, fun _ _ => rfl, fun _ _ => rfl⟩

section Bound

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- **The Keccak-GKR bounds a table that is not `KeccakRows`.** In a field of characteristic two with
challenges drawn from `S`, for a table of `perms` rows within the batch's `2^(p + Y)` instances
(`p ≤ 4`): if the table is not `KeccakRows` for the scheme's permutation, then for every prover strategy
`pv` the challenge tuples on which the GKR verifier accepts with both boundary claims true of the table
(`acceptsGkr`) are at most a `gkrErr p Y L / |S|` fraction, `L = h.rcsGkr.length` the number of rounds
(`keccakGkr_sound_rcs` at `gkr_diff_of_not_keccakRows`). -/
theorem keccakRows_or_gkr_bound (h2 : add (one : F) one = zero) (S : List F) (hS : S.Nodup) (p Y : Nat) (hp : p ≤ 4)
    (h : Hash) (perms : Nat) (hperms : perms ≤ 2 ^ (p + Y)) (tin tout : Nat → Nat → Bool)
    (pv : Dsig.Piop.KeccakGkrRound.Prover F) (hno : ¬ KeccakRows h.perm perms tin tout) :
    ((tuples S (gkrLen p Y h.rcsGkr.length)).filter (acceptsGkr p Y h.rcsGkr pv (bitT tin) (bitT tout))).length * S.length
      ≤ gkrErr p Y h.rcsGkr.length * S.length ^ gkrLen p Y h.rcsGkr.length := by
  obtain ⟨x, j, hx, hj, hne⟩ := gkr_diff_of_not_keccakRows h hno
  exact keccakGkr_sound_rcs h2 S hS p Y hp h.rcsGkr tin tout ⟨x, j, Nat.lt_of_lt_of_le hx hperms, hj, hne⟩ pv

end Bound

/-- The rounds: 24 for Keccak-256, 12 for TurboSHAKE256. -/
theorem Hash.rcsGkr_length (h : Hash) : h.rcsGkr.length = match h with | .keccak256 => 24 | .turboShake256 => 12 := by
  cases h <;> decide

end Solana.QAx

#assert_std_axioms Solana.QAx.stateBit_stateOfBits Solana.QAx.Hash.perm_bits Solana.QAx.gkr_diff_of_not_keccakRows
  Solana.QAx.keccakRows_of_states Solana.QAx.keccakRows_or_gkr_bound
