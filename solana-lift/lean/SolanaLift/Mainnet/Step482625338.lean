import SolanaLift.Refine.Account
import SolanaLift.Mainnet.Tx482625338

/-!
# The Transfer circuit's step on mainnet slot 482,625,338, transaction 66

The circuit words of the transaction's two token accounts as mainnet
recorded them before it (`state`), its published words (`pub`), and two
facts about them that `SolanaLift.Mainnet.Transfer482625338` uses:

* `accepts`: the Transfer path's checks hold of the recorded accounts, so
  `relation_of_accepts` gives the circuit step from `state`;
* `effect_recorded`: that step's effect moves the source and the
  destination from the accounts recorded before to the accounts mainnet
  recorded after.

`accountWord` and `accountWords_of` read any 165-byte account's image.
-/

namespace SolanaLift.Mainnet
open Trjitt Trjitt.Sbpf SolanaLift SolanaLift.Transfer SolanaLift.Refine PanZk.Solana
open PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## Accounts as circuit words -/

/-- Word `j` of the image of account `a` at address `k`: lamports, the
    twenty data words, the five-byte tail, the executable flag, the owner,
    the address. -/
def accountWord (k : Svm.Pubkey) (a : Svm.Account) (j : Nat) : Word :=
  if j = 0 then BitVec.ofNat 64 a.lamports
  else if j < 21 then (readU64LE a.data (8 * (j - 1))).toBitVec
  else if j = 21 then (readU64LE a.data 160).toBitVec &&& 0xffffffffff#64
  else if j = 22 then (if a.executable then 1#64 else 0#64)
  else if j < 27 then (readU64LE a.owner.bytes (8 * (j - 23))).toBitVec
  else (readU64LE k.bytes (8 * (j - 27))).toBitVec

/-- Words that are an account's `accountWord`s are its image. -/
theorem accountWords_of {k : Svm.Pubkey} {a : Svm.Account} {w : Nat → Word} {o : Nat}
    (hw : ∀ j, j < 31 → w (o + j) = accountWord k a j) (size : a.data.size = 165)
    (lam : a.lamports < 2 ^ 64) : AccountWords k a w o where
  lamports := by
    rw [show o = o + 0 from rfl, hw 0 (by decide)]
    simp [accountWord, Nat.mod_eq_of_lt lam]
  size := size
  data i hi := by
    rw [show o + 1 + i = o + (1 + i) by omega, hw (1 + i) (by omega)]
    unfold accountWord
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show 1 + i - 1 = i by omega]
    rfl
  tail := by
    rw [hw 21 (by decide)]
    rfl
  executable := by
    rw [hw 22 (by decide)]
    unfold accountWord
    simp only [show (22 : Nat) ≠ 0 by decide, show ¬ (22 : Nat) < 21 by decide,
      show (22 : Nat) ≠ 21 by decide, ite_false, ite_true]
    cases a.executable <;> rfl
  owner i hi := by
    rw [show o + 23 + i = o + (23 + i) by omega, hw (23 + i) (by omega)]
    unfold accountWord
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), show 23 + i - 23 = i by omega]
    rfl
  key i hi := by
    rw [show o + 27 + i = o + (27 + i) by omega, hw (27 + i) (by omega)]
    unfold accountWord
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), show 27 + i - 27 = i by omega]
    rfl

/-! ## The circuit step on the recorded accounts -/

/-- The step's state: the source's image, then the destination's. -/
def state : List Word :=
  (List.range 62).map fun i =>
    if i < 31 then accountWord sourceKey source i else accountWord destinationKey destination (i - 31)

/-- The amount the instruction carries. -/
def amount : Word := (readU64LE ix.data 1).toBitVec

/-- The step's published words, for an authority with `n` data bytes: the
    amount, the authority's address, its data length. -/
def pub (n : Nat) : List Word :=
  [amount, (readU64LE authority.bytes 0).toBitVec, (readU64LE authority.bytes 8).toBitVec,
    (readU64LE authority.bytes 16).toBitVec, (readU64LE authority.bytes 24).toBitVec,
    BitVec.ofNat 64 n]

/-- The step's state after: the recorded images with the amount moved. -/
def after : List Word := (List.range 62).map (stepOut state [amount])

theorem state_at (i : Nat) (hi : i < 62) :
    at! state i =
      if i < 31 then accountWord sourceKey source i else accountWord destinationKey destination (i - 31) := by
  unfold state at!
  simp [List.getD, hi]

theorem state_length : state.length = 62 := by simp [state]

theorem after_eq (n : Nat) : (List.range 62).map (stepOut state (pub n)) = after := rfl

theorem given_lt {n : Nat} (i : Nat) (hi : i < 62) : given state (pub n) i = at! state i := by
  unfold given; rw [ite_eq_left hi]

/-- The Transfer path's checks hold of the recorded accounts, for an
    authority whose data length is not that of a multisignature account. -/
theorem accepts {n : Nat} (ordinary : n ≠ 355) (small : n < 2 ^ 64) : Accepts (given state (pub n)) := by
  have g : ∀ i, i < 62 → given state (pub n) i = at! state i := given_lt
  have ga : given state (pub n) amountW = amount := rfl
  have gk : ∀ i, i < 4 → given state (pub n) (authW + i) = (readU64LE authority.bytes (8 * i)).toBitVec := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
  refine {
    positive := by rw [ga]; decide
    ordinary := by
      show BitVec.ofNat 64 n ≠ 355#64
      intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at this
      exact ordinary (by simpa using this)
    mint := fun i hi => by rw [g _ (by omega), g _ (by omega)]; revert i; decide
    owner := fun i hi => by rw [g _ (by omega), gk i hi]; revert i; decide
    srcState := by rw [g _ (by decide)]; decide
    dstState := by rw [g _ (by decide)]; decide
    noDelegate := by rw [g _ (by decide)]; decide
    srcImage := ⟨by rw [g _ (by decide)]; decide, by rw [g _ (by decide)]; decide,
      by rw [g _ (by decide)]; decide, fun i hi => by rw [g _ (by omega)]; revert i; decide⟩
    dstImage := ⟨by rw [g _ (by decide)]; decide, by rw [g _ (by decide)]; decide,
      by rw [g _ (by decide)]; decide, fun i hi => by rw [g _ (by omega)]; revert i; decide⟩
    funds := by rw [ga, g _ (by decide)]; decide }

/-- **The circuit's step on the recorded accounts is mainnet's**: its
    effect moves the source and the destination from the recorded accounts
    before to the recorded accounts after. -/
theorem effect_recorded :
    effect state after = ⟨[⟨keyOf sourceKey, some (ofSvm source), some (ofSvm sourceAfter)⟩,
      ⟨keyOf destinationKey, some (ofSvm destination), some (ofSvm destinationAfter)⟩]⟩ := by
  decide +kernel

end SolanaLift.Mainnet
