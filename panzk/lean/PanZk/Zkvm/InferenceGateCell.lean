-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Keccak.TurboShake50Slab
import PanZk.Zkvm.InferenceActionGate
import PanZk.Zkvm.WithdrawalScreen

/-!
# A gate account that holds one withdrawal

The state of a gate account (`PanZk.Zkvm.InferenceActionGate`) here is one withdrawal, in twelve words (`Cell`), and the
account's commitment is their digest (`Cell.digest`). The configuration is not state: model, policy, class and periods are
constants of the gate's key. `cellGate` is the `Gate` those circuits are for:

* `evaluates`: the committed model is this gate's network (`WithdrawalScreen`), and its verdict on the withdrawal that the
  input encodes is the output. No statement of this gate rests on a bond (`matured` is never true);
* `pays`: the transaction is the digest of a Solana message that transfers the amount from the gate's account to the
  recipient (`payMessage`), in the encoding of `solana_squared::evidence::message`. The kernel's verifier carries that
  message out, so what it moves arrives there and nowhere else.
-/

namespace PanZk.Zkvm.InferenceGateCell
open Dsig.Compiler.SlabKeccak (le8 byteOf)
open PanZk.Keccak.TurboShake50Slab (turbo50)
open PanZk.Zkvm.SolanaSquared (Digest Key native LegStatement)
open PanZk.Zkvm.InferenceActionGate (Gate InferenceClaim)
open PanZk.Zkvm.WithdrawalScreen (Model Withdrawal verdict)
set_option autoImplicit false

/-! ## Digests -/

/-- `n` as eight little-endian bytes. -/
def u64 (n : Nat) : List UInt8 := le8 (BitVec.ofNat 64 n)

/-- What `digest50_framed(label, [body])` hashes before `body`. -/
def frame (label : String) (len : Nat) : List UInt8 := u64 label.toUTF8.size ++ label.toUTF8.data.toList ++ u64 len

/-- Seven words as a digest. -/
def ofList : List (BitVec 64) → Digest
  | [a, b, c, d, e, f, g] => Dsig.Digest50.ofWords a b c d e f g
  | _ => 0#400

theorem ofList_toWords (d : Digest) : ofList d.toWords = d := by
  apply BitVec.eq_of_toNat_eq
  have h := d.isLt
  have m : (BitVec.ofNat 64 (d.toNat / 2 ^ 384) &&& 0xFFFF#64).toNat = d.toNat / 2 ^ 384 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (0xFFFF#64).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  simp only [Dsig.Digest50.toWords, ofList, Dsig.Digest50.ofWords, BitVec.toNat_ofNat, m]
  omega

theorem toWords_inj {a b : Digest} (h : a.toWords = b.toWords) : a = b := by rw [← ofList_toWords a, h, ofList_toWords]

theorem toWords_ofList (msg : List UInt8) : (ofList (turbo50 msg)).toWords = turbo50 msg := by
  simp only [turbo50, ofList]
  rw [Dsig.Digest50.toWords_ofWords, BitVec.and_assoc, BitVec.and_self]

/-! ## The state -/

/-- A withdrawal at a gate. Lamports, and slots of the ledger. -/
structure Cell where
  /-- The recipient's Solana address. -/
  r0 : BitVec 64
  r1 : BitVec 64
  r2 : BitVec 64
  r3 : BitVec 64
  amount : BitVec 64
  /-- What the vault behind the gate held when this was queued. -/
  balance : BitVec 64
  isNew : BitVec 64
  queuedAt : BitVec 64
  deadline : BitVec 64
  unlockAt : BitVec 64
  /-- `1` pending, `2` settled, `3` fallback. -/
  status : BitVec 64
  released : BitVec 64
  deriving DecidableEq, Repr

def Cell.words (c : Cell) : List (BitVec 64) :=
  [c.r0, c.r1, c.r2, c.r3, c.amount, c.balance, c.isNew, c.queuedAt, c.deadline, c.unlockAt, c.status, c.released]

def cellFrame : List UInt8 := frame "dregg.gate-cell/v1" 96

/-- `digest50("dregg.gate-cell/v1", [words])`. -/
def Cell.digest (c : Cell) : Digest := ofList (turbo50 (cellFrame ++ (c.words.flatMap le8 ++ [])))

/-- Words as one number, the first lowest. -/
def number : List (BitVec 64) → Nat
  | [] => 0
  | w :: l => w.toNat + 2 ^ 64 * number l

/-- The first `n` words of a number. -/
def limbs : Nat → Nat → List (BitVec 64)
  | 0, _ => []
  | n + 1, x => BitVec.ofNat 64 x :: limbs n (x / 2 ^ 64)

theorem limbs_number : ∀ l : List (BitVec 64), limbs l.length (number l) = l
  | [] => rfl
  | w :: l => by
    have h := w.isLt
    simp only [List.length_cons, limbs, number]
    rw [show (w.toNat + 2 ^ 64 * number l) / 2 ^ 64 = number l by omega, limbs_number l]
    congr 1
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega

/-- The model reads three words of the address. -/
def Cell.withdrawal (c : Cell) : Withdrawal := ⟨c.r0, c.r1, c.r2, c.amount, c.balance, c.isNew⟩

/-- The input commitment is the withdrawal itself. -/
def inputOf (x : Withdrawal) : Nat := number x.words

/-! ## The gate -/

/-- What a gate's key fixes. -/
structure Setup where
  model : Model
  ok : model.Ok
  lock : Nat
  review : Nat
  lock_pos : 0 < lock
  lock_lt : lock < 2 ^ 32
  review_lt : review < 2 ^ 32

def Setup.timing (S : Setup) : InferenceGate.Timing := ⟨S.lock, S.review, 1, S.lock_pos, by decide⟩

/-- `KECCAK256` of the model's numbers as signed 32-byte words, as a number. -/
def Setup.modelCommitment (S : Setup) : Nat :=
  number (Keccak.Keccak256Slab.keccak256Words (S.model.numbers.flatMap fun z =>
    (List.range 32).map fun i => UInt8.ofNat ((z % 2 ^ 256).toNat / 256 ^ (31 - i) % 256)))

/-- The rule: output `1` pays, `2` holds for review. -/
def policyId : Nat := 1

/-- The one configuration: epoch 1, this model, claims of class `WrappedValidityProof` alone, nothing on a bond. -/
def Setup.config (S : Setup) : InferenceGate.Config where
  verifier := 0
  cap := 0
  model := S.modelCommitment
  policy := policyId
  mask := 2 ^ InferenceActionGate.wrappedValidityProof
  grace := 1
  activatesAt := 1

def Cell.action (c : Cell) : InferenceGate.Action where
  recipient := number [c.r0, c.r1, c.r2, c.r3]
  amount := c.amount.toNat
  queuedAt := c.queuedAt.toNat
  deadline := c.deadline.toNat
  unlockAt := c.unlockAt.toNat
  epoch := 1
  status := c.status.toNat
  released := c.released.toNat
  input := inputOf c.withdrawal

/-- The gate machine's state: one action, number 1. -/
def view (S : Setup) (c : Cell) : InferenceGate.View where
  epoch := 1
  nonce := 1
  reserved := c.action.owed
  config := fun _ => S.config
  action := fun i => if i = 1 then c.action else .none

/-- The cell of a state's action 1. -/
def cellOf (s : InferenceGate.View) : Cell :=
  let a := s.action 1
  let r := fun i => BitVec.ofNat 64 (a.recipient / 2 ^ (64 * i))
  let x := fun i => BitVec.ofNat 64 (a.input / 2 ^ (64 * i))
  ⟨r 0, r 1, r 2, r 3, BitVec.ofNat 64 a.amount, x 4, x 5, BitVec.ofNat 64 a.queuedAt, BitVec.ofNat 64 a.deadline, BitVec.ofNat 64 a.unlockAt,
    BitVec.ofNat 64 a.status, BitVec.ofNat 64 a.released⟩

theorem limb_at (l : List (BitVec 64)) (i : Nat) (h : i < l.length) : BitVec.ofNat 64 (number l / 2 ^ (64 * i)) = l[i] := by
  induction l generalizing i with
  | nil => simp at h
  | cons w l ih =>
    have hw := w.isLt
    cases i with
    | zero =>
      apply BitVec.eq_of_toNat_eq
      simp only [number, Nat.mul_zero, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat, List.getElem_cons_zero]; omega
    | succ i =>
      have e : number (w :: l) / 2 ^ (64 * (i + 1)) = number l / 2 ^ (64 * i) := by
        rw [show 64 * (i + 1) = 64 + 64 * i by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
        congr 1; simp only [number]; omega
      rw [e, List.getElem_cons_succ]; exact ih i (by simpa using h)

theorem cellOf_view (S : Setup) (c : Cell) : cellOf (view S c) = c := by
  have r := fun i h => limb_at [c.r0, c.r1, c.r2, c.r3] i h
  have x := fun i h => limb_at c.withdrawal.words i h
  show Cell.mk _ _ _ _ _ _ _ _ _ _ _ _ = c
  cases c
  simp only [view, Cell.action, inputOf, ite_true, Cell.mk.injEq, BitVec.ofNat_toNat, BitVec.setWidth_eq, and_true, true_and]
  exact ⟨r 0 (by simp), r 1 (by simp), r 2 (by simp), r 3 (by simp), x 4 (by simp [Withdrawal.words]), x 5 (by simp [Withdrawal.words])⟩

/-! ## The transaction -/

def txFrame : List UInt8 := frame "solana-squared.tx/v1" 182 ++ [1, 0, 1, 4]

/-- The four words of a Solana address that is a ledger key. -/
def addressWords (k : Key) : List (BitVec 64) := limbs 4 k.toNat

/-- The message `payer` signs to have `amount` lamports go from `gate` to `recipient`: one signer, no address tables, the keys
payer, gate, recipient and the System program (all zero), a lifetime, and one instruction, `Transfer` by accounts 1
and 2. `payer`, `gate`, `recipient` and `lifetime` are four words each. -/
def payMessage (payer gate recipient lifetime : List (BitVec 64)) (amount : Nat) : List UInt8 :=
  [1, 0, 1, 4] ++ (payer ++ (gate ++ (recipient ++ (List.replicate 4 0#64 ++ lifetime)))).flatMap le8 ++
    ([1, 3, 2, 1, 2, 12, 2, 0, 0, 0] ++ u64 amount)

/-- `digest50("solana-squared.tx/v1", [message])`. -/
def txDigest (message : List UInt8) : Digest := ofList (turbo50 (frame "solana-squared.tx/v1" message.length ++ message))

/-- **The transaction pays**: it is a transfer of the amount from the account at `k` to the recipient. -/
def Pays (k : Key) (tx : Digest) (recipient amount : Nat) : Prop :=
  ∃ payer lifetime : List (BitVec 64), payer.length = 4 ∧ lifetime.length = 4 ∧
    tx = txDigest (payMessage payer (addressWords k) (limbs 4 recipient) lifetime amount)

def cellGate (S : Setup) : Gate where
  timing := S.timing
  asset := native
  commit := fun s => (cellOf s).digest
  context := fun k id => k.toNat * 2 ^ 64 + id
  clean := 1
  evaluates := fun model policy input output => model = S.modelCommitment ∧ policy = policyId ∧
    ∃ x : Withdrawal, input = inputOf x ∧ x.amount.toNat < 2 ^ 56 ∧ x.balance.toNat < 2 ^ 56 ∧ output = verdict S.model x
  matured := fun _ _ => False
  pays := Pays

theorem commit_view (S : Setup) (c : Cell) : (cellGate S).commit (view S c) = c.digest := by
  show (cellOf (view S c)).digest = _; rw [cellOf_view]

/-- The states a gate's circuits step between keep the machine's invariant. -/
theorem view_inv (S : Setup) {c : Cell} (h1 : c.status.toNat ≠ 0) (h4 : c.status.toNat ≤ 4) (hq : c.queuedAt.toNat < 2 ^ 63)
    (hp : c.status.toNat = 1 → c.unlockAt.toNat = 0 ∧ c.released.toNat = 0)
    (hl : c.status.toNat = 2 ∨ c.status.toNat = 3 → c.released.toNat = 0 → c.unlockAt.toNat ≠ 0) : InferenceGate.Inv (view S c) where
  sum := by simp [view, InferenceGate.owedTo]
  fresh := fun id h => by
    have : id ≠ 1 := by have h : id = 0 ∨ 1 < id := h; omega
    simp [view, this, InferenceGate.Action.none]
  epochs := fun id h => by
    by_cases e : id = 1
    · subst e; exact ⟨Nat.le_refl _, by simp [view, Cell.action]⟩
    · simp [view, e, InferenceGate.Action.none] at h
  pending := fun id h => by
    by_cases e : id = 1
    · subst e; exact hp h
    · simp [view, e, InferenceGate.Action.none] at h
  locked := fun id h => by
    by_cases e : id = 1
    · subst e; exact hl h
    · simp [view, e, InferenceGate.Action.none] at h
  statuses := fun id => by
    by_cases e : id = 1
    · subst e; exact h4
    · simp [view, e, InferenceGate.Action.none]
  early := fun id => by
    by_cases e : id = 1
    · subst e; exact hq
    · simp [view, e, InferenceGate.Action.none]
  epoch_lt := (by decide : (1 : Nat) < 2 ^ 32)
  nonce_lt := (by decide : (1 : Nat) < 2 ^ 64)

/-- One action replaced, in the machine's terms. -/
theorem view_step (S : Setup) {c c' : Cell} {r : Nat} (hr : c'.action.owed = r) :
    view S c' = { view S c with reserved := r, action := InferenceGate.set (view S c).action 1 c'.action } := by
  simp only [view, InferenceGate.View.mk.injEq, true_and]
  refine ⟨hr, funext fun i => ?_⟩
  by_cases e : i = 1 <;> simp [InferenceGate.set, e]

#assert_std_axioms ofList_toWords toWords_ofList cellOf_view view_inv

end PanZk.Zkvm.InferenceGateCell
