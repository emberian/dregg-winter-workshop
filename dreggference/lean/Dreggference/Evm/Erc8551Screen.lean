-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Erc8551Verifier
import PanZk.Zkvm.WithdrawalScreenBatch
import PanZk.Zkvm.InferenceRefuteStep

/-!
# The statements of the claim verifier

`Erc8551Verifier` hashes the public words of the proof it asks for out of the openings in its call data. Here is what those
words are: `screen_holds`, `batch_holds` and `step_holds` say that the entries it hashes are the public words of the screen
circuit, of the eight copies in the batch circuit and of the step circuit, for the opened withdrawals, units and verdicts.
Then the circuits' keys.
-/

namespace Dreggference.Evm.Erc8551.Verifier
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551 Dreggference.Evm.Erc8551.Gate Dreggference.Evm.P3OrdinaryRun
open Dsig.Compiler.SlabKeccak (le8 byteOf)
open PanZk.Keccak.Keccak256Slab (bswap64 bswap64_le8)
open Dreggference.Evm.P3WideTimes (word)
set_option autoImplicit false

/-! ## The opened claim -/

structure Opening where
  recipient : Nat
  amount : Nat
  balance : Nat
  isNew : Nat
  verdict : Nat
  context : Nat
  deriving Inhabited

structure Opening.Ok (o : Opening) : Prop where
  recipient : o.recipient < 2 ^ 160
  amount : o.amount < 2 ^ 96
  balance : o.balance < 2 ^ 96
  isNew : o.isNew < 2
  verdict : o.verdict < 256

/-- The hash of the withdrawal: the claim's input commitment. -/
def Opening.input (o : Opening) : Nat := keccakNat (abi [o.recipient, o.amount, o.balance, o.isNew])
def Opening.output (o : Opening) : Nat := keccakNat [UInt8.ofNat o.verdict]

/-- The claim it opens, of a model and a policy. -/
def Opening.claim (o : Opening) (model policy : Nat) : Claim := ⟨model, o.input, o.output, policy, o.context⟩

/-- The withdrawal as the circuit reads it. -/
def Opening.withdrawal (o : Opening) : PanZk.Zkvm.WithdrawalScreen.Withdrawal where
  r0 := bswap64 (BitVec.ofNat 64 (o.recipient / 2 ^ 128))
  r1 := bswap64 (BitVec.ofNat 64 (o.recipient / 2 ^ 64))
  r2 := bswap64 (BitVec.ofNat 64 o.recipient)
  amount := BitVec.ofNat 64 (o.amount / 2 ^ 40)
  balance := BitVec.ofNat 64 (o.balance / 2 ^ 40)
  isNew := if o.isNew = 0 then 0#64 else BitVec.allOnes 64

/-- The withdrawal and the verdict as the circuit's words. -/
def Opening.screening (o : Opening) : PanZk.Zkvm.WithdrawalScreen.Screening := (o.withdrawal, BitVec.ofNat 64 o.verdict)

theorem Opening.Ok.small {o : Opening} (h : o.Ok) : o.withdrawal.amount.toNat < 2 ^ 56 ∧ o.withdrawal.balance.toNat < 2 ^ 56 := by
  have h1 := h.amount; have h2 := h.balance
  simp only [Opening.withdrawal, BitVec.toNat_ofNat]
  omega

/-- A digest as the four words of its bytes. -/
def digestWords (d : Nat) : List (BitVec 64) :=
  [bswap64 (BitVec.ofNat 64 (d / 2 ^ 192)), bswap64 (BitVec.ofNat 64 (d / 2 ^ 128)), bswap64 (BitVec.ofNat 64 (d / 2 ^ 64)),
    bswap64 (BitVec.ofNat 64 d)]

/-! ## Public words -/

def digestPairs (d : Nat) : List (Nat × BitVec 64) := (List.range 4).zip (digestWords d)

def withdrawalPairs (w : Nat) (o : Opening) : List (Nat × BitVec 64) :=
  [(w + 4, o.withdrawal.r0), (w + 5, o.withdrawal.r1), (w + 6, o.withdrawal.r2), (w + 7, o.withdrawal.amount), (w + 8, o.withdrawal.balance),
    (w + 9, o.withdrawal.isNew)]

/-- A screen's public words but the digest, for the copy whose words start at `w`. -/
def screenPairs (p : Params) (w : Nat) (o : Opening) : List (Nat × BitVec 64) := withdrawalPairs w o ++ [(w + p.verdictWord, BitVec.ofNat 64 o.verdict)]

/-- The public words of a proof for one claim. -/
def publicPairs (p : Params) (d : Nat) (o : Opening) : List (Nat × BitVec 64) := digestPairs d ++ screenPairs p 0 o

/-- The public words of a proof for a batch: each copy's. -/
def batchPairs (p : Params) (os : Nat → Opening) : List (Nat × BitVec 64) :=
  (List.range (2 ^ batchLog)).flatMap fun k => screenPairs p (k * p.stride) (os k)

/-- What a refutation opens: a withdrawal with a verdict, units `a` before the output layer and `b` after the hidden one. -/
structure StepOpening where
  x : Opening
  a : List Nat
  b : List Nat

structure StepOpening.Ok (o : StepOpening) : Prop where
  x : o.x.Ok
  la : o.a.length = 3
  lb : o.b.length = 3
  a : ∀ n ∈ o.a, n ≤ 2 ^ 30
  b : ∀ n ∈ o.b, n ≤ 2 ^ 30

/-- The commitment to the state before a layer, and after it. -/
def StepOpening.before (o : StepOpening) (layer : Nat) : Nat := if layer = 0 then o.x.input else keccakNat (abi o.a)
def StepOpening.after (o : StepOpening) (layer : Nat) : Nat := if layer = 0 then keccakNat (abi o.b) else o.x.output

/-- The public words of a step's proof. -/
def stepPairs (p : Params) (d : Nat) (o : StepOpening) : List (Nat × BitVec 64) :=
  digestPairs d ++ withdrawalPairs 0 o.x ++ ([10, 11, 12, p.stepUnit 0, p.stepUnit 1, p.stepUnit 2, p.stepVerdict].zip
    ((o.a ++ o.b ++ [o.x.verdict]).map (BitVec.ofNat 64)))

/-! ## The entries are these words -/

section
variable {ctx : CallContext} {σ : St} {p : Params}

/-- The opening at `v b + o`. -/
def openAt (ctx : CallContext) (σ : St) (b : Fin 48) (o : Nat) : Opening :=
  ⟨(at' b o 0).ev ctx σ, (at' b o 1).ev ctx σ, (at' b o 2).ev ctx σ, (at' b o 3).ev ctx σ, (at' b o 4).ev ctx σ, (at' b o 5).ev ctx σ⟩

/-- The step at `v 10`. -/
def stepAt (ctx : CallContext) (σ : St) : StepOpening :=
  ⟨{ openAt ctx σ 10 0 with verdict := (at' 10 0 10).ev ctx σ, context := 0 }, [(at' 10 0 4).ev ctx σ, (at' 10 0 5).ev ctx σ, (at' 10 0 6).ev ctx σ],
    [(at' 10 0 7).ev ctx σ, (at' 10 0 8).ev ctx σ, (at' 10 0 9).ev ctx σ]⟩

theorem digest_holds {e : Exp} {d : Nat} (h : e.ev ctx σ = d) : Holds ctx σ (digestEntries e) (digestPairs d) := by
  have l := fun k (hk : k < 4) => limbE_ev (ctx := ctx) (σ := σ) (k := k) h hk
  refine ⟨⟨rfl, by decide, l 3 (by decide)⟩, ⟨rfl, by decide, l 2 (by decide)⟩, ⟨rfl, by decide, l 1 (by decide)⟩, ⟨rfl, by decide, ?_⟩, trivial⟩
  rw [l 0 (by decide), Nat.mul_zero, Nat.pow_zero, Nat.div_one]

theorem withdrawal_holds {b : Fin 48} {o : Nat} {x : Opening} (e0 : (at' b o 0).ev ctx σ = x.recipient) (e1 : (at' b o 1).ev ctx σ = x.amount)
    (e2 : (at' b o 2).ev ctx σ = x.balance) (e3 : (at' b o 3).ev ctx σ = x.isNew) (ok : x.Ok) {w : Nat} (hw : w < 2 ^ 15) :
    Holds ctx σ (withdrawalEntries w b o) (withdrawalPairs w x) := by
  have l := fun k (hk : k < 4) => limbE_ev (ctx := ctx) (σ := σ) (k := k) e0 hk
  refine ⟨⟨rfl, by omega, l 2 (by decide)⟩, ⟨rfl, by omega, l 1 (by decide)⟩, ⟨rfl, by omega, ?_⟩, ⟨rfl, by omega, swap7_ev e1 ok.amount⟩,
    ⟨rfl, by omega, swap7_ev e2 ok.balance⟩, ⟨rfl, by omega, flag_ev e3 ok.isNew⟩, trivial⟩
  rw [l 0 (by decide), Nat.mul_zero, Nat.pow_zero, Nat.div_one]; rfl

theorem copy_holds {b : Fin 48} {o w : Nat} (ok : (openAt ctx σ b o).Ok) (hw : w < 2 ^ 15) :
    Holds ctx σ (screenEntries p w b o) (screenPairs p w (openAt ctx σ b o)) :=
  (withdrawal_holds rfl rfl rfl rfl ok hw).append ⟨⟨rfl, by have := p.words_lt.1; omega, byte_ev rfl ok.verdict⟩, trivial⟩

/-- **The words of one claim.** -/
theorem screen_holds {e : Exp} {d : Nat} (h : e.ev ctx σ = d) {b : Fin 48} {o : Nat} (ok : (openAt ctx σ b o).Ok) :
    Holds ctx σ (digestEntries e ++ screenEntries p 0 b o) (publicPairs p d (openAt ctx σ b o)) :=
  (digest_holds h).append (copy_holds ok (by decide))

/-- **The words of a batch.** -/
theorem batch_holds {b : Fin 48} (ok : ∀ k, k < 2 ^ batchLog → (openAt ctx σ b (192 * k)).Ok) :
    Holds ctx σ ((List.range (2 ^ batchLog)).flatMap fun k => screenEntries p (k * p.stride) b (192 * k)) (batchPairs p fun k => openAt ctx σ b (192 * k)) := by
  refine Holds.flatMap fun k hk => copy_holds (ok k (List.mem_range.1 hk)) ?_
  have h1 := List.mem_range.1 hk
  have h2 := p.words_lt.2.1
  have h1 : k ≤ 7 := by simp only [batchLog] at h1; omega
  have := Nat.mul_le_mul h1 h2; omega

/-- **The words of a step.** -/
theorem step_holds {e : Exp} {d : Nat} (h : e.ev ctx σ = d) (ok : (stepAt ctx σ).Ok) : Holds ctx σ (stepEntries p e) (stepPairs p d (stepAt ctx σ)) := by
  have w := p.words_lt.2.2
  have sa : ∀ i, (at' 10 0 i).ev ctx σ ≤ 2 ^ 30 → (swapE (at' 10 0 i) 0 4).ev ctx σ = Bytes.toNat (le8 (BitVec.ofNat 64 ((at' 10 0 i).ev ctx σ))) :=
    fun i hi => swap4_ev rfl (by omega)
  have a := ok.a; have b := ok.b
  simp only [stepAt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at a b
  refine ((digest_holds h).append (withdrawal_holds rfl rfl rfl rfl ok.x (by decide))).append ?_
  exact ⟨⟨rfl, by decide, sa 4 a.1⟩, ⟨rfl, by decide, sa 5 a.2.1⟩, ⟨rfl, by decide, sa 6 a.2.2⟩, ⟨rfl, w.1 0, sa 7 b.1⟩, ⟨rfl, w.1 1, sa 8 b.2.1⟩,
    ⟨rfl, w.1 2, sa 9 b.2.2⟩, ⟨rfl, w.2, byte_ev rfl ok.x.verdict⟩, trivial⟩

theorem one_byte {n : Nat} (h : n < 256) : (abi [n * 2 ^ 248 % 2 ^ 256]).take 1 = [UInt8.ofNat n] := by
  have t : Bytes.toNat ([UInt8.ofNat n] ++ List.replicate 31 0) = n * 2 ^ 248 % 2 ^ 256 := by
    rw [Dreggference.Evm.P3OrdinaryRun.toNat_append, show Bytes.toNat (List.replicate 31 0) = 0 by decide]
    simp only [Bytes.toNat, Bytes.toNat.go, UInt8.toNat_ofNat', List.length_replicate]; omega
  rw [← t]
  simp only [abi, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [word_toNat (by simp)]; rfl

theorem verdictE_ev {e : Exp} (h : e.ev ctx σ < 256) : (verdictE e).ev ctx σ = keccakNat [UInt8.ofNat (e.ev ctx σ)] := by
  rw [verdictE, ev_hash]; simp only [Args.ofList, Args.ev]; rw [ev_shl _ _ (by omega), one_byte h]

theorem inputE_ev (b : Fin 48) (o : Nat) : (inputE b o).ev ctx σ = (openAt ctx σ b o).input := by
  rw [inputE, ev_hash]; simp only [Args.ofList, Args.ev]; rw [abi_take (by simp)]; rfl

/-- The hashed claim is the opened one. -/
theorem digestE_ev {b : Fin 48} {o : Nat} (h : (openAt ctx σ b o).verdict < 256) :
    (digestE p b o).ev ctx σ = ((openAt ctx σ b o).claim p.model p.policy).digest := by
  rw [digestE, ev_hash]
  simp only [Args.ofList, Args.ev]
  rw [abi_take (by simp), inputE_ev, verdictE_ev h, ev_lit, ev_lit, ev_lit, Nat.mod_eq_of_lt p.keys_lt.2.2.2.1, Nat.mod_eq_of_lt p.keys_lt.2.2.2.2]
  rfl

end

/-! ## The circuits' keys -/

open PanZk.Zkvm.WithdrawalScreen (Model screenCircuit stepCircuit batchCircuit policy)

/-- A key's payload: a circuit's `WPRG` bytes behind their length, and `RPT ‖ k` when the key is of `2^k` copies of it. -/
def vkPayload (wprg : ByteArray) (k : Nat) : Bytes :=
  (List.range 4).map (fun i => UInt8.ofNat (wprg.size / 256 ^ i)) ++ wprg.data.toList ++ (if k = 0 then [0, 0, 0, 0] else [0x52, 0x50, 0x54, UInt8.ofNat k])

/-- The verdict is the last word. -/
def screenVerdict (m : Model) : Nat := (screenCircuit m).numWords - 1

def screenWprg (m : Model) : ByteArray := PanZk.Pool.PoolSpend.encodeSlabCircuitWprg (screenCircuit m) 10 (screenVerdict m) 1
def stepWprg (m : Model) : ByteArray := PanZk.Pool.PoolSpend.encodeSlabCircuitWprg (stepCircuit m) 13 0 0

def screenVk (m : Model) : Nat := keccakNat (vkPayload (screenWprg m) 0)
/-- The key of `batchCircuit m batchLog`. -/
def batchKey (m : Model) : Nat := keccakNat (vkPayload (screenWprg m) batchLog)
def stepKey (m : Model) : Nat := keccakNat (vkPayload (stepWprg m) 0)

/-- The public words of the policy's circuits, in the order in which the contract hashes them. -/
theorem policy_words : (screenCircuit policy).pubIoWords = List.range 10 ++ [59] ∧ screenVerdict policy = 59 ∧
    (batchCircuit policy batchLog).pubIoWords = (List.range (2 ^ batchLog)).flatMap (fun k => [4, 5, 6, 7, 8, 9, 59].map (k * 64 + ·)) := by decide +kernel

theorem policy_step_words : (stepCircuit policy).pubIoWords = List.range 13 ++ [39, 48, 57, 62] ∧ (stepCircuit policy).numWords = 63 := by decide +kernel

/-- The commitment to the weights: `keccak` of every number of the model as a signed 32-byte word. -/
def modelCommitment (m : Model) : Nat := keccakNat (abi (m.numbers.map fun z => (z % 2 ^ 256).toNat))

/-- What the words mean, which the numbers do not say. -/
def policyText : String := "dregg withdrawal screen v1: a withdrawal of `amount` from a free balance `balance`, both in units of 2^40 wei; \
output 1 releases it, output 2 holds it for review"

def policyCommitment : Nat := keccakNat (asciiBytes policyText)

#assert_std_axioms screen_holds batch_holds step_holds digestE_ev policy_words policy_step_words

end Dreggference.Evm.Erc8551.Verifier
