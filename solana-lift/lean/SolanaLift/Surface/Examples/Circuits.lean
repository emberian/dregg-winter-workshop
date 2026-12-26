-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.ToSlabWords
import SolanaLift.Refine.Input
import SolanaLift.Surface.Examples.Finance14
import SolanaLift.Surface.Examples.Kernels

/-!
# The example programs as circuits

Layouts for the programs that `SolanaLift.Surface.Examples` writes for sBPF, the same source, and for each a call that it
accepts and one that it refuses. Each pair is a theorem about whatever `Program.compileSlab` gives: the run of the
compiler's order satisfies the circuit on the accepted call, any other state after that call has no witness, and the
refused call has none at all. `#guard` says that the compiler gives something; the kernel cannot evaluate the compiler
on words that are not fixed, because the hash of its tables is opaque to it.
-/

namespace SolanaLift.Surface.Circuits
open SolanaLift.Surface Dsig.Compiler

set_option autoImplicit false

def programId : List Cell := List.replicate 4 (.fix 0x2a2a2a2a2a2a2a2a)

/-- A writable account of the program whose data is `n` words of state. Its lamports are an argument. -/
def account (n : Nat) : AccountCells := { writable := true, key := programId, owner := programId, data := List.replicate n .state }

/-- One such account, and `k` words of instruction data. -/
def single (n k : Nat) : Layout := .called [account n] (List.replicate k .arg) programId

/-- The first 255 keys consist of 32 copies of bytes 1 through 255. -/
def keyWord (i : Nat) : UInt64 := .ofNat ((i + 1) * 0x0101010101010101)

/-- Each record has its own key and the runtime's all-ones rent epoch. -/
def several (k : Nat) : Layout :=
  let records := (List.range k).map fun i =>
    { account 1 with key := List.replicate 4 (.fix (keyWord i)), rent := .fix 0xffffffffffffffff }
  .called records (List.replicate k .arg) programId

/-- A program, the rounds of its loops, its layout, and calls to try it on: arguments and state. -/
structure Example where
  name : String
  program : Program
  rounds : Nat
  layout : Layout
  calls : List (List (BitVec 64) × List (BitVec 64))

def lamports : BitVec 64 := 10000000

def mul6Args : List (BitVec 64) := [lamports, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
def round61Args : List (BitVec 64) := [lamports, 1, 2, 3, 4, 2, 11]
def payArgs : List (BitVec 64) := [lamports, lamports, lamports, 0, 30, 12]
def claimArgs : List (BitVec 64) := [lamports, 2, 30, 100, 40, 5000, 0, 0, 0, 0, 0]
def zeros (n : Nat) : List (BitVec 64) := List.replicate n 0

def examples : List Example := [
  { name := "surface_mul6", program := Kernels.mul6, rounds := 1, layout := single 6 12
    calls := [(mul6Args, zeros 6), ([lamports, 2013265920, 7, 1, 2, 3, 2013265920, 5, 2013265919, 2013265920, 9, 8, 2013265920], zeros 6)] },
  { name := "surface_round61", program := Kernels.round61, rounds := 1, layout := single 1 6, calls := [(round61Args, zeros 1)] },
  { name := "surface_books", program := Kernels.books, rounds := 1, layout := single 6 2
    calls := [([lamports, 1, 500], [3, 1000, 900, 100, 0, 0]), ([lamports, 2, 500], [3, 1000, 900, 100, 0, 0]),
      ([lamports, 3, 100], [3, 1000, 900, 100, 0, 0]), ([lamports, 4, 60], [3, 1000, 900, 100, 40, 1])] },
  { name := "surface_pay3", program := Kernels.payAll, rounds := 4, layout := several 3, calls := [(payArgs, [100, 5, 0])] },
  { name := "surface_finance14", program := Finance14.finance14Short, rounds := 18, layout := single 6 10
    calls := [(claimArgs, zeros 6),
      ([lamports, 1, 20000000, 30000000, 5000, 1000000, 13000000, 0, 0, 0, 0], zeros 6),
      ([lamports, 3, 1000000000, 2000000000, 0, 0, 1000000, 3000000, 5000, 0, 0], zeros 6),
      ([lamports, 4, 1000000000, 2000000000, 0, 0, 1000000, 3000000, 5000, 0, 0], zeros 6),
      ([lamports, 5, 1000, 2000, 100000, 300000, 50000, 1, 0, 0, 0], zeros 6),
      ([lamports, 6, 500, 100000, 300000, 50000, 1, 1, 0, 0, 0], zeros 6),
      ([lamports, 7, 5000000000, 4000000000, 0, 0, 0, 0, 0, 0, 0], zeros 6),
      ([lamports, 8, 2, 30000000, 100, 10, 50, 1000, 1200, 500, 40000], zeros 6),
      ([lamports, 9, 1000, 100, 7, 50, 12, 1555, 0, 0, 0], zeros 6),
      ([lamports, 10, 1000, 100, 7, 50, 900, 1, 2, 3, 0], zeros 6),
      ([lamports, 11, 890880, 0, 0, 165, 3480, 2, 0, 0, 0], zeros 6),
      ([lamports, 12, 0, 200000, 1000, 65536, 5, 2, 0, 0, 0], zeros 6),
      ([lamports, 13, 1, 2, 3, 4, 5, 600, 7000, 80000, 9], zeros 6),
      ([lamports, 14, 1000, 2000, 3000, 4000, 5000, 0, 0, 0, 0], zeros 6)] }]

/-! ## The serialized three-account example -/

open SolanaLift.Refine (serialize_legacy legacyRecords legacyRecord)
open Svm.Bytes (u64le)

/-- Concatenating aligned words concatenates the guest bytes. -/
private theorem memOf_append (xs ys : List (BitVec 64)) :
    ToSlab.memOf (xs ++ ys) = ToSlab.memOf xs ++ ToSlab.memOf ys := by
  have size : (ToSlab.memOf (xs ++ ys)).size = (ToSlab.memOf xs ++ ToSlab.memOf ys).size := by
    simp only [ToSlab.memOf, ByteArray.size_append, bytesOf_size, List.length_append, Nat.mul_add]
  refine bytes_ext size (fun i => ?_)
  by_cases h : i < (ToSlab.memOf (xs ++ ys)).size
  · rw [ToSlab.memOf, bytesOf_size, List.length_append] at h
    have hxy : i < 8 * (xs ++ ys).length := by rw [List.length_append]; exact h
    rw [Refine.get!_append]
    unfold ToSlab.memOf
    rw [bytesOf_size, bytesOf_get _ hxy]
    by_cases hx : i < 8 * xs.length
    · rw [ite_eq_left hx, bytesOf_get _ hx,
        byteOf, byteOf, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (show i / 8 < xs.length by omega)]
    · rw [ite_eq_right hx, bytesOf_get _ (show i - 8 * xs.length < 8 * ys.length by omega),
        byteOf, byteOf, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (show xs.length ≤ i / 8 by omega),
        show (i - 8 * xs.length) / 8 = i / 8 - xs.length by omega,
        show (i - 8 * xs.length) % 8 = i % 8 by omega]
  · rw [Refine.get!_oob _ _ (Nat.le_of_not_lt h), Refine.get!_oob _ _ (by rw [← size]; omega)]

private theorem memOf_padding (n : Nat) :
    ToSlab.memOf (List.replicate n 0#64) = Svm.Bytes.zeros (8 * n) := by
  unfold ToSlab.memOf
  rw [List.length_replicate]
  refine bytes_ext (by simp [bytesOf_size, Svm.Bytes.zeros, Svm.Bytes.size_mk]) (fun i => ?_)
  rw [Refine.zeros_get]
  by_cases h : i < 8 * n
  · rw [bytesOf_get _ h, byteOf, List.getD_eq_getElem?_getD, List.getElem?_replicate,
      ite_eq_left (show i / 8 < n by omega)]
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp [hk]
  · rw [Refine.get!_oob _ _ (by rw [bytesOf_size]; omega)]

def payId : Svm.Pubkey := ⟨⟨Array.replicate 32 42⟩, by simp [ByteArray.size]⟩
def payKey (i : Nat) : Svm.Pubkey :=
  ⟨⟨Array.replicate 32 (.ofNat (i + 1))⟩, by simp [ByteArray.size]⟩

/-- The three eight-byte data balances, each in a writable account of
the fourth key. All three accounts hold the same number of lamports. -/
def payTable : Svm.TxnCtx :=
  { keys := #[payKey 0, payKey 1, payKey 2, payId]
    accounts := #[⟨lamports.toNat, u64le 100, payId, false⟩,
      ⟨lamports.toNat, u64le 5, payId, false⟩, ⟨lamports.toNat, u64le 0, payId, false⟩,
      ⟨1, .empty, Svm.Pubkey.bpfLoader, true⟩] }

def payCall (x y : Nat) : Svm.InstrInfo :=
  { programIdx := 3, accounts := #[⟨0, 0, true, false⟩, ⟨1, 1, true, false⟩, ⟨2, 2, true, false⟩]
    data := u64le 0 ++ u64le x ++ u64le y }

def PayInput (x y : Nat) (args : List (BitVec 64)) : Prop :=
  ∃ sr, Svm.serializeParameters ⟨false, false, false⟩ payTable (payCall x y) false = .ok sr ∧
    sr.inputRegions payTable (payCall x y) = #[Refine.wholeInput sr.buffer] ∧
    sr.buffer = ToSlab.memOf ((several 3).words args [100, 5, 0])

private def headerWords (i balance : Nat) : List (BitVec 64) :=
  let k := (keyWord i).toBitVec
  [0x100ff, k, k, k, k, 0x2a2a2a2a2a2a2a2a, 0x2a2a2a2a2a2a2a2a,
   0x2a2a2a2a2a2a2a2a, 0x2a2a2a2a2a2a2a2a, lamports, 8, .ofNat 64 balance]

private def recordWords (i balance : Nat) : List (BitVec 64) :=
  headerWords i balance ++ List.replicate 1280 0#64 ++ [0xffffffffffffffff]

private theorem payRecord {x y i balance : Nat}
    (ix : (payCall x y).accounts.getD i default = ⟨i, i, true, false⟩)
    (fresh : Svm.Serialize.duplicateOf (payCall x y).accounts i ⟨i, i, true, false⟩ = none)
    (acc : payTable.accounts[i]? = some ⟨lamports.toNat, u64le balance, payId, false⟩)
    (key : payTable.keys[i]? = some (payKey i))
    (h : Svm.AlignedRecord.header false true false (payKey i) payId lamports.toNat 8 ++
      u64le balance = ToSlab.memOf (headerWords i balance)) :
    legacyRecord payTable (payCall x y) i = ToSlab.memOf (recordWords i balance) := by
  have pad : Svm.maxPermittedDataIncrease + (Svm.Bytes.alignUp 8 Svm.bpfAlignOfU128 - 8) = 8 * 1280 := by decide
  simp only [legacyRecord, ix, fresh, acc, key, Option.getD_some, Refine.u64le_size, pad]
  rw [h, recordWords, memOf_append, memOf_append, memOf_padding,
    show u64le (2^64 - 1) = ToSlab.memOf [0xffffffffffffffff] by decide +kernel]

set_option maxHeartbeats 800000 in
private theorem paySerialized (x y : Nat) (args : List (BitVec 64))
    (layout : (several 3).words args [100, 5, 0] =
      [3] ++ (recordWords 0 100 ++ recordWords 1 5 ++ recordWords 2 0) ++ [24] ++
        [0, .ofNat 64 x, .ofNat 64 y] ++ List.replicate 4 0x2a2a2a2a2a2a2a2a)
    (instruction : (payCall x y).data = ToSlab.memOf [0, .ofNat 64 x, .ofNat 64 y]) :
    PayInput x y args := by
  obtain ⟨sr, ok, regions, _, buf, _⟩ := serialize_legacy ⟨false, false, false⟩ rfl payTable (payCall x y)
    payId (by change 3 ≤ Svm.maxInstrAccounts; decide) rfl (by
      intro i hi _
      have : i < 3 := hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩)
  refine ⟨sr, ok, regions, ?_⟩
  have records : legacyRecords payTable (payCall x y) 3 =
      ToSlab.memOf (recordWords 0 100 ++ recordWords 1 5 ++ recordWords 2 0) := by
    rw [legacyRecords, legacyRecords, legacyRecords, legacyRecords, ByteArray.empty_append,
      memOf_append, memOf_append]
    rw [payRecord (x := x) (y := y) (i := 0) (balance := 100) rfl rfl rfl rfl (by decide +kernel),
        payRecord (x := x) (y := y) (i := 1) (balance := 5) rfl rfl rfl rfl (by decide +kernel),
        payRecord (x := x) (y := y) (i := 2) (balance := 0) rfl rfl rfl rfl (by decide +kernel)]
  have len : (payCall x y).data.size = 24 := by
    simp [payCall, ByteArray.size_append, Refine.u64le_size]
  rw [buf, layout, len, show (payCall x y).accounts.size = 3 from rfl,
    show Refine.legacyTail false payTable (payCall x y) = ByteArray.empty from rfl]
  rw [ByteArray.append_empty, memOf_append, memOf_append, memOf_append, memOf_append, records, instruction,
    show u64le 3 = ToSlab.memOf [3] by decide +kernel, show u64le 24 = ToSlab.memOf [24] by decide +kernel,
    show payId.bytes = ToSlab.memOf (List.replicate 4 0x2a2a2a2a2a2a2a2a) by decide +kernel]

section
variable {c : SlabCall.Circuit} {ds : List SlabCall.Def}

/-- An accepted call and a refused one, on a layout with `k` words of state. -/
theorem pair {p : Program} {N : Nat} {L : Layout} {as bad pre post : List (BitVec 64)} {k : Nat} (h : p.compileSlab N L = .ok (c, ds)) (hL : 8 * L.length + 8 ≤ 2 ^ 32)
    (hk : L.states = k) (ha : as.length = L.args) (hb : bad.length = L.args) (hp : pre.length = k) (hq : post.length = k)
    (e : p.evalWords N (L.words as pre) = some (L.words as post)) (r : p.refusesWords N (L.words bad pre) = true) :
    (c.Sat (as ++ pre ++ post) (slabRun c ds (as ++ pre)) ∧ ∀ post', post'.length = k → post' ≠ post → ¬ ∃ w, c.Sat (as ++ pre ++ post') w) ∧
      ∀ post, post.length = k → ¬ ∃ w, c.Sat (bad ++ pre ++ post) w := by
  subst hk
  exact ⟨Program.accepts_words h hL ha hp hq e, Program.refuses_words h hL hb hp r⟩

/-- `X * X^5 = 31`, and nothing else; a limb that is not reduced is refused. -/
theorem mul6_circuit (h : Kernels.mul6.compileSlab 1 (single 6 12) = .ok (c, ds)) :
    (c.Sat (mul6Args ++ zeros 6 ++ [31, 0, 0, 0, 0, 0]) (slabRun c ds (mul6Args ++ zeros 6)) ∧
      ∀ post, post.length = 6 → post ≠ [31, 0, 0, 0, 0, 0] → ¬ ∃ w, c.Sat (mul6Args ++ zeros 6 ++ post) w) ∧
    ∀ post, post.length = 6 → ¬ ∃ w, c.Sat (mul6Args.set 1 2013265921 ++ zeros 6 ++ post) w :=
  pair h (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel)

/-- `1 + 2 X + 3 X^2 + 4 X^3` sums to 11 over 0 and 1 and is 49 at 2; the claim 12 is refused. -/
theorem round61_circuit (h : Kernels.round61.compileSlab 1 (single 1 6) = .ok (c, ds)) :
    (c.Sat (round61Args ++ zeros 1 ++ [49]) (slabRun c ds (round61Args ++ zeros 1)) ∧
      ∀ post, post.length = 1 → post ≠ [49] → ¬ ∃ w, c.Sat (round61Args ++ zeros 1 ++ post) w) ∧
    ∀ post, post.length = 1 → ¬ ∃ w, c.Sat (round61Args.set 6 12 ++ zeros 1 ++ post) w :=
  pair h (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel)

/-- The location check covers both loops, independently of the amounts. -/
theorem pay3_writes_state : Kernels.payAll.writesStateOnly 4 (several 3) = true := by decide +kernel

/-- Changing the second payment in the public input cannot describe the same
serialized instruction. -/
#tooth tooth_changed_pay_amount : ¬ PayInput 30 12 (payArgs.set 5 13) := by
  obtain ⟨sr, ok, _, good⟩ := paySerialized 30 12 payArgs (by decide +kernel) (by decide +kernel)
  rintro ⟨s', other, _, bad⟩
  have eq := Except.ok.inj (ok.symm.trans other)
  subst s'
  have words := ToSlab.memOf_inj (by rw [Layout.words_length, Layout.words_length]) (good.symm.trans bad)
  exact absurd words (by decide +kernel)

/-- Both input images are actual aligned serializations of three distinct
accounts. The first data balance funds 30 and 12 but cannot fund 90 and 20.
The lamport fields are unchanged arguments. -/
theorem pay3_circuit (h : Kernels.payAll.compileSlab 4 (several 3) = .ok (c, ds)) :
    payTable.keys.toList.Nodup ∧ PayInput 30 12 payArgs ∧
    PayInput 90 20 [lamports, lamports, lamports, 0, 90, 20] ∧
    (c.Sat (payArgs ++ [100, 5, 0] ++ [58, 35, 12]) (slabRun c ds (payArgs ++ [100, 5, 0])) ∧
      ∀ post, post.length = 3 → post ≠ [58, 35, 12] → ¬ ∃ w, c.Sat (payArgs ++ [100, 5, 0] ++ post) w) ∧
    ∀ post, post.length = 3 → ¬ ∃ w, c.Sat ([lamports, lamports, lamports, 0, 90, 20] ++ [100, 5, 0] ++ post) w :=
  ⟨by decide +kernel, paySerialized _ _ _ (by decide +kernel) (by decide +kernel),
    paySerialized _ _ _ (by decide +kernel) (by decide +kernel),
    pair h (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel)⟩

/-- A claim of 30 of 100 on 5000 with 40 sold gives 1500 and a refund of 18; a claim of more than all is refused. One
circuit has all fourteen calculations. -/
theorem finance14_circuit (h : Finance14.finance14Short.compileSlab 18 (single 6 10) = .ok (c, ds)) :
    (c.Sat (claimArgs ++ zeros 6 ++ [1, 1500, 18, 0, 0, 0]) (slabRun c ds (claimArgs ++ zeros 6)) ∧
      ∀ post, post.length = 6 → post ≠ [1, 1500, 18, 0, 0, 0] → ¬ ∃ w, c.Sat (claimArgs ++ zeros 6 ++ post) w) ∧
    ∀ post, post.length = 6 → ¬ ∃ w, c.Sat (claimArgs.set 2 101 ++ zeros 6 ++ post) w :=
  pair h (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel)
end

#assert_std_axioms pay3_writes_state tooth_changed_pay_amount
#assert_std_axioms mul6_circuit round61_circuit pay3_circuit finance14_circuit

-- the compiler accepts each of them, so the theorems above are about something
#guard examples.all fun e => (e.program.compileSlab e.rounds e.layout).toOption.isSome

end SolanaLift.Surface.Circuits
