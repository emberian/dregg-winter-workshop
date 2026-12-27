-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalCustodyLayouts
import SolanaLift.SolanaSquared.MainnetEvalHashInputs
import SolanaLift.Ran.Keccak
import SolanaLift.Ran.PlainMemory

/-!
# The Keccak hashes checked by the custody program

`Deployment.setup` uses `Ran.keccak`, four little-endian reads from the
Svm syscall digest. On the aligned inputs of `custody_hash_layouts` this
digest is the book's `custodyDigest`. The proof covers both absorption
passes, including the capacity lanes carried from one block to the next.
-/

namespace SolanaLift.SolanaSquared.Whole
open SolanaLift.Vault hiding rate
open Trjitt Trjitt.Sbpf SolanaLift.Asm
open PanZk.Zkvm.SolanaSquared.Book
open Svm.Crypto.Keccak256 (permute rate)
open SolanaLift.Ran (ba)

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

namespace CustodyKeccak

private theorem bytes_length (ws : List Word) : (custodyBytes ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    rw [custodyBytes, List.flatMap_cons, List.length_append, leB_length, ← custodyBytes, ih,
      List.length_cons]
    omega

private theorem byte_at (ws : List Word) (i j : Nat) (hi : i < ws.length) (hj : j < 8) :
    (ba (custodyBytes ws)).get! (8 * i + j) =
      ((⟨ws.getD i 0#64⟩ : UInt64) >>> (8 * j).toUInt64).toUInt8 := by
  have read : (custodyBytes ws)[8 * i + j]? =
      some (((⟨ws.getD i 0#64⟩ : UInt64) >>> (8 * j).toUInt64).toUInt8) := by
    induction ws generalizing i with
    | nil => cases hi
    | cons w ws ih =>
      rw [custodyBytes, List.flatMap_cons]
      cases i with
      | zero =>
        rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by rw [leB_length]; exact hj)]
        simp only [leB, List.getElem?_map, List.getElem?_range hj]; rfl
      | succ i =>
        rw [List.getElem?_append_right (by rw [leB_length]; omega), leB_length,
          show 8 * (i + 1) + j - 8 = 8 * i + j by omega]
        exact ih i (by simpa using hi)
  rw [ByteArray.get!, ba, getElem!_def, List.getElem?_toArray, read]

/-- Svm assembles one lane with shifts and bitwise OR. -/
private def pack (b : Nat → UInt8) (n : Nat) : UInt64 :=
  (List.range n).foldl (fun acc j => acc ||| ((b j).toUInt64 <<< (8 * j).toUInt64)) 0

private theorem pack_word (b : Nat → UInt8) (w : UInt64)
    (h : ∀ j < 8, b j = (w >>> (8 * j).toUInt64).toUInt8) : pack b 8 = w := by
  have bits (n : Nat) (hn : n ≤ 8) (k : Nat) (hk : k < 64) :
      (pack b n).toNat.testBit k = (decide (k < 8 * n) && w.toNat.testBit k) := by
    induction n with
    | zero => simp [pack]
    | succ n ih =>
      have shift : (8 * n).toUInt64.toNat % 64 = 8 * n := by
        rw [Dsig.Emit.MlDsa.toNat_toUInt64]; omega
      rw [pack, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← pack,
        UInt64.toNat_or, Nat.testBit_or, ih (by omega), UInt64.toNat_shiftLeft, shift,
        UInt8.toNat_toUInt64, h n (by omega), UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, shift,
        Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      by_cases lt : k < 8 * n
      · simp [hk, lt, Nat.not_le.mpr lt, show k < 8 * (n + 1) by omega]
      · simp only [hk, decide_true, Bool.true_and, decide_eq_false lt, Bool.false_and,
          Bool.false_or, show k ≥ 8 * n by omega, show 8 * n + (k - 8 * n) = k by omega,
          show k - 8 * n < 8 ↔ k < 8 * (n + 1) by omega]
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simpa only [show 8 * 8 = 64 from rfl, hk, decide_true, Bool.true_and, UInt64.toNat,
    BitVec.testBit_toNat] using bits 8 (Nat.le_refl _) k hk

/-! The input bytes after pad10*1. Here the two marker bits occupy different words. -/

private def padded (ws : List Word) (n : Nat) : List Word :=
  ws ++ [padOne] ++ List.replicate (n - ws.length - 2) 0#64 ++ [padEnd]

private def pad (msg : ByteArray) : ByteArray :=
  let b := msg.push 1
  let b := b ++ Svm.Bytes.zeros ((rate - b.size % rate) % rate)
  b.set! (b.size - 1) (b.get! (b.size - 1) ||| 0x80)

private theorem zeros (n : Nat) : custodyBytes (List.replicate n 0#64) =
    List.replicate (8 * n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, custodyBytes, List.flatMap_cons, ← custodyBytes, ih,
      show leB 8 ⟨0#64⟩ = List.replicate 8 0 from rfl, List.replicate_append_replicate,
      show 8 + 8 * n = 8 * (n + 1) by omega]

private theorem padded_bytes (ws : List Word) (n : Nat) :
    custodyBytes (padded ws n) =
      custodyBytes ws ++ [1] ++ List.replicate (7 + 8 * (n - ws.length - 2) + 7) 0 ++ [128] := by
  have app (a b : List Word) : custodyBytes (a ++ b) = custodyBytes a ++ custodyBytes b :=
    List.flatMap_append
  rw [padded, app, app, app, zeros,
    show custodyBytes [padOne] = [1] ++ List.replicate 7 0 from rfl,
    show custodyBytes [padEnd] = List.replicate 7 0 ++ [128] from rfl,
    ← List.replicate_append_replicate, ← List.replicate_append_replicate]
  simp only [List.append_assoc]

private theorem last_bit (b : ByteArray) (xs : List UInt8) (e : b.data.toList = xs ++ [0]) :
    (b.set! (b.size - 1) (b.get! (b.size - 1) ||| 0x80)).data.toList = xs ++ [128] := by
  have size := congrArg List.length e
  simp only [Array.length_toList, List.length_append, List.length_singleton] at size
  have atEnd : b.size - 1 = xs.length := by change b.data.size - 1 = _; omega
  have last : b.get! xs.length = 0 := by
    rw [ByteArray.get!, getElem!_def, ← Array.getElem?_toList, e,
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  rw [atEnd, last, ByteArray.set!, Array.toList_set!, e,
    List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]
  rfl

private theorem same_bytes {a b : ByteArray} (e : a.data.toList = b.data.toList) : a = b :=
  congrArg ByteArray.mk (Array.toList_inj.mp e)

private theorem pad_eq (ws : List Word) (n : Nat)
    (blocks : (n = 17 ∧ ws.length ≤ 15) ∨ (n = 34 ∧ 17 ≤ ws.length ∧ ws.length ≤ 32)) :
    pad (ba (custodyBytes ws)) = ba (custodyBytes (padded ws n)) := by
  let b := (ba (custodyBytes ws)).push 1
  have len : b.size = 8 * ws.length + 1 := by
    simp [b, ba, Svm.Bytes.size_mk, bytes_length]
  have count : (rate - b.size % rate) % rate = 7 + 8 * (n - ws.length - 2) + 7 + 1 := by
    unfold rate; omega
  have list : (b ++ Svm.Bytes.zeros ((rate - b.size % rate) % rate)).data.toList =
      custodyBytes ws ++ [1] ++ List.replicate (7 + 8 * (n - ws.length - 2) + 7) 0 ++ [0] := by
    rw [ByteArray.data_append, Array.toList_append, count, Svm.Bytes.zeros, Array.toList_replicate,
      List.replicate_succ', ← List.append_assoc]
    simp only [b, ba, ByteArray.data_push, Array.toList_push]
  apply same_bytes
  unfold pad
  rw [last_bit _ _ list, padded_bytes]
  rfl

/-! The runtime state and the book's 25-lane lists. -/

private structure Represents (a : Array UInt64) (ws : List Word) : Prop where
  size : a.size = 25
  len : ws.length = 25
  lane : ∀ i < 25, a[i]!.toBitVec = ws.getD i 0#64

open Dsig.Emit.MlDsa (ofBits bt_ofBits ofBits_size)
open Dsig.Compiler.SlabKeccak (stateBits stateBits_kn)

private theorem bits_lane (f : Nat → Word) (i : Nat) (hi : i < 25) :
    (ofBits (stateBits f))[i]!.toBitVec = f i := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  exact (bt_ofBits _ _ _ hi hz).trans (stateBits_kn f i z hz)

private theorem lanes_ext {a b : Array UInt64} (size : a.size = b.size)
    (atLane : ∀ i < a.size, a[i]!.toBitVec = b[i]!.toBitVec) : a = b := by
  apply Array.ext size
  intro i hi hj
  rw [← getElem!_pos a i hi, ← getElem!_pos b i hj]
  exact UInt64.toBitVec_inj.mp (atLane i hi)

private theorem mapped (f : Nat → Word) (i : Nat) (hi : i < 25) :
    ((List.range 25).map f).getD i 0#64 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

private theorem permutation {a : Array UInt64} {ws : List Word} (size : a.size = 25)
    (matchLane : ∀ i < 25, a[i]!.toBitVec = ws.getD i 0#64) :
    Represents (permute a) (keccakF24 ws) := by
  let f := fun i => ws.getD i 0#64
  have asBits : a = ofBits (stateBits f) := by
    apply lanes_ext (size.trans (ofBits_size _).symm)
    intro i hi
    have lt := Nat.lt_of_lt_of_eq hi size
    exact (matchLane i lt).trans (bits_lane f i lt).symm
  rw [Ran.Keccak.permute_eq _ size, asBits, PanZk.Keccak.Keccak256Slab.keccakFArray_bridge]
  refine ⟨ofBits_size _, by simp [keccakF24], fun i hi => ?_⟩
  exact (bits_lane (Dsig.Compiler.SlabKeccak.keccakF f) i hi).trans (mapped _ i hi).symm

private def mix (b : ByteArray) (blk : Nat) (a : Array UInt64) :=
  Ran.Keccak.sweep (List.range 17) id
    (fun i w => w ^^^ pack (fun j => b.get! (rate * blk + 8 * i + j)) 8) a

private def absorb (b : ByteArray) (a : Array UInt64) (blk : Nat) := permute (mix b blk a)

private theorem mix_rate (ws : List Word) (blk : Nat) (a : Array UInt64) (size : a.size = 25)
    (i : Nat) (hi : i < 17) (lt : 17 * blk + i < ws.length) :
    (mix (ba (custodyBytes ws)) blk a)[i]!.toBitVec =
      a[i]!.toBitVec ^^^ ws.getD (17 * blk + i) 0#64 := by
  have read : pack (fun j => (ba (custodyBytes ws)).get! (rate * blk + 8 * i + j)) 8 =
      ⟨ws.getD (17 * blk + i) 0#64⟩ := by
    apply pack_word
    intro j hj
    rw [show rate * blk + 8 * i = 8 * (17 * blk + i) by unfold rate; omega]
    exact byte_at _ _ _ lt hj
  have get (f : Nat → UInt64 → UInt64) :
      (Ran.Keccak.sweep (List.range 17) id f a)[i]! = f i a[i]! :=
    Ran.Keccak.sweep_get _ id _ _ (by simp [List.nodup_range]) (List.mem_range.mpr hi)
      (by simp [size]; omega)
  rw [mix, get, read, UInt64.toBitVec_xor]

private theorem mix_capacity (b : ByteArray) (blk : Nat) (a : Array UInt64) (i : Nat) (hi : 17 ≤ i) :
    (mix b blk a)[i]! = a[i]! := by
  apply Ran.Keccak.sweep_skip
  simp [hi]

private def initial : Array UInt64 := Array.replicate 25 0

private theorem first (ws : List Word) (len : 17 ≤ ws.length) :
    Represents (absorb (ba (custodyBytes ws)) initial 0)
      (keccakF24 (ws.take 17 ++ List.replicate 8 0#64)) := by
  unfold absorb
  apply permutation (by rw [mix, Ran.Keccak.sweep_size]; rfl)
  intro i hi
  have l : (ws.take 17).length = 17 := by simp [len]
  by_cases rateLane : i < 17
  · rw [mix_rate _ _ _ rfl i rateLane (by omega), Nat.mul_zero, Nat.zero_add,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      List.getElem?_take, ite_eq_left rateLane]
    simp [initial, hi]
  · rw [mix_capacity _ _ _ _ (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), List.getElem?_replicate_of_lt (by omega)]
    simp [initial, hi]

private theorem second (ws : List Word) (len : ws.length = 34)
    {a : Array UInt64} {st : List Word} (h : Represents a st) :
    Represents (absorb (ba (custodyBytes ws)) a 1)
      (keccakF24 (absorbed st (ws.drop 17))) := by
  unfold absorb
  apply permutation (by rw [mix, Ran.Keccak.sweep_size]; exact h.size)
  intro i hi
  have l : (List.zipWith (· ^^^ ·) (st.take 17) (ws.drop 17)).length = 17 := by
    simp [h.len, len]
  unfold absorbed
  by_cases rateLane : i < 17
  · have lt : i < st.length := by rw [h.len]; omega
    have bound : 17 + i < ws.length := by omega
    rw [mix_rate _ _ _ h.size i rateLane (by omega), Nat.mul_one, h.lane i hi]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (Nat.lt_of_lt_of_eq rateLane l.symm),
      List.getElem?_zipWith, List.getElem?_take, ite_eq_left rateLane, List.getElem?_drop,
      List.getElem?_eq_getElem lt, List.getElem?_eq_getElem bound, Option.getD_some]
  · rw [mix_capacity _ _ _ _ (by omega), h.lane i hi, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_trans (Nat.le_of_eq l) (Nat.le_of_not_gt rateLane)),
      l, List.getElem?_drop,
      show 17 + (i - 17) = i by omega]

/-! Reading the four words of the syscall output. -/

private def state (b : ByteArray) := (List.range (b.size / rate)).foldl (absorb b) initial

private def output (st : Array UInt64) : ByteArray :=
  (List.range 4).foldl (fun out i => (List.range 8).foldl
    (fun b j => b.push (st[i]! >>> (8 * j).toUInt64).toUInt8) out) ByteArray.empty

private theorem hash_eq (msg : ByteArray) :
    Svm.Crypto.Keccak256.hash msg = output (state (pad msg)) := by
  simp only [Svm.Crypto.Keccak256.hash, Id.run, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, List.forIn_pure_yield_eq_foldl, pure_bind, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range']
  rfl

private theorem pushed (xs : List Nat) (b : ByteArray) (f : Nat → UInt8) :
    (xs.foldl (fun acc i => acc.push (f i)) b).data.toList = b.data.toList ++ xs.map f := by
  induction xs generalizing b with
  | nil => simp
  | cons i xs ih => rw [List.foldl_cons, ih, ByteArray.data_push, Array.toList_push,
      List.append_assoc, List.map_cons]; rfl

private theorem output_bytes (a : Array UInt64) : (output a).data.toList = digestB (fun i => a[i]!) := by
  simp only [output, show List.range 4 = [0, 1, 2, 3] from rfl, List.foldl_cons, List.foldl_nil,
    pushed, show ByteArray.empty.data.toList = [] from rfl, List.nil_append, List.append_assoc,
    digestB, leB]

private theorem digest_eq (msg : List UInt8) (ws : List Word)
    (h : Represents (state (pad (ba msg))) ws) : K4 Ran.keccak msg = headDg ws := by
  apply dgB_inj
  change dgB (dg4 (Ran.wordAt (Svm.Crypto.Keccak256.hash (ba msg)))) = _
  rw [Ran.dg4_words, Ran.digest_words (SolanaLift.Layout.Alike.keccak_size _), hash_eq, output_bytes]
  have eq (i : Nat) (hi : i < 25) :
      (state (pad (ba msg)))[i]! = (⟨ws.getD i 0#64⟩ : UInt64) :=
    UInt64.toBitVec_inj.mp (h.lane i hi)
  rw [digestB, eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide)]
  simp only [headDg, dgB, List.append_assoc]

private theorem one_block (ws : List Word) (len : ws.length = 17) :
    Represents (state (ba (custodyBytes ws))) (keccakF24 (ws ++ List.replicate 8 0#64)) := by
  have firstBlock := first ws (by omega)
  rw [List.take_of_length_le (by omega)] at firstBlock
  rw [state, show (ba (custodyBytes ws)).size / rate = 1 by
    simp [rate, ba, Svm.Bytes.size_mk, bytes_length, len]]
  exact firstBlock

private theorem two_blocks (ws : List Word) (len : ws.length = 34) :
    Represents (state (ba (custodyBytes ws))) (twoBlocks keccakF24 ws) := by
  rw [state, show (ba (custodyBytes ws)).size / rate = 2 by
    simp [rate, ba, Svm.Bytes.size_mk, bytes_length, len]]
  exact second ws len (first ws (by omega))

end CustodyKeccak

open CustodyKeccak

/-- The exact hypothesis of `custody_hash_layouts`. Length 16 would put
the two markers in the same word, outside the book's separate-word layout. -/
theorem custody_keccak (ws : List Word) (h : ws.length ≤ 32) (hne : ws.length ≠ 16) :
    K4 Ran.keccak (custodyBytes ws) = custodyDigest ws := by
  by_cases small : ws.length ≤ 15
  · rw [custodyDigest, ite_eq_left small]
    apply digest_eq
    rw [pad_eq _ 17 (.inl ⟨rfl, small⟩)]
    exact one_block (padded ws 17) (by simp [padded]; omega)
  · rw [custodyDigest, ite_eq_right small]
    apply digest_eq
    rw [pad_eq _ 34 (.inr ⟨rfl, by omega, h⟩)]
    exact two_blocks (padded ws 34) (by simp [padded]; omega)

/-- The 25-word link, 20-word exit leaf and nine-word tree node. -/
theorem custody_compatible :
    Clean.Inbox.Compatible Ran.keccak ∧ Clean.ClaimPath.Compatible Ran.keccak :=
  custody_hash_layouts custody_keccak

/-- The course's return-data override does not affect the Keccak syscall. -/
theorem course_hashes (c : Ran.Course) : Hashes c.runtime Ran.keccak := by
  intro g g' p out r l flat layout ran
  rw [c.runtime_other (by decide)] at ran
  exact Ran.runtime_hashes g g' p out r l flat layout ran

/-- History membership alone suffices for the hash premise. -/
theorem deployment_hashes {E ι M : Type} [Dsig.Piop.LawfulIntegralDomain E]
    {d : Deployment E ι M} {r : Past_} (hr : r ∈ d.setup.runs) : Hashes r.runtime d.setup.keccak := by
  obtain ⟨ev, _, rfl⟩ := List.mem_map.mp hr
  exact course_hashes ev.course

section
open Clean
variable {c : Ran.Course} {g₀ g m : GuestMem} {n D l : Nat} {A L : Nat → Nat}

open Clean.Inbox in
/-- A successful enqueue extends the journal with the actual record written. -/
theorem enqueue_chained_svm (T : AccountScan.Calls c.runtime) (B : Began g₀ g n A L D l)
    (v : IsVault g (D + l) (A 1)) (r : Dispatched c.runtime g m opEnqueue)
    {start : Nat} {before : Dg} {rs : List Record} {saved : Nat → Dg}
    (h : Chained start before rs saved g (A 1)) :
    (atRecord m (A 2)).seq = w64 (start + rs.length) ∧
    Chained start before (rs ++ [atRecord m (A 2)]) (save saved rs.length (digest m (A 2) inChain)) m (A 1) :=
  enqueue_chained T (course_hashes c) custody_compatible.1 B v r h

open Clean.ClaimPath in
/-- A successful claim checks the book's path. A SOL claim debits the shown amount. -/
theorem claim_verified_svm (T : AccountScan.Calls c.runtime) (B : Began g₀ g n A L D l)
    (v : IsVault g (D + l) (A 0)) (r : Dispatched c.runtime g m opClaimExit) :
    ExitPath.Verified keccakF24 (dgOf g (.ofNat (A 0 + aKey))) (dgOf g (.ofNat (A 1 + (aData + obMerkleRoot))))
      (count g (A 1)) (index g D) (shown g D) (sibling g D) ∧
    (PaysLamports g D → lamportsOf m (A 0) + (shown g D).amount.toNat = lamportsOf g (A 0)) :=
  claim_verified T (course_hashes c) custody_compatible.2 B v r

end

section
open Clean
variable {E ι M : Type} [Dsig.Piop.LawfulIntegralDomain E] {d : Deployment E ι M} {r : Past_}

open Clean.Inbox in
/-- The sequence number and link of a recorded enqueue. The new record
and the vault both contain the new link. Start a one-entry journal at the
old tip, so this conclusion needs no earlier archive. -/
theorem CleanAssumes.enqueued_link (a : CleanAssumes d) (hr : r ∈ d.setup.runs)
    (read : WalkedOpcode r opEnqueue) :
    ∃ g m c A L D l, Began r.input g c A L D l ∧
      Turn d.setup.day r.runtime d.setup.keccak d.setup.program d.setup.vaults d.setup.asked
        r.before r.after g m c A D l ∧ Dispatched r.runtime g m opEnqueue ∧
      let recAcc := r.after (keyOf_ g A 2)
      let vault := r.after (keyOf_ g A 1)
      let entry := atRecord recAcc.g recAcc.a
      entry.seq = w64 (AccountScan.num g (A 1 + (aData + v3InboxSeq))) ∧
      digest recAcc.g recAcc.a inChain = digest vault.g vault.a v3InboxChain ∧
      digest vault.g vault.a v3InboxChain = kLink keccakF24 (digest g (A 1) v3InboxChain) entry := by
  obtain ⟨g, m, c, A, L, D, l, _, b, turn, run⟩ := a.handler_of_opcode hr (op := opEnqueue) (by decide) read
  have t := a.calls hr
  have v := run.enqueue_vault t.tidy.tidy b
  obtain ⟨seq, old, _⟩ := enqueue_count t b v run
  obtain ⟨number, ch⟩ := enqueue_chained t (deployment_hashes (d := d) hr) custody_compatible.1
    b v run (begin_at (saved := fun _ => Dg.zero) old)
  have bound := (run.count b).1
  refine ⟨g, m, c, A, L, D, l, b, turn, run, ?_⟩
  rw [turn.after 2 (by omega), turn.after 1 (by omega), AccountScan.num_of old]
  have copy := ch.history 0 (by simp)
  exact ⟨number, copy.trans ch.last.symm, ch.last⟩

open Clean.ClaimPath in
/-- A claim in the deployment's history checked the exit against the
outbox. For a lamport payment the debit is in the recorded vault account. -/
theorem CleanAssumes.claim_path (a : CleanAssumes d) (hr : r ∈ d.setup.runs)
    (read : WalkedOpcode r opClaimExit) :
    ∃ g m c A L D l, Began r.input g c A L D l ∧
      Turn d.setup.day r.runtime d.setup.keccak d.setup.program d.setup.vaults d.setup.asked
        r.before r.after g m c A D l ∧ Dispatched r.runtime g m opClaimExit ∧
      ExitPath.Verified keccakF24 (keyOf_ g A 0) (dgOf g (.ofNat (A 1 + (aData + obMerkleRoot))))
        (count g (A 1)) (index g D) (shown g D) (sibling g D) ∧
      (PaysLamports g D →
        let vault := keyOf_ g A 0
        (((r.after vault).hw aLamports).getD 0).toNat + (shown g D).amount.toNat =
          (((r.before vault).hw aLamports).getD 0).toNat) := by
  obtain ⟨g, m, c, A, L, D, l, _, b, turn, run⟩ := a.handler_of_opcode hr (op := opClaimExit) (by decide) read
  have t := a.calls hr
  have v := run.claim_vault t.tidy.tidy b
  obtain ⟨path, debit⟩ := claim_verified t (deployment_hashes (d := d) hr) custody_compatible.2 b v run
  refine ⟨g, m, c, A, L, D, l, b, turn, run, path, fun pay => ?_⟩
  have hi : 0 < c := by have := (run.count b).1; omega
  dsimp only
  rw [turn.after 0 hi, ← (turn.given_ 0 hi).2]
  exact debit pay

end

#assert_std_axioms custody_keccak custody_compatible course_hashes deployment_hashes
  enqueue_chained_svm claim_verified_svm CleanAssumes.enqueued_link CleanAssumes.claim_path

end SolanaLift.SolanaSquared.Whole
