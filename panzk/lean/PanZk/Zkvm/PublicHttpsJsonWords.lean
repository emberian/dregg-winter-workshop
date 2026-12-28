-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsBytes

/-! # Word packing of the public HTTPS scanner

The capture cursor advances on every emitted byte, even when the
accumulator has filled its quota. Full words and the pending low bytes
are indexed by the cursor independently of that quota.
-/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Dg Comp Asked chain chainFrom chainFrom_append ChainIn)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.WitnessedCall (Bytes ByteRange leWords leNat)
open PanZk.WitnessedCall.RecordBook (leNat_lt leNat_append)
open PanZk.WitnessedCall.Resp (bit_k)

set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem shlByte_bwp {mem : Heap} {sp : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {gv : Bool} {n : Nat} {es : ESt} {b i : U}
    (hb : b.id < n) (hi : i.id < n) :
    SemBWP mem sp CallOk V g gv n es (shlByte b i) (fun o n' _ =>
      n ≤ n' ∧ o.id < n' ∧ V o.id = V b.id <<< (8 * ((V i.id).toNat % 8))) := by
  unfold shlByte
  mstep b0 h0
  mstep s8 h8
  mstep w1 hw1
  mstep j1 hj1
  mstep b1 h1
  mstep s16 h16
  mstep w2 hw2
  mstep j2 hj2
  mstep b2 h2
  mstep s32 h32
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).weaken ?_
  intro o _ _ _ ⟨_, ho, _, vo⟩
  refine ⟨by omega, ho, ?_⟩
  have shift : ∀ (c : Bool) (x : Word) (k : Nat),
      (if c then x <<< k else x) = x <<< (if c then k else 0) := by
    intro c x k; cases c <;> simp
  rw [vo, h32, shift, hw2, h16, shift, hw1, h8, shift, h0, h1, h2, hj1, hj2,
    ← BitVec.shiftLeft_add, ← BitVec.shiftLeft_add, ← Nat.add_assoc]
  simp only [maskOf_getLsbD_zero]
  congr 1
  change (if (V i.id).getLsbD 0 then 8 else 0) +
      (if (V i.id >>> 1).getLsbD 0 then 16 else 0) +
      (if (V i.id >>> 2).getLsbD 0 then 32 else 0) = _
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight, bit_k, bit_k, bit_k]
  simp only [decide_eq_true_eq, Nat.pow_zero, Nat.div_one, Nat.reducePow, Nat.add_zero]
  split <;> split <;> split <;> omega

def packed (s : Bytes) : Word := BitVec.ofNat 64 (leNat s)

private theorem xor_high (k lo hi : Nat) (h : lo < 2 ^ k) :
    lo ^^^ (hi * 2 ^ k) = lo + 2 ^ k * hi := by
  rw [Nat.add_comm, Nat.mul_comm hi]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add hi h, Nat.testBit_two_pow_mul]
  by_cases hj : j < k
  · simp [hj, Nat.not_le.mpr hj]
  · have le : k ≤ j := by omega
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) le))]
    simp [hj, le]

theorem packed_snoc (s : Bytes) (hs : ByteRange s) (b : Word) :
    packed s ^^^ (b <<< (8 * s.length)) = packed (s ++ [b.toNat]) := by
  have bound := leNat_lt s hs
  have pow : 256 ^ s.length = 2 ^ (8 * s.length) := by rw [Nat.pow_mul] <;> rfl
  rw [pow] at bound
  unfold packed
  rw [leNat_append, pow, show leNat [b.toNat] = b.toNat from rfl, ← xor_high _ _ _ bound,
    BitVec.ofNat_xor, ← Nat.shiftLeft_eq]
  congr 1

def pending (s : Bytes) := s.drop (8 * (s.length / 8))
def fullWords (s : Bytes) := leWords (s.length / 8) s
def allWords (s : Bytes) := leWords ((s.length + 7) / 8) s

theorem pending_length (s : Bytes) : (pending s).length = s.length % 8 := by
  simp only [pending, List.length_drop]; omega

private theorem leWords_prefix (n : Nat) (s t : Bytes) (h : 8 * n ≤ s.length) :
    leWords n (s ++ t) = leWords n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [leWords, leWords, List.take_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega), ih _ (by rw [List.length_drop]; omega)]

private theorem leWords_last (n : Nat) (s : Bytes) :
    leWords (n+1) s = leWords n s ++ [packed ((s.drop (8*n)).take 8)] := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [leWords, ih, leWords, List.cons_append, List.drop_drop,
      show 8 + 8*n = 8*(n+1) by omega]

theorem allWords_eq (s : Bytes) :
    allWords s = if s.length % 8 ≠ 0 then fullWords s ++ [packed (pending s)] else fullWords s := by
  unfold allWords fullWords
  split
  · rw [show (s.length + 7) / 8 = s.length / 8 + 1 by omega, leWords_last]
    have h : (pending s).length ≤ 8 := by rw [pending_length]; omega
    unfold pending at h ⊢
    rw [List.take_of_length_le h]
  · rw [show (s.length + 7) / 8 = s.length / 8 by omega]

/-- The two cases of the scanner's `wordFull` multiplex. -/
theorem pack_emit (s : Bytes) (hs : ByteRange s) (b : Word) :
    let i := s.length % 8
    let w := packed (pending s) ^^^ (b <<< (8 * i))
    fullWords (s ++ [b.toNat]) = (if i = 7 then fullWords s ++ [w] else fullWords s) ∧
    packed (pending (s ++ [b.toNat])) = (if i = 7 then 0#64 else w) := by
  have range : ByteRange (pending s) := fun x hx => hs _ (List.mem_of_mem_drop hx)
  have e := packed_snoc _ range b
  rw [pending_length] at e
  dsimp only
  rw [e]
  have len : (s ++ [b.toNat]).length = s.length + 1 := by simp
  have pre := leWords_prefix (s.length / 8) s [b.toNat] (by omega)
  have dr : (s ++ [b.toNat]).drop (8 * (s.length / 8)) = pending s ++ [b.toNat] :=
    List.drop_append_of_le_length (by omega)
  by_cases h : s.length % 8 = 7
  · rw [ite_eq_left h, ite_eq_left h]
    have size : (pending s ++ [b.toNat]).length = 8 := by simp [pending_length, h]
    constructor
    · unfold fullWords
      rw [len, show (s.length + 1)/8 = s.length/8 + 1 by omega, leWords_last, pre, dr,
        List.take_of_length_le (Nat.le_of_eq size)]
    · rw [List.eq_nil_of_length_eq_zero (show (pending (s ++ [b.toNat])).length = 0 by
          rw [pending_length, len]; omega)]
      rfl
  · rw [ite_eq_right h, ite_eq_right h]
    have d : (s ++ [b.toNat]).length / 8 = s.length / 8 := by omega
    exact ⟨by unfold fullWords; rw [d, pre], by unfold pending; rw [d, dr] <;> rfl⟩

/-- Prefix of the length and all data words which have been submitted. -/
def blocks (room : Word) (ws : List Word) : List Dg :=
  (ws.take room.toNat).map fun w => ⟨w, 0#64, 0#64, 0#64⟩

structure Stored (H : Comp) (Q : Asked) (room count : Word) (acc : Dg) (ws : List Word) : Prop where
  size : count.toNat = min room.toNat ws.length
  digest : acc = chain H (blocks room ws)
  asked : ChainIn H Q Dg.zero (blocks room ws)

variable {H : Comp} {Q : Asked} {room count : Word} {acc : Dg} {ws : List Word}

theorem Stored.start (len : Word)
    (hc : count = if room = 0#64 then 0#64 else 1#64)
    (ha : if room = 0#64 then acc = Dg.zero else
      acc = H Dg.zero ⟨len, 0#64, 0#64, 0#64⟩ ∧ Q Dg.zero ⟨len, 0#64, 0#64, 0#64⟩) :
    Stored H Q room count acc [len] := by
  split at ha
  · subst room
    rw [hc, ite_eq_left rfl]
    exact ⟨rfl, ha, trivial⟩
  · rename_i nz
    have hn : room.toNat ≠ 0 := fun eq => nz (BitVec.eq_of_toNat_eq eq)
    have eb : blocks room [len] = [⟨len, 0#64, 0#64, 0#64⟩] := by
      unfold blocks; rw [List.take_of_length_le (by simp <;> omega)]; rfl
    rw [hc, ite_eq_right nz]
    exact ⟨by simp <;> omega, by rw [eb]; exact ha.1, by rw [eb]; exact ⟨ha.2, trivial⟩⟩

theorem Stored.push (h : Stored H Q room count acc ws) (w : Word) {a : Dg}
    (ha : if count.toNat < room.toNat then
      a = H acc ⟨w, 0#64, 0#64, 0#64⟩ ∧ Q acc ⟨w, 0#64, 0#64, 0#64⟩ else a = acc) :
    Stored H Q room (if count.toNat < room.toNat then count + 1#64 else count) a (ws ++ [w]) := by
  have size := h.size
  split at ha
  · rename_i lt
    rw [ite_eq_left lt]
    have eb : blocks room (ws ++ [w]) = blocks room ws ++ [⟨w, 0#64, 0#64, 0#64⟩] := by
      unfold blocks
      rw [List.take_of_length_le (by simp <;> omega), List.take_of_length_le (by omega), List.map_append]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [BitVec.toNat_add, List.length_append]
      have := room.isLt
      change (count.toNat + 1) % 2^64 = min _ (ws.length + 1)
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [eb, chain, chainFrom_append, ha.1, h.digest]
      rfl
    · rw [eb, ChainIn.append]
      refine ⟨h.asked, ?_⟩
      rw [show chainFrom H Dg.zero (blocks room ws) = acc from h.digest.symm]
      exact ⟨ha.2, trivial⟩
  · rename_i ge
    rw [ite_eq_right ge, ha]
    have eb : blocks room (ws ++ [w]) = blocks room ws := by
      unfold blocks; rw [List.take_append_of_le_length (by omega)]
    exact ⟨by simp <;> omega, by rw [eb]; exact h.digest, by rw [eb]; exact h.asked⟩

theorem Stored.finish {s : Bytes} {len : Word}
    (h : Stored H Q room count acc (len :: fullWords s)) {want : Dg}
    (flush : if s.length % 8 ≠ 0 ∧ count.toNat < room.toNat then
      want = H acc ⟨packed (pending s), 0#64, 0#64, 0#64⟩ ∧
      Q acc ⟨packed (pending s), 0#64, 0#64, 0#64⟩ else want = acc) :
    want = chain H (blocks room (len :: allWords s)) ∧
      ChainIn H Q Dg.zero (blocks room (len :: allWords s)) := by
  rw [allWords_eq]
  by_cases p : s.length % 8 ≠ 0
  · rw [ite_eq_left p]
    have a := h.push (packed (pending s)) (a := want) (by
      by_cases lt : count.toNat < room.toNat
      · rw [ite_eq_left lt]
        rwa [ite_eq_left (And.intro p lt)] at flush
      · rw [ite_eq_right lt]
        rwa [ite_eq_right (fun h => lt h.2)] at flush)
    exact ⟨a.digest, a.asked⟩
  · rw [ite_eq_right p]
    rw [ite_eq_right (fun hp => p hp.1)] at flush
    exact ⟨flush.trans h.digest, h.asked⟩


/-- Before capture closes, the carried cursor, pending word, count and
digest all describe the same bytes. The length word was supplied by
the caller. It is checked against this cursor at the closing step. -/
structure Packing (H : Comp) (Q : Asked) (len room pos cur count : Word)
    (acc : Dg) (s : Bytes) : Prop where
  range : ByteRange s
  cursor : pos.toNat = s.length
  current : cur = packed (pending s)
  stored : Stored H Q room count acc (len :: fullWords s)

variable {len pos cur : Word} {s : Bytes}

/-- Initialization for either calling convention. Only the agent book
permits a zero quota. In that case no length query is required. -/
theorem Packing.start
    (hc : count = if room = 0#64 then 0#64 else 1#64)
    (ha : if room = 0#64 then acc = Dg.zero else
      acc = H Dg.zero ⟨len, 0#64, 0#64, 0#64⟩ ∧ Q Dg.zero ⟨len, 0#64, 0#64, 0#64⟩) :
    Packing H Q len room 0#64 0#64 count acc [] :=
  ⟨(by intro b h; cases h), rfl, rfl, Stored.start len hc ha⟩

private theorem Stored.emit {data : List Word} (old : Stored H Q room count acc (len :: data))
    (w : Word) (full : Prop) [Decidable full] {next : Dg}
    (query : full ∧ count.toNat < room.toNat →
      next = H acc ⟨w, 0#64, 0#64, 0#64⟩ ∧ Q acc ⟨w, 0#64, 0#64, 0#64⟩) :
    Stored H Q room (if full ∧ count.toNat < room.toNat then count + 1#64 else count)
      (if full ∧ count.toNat < room.toNat then next else acc)
      (len :: (if full then data ++ [w] else data)) := by
  by_cases f : full
  · simp only [f, true_and, ite_true]
    rw [← List.cons_append]
    apply old.push
    by_cases lt : count.toNat < room.toNat
    · simp only [ite_eq_left lt]
      exact query ⟨f, lt⟩
    · simp only [ite_eq_right lt]
  · simpa only [f, false_and, ite_false] using old

/-- A byte emitted by region 28. The scanner only submits a block on
filling a word while below the quota. No condition is imposed on the
disabled hash output. -/
theorem Packing.emit (p : Packing H Q len room pos cur count acc s) (b : Word)
    (byte : b.toNat < 256) (space : pos.toNat + 1 < 2^64) {next : Dg}
    (query : pos.toNat % 8 = 7 ∧ count.toNat < room.toNat →
      let w := cur ^^^ (b <<< (8 * (pos.toNat % 8)))
      next = H acc ⟨w, 0#64, 0#64, 0#64⟩ ∧ Q acc ⟨w, 0#64, 0#64, 0#64⟩) :
    let full := pos.toNat % 8 = 7
    let push := full ∧ count.toNat < room.toNat
    let w := cur ^^^ (b <<< (8 * (pos.toNat % 8)))
    Packing H Q len room (pos + 1#64) (if full then 0#64 else w)
      (if push then count + 1#64 else count) (if push then next else acc) (s ++ [b.toNat]) := by
  obtain ⟨words, word⟩ := pack_emit s p.range b
  dsimp only
  rw [p.current, p.cursor] at query ⊢
  refine ⟨?_, ?_, word.symm, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact p.range x h
    · rw [List.mem_singleton.mp h]
      exact byte
  · rw [BitVec.toNat_add, List.length_append]
    change (pos.toNat + 1) % 2^64 = s.length + 1
    rw [Nat.mod_eq_of_lt space, p.cursor]
  · rw [words]
    exact p.stored.emit _ _ query

/-- Both ways of finishing the capture, with or without a partial word. -/
theorem Packing.finish (p : Packing H Q len room pos cur count acc s) {want : Dg}
    (checked : pos = len)
    (flush : if pos.toNat % 8 ≠ 0 ∧ count.toNat < room.toNat then
      want = H acc ⟨cur, 0#64, 0#64, 0#64⟩ ∧ Q acc ⟨cur, 0#64, 0#64, 0#64⟩ else want = acc) :
    s.length = len.toNat ∧ ByteRange s ∧ want = chain H (blocks room (len :: allWords s)) ∧
      ChainIn H Q Dg.zero (blocks room (len :: allWords s)) := by
  rw [p.cursor, p.current] at flush
  exact ⟨p.cursor.symm.trans (congrArg BitVec.toNat checked), p.range, p.stored.finish flush⟩

#assert_std_axioms Packing.start Packing.emit Packing.finish
#print axioms Packing.emit

#assert_std_axioms shlByte_bwp pack_emit Stored.start Stored.push Stored.finish
#print axioms pack_emit
#print axioms Stored.finish

end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
