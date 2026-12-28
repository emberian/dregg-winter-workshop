-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Keccak.Keccak256Slab

/-!
# 50-byte `TurboSHAKE256` digests of messages of any length, as rows

`SlabKeccak.turboShake256Block50` is one block. Here a message is a constant prefix, words, and a constant suffix, and takes
as many rate blocks (136 bytes) as it needs, domain byte `0x1F`: the digests of `dsig_field::keccak::digest50_framed`.

* `turbo50 msg`: the digest as seven words, the last of 16 bits;
* `turbo50W pfx msg sfx`: 325 words a block and one for the tail, every word defined by one row from earlier ones;
  `turbo50W_sound`: its output is the digest of `pfx ++ LE bytes of msg ++ sfx`.
-/

namespace PanZk.Keccak.TurboShake50Slab
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabKeccak Dsig.Compiler.SlabDsl
open PanZk.Keccak.Keccak256Slab (padAt absorbLimbs)
set_option autoImplicit false

/-! ## The digest -/

def lastByte (len : Nat) : Nat := 136 * (len / 136) + 135

/-- The padded message, zero past its last block. -/
def pad (msg : List UInt8) : Nat → UInt8 := padAt msg 0x1F (lastByte msg.length)

/-- The state after the first `k` blocks. -/
def state (P : Nat → UInt8) : Nat → Nat → BitVec 64
  | 0 => fun _ => 0#64
  | k + 1 => keccakP12 (absorbLimbs (state P k) P k)

def blocks (len : Nat) : Nat := len / 136 + 1

def turbo50 (msg : List UInt8) : List (BitVec 64) :=
  let s := state (pad msg) (blocks msg.length)
  [s 0, s 1, s 2, s 3, s 4, s 5, s 6 &&& 0xFFFF#64]

@[simp] theorem turbo50_length (msg : List UInt8) : (turbo50 msg).length = 7 := rfl

/-! ## Execution

The specification composes functions from lanes to words. Direct
evaluation of one final lane can traverse each earlier round many
times. Retain all 25 results after each round and use an array for the
message. The fallback preserves the function even outside the state.
The compiler substitution is proved for all messages. -/

private structure Snapshot where
  words : Vector (BitVec 64) 25
  outside : Nat → BitVec 64

private def save (f : Nat → BitVec 64) : Snapshot :=
  ⟨Vector.ofFn (fun i => f i.val), f⟩

private def Snapshot.get (s : Snapshot) (i : Nat) :=
  if h : i < 25 then s.words[i] else s.outside i

private theorem get_save (f : Nat → BitVec 64) : (save f).get = f := by
  funext i
  by_cases h : i < 25 <;> simp [save, Snapshot.get, h]

private def evalRounds (s : Snapshot) (is : List Nat) :=
  is.foldl (fun t i => save (keccakRoundBV (rc12 i) t.get)) s

private theorem evalRounds_eq (s : Snapshot) (is : List Nat) :
    (evalRounds s is).get = is.foldl (fun t i => keccakRoundBV (rc12 i) t) s.get := by
  unfold evalRounds
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => simp only [List.foldl_cons, ih, get_save]

private def evalState (P : Nat → UInt8) : Nat → Snapshot
  | 0 => save fun _ => 0#64
  | k + 1 => evalRounds (save (absorbLimbs (evalState P k).get P k)) (List.range 12)

private theorem evalState_eq (P : Nat → UInt8) (n : Nat) : (evalState P n).get = state P n := by
  induction n with
  | zero => rw [evalState, get_save, state]
  | succ n ih => rw [evalState, evalRounds_eq, get_save, ih, state]; rfl

private theorem indexed : ∀ (xs : List UInt8) (i : Nat), xs[i]?.getD 0 = byteAt xs i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i+1 => indexed xs i

private def evalPad (msg : List UInt8) : Nat → UInt8 :=
  let a := msg.toArray
  let n := a.size
  let last := lastByte n
  fun i => a[i]?.getD 0 ^^^ (if i = n then 0x1F else 0) ^^^ (if i = last then 0x80 else 0)

private theorem evalPad_eq (msg : List UInt8) : evalPad msg = pad msg := by
  funext i
  simp [evalPad, indexed, pad, padAt]

private def evalDigest (msg : List UInt8) : List (BitVec 64) :=
  let s := (evalState (evalPad msg) (blocks msg.length)).get
  [s 0, s 1, s 2, s 3, s 4, s 5, s 6 &&& 0xFFFF#64]

@[csimp] theorem turbo50_eval : turbo50 = evalDigest := by
  funext msg
  simp only [turbo50, evalDigest, evalPad_eq, evalState_eq]

-- Same empty and three-block vectors as Dsig.Compiler.FutamuraSlabEmit.
private def limbs50 (d : BitVec 400) :=
  (List.range 7).map fun i => BitVec.ofNat 64 (d.toNat >>> (64*i))

#guard evalDigest [] == limbs50
  0xba2f007fdd06df326beb60ea912ee1c0ed11dbe7f8189af53510c663662cdc9576c513ae05f967ec02781c87eaaf9d327a36#400
#guard evalDigest ((List.range 289).map fun i => UInt8.ofNat (i % 251)) == limbs50
  0x2cfe166311805860784bebe6b7e8837b5ee3cacf0593cdd4b9be75dfc631de2f881057c9fd727384c0240478908edb10b866#400

#assert_std_axioms turbo50_eval

/-! ## The padded message as linear forms -/

theorem byteAt_zeros (n p : Nat) : byteAt ((List.replicate n 0#64).flatMap le8) p = 0 := by
  apply UInt8.toNat_inj.1
  apply Nat.eq_of_testBit_eq; intro u
  by_cases hu : u < 8
  · rw [bytes_bit _ _ _ hu, wordsBit_zeros]; simp
  · have h := (byteAt ((List.replicate n 0#64).flatMap le8) p).toNat_lt
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (show 8 ≤ u by omega)))]; simp

/-- The bits of the words, from bit `8 * pfx.length` on, are what a message has beside its constants. -/
theorem blockBit_words (pfx sfx : List UInt8) (vs : List (BitVec 64)) (d : UInt8) (last n : Nat) :
    blockBit (padAt (pfx ++ (vs.flatMap le8 ++ sfx)) d last) n =
      (blockBit (padAt (pfx ++ ((List.replicate vs.length 0#64).flatMap le8 ++ sfx)) d last) n ^^
        (decide (8 * pfx.length ≤ n) && wordsBit vs (n - 8 * pfx.length))) := by
  have hz : ((List.replicate vs.length 0#64).flatMap le8).length = (vs.flatMap le8).length := by
    rw [flatMap_le8_length, flatMap_le8_length, List.length_replicate]
  have hlen : (pfx ++ (vs.flatMap le8 ++ sfx)).length = (pfx ++ ((List.replicate vs.length 0#64).flatMap le8 ++ sfx)).length := by
    simp only [List.length_append, hz]
  have hu : n % 8 < 8 := Nat.mod_lt _ (by decide)
  unfold blockBit padAt
  rw [hlen]
  simp only [UInt8.toNat_xor, Nat.testBit_xor, byteAt_append, hz]
  by_cases hp : n / 8 < pfx.length
  · simp [hp, show ¬ 8 * pfx.length ≤ n by omega]
  · have h1 : 8 * pfx.length ≤ n := by omega
    rw [ite_eq_right hp, ite_eq_right hp, decide_eq_true h1, Bool.true_and]
    have wb := bytes_bit vs (n / 8 - pfx.length) (n % 8) hu
    rw [show 8 * (n / 8 - pfx.length) + n % 8 = n - 8 * pfx.length by omega] at wb
    by_cases hm : n / 8 - pfx.length < (vs.flatMap le8).length
    · rw [ite_eq_left hm, ite_eq_left hm, byteAt_zeros, wb]
      simp only [UInt8.toNat_zero, Nat.zero_testBit, Bool.false_xor]
      rw [Bool.xor_assoc, Bool.xor_comm]
    · rw [ite_eq_right hm, ite_eq_right hm, ← wb]
      have : byteAt (vs.flatMap le8) (n / 8 - pfx.length) = 0 := by
        have := byteAt_append (vs.flatMap le8) [] (n / 8 - pfx.length)
        rw [List.append_nil, ite_eq_right hm] at this; rw [this]; rfl
      rw [this]; simp

/-- Limb `g` of the padded `pfx ++ LE bytes of the words ++ sfx`. -/
def limbLin (pfx sfx : List UInt8) (ms : List Nat) (last g : Nat) : SlabLin :=
  ⟨limbOfBytes (padAt (pfx ++ ((List.replicate ms.length 0#64).flatMap le8 ++ sfx)) 0x1F last) g, absorbTerms g pfx.length ms⟩

theorem limbLin_eval (w : Nat → BitVec 64) (pfx sfx : List UInt8) (ms : List Nat) (last g : Nat) :
    (limbLin pfx sfx ms last g).eval w = limbOfBytes (padAt (pfx ++ ((ms.map w).flatMap le8 ++ sfx)) 0x1F last) g := by
  rw [eval_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  show (limbOfBytes _ g ^^^ termsXor w (absorbTerms g pfx.length ms)).getLsbD i = _
  rw [BitVec.getLsbD_xor, absorbTerms_bit w g i hi, limbOfBytes_bit _ _ _ hi, limbOfBytes_bit _ _ _ hi,
    blockBit_words pfx sfx (ms.map w), List.length_map]

/-! ## The rows -/

/-- Limb `j` of the state before a block's permutation: `prev` is where the block before ended. -/
def startLin (pfx sfx : List UInt8) (ms : List Nat) (last k : Nat) (prev : Option Nat) (j : Nat) : SlabLin :=
  let p := match prev with | none => SlabLin.zero | some b => SlabLin.word (b + 300 + j)
  if j < 17 then p.xor (limbLin pfx sfx ms last (17 * k + j)) else p

/-- One block in the words `base ..< base + 325`. -/
def blockRows (pfx sfx : List UInt8) (ms : List Nat) (last k : Nat) (prev : Option Nat) (base : Nat) : List SlabAndRow :=
  (List.range 25).map (fun j => SlabAndRow.eqLin (SlabLin.word (base + j)) (startLin pfx sfx ms last k prev j)) ++ emitTurboShake12OneBlock base

/-- Blocks `k ..< k + n`, one after the other from `base` on. -/
def allRows (pfx sfx : List UInt8) (ms : List Nat) (last : Nat) : Nat → Nat → Option Nat → Nat → List SlabAndRow
  | 0, _, _, _ => []
  | n + 1, k, prev, base => blockRows pfx sfx ms last k prev base ++ allRows pfx sfx ms last n (k + 1) (some base) (base + 325)

def prevAt (w : Nat → BitVec 64) (prev : Option Nat) (j : Nat) : BitVec 64 :=
  match prev with | none => 0#64 | some b => w (b + 300 + j)

theorem block_sound (w : Nat → BitVec 64) (pfx sfx : List UInt8) (ms : List Nat) (last k : Nat) (prev : Option Nat) (base : Nat)
    (hp : ∀ j, j < 25 → prevAt w prev j = state (padAt (pfx ++ ((ms.map w).flatMap le8 ++ sfx)) 0x1F last) k j)
    (h : ∀ r ∈ blockRows pfx sfx ms last k prev base, r.Sat w) :
    ∀ j, j < 25 → w (base + 300 + j) = state (padAt (pfx ++ ((ms.map w).flatMap le8 ++ sfx)) 0x1F last) (k + 1) j := by
  unfold blockRows at h
  rw [forall_mem_append', forall_mem_map_range] at h
  obtain ⟨h0, h1⟩ := h
  have hin : ∀ j, j < 25 → w (base + j) = absorbLimbs (state (padAt (pfx ++ ((ms.map w).flatMap le8 ++ sfx)) 0x1F last) k)
      (padAt (pfx ++ ((ms.map w).flatMap le8 ++ sfx)) 0x1F last) k j := by
    intro j hj
    have e := (eqLin_sat_iff w _ _).1 (h0 j hj)
    have ep : (match prev with | none => SlabLin.zero | some b => SlabLin.word (b + 300 + j)).eval w = prevAt w prev j := by
      cases prev with
      | none => rfl
      | some b => exact eval_word w _
    rw [eval_word] at e
    unfold startLin at e
    unfold absorbLimbs
    by_cases q : j < 17
    · simp only [ite_eq_left q] at e ⊢
      rw [eval_xor, ep, limbLin_eval, hp j hj] at e; exact e
    · simp only [ite_eq_right q] at e ⊢
      rw [ep, hp j hj] at e; exact e
  intro j hj
  have hr := rounds_of_rel base w ((turboShake12OneBlock_sat_iff base w).1 h1) 12 (Nat.le_refl _) j hj
  rw [show base + 25 * 12 + j = base + 300 + j by omega] at hr
  rw [hr]
  exact keccakRounds_congr hin 12 j hj

theorem all_sound (w : Nat → BitVec 64) (pfx sfx : List UInt8) (ms : List Nat) (last : Nat) : ∀ (n k : Nat) (prev : Option Nat) (base : Nat),
    (∀ j, j < 25 → prevAt w prev j = state (padAt (pfx ++ ((ms.map w).flatMap le8 ++ sfx)) 0x1F last) k j) →
    (∀ r ∈ allRows pfx sfx ms last (n + 1) k prev base, r.Sat w) →
    ∀ j, j < 25 → w (base + 325 * n + 300 + j) = state (padAt (pfx ++ ((ms.map w).flatMap le8 ++ sfx)) 0x1F last) (k + n + 1) j
  | 0, k, prev, base, hp, h => by
    unfold allRows at h
    exact fun j hj => block_sound w pfx sfx ms last k prev base hp (fun r hr => h r (List.mem_append_left _ hr)) j hj
  | n + 1, k, prev, base, hp, h => by
    rw [allRows, forall_mem_append'] at h
    have h1 := block_sound w pfx sfx ms last k prev base hp h.1
    have ih := all_sound w pfx sfx ms last n (k + 1) (some base) (base + 325) h1 h.2
    intro j hj
    rw [show base + 325 * (n + 1) + 300 + j = base + 325 + 325 * n + 300 + j by omega, ih j hj]
    rw [show k + 1 + n + 1 = k + (n + 1) + 1 by omega]

/-! ## The gadget -/

/-- The digest of `pfx ++ LE bytes of msg ++ sfx`. -/
def turbo50W {m : Nat} (pfx : List UInt8) (msg : WVec m) (sfx : List UInt8) : SlabM (WVec 7) :=
  let len := pfx.length + (8 * m + sfx.length)
  let n := len / 136
  ⟨fun s =>
    let base := s.nextWord
    let final := base + 325 * n + 300
    let tail := base + 325 * (n + 1)
    let out : WVec 7 := ⟨[⟨final⟩, ⟨final + 1⟩, ⟨final + 2⟩, ⟨final + 3⟩, ⟨final + 4⟩, ⟨final + 5⟩, ⟨tail⟩], rfl⟩
    let rows := allRows pfx sfx msg.indices (lastByte len) (n + 1) 0 none base ++
      [⟨SlabLin.word (final + 6), SlabLin.const 0xFFFF#64, SlabLin.word tail⟩]
    (out, { s with nextWord := tail + 1, rowsRev := rows.reverse ++ s.rowsRev }),
   fun s => ⟨by show s.nextWord ≤ _; simp only; omega, fun _ h => List.mem_append_right _ h, ⟨[], by simp⟩, fun _ h => h⟩⟩

@[simp] theorem turbo50W_pub {m : Nat} (pfx : List UInt8) (msg : WVec m) (sfx : List UInt8) (s : SlabSt) :
    ((turbo50W pfx msg sfx).run s).2.pubIoRev = s.pubIoRev := rfl

theorem turbo50W_sound (w : Nat → BitVec 64) {m : Nat} (pfx : List UInt8) (msg : WVec m) (sfx : List UInt8) :
    SlabSound w (turbo50W pfx msg sfx) (fun o => o.vals w = turbo50 (pfx ++ ((msg.vals w).flatMap le8 ++ sfx))) := ⟨by
  intro s hsat
  have hlen : (pfx ++ ((msg.vals w).flatMap le8 ++ sfx)).length = pfx.length + (8 * m + sfx.length) := by
    rw [List.length_append, List.length_append, flatMap_le8_length, msg.vals_length]
  have rows : ∀ r ∈ allRows pfx sfx msg.indices (lastByte (pfx.length + (8 * m + sfx.length))) ((pfx.length + (8 * m + sfx.length)) / 136 + 1) 0 none
      s.nextWord ++ [⟨SlabLin.word (s.nextWord + 325 * ((pfx.length + (8 * m + sfx.length)) / 136) + 300 + 6), SlabLin.const 0xFFFF#64,
        SlabLin.word (s.nextWord + 325 * ((pfx.length + (8 * m + sfx.length)) / 136 + 1))⟩], r.Sat w :=
    fun r hr => hsat.1 r (List.mem_append_left _ (List.mem_reverse.mpr hr))
  rw [forall_mem_append', forall_mem_singleton'] at rows
  obtain ⟨h1, h2⟩ := rows
  have a := all_sound w pfx sfx msg.indices _ _ 0 none s.nextWord (fun j _ => rfl) h1
  rw [WVec.map_indices] at a
  have t := (PanZk.Keccak.Keccak256Slab.andRow_sat_iff w _ _ _).1 h2
  rw [eval_word, eval_word, eval_const, a 6 (by decide)] at t
  have hs : ∀ j, state (pad (pfx ++ ((msg.vals w).flatMap le8 ++ sfx))) (blocks (pfx ++ ((msg.vals w).flatMap le8 ++ sfx)).length) j =
      state (padAt (pfx ++ ((msg.vals w).flatMap le8 ++ sfx)) 0x1F (lastByte (pfx.length + (8 * m + sfx.length))))
        (0 + (pfx.length + (8 * m + sfx.length)) / 136 + 1) j := by
    intro j; unfold pad blocks; rw [hlen, Nat.zero_add]
  show [w _, w _, w _, w _, w _, w _, w _] = turbo50 _
  unfold turbo50
  simp only [hs]
  rw [t, ← a 0 (by decide), ← a 1 (by decide), ← a 2 (by decide), ← a 3 (by decide), ← a 4 (by decide), ← a 5 (by decide)]⟩

#assert_std_axioms turbo50W_sound

end PanZk.Keccak.TurboShake50Slab
