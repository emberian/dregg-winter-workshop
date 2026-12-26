-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CycleWork
import Dsig.Compiler.SkewMosaic

/-! # Sharing one bank of one-block ports between alternative endpoint regions

The regional columns remain in the witness. Only the selected region's
messages enter the bank. Each slot has a single Sheetpan hash port. Its
digest must be masked back into **every** region that uses this slot, so
disabled results stay zero even if the hash of the zero message is nonzero.
-/
namespace PanZk.Zkvm.CycleHashBank

open PanZk.Zkvm.WordCompile
open Dsig.Compiler.SkewMosaic (Word)

set_option autoImplicit false

/-- Word 0 is the enable mask. Words 1–12 are the region's request and
reply. Words 13–24 are the bank's request and reply. -/
def route : WordCircuit where
  numWords := 25
  inputWords := 21
  outputOffset := 21
  outputWords := 4
  andRows := ((List.range 8).map fun i =>
    ⟨WordLin.word 0, (WordLin.word (1+i)).xor (WordLin.word (13+i)), WordLin.zero⟩) ++
    ((List.range 4).map fun i => ⟨WordLin.word 0, WordLin.word (21+i), WordLin.word (9+i)⟩)
  mulRows := []

theorem route_decode :
    decodeWordCircuitWprg (encodeWordCircuitWprg route) = .ok route := by
  apply decodeWordCircuitWprg_encode
  unfold WordCircuit.FitsU32
  decide +kernel

theorem route_iff (w : Nat → Word) :
    route.Sat w ↔ (∀ i < 8, w 0 &&& (w (1+i) ^^^ w (13+i)) = 0#64) ∧
      (∀ i < 4, w 0 &&& w (21+i) = w (9+i)) := by
  simp only [WordCircuit.Sat, route, List.forall_mem_append, List.forall_mem_map]
  simp [WordAndRow.sat_iff, WordLin.eval_xor]

abbrev Message := Fin 8 → Word
abbrev Reply := Fin 4 → Word

structure Request where
  msg : Message
  reply : Reply

def view (en : Word) (r b : Request) (i : Nat) : Word :=
  if i = 0 then en else if h : i < 9 then r.msg ⟨i-1, by omega⟩
  else if h : i < 13 then r.reply ⟨i-9, by omega⟩
  else if h : i < 21 then b.msg ⟨i-13, by omega⟩
  else if h : i < 25 then b.reply ⟨i-21, by omega⟩
  else 0

def onMask := BitVec.allOnes 64

theorem route_on (r b : Request) :
    route.Sat (view onMask r b) ↔ r.msg = b.msg ∧ r.reply = b.reply := by
  rw [route_iff]
  have h1 (i : Nat) (hi : i < 8) :
      view onMask r b (1+i) = r.msg ⟨i, hi⟩ ∧ view onMask r b (13+i) = b.msg ⟨i, hi⟩ := by
    simp [view, show ¬ 13+i < 9 by omega, show ¬ 13+i < 13 by omega, show 1+i < 9 by omega, show 13+i < 21 by omega, Nat.add_sub_cancel_left]
  have h2 (i : Nat) (hi : i < 4) :
      view onMask r b (9+i) = r.reply ⟨i, hi⟩ ∧ view onMask r b (21+i) = b.reply ⟨i, hi⟩ := by
    simp [view, show ¬ 9+i < 9 by omega, show ¬ 21+i < 9 by omega, show ¬ 21+i < 13 by omega,
      show ¬ 21+i < 21 by omega, show 9+i < 13 by omega, show 21+i < 25 by omega, Nat.add_sub_cancel_left]
  have hz : view onMask r b 0 = BitVec.allOnes 64 := rfl
  simp only [hz, BitVec.allOnes_and, bitvec_xor_eq_zero_iff]
  constructor
  · rintro ⟨hm, ho⟩
    exact ⟨funext fun i => (h1 i i.isLt).1.symm.trans ((hm i i.isLt).trans (h1 i i.isLt).2),
      funext fun i => (h2 i i.isLt).1.symm.trans ((ho i i.isLt).symm.trans (h2 i i.isLt).2)⟩
  · rintro ⟨hm, ho⟩
    exact ⟨fun i h => by rw [(h1 i h).1, (h1 i h).2, hm],
      fun i h => by rw [(h2 i h).1, (h2 i h).2, ho]⟩

theorem route_off (r b : Request) :
    route.Sat (view 0 r b) ↔ r.reply = fun _ => 0 := by
  rw [route_iff]
  have hz : view 0 r b 0 = 0#64 := rfl
  have eq (i : Nat) (hi : i < 4) : view 0 r b (9+i) = r.reply ⟨i, hi⟩ := by
    simp [view, show ¬ 9+i < 9 by omega, show 9+i < 13 by omega, Nat.add_sub_cancel_left]
  simp only [hz, BitVec.zero_and, implies_true, true_and]
  exact ⟨fun h => funext fun i => (eq i i.isLt).symm.trans (h i i.isLt).symm,
    fun h i hi => by rw [eq i hi, h]; rfl⟩

#assert_std_axioms route_decode route_iff route_on route_off

/-- A selector fixed by the one-bit rotation has the same bit everywhere. -/
theorem mask_of_rotate (x : Word) (rot : x = x.rotateRight 1) : x = 0 ∨ x = onMask := by
  have same (i : Nat) (hi : i < 64) : x.getLsbD i = x.getLsbD 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have eq := congrArg (fun t : Word => t.getLsbD i) rot
      rw [BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt (by decide : 1 < 64)] at eq
      have e : x.getLsbD i = x.getLsbD (i+1) := by
        simpa [show i < 64 - 1 by omega, Nat.add_comm] using eq
      exact e.symm.trans (ih (by omega))
  cases bit : x.getLsbD 0
  · left
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [same i hi, bit]; simp
  · right
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [same i hi, bit, onMask, BitVec.getLsbD_allOnes, hi, decide_true]

/-- The contents of the region wires, shared between the two layouts. -/
structure Lane where
  arms : Nat
  en : Nat → Word
  count : Nat → Nat
  req : Nat → Nat → Request

/-- The three selector tests made by EndpointIvc.compile. -/
structure Selectors (x : Lane) : Prop where
  rotate : ∀ i < x.arms, x.en i = (x.en i).rotateRight 1
  disjoint : ∀ i j, i < j → j < x.arms → x.en i &&& x.en j = 0
  parity : (List.range x.arms).foldl (fun a i => a ^^^ x.en i) onMask = 0

theorem selected {x : Lane} (h : Selectors x) :
    ∃ a < x.arms, x.en a = onMask ∧ ∀ i < x.arms, i ≠ a → x.en i = 0 := by
  have someOn : ∃ a < x.arms, x.en a = onMask := by
    apply Classical.byContradiction
    intro hn
    have off (i : Nat) (hi : i < x.arms) : x.en i = 0 :=
      (mask_of_rotate _ (h.rotate i hi)).resolve_right fun eq => hn ⟨i, hi, eq⟩
    have allOff (n : Nat) (le : n ≤ x.arms) :
        (List.range n).foldl (fun a i => a ^^^ x.en i) onMask = onMask := by
      induction n with
      | zero => rfl
      | succ n ih =>
        simp [List.range_succ, List.foldl_append, ih (by omega), off n le]
    exact (by decide : onMask ≠ 0) ((allOff _ (Nat.le_refl _)).symm.trans h.parity)
  obtain ⟨a, ha, eq⟩ := someOn
  refine ⟨a, ha, eq, fun i hi ne => ?_⟩
  by_cases ilt : i < a
  · simpa only [eq, onMask, BitVec.allOnes_and, BitVec.and_allOnes] using h.disjoint i a ilt ha
  · simpa only [eq, onMask, BitVec.allOnes_and, BitVec.and_allOnes] using h.disjoint a i (by omega) hi

/-- In the old program every request has a private raw digest, including
those of disabled regions. -/
def Padded (hash : Message → Reply) (x : Lane) (raw : Nat → Nat → Reply) : Prop :=
  ∀ i < x.arms, ∀ j < x.count i,
    raw i j = hash (x.req i j).msg ∧
    (x.req i j).reply = fun k => x.en i &&& raw i j k

/-- Every slot is a real port. Only an enabled arm can force its message.
The key may have spare slots when the chosen region is shorter. -/
def Packed (hash : Message → Reply) (width : Nat) (x : Lane) (bank : Nat → Request) : Prop :=
  (∀ j < width, (bank j).reply = hash (bank j).msg) ∧
  ∀ i < x.arms, ∀ j < x.count i, route.Sat (view (x.en i) (x.req i j) (bank j))

def fill (hash : Message → Reply) (x : Lane) (a : Nat) (j : Nat) : Request :=
  if j < x.count a then x.req a j else ⟨fun _ => 0, hash (fun _ => 0)⟩

/-- **Sharing the ports is sound without the exclusion of the arms.** When
every enable is fixed by the one-bit rotation, each request of each arm
has the digest of its own message, masked by its enable: the disjointness
and parity tests are not used. Recomputing the raw digests serves only to
reconstruct a witness in the old layout. -/
theorem unpack_of_masks (hash : Message → Reply) {width : Nat} {x : Lane}
    (rotate : ∀ i < x.arms, x.en i = (x.en i).rotateRight 1)
    (fits : ∀ i < x.arms, x.count i ≤ width) {bank : Nat → Request} (ok : Packed hash width x bank) :
    Padded hash x (fun i j => hash (x.req i j).msg) := by
  intro i hi j hj
  refine ⟨rfl, ?_⟩
  have row := ok.2 i hi j hj
  rcases mask_of_rotate _ (rotate i hi) with off | on
  · rw [off, route_off] at row
    simp [row, off]
  · rw [on, route_on] at row
    simp only [on, onMask, BitVec.allOnes_and, row.1, row.2, ok.1 j (Nat.lt_of_lt_of_le hj (fits i hi))]

/-- Project to the same region wires. -/
theorem unpack (hash : Message → Reply) {width : Nat} {x : Lane} (h : Selectors x)
    (fits : ∀ i < x.arms, x.count i ≤ width) {bank : Nat → Request} (ok : Packed hash width x bank) :
    Padded hash x (fun i j => hash (x.req i j).msg) :=
  unpack_of_masks hash h.rotate fits ok

/-- Two enabled arms that use one slot carry the same request there, so
neither reads the digest of the other's message. The selector tests exclude
two enabled arms; the routing rows already force this without them. -/
theorem enabled_agree {hash : Message → Reply} {width : Nat} {x : Lane} {bank : Nat → Request}
    (ok : Packed hash width x bank) {a b j : Nat} (ha : a < x.arms) (hb : b < x.arms)
    (ja : j < x.count a) (jb : j < x.count b) (ona : x.en a = onMask) (onb : x.en b = onMask) :
    (x.req a j).msg = (x.req b j).msg ∧ (x.req a j).reply = (x.req b j).reply := by
  have ra := ok.2 a ha j ja
  have rb := ok.2 b hb j jb
  rw [ona, route_on] at ra
  rw [onb, route_on] at rb
  exact ⟨ra.1.trans rb.1.symm, ra.2.trans rb.2.symm⟩

/-- A witness lifts by copying the active arm's messages and replies.
The zero input in the unused suffix has its actual digest. -/
theorem pack (hash : Message → Reply) {width a : Nat} {x : Lane} (ha : a < x.arms)
    (on : x.en a = onMask) (off : ∀ i < x.arms, i ≠ a → x.en i = 0)
    {raw : Nat → Nat → Reply} (ok : Padded hash x raw) :
    Packed hash width x (fill hash x a) := by
  constructor
  · intro j _
    by_cases hj : j < x.count a
    · obtain ⟨hr, hd⟩ := ok a ha j hj
      simp only [fill, hj, ite_true, hd, on, onMask, BitVec.allOnes_and, hr]
    · simp [fill, hj]
  · intro i hi j hj
    by_cases eq : i = a
    · subst i
      simp [fill, hj, on, route_on]
    · have hd := (ok i hi j hj).2
      rw [off i hi eq, route_off]
      simp [hd, off i hi eq]

/-- The same statement and arbitrary surrounding constraints on the
regional wires work in both directions. -/
theorem bank_iff (hash : Message → Reply) (width : Nat) (x : Lane) (h : Selectors x)
    (fits : ∀ i < x.arms, x.count i ≤ width) :
    (∃ bank, Packed hash width x bank) ↔ ∃ raw, Padded hash x raw := by
  obtain ⟨a, ha, on, off⟩ := selected h
  exact ⟨fun ⟨_, ok⟩ => ⟨_, unpack hash h fits ok⟩,
    fun ⟨_, ok⟩ => ⟨_, pack hash ha on off ok⟩⟩

/-- The ordered coprocessor calls observed by SkewMosaic for this arm. -/
def calls (tag n : Nat) (r : Nat → Request) : List Dsig.Compiler.SkewMosaic.CallRecord :=
  (List.range n).map fun j => ⟨tag, List.ofFn (r j).msg, List.ofFn (r j).reply⟩

theorem active_calls (tag : Nat) {hash : Message → Reply} {x : Lane} {width a : Nat}
    {bank : Nat → Request} (ok : Packed hash width x bank) (ha : a < x.arms)
    (on : x.en a = onMask) :
    calls tag (x.count a) bank = calls tag (x.count a) (x.req a) := by
  apply List.map_congr_left
  intro j hj
  have row := ok.2 a ha j (List.mem_range.mp hj)
  rw [on, route_on] at row
  simp only [row.1, row.2]

/-- The four words squeezed by the registered one-block port. -/
def turbo (m : Message) : Reply :=
  fun i => (CycleWork.portHash CycleWork.keccakP12 (List.ofFn m)).getD i.val 0

theorem payment_iff (x : Lane) (h : Selectors x) (lengths : ∀ i < x.arms, x.count i = 3) :
    (∃ bank, Packed turbo 3 x bank) ↔ ∃ raw, Padded turbo x raw :=
  bank_iff turbo 3 x h fun i hi => Nat.le_of_eq (lengths i hi)

#assert_std_axioms mask_of_rotate selected unpack_of_masks unpack enabled_agree pack bank_iff active_calls payment_iff

end PanZk.Zkvm.CycleHashBank
