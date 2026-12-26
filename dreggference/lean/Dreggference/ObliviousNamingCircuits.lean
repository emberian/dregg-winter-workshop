-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.ObliviousNaming
import Dsig.Compiler.SlabRunArray
import PanZk.Bushel.AnonymousGuardianRecovery
import PanZk.Keccak.Keccak256Slab
import PanZk.Keccak.TurboShake50Slab
import PanZk.Pool.Pool5ConsolidateSlabEmit

/-!
# Guardian releases and pre-onboarding policy openings

The two statements use TurboSHAKE256, domain 0x1f. A Digest50
occupies seven public words but contributes exactly **50 bytes** to a hash. The short
word absorber below also places the little-endian u32 guardian index without padding.

The direct four-word seed opening under PQTR/SCHED/LEAF/v1 and the 16-position
pqtr/v2/slot-leaf authentication path use separate circuits and verification keys.
The claim opens a salted policy and binds a public fact digest to that same opening,
nullifier, recipient key and pin. The verifier authenticates that digest under a pinned
notary key and derives the tag digest from the ledger lock.
-/

namespace Dreggference.ObliviousNaming

open Dsig
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabKeccak
open Dsig.Compiler.SlabDsl

set_option autoImplicit false

namespace NamingHash

abbrev Word := BitVec 64
abbrev Words := List Word
abbrev Trace := Nat → Word

/-- One wire and the number of low bytes it contributes. The remaining bits must be zero. -/
abbrev Part := WWord × Fin 9

def full (xs : List WWord) : List Part := xs.map fun x => (x, 8)

def digest (v : WVec 7) : List Part :=
  full (v.words.take 6) ++ [(v.words.getD 6 ⟨0⟩, 2)]

abbrev digestBytes := PanZk.Bushel.AnonymousGuardianRecovery.digestBytes

def bytes (w : Trace) (xs : List Part) : List UInt8 :=
  xs.flatMap fun x => (le8 (x.1.val w)).take x.2.val

theorem bytes_append (w : Trace) (xs ys : List Part) :
    bytes w (xs ++ ys) = bytes w xs ++ bytes w ys := List.flatMap_append

theorem bytes_full (w : Trace) (xs : List WWord) :
    bytes w (full xs) = (xs.map (fun x => x.val w)).flatMap le8 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (le8 (x.val w)).take 8 ++ bytes w (full xs) = _
    rw [ih]
    rfl

theorem bytes_vec (w : Trace) {n : Nat} (v : WVec n) :
    bytes w (full v.words) = (v.vals w).flatMap le8 := bytes_full w v.words

theorem bytes_digest (w : Trace) (v : WVec 7) :
    bytes w (digest v) = digestBytes (v.vals w) := by
  have h6 : 6 < v.words.length := by rw [v.len_eq]; decide
  have he : (v.words.getD 6 ⟨0⟩).val w = (v.vals w).getD 6 0#64 := by
    simp [WVec.vals, List.getD, List.getElem?_eq_getElem h6]
  unfold digest digestBytes
  rw [bytes_append, bytes_full, List.map_take]
  change _ ++ ((le8 ((v.words.getD 6 ⟨0⟩).val w)).take 2 ++ []) = _
  rw [he, List.append_nil]
  rfl

def widthRows (xs : List Part) : List SlabAndRow :=
  (xs.filter fun x => x.2.val < 8).map fun x =>
    SlabAndRow.eqLin (x.1.shift (shrOp (8 * x.2.val))) SlabLin.zero

theorem widthRows_sound (w : Trace) (xs : List Part)
    (h : ∀ r ∈ widthRows xs, r.Sat w) :
    ∀ x ∈ xs, (x.1.val w).toNat < 2 ^ (8 * x.2.val) := by
  intro x hx
  by_cases ht : x.2.val < 8
  · have hr := h _ (List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, decide_eq_true ht⟩, rfl⟩)
    rw [eqLin_sat_iff, WWord.eval_shift, shrOp_eval _ (by omega), eval_zero] at hr
    apply (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos (8 * x.2.val))).mp
    simpa only [BitVec.toNat_ushiftRight, BitVec.toNat_zero, Nat.shiftRight_eq_div_pow]
      using congrArg BitVec.toNat hr
  · rw [show x.2.val = 8 by omega]
    exact (x.1.val w).isLt

def partTerms (j : Nat) : Nat → List Part → List (Nat × SlabShiftOp)
  | _, [] => []
  | p, x :: xs => wordTerms j p x.1.idx ++ partTerms j (p + x.2.val) xs

theorem byteAt_take_lt (bs : List UInt8) (n i : Nat) (hi : i < n) :
    byteAt (bs.take n) i = byteAt bs i := by
  induction bs generalizing i n with
  | nil => simp
  | cons b bs ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases i with
      | zero => rfl
      | succ i => exact ih n i (by omega)

theorem byteAt_past (bs : List UInt8) (i : Nat) (hi : bs.length ≤ i) :
    byteAt bs i = 0 := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih =>
    cases i with
    | zero => simp at hi
    | succ i => exact ih i (by simpa using hi)

theorem partTerms_bit (w : Trace) (j i : Nat) (hi : i < 64) (xs : List Part)
    (h : ∀ x ∈ xs, (x.1.val w).toNat < 2 ^ (8 * x.2.val)) (p : Nat) :
    let n := 64 * j + i
    (termsXor w (partTerms j p xs)).getLsbD i =
      (decide (p ≤ n / 8) && (byteAt (bytes w xs) (n / 8 - p)).toNat.testBit (n % 8)) := by
  induction xs generalizing p with
  | nil => simp [partTerms, termsXor_nil, bytes, byteAt]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    let n := 64 * j + i
    have hlen : ((le8 (x.1.val w)).take x.2.val).length = x.2.val := by
      rw [List.length_take, show (le8 (x.1.val w)).length = 8 by rfl, Nat.min_eq_left (by omega)]
    have hb : bytes w (x :: xs) = (le8 (x.1.val w)).take x.2.val ++ bytes w xs := rfl
    dsimp only
    rw [partTerms, termsXor_append, BitVec.getLsbD_xor, wordTerms_bit w j p _ i hi,
      ih h.2, hb, byteAt_append, hlen]
    by_cases hp : p ≤ n / 8
    · rw [decide_eq_true hp, Bool.true_and]
      by_cases hx : n / 8 - p < x.2.val
      · have hr : 8 * p ≤ n ∧ n < 8 * p + 64 := by omega
        have ht : ¬ p + x.2.val ≤ n / 8 := by omega
        rw [decide_eq_true hr, decide_eq_false ht, Bool.false_and, Bool.xor_false,
          Bool.true_and, ite_eq_left hx, byteAt_take_lt _ _ _ hx, byteAt_le8 _ _ (by omega),
          byteOf_bit _ _ _ (by omega), show 8 * (n / 8 - p) + n % 8 = n - 8 * p by omega]
        rfl
      · have ht : p + x.2.val ≤ n / 8 := by omega
        have hz : (w x.1.idx).getLsbD (n - 8 * p) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h.1 (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [hz, Bool.and_false, Bool.false_xor, decide_eq_true ht, Bool.true_and,
          ite_eq_right hx, Nat.sub_sub]
    · have hr : ¬ (8 * p ≤ n ∧ n < 8 * p + 64) := by omega
      have ht : ¬ p + x.2.val ≤ n / 8 := by omega
      rw [decide_eq_false hp, decide_eq_false hr, decide_eq_false ht]
      rfl

/-- Constant part of the block including the domain byte at the exact message end. -/
def frameLin (domain : UInt8) (tag : List UInt8) (xs : List Part) (j : Nat) : SlabLin :=
  let len := tag.length + (xs.map fun x => x.2.val).sum
  ⟨limbOfBytes (fun p => byteAt tag p ^^^ (if p = len then domain else 0) ^^^
      (if p = 135 then 0x80 else 0)) j, partTerms j tag.length xs⟩

theorem bytes_length (w : Trace) (xs : List Part) :
    (bytes w xs).length = (xs.map fun x => x.2.val).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ((le8 (x.1.val w)).take x.2.val ++ bytes w xs).length = _
    rw [List.length_append, ih, List.length_take, show (le8 (x.1.val w)).length = 8 by rfl,
      Nat.min_eq_left (by omega)]
    rfl

theorem frameLin_eval (w : Trace) (domain : UInt8) (tag : List UInt8) (xs : List Part)
    (h : ∀ x ∈ xs, (x.1.val w).toNat < 2 ^ (8 * x.2.val)) (j : Nat) :
    (frameLin domain tag xs j).eval w = limbOfBytes (padBlockByte (tag ++ bytes w xs) domain) j := by
  rw [eval_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [frameLin, BitVec.getLsbD_xor, limbOfBytes_bit _ _ _ hi, partTerms_bit w j i hi xs h,
    blockBit, padBlockByte, List.length_append, bytes_length, UInt8.toNat_xor, Nat.testBit_xor,
    byteAt_append]
  by_cases hp : tag.length ≤ (64 * j + i) / 8
  · rw [byteAt_past tag _ hp, ite_eq_right (Nat.not_lt.mpr hp), decide_eq_true hp]
    rw [show (0 : UInt8).toNat = 0 by rfl, Nat.zero_testBit]
    exact (bool_xor3 _ _ _).symm
  · simp [hp, Nat.lt_of_not_ge hp]

/-- As in SlabKeccak.emitTurboShake12Commit, with short input words. -/
def hash50W (tag : List UInt8) (xs : List Part) : SlabM (WVec 7) :=
  ⟨fun s =>
    let b := s.nextWord
    let rows := widthRows xs ++ (List.range 25).map (fun j =>
      SlabAndRow.eqLin (SlabLin.word (b + j)) (frameLin namingDomain tag xs j)) ++
        emitTurboShake12OneBlock b ++ [tailRow b]
    (⟨(commitPubWords b).map WWord.mk, rfl⟩,
      { s with nextWord := b + 326, rowsRev := rows.reverse ++ s.rowsRev }),
   fun _ => ⟨by simp, fun _ h => List.mem_append_right _ h, ⟨[], by simp⟩, fun _ h => h⟩⟩

@[simp] theorem hash50W_pub (tag : List UInt8) (xs : List Part) (s : SlabSt) :
    ((hash50W tag xs).run s).2.pubIoRev = s.pubIoRev := rfl

theorem hash50W_sound (w : Trace) (tag : List UInt8) (xs : List Part) :
    SlabSound w (hash50W tag xs) (fun out =>
      out.vals w = turboShake256Block50 (tag ++ bytes w xs) namingDomain) := by
  constructor
  intro s hs
  let b := s.nextWord
  have hr : ∀ r ∈ widthRows xs ++ (List.range 25).map (fun j =>
      SlabAndRow.eqLin (SlabLin.word (b + j)) (frameLin namingDomain tag xs j)) ++
        emitTurboShake12OneBlock b ++ [tailRow b], r.Sat w :=
    fun r h => hs.1 r (List.mem_append_left _ (List.mem_reverse.mpr h))
  rw [forall_mem_append', forall_mem_append', forall_mem_append', forall_mem_map_range,
    List.forall_mem_singleton, tailRow_sat_iff] at hr
  obtain ⟨⟨⟨hw, h0⟩, rounds⟩, ht⟩ := hr
  have hinit : ∀ j, j < 25 →
      w (b + j) = limbOfBytes (padBlockByte (tag ++ bytes w xs) namingDomain) j := by
    intro j hj
    have ha := h0 j hj
    rwa [eqLin_sat_iff, eval_word, frameLin_eval w namingDomain tag xs (widthRows_sound w xs hw)] at ha
  have hout : ∀ m, m < 25 →
      w (b + 300 + m) = turboShakeOut (tag ++ bytes w xs) namingDomain m :=
    fun m hm => (turboShake12OneBlock_out b w rounds m hm).trans
      (keccakRounds_congr hinit 12 m hm)
  change [w (b+300+0), w (b+300+1), w (b+300+2), w (b+300+3), w (b+300+4),
    w (b+300+5), w (b+325)] = _
  rw [ht]
  change [_, _, _, _, _, _, w (b+300+6) &&& 0xFFFF#64] = _
  rw [hout 0 (by decide), hout 1 (by decide), hout 2 (by decide), hout 3 (by decide),
    hout 4 (by decide), hout 5 (by decide), hout 6 (by decide)]
  rfl

#assert_std_axioms bytes_append bytes_full bytes_vec bytes_digest widthRows_sound
  byteAt_take_lt byteAt_past partTerms_bit bytes_length frameLin_eval hash50W_pub hash50W_sound

end NamingHash
open NamingHash

/-! ## Silent pre-onboarding -/

def claimPolicyTag := "DRGPONB/POLICY/v2".toUTF8.data.toList
def claimNfTag := "DRGPONB/NF/v2".toUTF8.data.toList
def claimDestTag := "DRGPONB/DEST/v2".toUTF8.data.toList
def claimFactTag := "DRGPONB/FACT/v2".toUTF8.data.toList

open PanZk.Keccak.TurboShake50Slab (turbo50 turbo50W turbo50W_pub turbo50W_sound)

/-- The two longer preimages span the 136-byte rate boundary. -/
def deriveClaimPolicy (origin : Words) (len : Word) (handle salt : Words) : Words :=
  turbo50 (claimPolicyTag ++ (origin ++ (len :: (handle ++ salt))).flatMap le8)

/-- The same lock has one nullifier across recipient key changes. -/
def deriveClaimNullifier (tagDigest policy : Words) : Words :=
  (turboShake256Block50
    (claimNfTag ++ (tagDigest.flatMap le8 ++ digestBytes policy)) namingDomain).take 4

/-- Salt the public fact to keep low-entropy handles out of a public dictionary.
The notary authenticates this digest after checking control of the origin and handle. -/
def deriveClaimFact (origin : Words) (len : Word) (handle salt nf pin ek : Words) : Words :=
  let dest := turboShake1Block32 claimDestTag (nf ++ pin ++ ek) namingDomain
  (turbo50 (claimFactTag ++ (origin ++ (len :: (handle ++ salt ++ dest))).flatMap le8)).take 4

structure ClaimHandles where
  claimPolicyCommit : WVec 7
  tagDigest32 : WVec 4
  ekRDigest : WVec 4
  newPrincipalPin : WVec 4
  claimNullifier : WVec 4
  originHostDigest : WVec 4
  len : WWord
  canonHandleWords : WVec 8
  senderSalt : WVec 4
  notaryFactDigest : WVec 4

def preonboardClaimBody : SlabM ClaimHandles := do
  let policy ← allocPubVec 7
  let slot ← allocPubVec 4
  let ek ← allocPubVec 4
  let pin ← allocPubVec 4
  let nf ← allocPubVec 4
  let fact ← allocPubVec 4
  let origin ← allocPrivVec 4
  let len ← allocPrivWord
  let handle ← allocPrivVec 8
  let salt ← allocPrivVec 4
  checkNameSyntax64W handle len
  let message := origin.append (WVec.cons len (handle.append salt))
  let computed ← turbo50W claimPolicyTag message []
  assertEqVec policy computed
  let digestNf ← hash50W claimNfTag (full slot.words ++ digest policy)
  assertEqVec nf ⟨digestNf.words.take 4, by simp [digestNf.len_eq]⟩
  let dest ← turboShake1BlockW claimDestTag ((nf.append pin).append ek) namingDomain
  let statement ← turbo50W claimFactTag
    (origin.append (WVec.cons len ((handle.append salt).append dest))) []
  assertEqVec fact ⟨statement.words.take 4, by simp [statement.len_eq]⟩
  return ⟨policy, slot, ek, pin, nf, origin, len, handle, salt, fact⟩

def preonboardClaimCircuit : SlabCircuit := (SlabM.buildWith preonboardClaimBody).2
def preonboardClaimSlbc : ByteArray := encodeSlabCircuitSlbc preonboardClaimCircuit

def ClaimHandles.publicWords (h : ClaimHandles) (w : Trace) : Words :=
  h.claimPolicyCommit.vals w ++ h.tagDigest32.vals w ++ h.ekRDigest.vals w ++
    h.newPrincipalPin.vals w ++ h.claimNullifier.vals w ++ h.notaryFactDigest.vals w

structure ClaimHandles.Valid (h : ClaimHandles) (w : Trace) : Prop where
  syntax64 : IsCanonicalPadded64 (h.canonHandleWords.vals w) (h.len.val w).toNat
  policy : h.claimPolicyCommit.vals w = deriveClaimPolicy (h.originHostDigest.vals w) (h.len.val w)
    (h.canonHandleWords.vals w) (h.senderSalt.vals w)
  nullifier : h.claimNullifier.vals w = deriveClaimNullifier (h.tagDigest32.vals w)
    (h.claimPolicyCommit.vals w)
  fact : h.notaryFactDigest.vals w = deriveClaimFact (h.originHostDigest.vals w) (h.len.val w)
    (h.canonHandleWords.vals w) (h.senderSalt.vals w) (h.claimNullifier.vals w)
    (h.newPrincipalPin.vals w) (h.ekRDigest.vals w)

theorem preonboardClaimBody_sound (w : Trace) :
    SlabSoundPub w preonboardClaimBody (fun h => h.publicWords w) (fun h => h.Valid w) := by
  constructor
  · intro s
    unfold preonboardClaimBody
    simp only [SlabM.run_bind, SlabM.run_pure, checkNameSyntax64W_pubIoRev, hash50W_pub, turbo50W_pub,
      assertEqVec_pubIoRev, turboShake1BlockW_pubIoRev, allocPrivVec_pubIoRev,
      allocPrivWord_pubIoRev, allocPubVec, ClaimHandles.publicWords,
      List.reverse_append, List.reverse_reverse, List.map_append, WVec.map_indices, List.append_assoc]
  unfold preonboardClaimBody
  apply (allocPubVec_sound w 7).step; intro policy _
  apply (allocPubVec_sound w 4).step; intro slot _
  apply (allocPubVec_sound w 4).step; intro ek _
  apply (allocPubVec_sound w 4).step; intro pin _
  apply (allocPubVec_sound w 4).step; intro nf _
  apply (allocPubVec_sound w 4).step; intro fact _
  apply (allocPrivVec_sound w 4).step; intro origin _
  apply (allocPrivWord_sound w).step; intro len _
  apply (allocPrivVec_sound w 8).step; intro handle _
  apply (allocPrivVec_sound w 4).step; intro salt _
  apply (checkNameSyntax64W_sound w handle len).step; intro _ hs
  apply (turbo50W_sound w _ _ []).step; intro computed hp
  apply (assertEqVec_sound w policy computed).step; intro _ hpc
  apply (hash50W_sound w _ _).step; intro digestNf hn
  apply (assertEqVec_sound w nf _).step; intro _ hnf
  apply (turboShake1BlockW_sound w _ _ namingDomain).step; intro dest hd
  apply (turbo50W_sound w _ _ []).step; intro statement hf
  apply (assertEqVec_sound w fact _).step; intro _ hfact
  apply SlabSound.pure
  refine ⟨hs, ?_, ?_, ?_⟩
  · rw [List.append_nil, WVec.vals_append, WVec.vals_cons, WVec.vals_append] at hp
    exact hpc.trans hp
  · rw [bytes_append, bytes_vec, bytes_digest] at hn
    have he : nf.vals w = (digestNf.vals w).take 4 := hnf.trans List.map_take
    exact he.trans (congrArg (List.take 4) hn)
  · rw [WVec.vals_append, WVec.vals_append] at hd
    rw [List.append_nil, WVec.vals_append, WVec.vals_cons, WVec.vals_append,
      WVec.vals_append, hd] at hf
    have he : fact.vals w = (statement.vals w).take 4 := hfact.trans List.map_take
    exact he.trans (congrArg (List.take 4) hf)

/-- The claim has exactly 27 public words. The canonical opening and the three hash
equations hold on the very wires allocated by the compiled circuit. -/
theorem preonboardClaimCircuit_sound {pub : Words} {w : Trace}
    (hsat : preonboardClaimCircuit.Sat pub w) :
    let h := (SlabM.buildWith preonboardClaimBody).1
    pub = h.publicWords w ∧ h.Valid w :=
  SlabM.run_sound (preonboardClaimBody_sound w) hsat

#assert_std_axioms preonboardClaimBody_sound preonboardClaimCircuit_sound

/-! ## Eight-slot monotone gates -/

open PanZk.Bushel.AnonymousGuardianRecovery
  (activeBit activeCount clause covers evalGateMask leafTag nodeTag policyTag innerTag scopeTag charterTag addressTag
   leafHash nodeHash treeRoot computeGuardianPolicyRoot scheduleInner scheduleScope walletLane)

namespace Guardian

def constW (v : Word) : SlabM WWord := do
  let x ← allocPrivWord
  assertEqConstW x v
  return x

theorem constW_sound (w : Trace) (v : Word) :
    SlabSound w (constW v) (fun x => x.val w = v) := by
  unfold constW
  apply (allocPrivWord_sound w).step; intro x _
  apply (assertEqConstW_sound w x v).step; intro _ h
  exact SlabSound.pure _ _ h

def bitW (x : WWord) (i : Nat) : SlabM WWord :=
  andLinW (x.shift (shrOp i)) (SlabLin.const 1#64)

theorem bitW_sound (w : Trace) (x : WWord) (i : Nat) (hi : i < 64) :
    SlabSound w (bitW x i) (fun y => (y.val w).toNat = (activeBit (x.val w) i).toNat) := by
  refine (andLinW_sound w _ _).weaken fun y h => ?_
  rw [h, WWord.eval_shift, shrOp_eval i hi, eval_const, BitVec.toNat_and,
    show (1#64).toNat = 1 by rfl, Nat.and_one_is_mod, BitVec.toNat_ushiftRight]
  have hb : activeBit (x.val w) i = ((x.val w).toNat >>> i).testBit 0 := by
    simp [activeBit, BitVec.getLsbD]
  rw [hb, Nat.testBit_zero]
  by_cases he : (x.val w).toNat >>> i % 2 = 1
  · rw [decide_eq_true he, he]; rfl
  · rw [decide_eq_false he]
    change _ = 0
    omega

/-- Turn a bit of the private bitmap into a private all-ones/zero selector. -/
def maskW (x : WWord) (i : Nat) : SlabM WWord := do
  let b ← bitW x i
  isNonZeroMaskW b

theorem maskW_sound (w : Trace) (x : WWord) (i : Nat) (hi : i < 64) :
    SlabSound w (maskW x i) (fun y =>
      y.val w = if activeBit (x.val w) i then BitVec.allOnes 64 else 0#64) := by
  unfold maskW
  apply (bitW_sound w x i hi).step; intro b hb
  refine (isNonZeroMaskW_sound w b).weaken fun y h => ?_
  rw [h]
  cases he : activeBit (x.val w) i
  · have hz : b.val w = 0#64 := BitVec.eq_of_toNat_eq (by rw [hb, he]; rfl)
    simp [hz]
  · have hn : b.val w ≠ 0#64 := by
      intro hz
      rw [he, hz] at hb
      contradiction
    simp [hn]

def countStep (mask : WWord) (i : Nat) (acc : WWord) : SlabM WWord := do
  let b ← bitW mask i
  addNoOverflowW acc b

theorem count_sound (w : Trace) (mask z : WWord) (hz : z.val w = 0#64) :
    SlabSound w (foldRangeM 8 z (countStep mask))
      (fun acc => (acc.val w).toNat = activeCount (mask.val w) 8) := by
  refine foldRangeM_sound 8 z _ (fun i acc =>
    (acc.val w).toNat = activeCount (mask.val w) i) (by rw [hz]; rfl) ?_
  intro i acc hi ha
  unfold countStep
  apply (bitW_sound w mask i (by omega)).step; intro b hb
  refine (addNoOverflowW_sound w acc b).weaken fun out h => ?_
  rw [← h, ha, hb]
  simp [activeCount, List.range_succ]

/-- Start at all ones. Clear the accumulator if a nonempty clause has no missing slot. -/
def clauseStep (spec mask : WWord) (i : Nat) (acc : WWord) : SlabM WWord := do
  let c ← andLinW (spec.shift (shrOp (8 * (i+1)))) (SlabLin.const 0xff#64)
  let someSlot ← isNonZeroMaskW c
  let missing ← andLinW c.lin mask.lin.not
  let incomplete ← isNonZeroMaskW missing
  let hit ← andLinW someSlot.lin incomplete.lin.not
  andLinW acc.lin hit.lin.not

theorem clauses_sound (w : Trace) (spec mask ones : WWord) (ho : ones.val w = BitVec.allOnes 64) :
    SlabSound w (foldRangeM 7 ones (clauseStep spec mask))
      (fun acc => acc.val w = if (List.range 7).any (covers (spec.val w) (mask.val w))
        then 0#64 else BitVec.allOnes 64) := by
  refine foldRangeM_sound 7 ones _ (fun i acc => acc.val w =
    if (List.range i).any (covers (spec.val w) (mask.val w)) then 0#64 else BitVec.allOnes 64)
    ho ?_
  intro i acc hi ha
  unfold clauseStep
  apply (andLinW_sound w _ _).step; intro c hc
  apply (isNonZeroMaskW_sound w c).step; intro someSlot hs
  apply (andLinW_sound w _ _).step; intro missing hm
  apply (isNonZeroMaskW_sound w missing).step; intro incomplete hn
  apply (andLinW_sound w _ _).step; intro hit hh
  refine (andLinW_sound w _ _).weaken fun out hout => ?_
  rw [WWord.eval_shift, shrOp_eval _ (by omega), eval_const] at hc
  change c.val w = clause (spec.val w) i at hc
  rw [WWord.eval_lin, eval_not, WWord.eval_lin, hc] at hm
  rw [WWord.eval_lin, eval_not, WWord.eval_lin, hs, hn, hc, hm] at hh
  rw [hout, WWord.eval_lin, eval_not, WWord.eval_lin, hh, ha, List.range_succ, List.any_append]
  cases (List.range i).any (covers (spec.val w) (mask.val w)) <;>
    by_cases h1 : clause (spec.val w) i = 0#64 <;>
    by_cases h2 : clause (spec.val w) i &&& ~~~(mask.val w) = 0#64 <;>
    simp [covers, h1, h2]

def checkGateW (spec mask : WWord) : SlabM Unit := do
  assertShiftRightZeroW mask 8
  assertNonZeroW spec
  let z ← constW 0#64
  let ones ← constW (BitVec.allOnes 64)
  let n ← foldRangeM 8 z (countStep mask)
  let threshold ← andLinW spec.lin (SlabLin.const 0xff#64)
  assertLeW threshold n
  let noMatch ← foldRangeM 7 ones (clauseStep spec mask)
  emitRow ⟨noMatch.lin, spec.shift (shrOp 8), SlabLin.zero⟩

@[simp] theorem checkGateW_pub (spec mask : WWord) (s : SlabSt) :
    ((checkGateW spec mask).run s).2.pubIoRev = s.pubIoRev := by
  have he : ∀ i acc s, ((countStep mask i acc).run s).2.pubIoRev = s.pubIoRev := fun _ _ _ => rfl
  have hc : ∀ i acc s, ((clauseStep spec mask i acc).run s).2.pubIoRev = s.pubIoRev :=
    fun _ _ _ => rfl
  simp only [checkGateW, SlabM.run_bind, emitRow_pubIoRev,
    foldRangeM_pubIoRev _ _ _ he, foldRangeM_pubIoRev _ _ _ hc, assertLeW_pubIoRev, andLinW_pubIoRev]
  rfl

theorem checkGateW_sound (w : Trace) (spec mask : WWord) :
    SlabSound w (checkGateW spec mask) (fun _ =>
      (mask.val w).toNat < 256 ∧ evalGateMask (spec.val w) (mask.val w) = true) := by
  unfold checkGateW
  apply (assertShiftRightZeroW_sound w mask 8 (by decide)).step; intro _ hw
  apply (assertNonZeroW_sound w spec).step; intro _ hs
  apply (constW_sound w _).step; intro z hz
  apply (constW_sound w _).step; intro ones ho
  apply (count_sound w mask z hz).step; intro n hn
  apply (andLinW_sound w _ _).step; intro threshold ht
  apply (assertLeW_sound w threshold n).step; intro _ hle
  apply (clauses_sound w spec mask ones ho).step; intro noMatch hm
  refine (emitRow_sound w _).weaken fun _ hr => ⟨hw, ?_⟩
  rw [ht, WWord.eval_lin, eval_const, hn] at hle
  rw [andZero_sat_iff, WWord.eval_lin, WWord.eval_shift, shrOp_eval _ (by decide), hm] at hr
  unfold evalGateMask
  rw [decide_eq_true hs, decide_eq_true hle, Bool.true_and, Bool.true_and]
  cases h : (List.range 7).any (covers (spec.val w) (mask.val w))
  · rw [h, ite_eq_right (by decide), BitVec.allOnes_and] at hr
    simp [hr]
  · simp

theorem gate_examples :
    evalGateMask 3 0x85 = true ∧ evalGateMask 3 0x81 = false ∧
    evalGateMask 0x0c0300 12 = true ∧ evalGateMask 0x0c0300 5 = false ∧
    evalGateMask 0x0c0303 3 = false ∧ evalGateMask 0x0c0303 7 = true ∧
    evalGateMask 0 255 = false := by decide

#assert_std_axioms constW_sound bitW_sound maskW_sound count_sound clauses_sound
  checkGateW_pub checkGateW_sound gate_examples


/-! ## Anonymous recovery -/

structure Public where
  guardianPolicyRoot : WVec 7
  charterDigest : WVec 7
  claimLane : WWord

def Public.words (p : Public) (w : Trace) : Words :=
  p.guardianPolicyRoot.vals w ++ p.charterDigest.vals w ++ [p.claimLane.val w]

structure Private where
  gateSpec : WWord
  activeMask : WWord
  scope : WVec 7
  lane : WWord

def Private.active (p : Private) (w : Trace) (i : Nat) := activeBit (p.activeMask.val w) i

def scopeWord (v : WVec 7) (i : Nat) := v.words.getD i ⟨0⟩

theorem scopeWord_val (v : WVec 7) (w : Trace) (i : Nat) (hi : i < 7) :
    (scopeWord v i).val w = (v.vals w).getD i 0#64 := by
  have h : i < v.words.length := by rw [v.len_eq]; exact hi
  simp [scopeWord, WVec.vals, List.getD, List.getElem?_eq_getElem h]

def seedTag := "PQTR/SCHED/LEAF/v1".toUTF8.data.toList

def seedOpening (lane : Word) (seed : Words) : Words :=
  turboShake1Block32 seedTag (lane :: seed) namingDomain

/-- The schedule computes a candidate root privately. Only active slots have to match it.
Metadata, when present, precedes the root in the committed leaf. -/
structure Opening (α : Type) where
  witness : α
  metadata : List Part
  candidate : WVec 4

structure Schedule (α : Type) where
  prepare : WWord → SlabM (Opening α)
  valid : Trace → Word → Opening α → Prop
  sound : ∀ w lane, SlabSound w (prepare lane) (valid w (lane.val w))
  privateIO : ∀ lane s, ((prepare lane).run s).2.pubIoRev = s.pubIoRev

def direct : Schedule (WVec 4) where
  prepare lane := do
    let releaseSeed ← allocPrivVec 4
    let candidate ← turboShake1BlockW seedTag (WVec.cons lane releaseSeed) namingDomain
    return ⟨releaseSeed, [], candidate⟩
  valid w lane o := o.metadata = [] ∧
    o.candidate.vals w = seedOpening lane (o.witness.vals w)
  sound w lane := by
    apply (allocPrivVec_sound w 4).step; intro seed _
    apply (turboShake1BlockW_sound w _ _ namingDomain).step; intro candidate h
    rw [WVec.vals_cons] at h
    exact SlabSound.pure _ _ ⟨rfl, h⟩
  privateIO _ _ := rfl

structure Slot (α : Type) where
  active : WWord
  leafSalt : WVec 4
  guardianRoot : WVec 4
  opening : Opening α
  leaf : WVec 7

variable {α : Type}

def slotW (sch : Schedule α) (p : Private) (i : Nat) : SlabM (Slot α) := do
  let active ← maskW p.activeMask i
  let salt ← allocPrivVec 4
  let root ← allocPrivVec 4
  let o ← sch.prepare p.lane
  assertGatedEqVec active root o.candidate
  let idx ← constW (BitVec.ofNat 64 i)
  let leaf ← hash50W leafTag (full salt.words ++ [(idx, 4)] ++ (o.metadata ++ full root.words))
  return ⟨active, salt, root, o, leaf⟩

structure Slot.Valid (sch : Schedule α) (p : Private) (w : Trace) (i : Nat) (s : Slot α) : Prop where
  mask : s.active.val w = if p.active w i then BitVec.allOnes 64 else 0#64
  opening : sch.valid w (p.lane.val w) s.opening
  leaf : s.leaf.vals w = leafHash (s.leafSalt.vals w) i
    (bytes w s.opening.metadata ++ (s.guardianRoot.vals w).flatMap le8)
  release : p.active w i = true → s.guardianRoot.vals w = s.opening.candidate.vals w

theorem slotW_sound (w : Trace) (sch : Schedule α) (p : Private) (i : Nat) (hi : i < 8) :
    SlabSound w (slotW sch p i) (Slot.Valid sch p w i) := by
  unfold slotW
  apply (maskW_sound w _ i (by omega)).step; intro active ha
  apply (allocPrivVec_sound w 4).step; intro salt _
  apply (allocPrivVec_sound w 4).step; intro root _
  apply (sch.sound w p.lane).step; intro o ho
  apply (assertGatedEqVec_sound w active root o.candidate).step; intro _ hr
  apply (constW_sound w _).step; intro idx he
  apply (hash50W_sound w _ _).step; intro leaf hl
  apply SlabSound.pure
  change active.val w = (if p.active w i then BitVec.allOnes 64 else 0#64) at ha
  refine ⟨ha, ho, ?_, fun h => hr (by rw [ha, h]; rfl)⟩
  · have hb : bytes w [(idx, 4)] = (le8 (BitVec.ofNat 64 i)).take 4 := by
      change (le8 (idx.val w)).take 4 ++ [] = _
      rw [he, List.append_nil]
    rw [bytes_append, bytes_append, bytes_vec, hb, bytes_append, bytes_vec] at hl
    exact hl

@[simp] theorem slotW_pub (sch : Schedule α) (p : Private) (i : Nat) (s : SlabSt) :
    ((slotW sch p i).run s).2.pubIoRev = s.pubIoRev := by
  simp only [slotW, SlabM.run_bind, SlabM.run_pure,
    assertGatedEqVec_pubIoRev,
    hash50W_pub, sch.privateIO, constW, assertEqConstW_pubIoRev, allocPrivWord_pubIoRev,
    allocPrivVec_pubIoRev]
  rfl

#assert_std_axioms scopeWord_val slotW_sound slotW_pub


/-! ## The guardian policy tree -/

/-- Build slots 0 through last, inclusive. The circuit and specifications only read those indices. -/
def tabulateW {β : Type} (f : Nat → SlabM β) : Nat → SlabM (Nat → β)
  | 0 => do
    let x ← f 0
    return fun _ => x
  | i+1 => do
    let before ← tabulateW f i
    let x ← f (i+1)
    return fun j => if j = i+1 then x else before j

theorem tabulateW_sound {β : Type} (w : Trace) (f : Nat → SlabM β) (last : Nat)
    (P : Nat → β → Prop) (hf : ∀ i ≤ last, SlabSound w (f i) (P i)) :
    SlabSound w (tabulateW f last) (fun xs => ∀ i ≤ last, P i (xs i)) := by
  induction last with
  | zero =>
    rw [tabulateW]
    apply (hf 0 (by decide)).step; intro x hx
    apply SlabSound.pure
    intro i hi
    obtain rfl : i = 0 := by omega
    exact hx
  | succ k ih =>
    rw [tabulateW]
    apply (ih fun i hi => hf i (by omega)).step; intro xs hxs
    apply (hf (k+1) (by omega)).step; intro x hx
    apply SlabSound.pure
    intro i hi
    dsimp only
    by_cases he : i = k+1
    · subst i; rw [ite_eq_left rfl]; exact hx
    · rw [ite_eq_right he]
      exact hxs i (by omega)

theorem tabulateW_pub {β : Type} (f : Nat → SlabM β) (last : Nat)
    (h : ∀ i s, ((f i).run s).2.pubIoRev = s.pubIoRev) (s : SlabSt) :
    ((tabulateW f last).run s).2.pubIoRev = s.pubIoRev := by
  induction last with
  | zero => simp only [tabulateW, SlabM.run_bind, SlabM.run_pure, h]
  | succ k ih => simp only [tabulateW, SlabM.run_bind, SlabM.run_pure, h, ih]

def treeW (leaf : Nat → WVec 7) : Nat → Nat → SlabM (WVec 7)
  | 0, start => pure (leaf start)
  | d+1, start => do
    let left ← treeW leaf d start
    let right ← treeW leaf d (start + 2^d)
    hash50W nodeTag (digest left ++ digest right)

theorem treeW_sound (w : Trace) (leaf : Nat → WVec 7) (depth start : Nat) :
    SlabSound w (treeW leaf depth start) (fun root =>
      root.vals w = treeRoot (fun i => (leaf i).vals w) depth start) := by
  induction depth generalizing start with
  | zero => exact SlabSound.pure _ _ rfl
  | succ d ih =>
    rw [treeW]
    apply (ih start).step; intro l hl
    apply (ih (start + 2^d)).step; intro r hr
    refine (hash50W_sound w _ _).weaken fun out h => ?_
    rw [h, bytes_append, bytes_digest, bytes_digest, hl, hr, treeRoot]
    rfl

@[simp] theorem treeW_pub (leaf : Nat → WVec 7) (depth start : Nat) (s : SlabSt) :
    ((treeW leaf depth start).run s).2.pubIoRev = s.pubIoRev := by
  induction depth generalizing start s with
  | zero => rfl
  | succ d ih => simp only [treeW, SlabM.run_bind, hash50W_pub, ih]

structure Handles (α : Type) where
  statement : Public
  secret : Private
  home : WVec 7
  address : WVec 4
  charterSalt : WVec 4
  slots : Nat → Slot α

open PanZk.Pool.Pool5Consolidate
  (assertPairwiseActiveNeq assertPairwiseActiveNeq_sound assertPairwiseActiveNeq_pubIoRev
   PairwiseActiveNeq)

abbrev Family (β : Type) := WWord → WWord → Schedule β

def Private.schedule (p : Private) (sch : Family α) :=
  sch (scopeWord p.scope 0) (scopeWord p.scope 1)

def recoveryBody (sch : Family α) : SlabM (Handles α) := do
  let policy ← allocPubVec 7
  let charter ← allocPubVec 7
  let lane ← allocPubWord
  let gate ← allocPrivWord
  let mask ← allocPrivWord
  let home ← allocPrivVec 7
  let address ← allocPrivVec 4
  let salt ← allocPrivVec 4
  checkGateW gate mask
  let assigned ← hash50W addressTag (full address.words ++ digest policy)
  let finalDigest ← hash50W charterTag (digest home ++ digest assigned)
  assertEqVec charter finalDigest
  let inner ← hash50W innerTag (full (salt.append (WVec.ofSingle gate)).words)
  let scope ← hash50W scopeTag (digest home ++ digest inner)
  let round ← andLinW ((scopeWord scope 2).lin.xor lane.lin) (SlabLin.const (BitVec.allOnes 64))
  let p : Private := ⟨gate, mask, scope, round⟩
  let slots ← tabulateW (slotW (p.schedule sch) p) 7
  let ones ← constW (BitVec.allOnes 64)
  assertPairwiseActiveNeq ((List.range 8).map fun i => (ones, (slots i).guardianRoot))
  let tree ← treeW (fun i => (slots i).leaf) 3 0
  let width ← constW 8#64
  let computed ← hash50W policyTag
    (full (salt.append (WVec.cons width (WVec.ofSingle gate))).words ++ digest tree)
  assertEqVec policy computed
  return ⟨⟨policy, charter, lane⟩, p, home, address, salt, slots⟩

structure Handles.Valid (sch : Family α) (h : Handles α) (w : Trace) : Prop where
  bitmap : (h.secret.activeMask.val w).toNat < 256
  gate : evalGateMask (h.secret.gateSpec.val w) (h.secret.activeMask.val w) = true
  charter : h.statement.charterDigest.vals w =
    PanZk.Bushel.AnonymousGuardianRecovery.charterDigest (h.home.vals w) (h.address.vals w)
      (h.statement.guardianPolicyRoot.vals w)
  scope : h.secret.scope.vals w =
    scheduleScope (h.home.vals w) (scheduleInner (h.charterSalt.vals w) (h.secret.gateSpec.val w))
  round : h.secret.lane.val w = walletLane (h.secret.scope.vals w) (h.statement.claimLane.val w)
  slots : ∀ i < 8, Slot.Valid (h.secret.schedule sch) h.secret w i (h.slots i)
  distinct : PairwiseActiveNeq ((List.range 8).map fun i => (true, (h.slots i).guardianRoot.vals w))
  policy : h.statement.guardianPolicyRoot.vals w =
    computeGuardianPolicyRoot (h.charterSalt.vals w) 8 (h.secret.gateSpec.val w)
      (treeRoot (fun i => (h.slots i).leaf.vals w) 3 0)

theorem recoveryBody_sound (w : Trace) (sch : Family α) :
    SlabSoundPub w (recoveryBody sch) (fun h => h.statement.words w) (fun h => h.Valid sch w) := by
  constructor
  · intro s
    unfold recoveryBody
    simp only [SlabM.run_bind, SlabM.run_pure, checkGateW_pub, hash50W_pub, treeW_pub,
      assertPairwiseActiveNeq_pubIoRev, tabulateW_pub _ _ (slotW_pub _ _), assertEqVec_pubIoRev,
      allocPrivVec_pubIoRev, andLinW_pubIoRev, constW, assertEqConstW_pubIoRev,
      allocPrivWord_pubIoRev, allocPubVec, allocPubWord, Public.words, List.reverse_append,
      List.reverse_cons, List.reverse_reverse, List.map_append, List.map_cons, List.map_nil,
      WVec.map_indices, List.append_assoc]
    rfl
  unfold recoveryBody
  apply (allocPubVec_sound w 7).step; intro policy _
  apply (allocPubVec_sound w 7).step; intro charter _
  apply (allocPubWord_sound w).step; intro lane _
  apply (allocPrivWord_sound w).step; intro gate _
  apply (allocPrivWord_sound w).step; intro mask _
  apply (allocPrivVec_sound w 7).step; intro home _
  apply (allocPrivVec_sound w 4).step; intro address _
  apply (allocPrivVec_sound w 4).step; intro salt _
  apply (checkGateW_sound w gate mask).step; intro _ hg
  apply (hash50W_sound w _ _).step; intro assigned ha
  apply (hash50W_sound w _ _).step; intro finalDigest hf
  apply (assertEqVec_sound w charter finalDigest).step; intro _ he
  apply (hash50W_sound w _ _).step; intro inner hinner
  apply (hash50W_sound w _ _).step; intro scope hscope
  apply (andLinW_sound w _ _).step; intro round hr
  let p : Private := ⟨gate, mask, scope, round⟩
  apply (tabulateW_sound w (slotW (p.schedule sch) p) 7 (Slot.Valid (p.schedule sch) p w)
    (fun i hi => slotW_sound w _ p i (by omega))).step; intro slots hs
  apply (constW_sound w _).step; intro ones ho
  apply (assertPairwiseActiveNeq_sound w _).step; intro _ hd
  apply (treeW_sound w _ 3 0).step; intro tree ht
  apply (constW_sound w _).step; intro width hw
  apply (hash50W_sound w _ _).step; intro computed hc
  apply (assertEqVec_sound w policy computed).step; intro _ hp
  apply SlabSound.pure
  rw [bytes_append, bytes_vec, bytes_digest] at ha
  rw [bytes_append, bytes_digest, bytes_digest, ha] at hf
  rw [bytes_vec, WVec.vals_append, WVec.vals_ofSingle] at hinner
  rw [bytes_append, bytes_digest, bytes_digest, hinner] at hscope
  rw [eval_xor, WWord.eval_lin, WWord.eval_lin, eval_const, BitVec.and_allOnes,
    scopeWord_val _ _ 2 (by decide)] at hr
  rw [bytes_append, bytes_vec, WVec.vals_append, WVec.vals_cons, WVec.vals_ofSingle,
    hw, bytes_digest, ht] at hc
  refine ⟨hg.1, hg.2, he.trans hf, hscope, hr, fun i hi => hs i (by omega), ?_, hp.trans hc⟩
  simpa only [List.map_map, Function.comp_def, ho, decide_true] using hd

#assert_std_axioms tabulateW_sound tabulateW_pub treeW_sound treeW_pub recoveryBody_sound

end Guardian

open Guardian

def directFamily : Family (WVec 4) := fun _ _ => direct
def anonGuardianRecoveryBody := recoveryBody directFamily
def anonGuardianRecoveryCircuit : SlabCircuit := (SlabM.buildWith anonGuardianRecoveryBody).2
def anonGuardianRecoverySlbc : ByteArray := encodeSlabCircuitSlbc anonGuardianRecoveryCircuit

/-- A separate direct-seed descriptor used for circuit tests only. -/
theorem anonGuardianRecoveryCircuit_sound {pub : Words} {w : Trace}
    (hsat : anonGuardianRecoveryCircuit.Sat pub w) :
    let h := (SlabM.buildWith anonGuardianRecoveryBody).1
    pub = h.statement.words w ∧ h.Valid directFamily w ∧
      ∀ i < 8, h.secret.active w i = true →
        (h.slots i).guardianRoot.vals w =
          seedOpening (h.secret.lane.val w) ((h.slots i).opening.witness.vals w) := by
  obtain ⟨hpub, hv⟩ := SlabM.run_sound (recoveryBody_sound w directFamily) hsat
  refine ⟨hpub, hv, ?_⟩
  intro i hi ha
  have hs := hv.slots i hi
  exact (hs.release ha).trans hs.opening.2

#assert_std_axioms anonGuardianRecoveryCircuit_sound

/-- Input lengths, including the domain tag but before sponge padding. -/
theorem namingCircuit_block_sizes :
    claimPolicyTag.length + 8 * (4 + 1 + 8 + 4) = 153 ∧
    claimNfTag.length + 32 + 50 ≤ 135 ∧
    claimDestTag.length + 32 + 32 + 32 ≤ 135 ∧
    claimFactTag.length + 8 * (4 + 1 + 8 + 4 + 4) = 183 ∧
    seedTag.length + 8 + 32 ≤ 135 ∧
    leafTag.length + 32 + 4 + 32 ≤ 135 ∧
    addressTag.length + 32 + 50 ≤ 135 ∧
    innerTag.length + 32 + 8 ≤ 135 ∧
    scopeTag.length + 50 + 50 ≤ 135 ∧
    charterTag.length + 50 + 50 ≤ 135 ∧
    nodeTag.length + 50 + 50 ≤ 135 ∧
    policyTag.length + 32 + 8 + 8 + 50 ≤ 135 := by decide

theorem claim_public_length (h : ClaimHandles) (w : Trace) : (h.publicWords w).length = 27 := by
  simp [ClaimHandles.publicWords]

theorem recovery_public_length (p : Guardian.Public) (w : Trace) : (p.words w).length = 15 := by
  simp [Guardian.Public.words]

#assert_std_axioms namingCircuit_block_sizes claim_public_length recovery_public_length

#guard preonboardClaimCircuit.pubIoWords == List.range 27
#guard anonGuardianRecoveryCircuit.pubIoWords == List.range 15


/-! ## pqtr-sched with 16 positions per commitment

This variant uses Keccak-256 (domain 0x01, 24 rounds) inside the schedule. The public
policy, charter and tree hashes still use TurboSHAKE256. A full schedule commitment is
member:u32, chain:u64, epoch:u64, count:u32, root:32B. Path indices, unlike lanes, are
positions in the sorted schedule. A complete 16-leaf tree always has four siblings.
-/

namespace Guardian.Pqtr16

open PanZk.Keccak.Keccak256Slab
open PanZk.Pool.CoReceiptFill (selectMaskVec selectMaskVec_sound selectMaskVec_pubIoRev)

open PanZk.Bushel.AnonymousGuardianRecovery
  (slotTag pathTag eventPrefix le4 slotLeaf pathNode pathRoot)

/-- One Keccak-256 block containing short input words. Capacity limbs start at zero. -/
def kRow (base : Nat) (tag : List UInt8) (xs : List Part) (j : Nat) : SlabAndRow :=
  SlabAndRow.eqLin (SlabLin.word (base + j))
    (if j < 17 then frameLin 0x01 tag xs j else SlabLin.zero)

def kBlockW (tag : List UInt8) (xs : List Part) : SlabM (WVec 4) :=
  ⟨fun s =>
    let b := s.nextWord
    let rows := widthRows xs ++ (List.range 25).map (kRow b tag xs) ++ emitKeccakF b
    (⟨[⟨b+600⟩, ⟨b+601⟩, ⟨b+602⟩, ⟨b+603⟩], rfl⟩,
      { s with nextWord := b + 625, rowsRev := rows.reverse ++ s.rowsRev }),
   fun _ => ⟨by simp, fun _ h => List.mem_append_right _ h, ⟨[], by simp⟩, fun _ h => h⟩⟩

theorem kBlockW_sound (w : Trace) (tag : List UInt8) (xs : List Part)
    (hlen : (tag ++ bytes w xs).length < 136) :
    SlabSound w (kBlockW tag xs) (fun out => out.vals w = keccak256Words (tag ++ bytes w xs)) := by
  constructor
  intro s hs
  let b := s.nextWord
  let msg := tag ++ bytes w xs
  have hr : ∀ r ∈ widthRows xs ++ (List.range 25).map (kRow b tag xs) ++ emitKeccakF b, r.Sat w :=
    fun r h => hs.1 r (List.mem_append_left _ (List.mem_reverse.mpr h))
  rw [forall_mem_append', forall_mem_append', forall_mem_map_range] at hr
  obtain ⟨⟨hw, h0⟩, rounds⟩ := hr
  have hd : msg.length / 136 = 0 := Nat.div_eq_of_lt hlen
  have hp : k256Pad msg = padBlockByte msg 0x01 := by
    unfold k256Pad k256Last
    rw [hd]
    rfl
  have hinit : ∀ j, j < 25 →
      w (b + j) = absorbLimbs (fun _ => 0#64) (k256Pad msg) 0 j := by
    intro j hj
    have h := h0 j hj
    rw [kRow, eqLin_sat_iff, eval_word] at h
    rw [h, hp, absorbLimbs]
    by_cases hj' : j < 17
    · simp only [ite_eq_left hj', frameLin_eval w 0x01 tag xs (widthRows_sound w xs hw),
        Nat.mul_zero, Nat.zero_add, BitVec.zero_xor, msg]
    · simp [hj', eval_zero]
  have hout : ∀ i, i < 25 → w (b + 600 + i) = spongeState (k256Pad msg) (k256Blocks msg.length) i := by
    intro i hi
    rw [k256Blocks, hd]
    exact (PermOk.out rounds i hi).trans (keccakFRounds_congr hinit 24 i hi)
  change [w (b+600+0), w (b+600+1), w (b+600+2), w (b+600+3)] = _
  rw [hout 0 (by decide), hout 1 (by decide), hout 2 (by decide), hout 3 (by decide)]
  rfl

theorem eventPrefix_encoding :
    le8 0x31762f7274717000#64 ++ (le8 0x746f6c732f#64).take 5 = eventPrefix := by decide

def slotLeafW (member chain epoch lane : WWord) (seedHash keyHash : WVec 4) : SlabM (WVec 4) := do
  let lo ← constW 0x31762f7274717000#64
  let hi ← constW 0x746f6c732f#64
  let outcome ← constW 0#64
  kBlockW slotTag ([(member, 4)] ++ [(lo, 8), (hi, 5)] ++ full [chain, epoch, lane] ++
    [(outcome, 4)] ++ full (seedHash.append keyHash).words)

theorem slotLeafW_sound (w : Trace) (member chain epoch lane : WWord) (seedHash keyHash : WVec 4) :
    SlabSound w (slotLeafW member chain epoch lane seedHash keyHash)
      (fun out => out.vals w = slotLeaf (member.val w) (chain.val w) (epoch.val w)
        (lane.val w) (seedHash.vals w) (keyHash.vals w)) := by
  unfold slotLeafW
  apply (constW_sound w _).step; intro lo hl
  apply (constW_sound w _).step; intro hi hh
  apply (constW_sound w _).step; intro outcome hz
  refine (kBlockW_sound w _ _ ?_).weaken fun out h => ?_
  · rw [List.length_append, show slotTag.length = 17 by decide, bytes_append, List.length_append,
      bytes_vec, flatMap_le8_length, WVec.vals_length, bytes_length]
    change 126 < 136
    decide
  · have hm : bytes w [(member, 4)] = le4 (member.val w) := by
      change (le8 (member.val w)).take 4 ++ [] = _
      rw [List.append_nil]; rfl
    have he : bytes w [(lo, 8), (hi, 5)] = eventPrefix := by
      change le8 (lo.val w) ++ ((le8 (hi.val w)).take 5 ++ []) = _
      rw [hl, hh, List.append_nil, eventPrefix_encoding]
    have ho : bytes w [(outcome, 4)] = le4 0#64 := by
      change (le8 (outcome.val w)).take 4 ++ [] = _
      rw [hz, List.append_nil]; rfl
    rw [bytes_append, bytes_append, bytes_append, bytes_append, hm, he, bytes_full, ho,
      bytes_vec, WVec.vals_append] at h
    exact h

#assert_std_axioms kBlockW_sound eventPrefix_encoding slotLeafW_sound


def pathStepW (index : WWord) (siblings : Nat → WVec 4) (i : Nat) (prev : WVec 4) :
    SlabM (WVec 4) := do
  let right ← maskW index i
  let l ← selectMaskVec right (siblings i) prev
  let r ← selectMaskVec right prev (siblings i)
  keccak256FlatW pathTag (l.append r)

theorem path_sound (w : Trace) (index : WWord) (siblings : Nat → WVec 4) (leaf : WVec 4) :
    SlabSound w (foldRangeM 4 leaf (pathStepW index siblings))
      (fun out => out.vals w =
        pathRoot (index.val w) (fun i => (siblings i).vals w) (leaf.vals w) 4) := by
  refine foldRangeM_sound 4 leaf _ (fun n out => out.vals w =
    pathRoot (index.val w) (fun i => (siblings i).vals w) (leaf.vals w) n) rfl ?_
  intro i prev hi hp
  unfold pathStepW
  apply (maskW_sound w index i (by omega)).step; intro right hm
  apply (selectMaskVec_sound w _ _ _).step; intro l hl
  apply (selectMaskVec_sound w _ _ _).step; intro r hr
  refine (keccak256FlatW_sound w _ _).weaken fun out h => ?_
  rw [h, WVec.vals_append, pathRoot]
  cases hb : activeBit (index.val w) i
  · have he : right.val w = 0#64 := by rw [hm, hb]; rfl
    rw [hl.2 he, hr.2 he, hp]
    rfl
  · have he : right.val w = BitVec.allOnes 64 := by rw [hm, hb]; rfl
    rw [hl.1 he, hr.1 he, hp]
    rfl

structure Release where
  member : WWord
  chain : WWord
  epoch : WWord
  seed : WVec 8
  keyHash : WVec 4
  index : WWord
  siblings : Nat → WVec 4

def Release.header (r : Release) (w : Trace) : List UInt8 :=
  le4 (r.member.val w) ++ [r.chain.val w, r.epoch.val w].flatMap le8 ++ le4 16#64

def Release.root (r : Release) (w : Trace) (lane : Word) : Words :=
  let seedHash := keccak256Words ((r.seed.vals w).flatMap le8)
  let leaf := slotLeaf (r.member.val w) (r.chain.val w) (r.epoch.val w) lane seedHash (r.keyHash.vals w)
  pathRoot (r.index.val w) (fun i => (r.siblings i).vals w) leaf 4

def prepareW (chain epoch lane : WWord) : SlabM (Opening Release) := do
  let member ← allocPrivWord
  let count ← constW 16#64
  let seed ← allocPrivVec 8
  let keyHash ← allocPrivVec 4
  let index ← allocPrivWord
  let siblings ← tabulateW (fun _ => allocPrivVec 4) 3
  assertShiftRightZeroW member 32
  assertShiftRightZeroW index 4
  let sh ← keccak256FlatW [] seed
  let leaf ← slotLeafW member chain epoch lane sh keyHash
  let candidate ← foldRangeM 4 leaf (pathStepW index siblings)
  return ⟨⟨member, chain, epoch, seed, keyHash, index, siblings⟩,
    [(member, 4)] ++ full [chain, epoch] ++ [(count, 4)], candidate⟩

structure Valid (w : Trace) (chain epoch lane : Word) (o : Opening Release) : Prop where
  chainEq : o.witness.chain.val w = chain
  epochEq : o.witness.epoch.val w = epoch
  member : (o.witness.member.val w).toNat < 2^32
  index : (o.witness.index.val w).toNat < 16
  header : bytes w o.metadata = o.witness.header w
  root : o.candidate.vals w = o.witness.root w lane

theorem prepareW_sound (w : Trace) (chain epoch lane : WWord) :
    SlabSound w (prepareW chain epoch lane) (Valid w (chain.val w) (epoch.val w) (lane.val w)) := by
  unfold prepareW
  apply (allocPrivWord_sound w).step; intro member _
  apply (constW_sound w _).step; intro count hc
  apply (allocPrivVec_sound w 8).step; intro seed _
  apply (allocPrivVec_sound w 4).step; intro keyHash _
  apply (allocPrivWord_sound w).step; intro index _
  apply (tabulateW_sound w (fun _ => allocPrivVec 4) 3 (fun _ _ => True)
    (fun _ _ => allocPrivVec_sound w 4)).step; intro siblings _
  apply (assertShiftRightZeroW_sound w member 32 (by decide)).step; intro _ hm
  apply (assertShiftRightZeroW_sound w index 4 (by decide)).step; intro _ hi
  apply (keccak256FlatW_sound w [] seed).step; intro sh hs
  apply (slotLeafW_sound w _ _ _ _ _ _).step; intro leaf hl
  apply (path_sound w index siblings leaf).step; intro candidate hp
  apply SlabSound.pure
  refine ⟨rfl, rfl, hm, hi, ?_, ?_⟩
  · have short : ∀ x : WWord, bytes w [(x, 4)] = le4 (x.val w) := by
      intro x
      change (le8 (x.val w)).take 4 ++ [] = _
      rw [List.append_nil]; rfl
    change bytes w ([(member, 4)] ++ full [chain, epoch] ++ [(count, 4)]) = _
    rw [bytes_append, bytes_append, short, bytes_full, short, hc]
    rfl
  · rw [hl, hs, List.nil_append] at hp
    exact hp

theorem prepareW_pub (chain epoch lane : WWord) (s : SlabSt) :
    ((prepareW chain epoch lane).run s).2.pubIoRev = s.pubIoRev := by
  have step : ∀ index siblings i prev s,
      ((pathStepW index siblings i prev).run s).2.pubIoRev = s.pubIoRev := by
    intro index siblings i prev st
    simp only [pathStepW, SlabM.run_bind, keccak256FlatW_pubIoRev, selectMaskVec_pubIoRev]
    rfl
  have slot : ∀ m c e l a b s, ((slotLeafW m c e l a b).run s).2.pubIoRev = s.pubIoRev :=
    fun _ _ _ _ _ _ _ => rfl
  simp only [prepareW, SlabM.run_bind, SlabM.run_pure, foldRangeM_pubIoRev _ _ _ (step _ _),
    slot, keccak256FlatW_pubIoRev, assertShiftRightZeroW_pubIoRev,
    tabulateW_pub (fun _ => allocPrivVec 4) 3 (fun _ => allocPrivVec_pubIoRev 4),
    allocPrivWord_pubIoRev, allocPrivVec_pubIoRev]
  rfl

def schedule : Family Release := fun chain epoch =>
  ⟨prepareW chain epoch, fun w => Valid w (chain.val w) (epoch.val w),
    fun w => prepareW_sound w chain epoch, prepareW_pub chain epoch⟩

theorem block_sizes : slotTag.length + 4 + eventPrefix.length + 24 + 4 + 32 + 32 = 126 ∧
    pathTag.length + 64 = 76 ∧ leafTag.length + 32 + 4 + 56 ≤ 135 := by decide

#assert_std_axioms path_sound prepareW_sound prepareW_pub block_sizes

end Guardian.Pqtr16

def pqtr16GuardianRecoveryBody := recoveryBody Guardian.Pqtr16.schedule
def pqtr16GuardianRecoveryCircuit : SlabCircuit := (SlabM.buildWith pqtr16GuardianRecoveryBody).2
def pqtr16GuardianRecoverySlbc : ByteArray := encodeSlabCircuitSlbc pqtr16GuardianRecoveryCircuit

namespace Guardian.Pqtr16

open PanZk.Bushel.AnonymousGuardianRecovery (Response Witness Statement Policy)

def response (r : Release) (w : Trace) : Response :=
  ⟨r.member.val w, r.seed.vals w, r.keyHash.vals w, r.index.val w, fun j => (r.siblings j).vals w⟩

def statement (h : Handles Release) (w : Trace) : Statement :=
  ⟨h.statement.guardianPolicyRoot.vals w, h.statement.charterDigest.vals w, h.statement.claimLane.val w⟩

def witness (h : Handles Release) (w : Trace) : Witness where
  home := h.home.vals w
  address := h.address.vals w
  salt := h.charterSalt.vals w
  gate := h.secret.gateSpec.val w
  leafSalt i := (h.slots i).leafSalt.vals w
  member i := (h.slots i).opening.witness.member.val w
  root i := (h.slots i).guardianRoot.vals w
  mask := h.secret.activeMask.val w
  responses i := response (h.slots i).opening.witness w

theorem tree_congr {a b : Nat → Words} (d k : Nat) (h : ∀ i, k ≤ i → i < k + 2^d → a i = b i) :
    treeRoot a d k = treeRoot b d k := by
  induction d generalizing k with
  | zero => exact h k (by omega) (by simp)
  | succ d ih =>
    rw [treeRoot, treeRoot]
    have ht := Nat.pow_succ 2 d
    rw [ih k (fun i _ _ => h i (by omega) (by omega)),
      ih (k + 2^d) (fun i _ _ => h i (by omega) (by omega))]

theorem refines (h : Handles Release) (w : Trace) (hv : h.Valid schedule w) :
    PanZk.Bushel.AnonymousGuardianRecovery.Valid (statement h w) (witness h w) := by
  let p := (witness h w).toPolicy
  have hs : h.secret.scope.vals w = p.scope := hv.scope
  have hr : h.secret.lane.val w = walletLane p.scope (h.statement.claimLane.val w) :=
    hv.round.trans (by rw [hs])
  have ho : ∀ i < 8, Valid w (p.scope.getD 0 0#64) (p.scope.getD 1 0#64)
      (h.secret.lane.val w) (h.slots i).opening := by
    intro i hi
    rw [← hs, ← scopeWord_val _ _ 0 (by decide), ← scopeWord_val _ _ 1 (by decide)]
    exact (hv.slots i hi).opening
  refine ⟨WVec.vals_length _ _, WVec.vals_length _ _, WVec.vals_length _ _, hv.bitmap, hv.gate, hv.distinct,
    hv.policy.trans ?_, hv.charter, ?_⟩
  · refine congrArg (computeGuardianPolicyRoot _ 8 _) (tree_congr 3 0 ?_)
    intro i _ hi
    have hslot := hv.slots i hi
    have o := ho i hi
    rw [hslot.leaf, o.header, Release.header, o.chainEq, o.epochEq]
    rfl
  · intro i hi
    have o := ho i hi
    refine ⟨WVec.vals_length _ _, WVec.vals_length _ _, o.member, rfl, WVec.vals_length _ _,
      WVec.vals_length _ _, o.index, fun _ _ => WVec.vals_length _ _, ?_⟩
    intro ha
    refine ((hv.slots i hi).release ha).trans (o.root.trans ?_)
    rw [Release.root, o.chainEq, o.epochEq, hr]
    rfl

#assert_std_axioms tree_congr refines

end Guardian.Pqtr16

/-- The public words of the actual emitted key, with a private witness for
the same policy, gate, schedule and response relation used by Bushel. -/
theorem pqtr16GuardianRecoveryCircuit_sound {pub : Words} {w : Trace}
    (hsat : pqtr16GuardianRecoveryCircuit.Sat pub w) :
    ∃ s v, pub = PanZk.Bushel.AnonymousGuardianRecovery.Statement.words s ∧
      PanZk.Bushel.AnonymousGuardianRecovery.Valid s v := by
  obtain ⟨hpub, hv⟩ := SlabM.run_sound (recoveryBody_sound w Guardian.Pqtr16.schedule) hsat
  let h := (SlabM.buildWith pqtr16GuardianRecoveryBody).1
  exact ⟨Guardian.Pqtr16.statement h w, Guardian.Pqtr16.witness h w, hpub, Guardian.Pqtr16.refines h w hv⟩

#assert_std_axioms pqtr16GuardianRecoveryCircuit_sound

open PanZk.Bushel.AnonymousGuardianRecovery (Statement Witness statement_inj)

/-- For a statement supplied by the receiver, the private relation holds
at that exact statement. Neither the digest split nor the lane is existential. -/
theorem pqtr16_refines_statement (s : Statement) (hlen : s.policy.length = 7) {w : Trace}
    (h : pqtr16GuardianRecoveryCircuit.Sat s.words w) :
    ∃ v : Witness, PanZk.Bushel.AnonymousGuardianRecovery.Valid s v := by
  obtain ⟨t, v, he, hv⟩ := pqtr16GuardianRecoveryCircuit_sound h
  have ht : t.policy.length = 7 := by rw [hv.policy]; rfl
  rw [statement_inj hlen ht he]
  exact ⟨v, hv⟩

#assert_std_axioms pqtr16_refines_statement

#guard pqtr16GuardianRecoveryCircuit.pubIoWords == List.range 15


/-! ## Concrete traces

TurboSHAKE256 (domain 31) and Keccak-256 outputs of a separate implementation. Supply the
public words and private inputs, schedule the remaining words from the rows, and evaluate
every row. The invalid cases include the recomputed hashes of the changed input.
-/

namespace NamingExamples

open Dsig.Compiler.SlabCall

abbrev Inputs := List (Nat × Word)

def put {n : Nat} (v : WVec n) (xs : Words) : Inputs := v.indices.zip xs

/-- Return the number of unsatisfied rows. Missing definitions or unexpected row
families make the test fail separately. -/
def failures (c : SlabCircuit) (inputs : Inputs) : Option Nat := do
  guard (c.mulRows.isEmpty && c.blocks.isEmpty && c.shoutReads.isEmpty && c.shoutTables.isEmpty)
  let C : Circuit := ⟨c, []⟩
  let ids := inputs.map Prod.fst
  let order := C.schedule ids
  guard (C.runOkFast (fun _ => none) ids order)
  let initial := inputs.foldl (fun a p => a.setIfInBounds p.1 p.2) (Array.replicate c.numWords 0#64)
  let trace ← C.ix.exec (fun _ => none) order initial
  let w := fun i => trace.getD i 0#64
  return c.andRows.countP fun r => (r.a.eval w &&& r.b.eval w) ^^^ r.c.eval w != 0#64

/-- Same length 3, valid "bob" vs invalid "bo-". The syntax gadget's first eight
advice words are the byte-lane active masks. -/
def claimExample (bad : Bool) : Option Nat :=
  let (h, c) := SlabM.buildWith preonboardClaimBody
  let origin : Words := [42,43,44,45]
  let tag : Words := [77,78,79,80]
  let handle : Words := (if bad then 0x2d6f62 else 0x626f62) :: List.replicate 7 0
  let salt : Words := [11,12,13,14]
  let policy : Words := if bad then
    [0x58a81c85db0e56d7, 0xaf7b41bfcf468335, 0xd4f3a420c8eb9170, 0xfac3027e896f71a4, 0x9c63f0607aaa6892, 0x861dde2e183dd779, 0x2dde] else
    [0x71735167366ed414, 0x15461d3d62e23f52, 0x60cc70d4c82566df, 0x61176a6c2720d585, 0x9bd1316d7a5602a2, 0xacbf0d245f2c5494, 0x1ad0]
  let nf : Words := if bad then
    [0xf4d6e261b20d095f, 0x6900339e5e00f030, 0x99020e815f2aca61, 0x480bc0c110f24971] else
    [0x3e66e03662a8d265, 0x8ab17c77f548b5a8, 0xfb41a3c8f3fafd98, 0xc441607ff8b9281d]
  let fact : Words := if bad then
    [0x3affcabc0102fc11, 0xd19047c1753bb0fd, 0x87c6a63b936f51c7, 0xaee86c2a6663a31d] else
    [0x1b054032dd2f60ad, 0xdaaaaf7f0e0e594, 0xa379cede5ef51cd3, 0x730b0d845c94ae3d]
  let act := h.senderSalt.indices.getLast?.getD 0 + 1
  failures c (put h.claimPolicyCommit policy ++ put h.tagDigest32 tag ++
    put h.ekRDigest [1,2,3,4] ++ put h.newPrincipalPin [5,6,7,8] ++ put h.claimNullifier nf ++
    put h.originHostDigest origin ++ [(h.len.idx, 3#64)] ++
    put h.canonHandleWords handle ++ put h.senderSalt salt ++ put h.notaryFactDigest fact ++
    (List.range 8).map fun i => (act + i, if i = 0 then 0x010101 else 0))

/-- Vectors for distinct and repeated roots. The second
case recomputes the entire tree and both public digests. -/
def recoveryExample {α : Type} (body : SlabM (Handles α)) (duplicate : Bool)
    (outputs : Words × Words) (root : Nat → Words) (advice : Nat → α → Inputs) : Option Nat :=
  let (h, c) := SlabM.buildWith body
  let source := fun i : Nat => if duplicate && i == 2 then 0 else i
  failures c (put h.statement.guardianPolicyRoot outputs.1 ++ put h.statement.charterDigest outputs.2 ++
    [(h.statement.claimLane.idx, 701), (h.secret.gateSpec.idx, 3), (h.secret.activeMask.idx, 0x85)] ++
    put h.charterSalt [30,31,32,33] ++ put h.home [10,20,30,40,50,60,0x1234] ++
    put h.address [5,6,7,8] ++ (List.range 8).flatMap fun i =>
      let slot := h.slots i
      put slot.guardianRoot (root (source i)) ++ put slot.leafSalt [BitVec.ofNat 64 (20+i),21,22,23] ++
        advice (source i) slot.opening.witness)

def directRoot : Nat → Words
  | 0 => [0xdd13a829683314c1,0x22422664efe8a047,0x10db5a1f6bafff2,0x4c9d36121b2bde6d]
  | 2 => [0x91b94d92e4f1960c,0xccdaa7973fa196bd,0x66fa847322c4023,0x14a2b3b941ca06f2]
  | 7 => [0x4edbb7b0091eb38,0x42a0c1aec8d50098,0xb1d31a5b8811657d,0xb95f584677322701]
  | i => [BitVec.ofNat 64 (1+i),0,0,0]

def directExample (duplicate : Bool) : Option Nat :=
  let outputs : Words × Words := if duplicate then
    ([0xc4caf6d03180bbbc,0xccee2db687cc00e3,0xe775bf9fa974e7ac,0xc44716fc7b636f9a,0x14c07a2b7d899a1d,0xfad20eea8da0c1d,0x3faf],
     [0x9457026348ff359,0xe8a9ef11461794d4,0x9ad99c033c02c21a,0x3dfad16e614d8c39,0xdf87a11c737bb303,0xeab7ddac5a622b8e,0x1a0e]) else
    ([0xdf7c97959b1b6a85,0x56bd91f26c0a7d0e,0xad3b5d6854456313,0xe49594b6089c52f4,0x8072f8ec95a6b043,0xdf749eed97a5835d,0x50c9],
     [0x91f88b375c18df1a,0x8b2a238c2be7f6c1,0x1d14e0df614f00da,0x64d15ce504b2399b,0x13decc32f6da73e6,0x4366d212c9c810ab,0x379d])
  recoveryExample anonGuardianRecoveryBody duplicate outputs directRoot
    (fun i v => put v [BitVec.ofNat 64 (1+i),2,3,4])

def pqtrRoot : Nat → Words
  | 0 => [0x5a5982c7954e07dc,0x93487fe30a41853,0x29306ed60b278cd3,0xf9c0b85cf2b8da8d]
  | 2 => [0xb526cabfa29b9c5a,0x5867719c1e42bb00,0x831b7de15a153273,0x8908d394bfbcb8d9]
  | 7 => [0x34d466241568612,0xcd266fdece9a6a5,0xd671e3be6e8ad321,0x2fe9f93cf65b5dc3]
  | i => [BitVec.ofNat 64 (1+i),0,0,0]

def pqtrExample (duplicate wrongIndex : Bool) : Option Nat :=
  let outputs : Words × Words := if duplicate then
    ([0x7e5c31c016f14617,0x8a422d084e79131c,0xee770eeaab96c396,0xb0bba1a40807e595,0x2377c702d558606,0xa024fa0ed7d33360,0xae28],
     [0x95b1f838ac3d3e19,0xec81b65f9d3dfe5,0xac2b67116f3e9e32,0x29f2038031514d39,0x388eaec79409e9f,0xdcf4bdb9f80922ac,0x73d]) else
    ([0x147e9a24ea7511ac,0xe18e34f92abcc31b,0xbb5b3ac798df5baa,0xc93a52cdf31bc310,0x4d6f9126b9c14773,0xf4fbf8f08c2f981c,0xc35c],
     [0x918ecb8a3e1bd748,0x33b9d66aed13a68c,0x7369077b03d445d5,0x8a44793f4035977,0x88981abaf0682a0c,0xc345b6892e9e7bd3,0x9da1])
  recoveryExample pqtr16GuardianRecoveryBody duplicate outputs pqtrRoot fun i r =>
    [(r.member.idx, BitVec.ofNat 64 (100+i)), (r.index.idx, if wrongIndex && i == 0 then 12 else 13)] ++
      put r.seed [BitVec.ofNat 64 (1+i),2,3,4,5,6,7,8] ++ put r.keyHash [9,10,11,12] ++
      (List.range 4).flatMap fun j => put (r.siblings j) [BitVec.ofNat 64 (j+40),41,42,43]

#guard directExample false == some 0
#guard directExample true == some 1
#guard pqtrExample false false == some 0
#guard pqtrExample true false == some 1
#guard (pqtrExample false true).any (· > 0)

#guard claimExample false == some 0
#guard claimExample true == some 1
end NamingExamples

end Dreggference.ObliviousNaming
