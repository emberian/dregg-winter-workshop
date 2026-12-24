-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ShieldedDispatch
import PanZk.WitnessedCall.ValueCommitGadgets

/-!
# A provider's credit, in a note that says nothing of it

A cleared cell of `ShieldedDispatch` owes each provider what its plan is worth at the prices. The provider makes a `DRGPOOL5` note of it, and
proves `creditCircuit` for the digest of its port, the prices and the note's commitment: the note's amount is what the plan behind that digest is
worth. Nobody else learns the plan, the amount or the owner.

* `creditCircuit_sound`: a satisfying trace has the seven words of a port of that digest, and a note of that commitment whose amount is the
  cells of the port at the prices.
* `seal_words`: the seal of the dispatch circuits, over a prime field, and the one here, over words, are one function.
* `credit_is_the_plans`: so with an accepted dispatch the amount is the credit of the provider's own plan in it, the one its credits add up to the
  demand's worth with, or the seal has one digest for the two openings that the two proofs have of this port.
-/

namespace PanZk.Zkvm.SolanaSquared.DispatchCredit

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabKeccak (le8 byteOf turboShake256Block50 turboShakeOut emitTurboShake12Commit commitPubWords turboShake12Commit_sound
  limbOfBytes limbOfBytes_bit padBlockByte blockBit byteAt)
open PanZk.Pool.PoolSpend (hash32Lo poolDomain)
open PanZk.Pool.Pool5Spend (note5Tag note5Words note5Commit)

set_option autoImplicit false

abbrev Word := BitVec 64

/-! ## The circuit -/

/-- One block of the seal, with its fifty bytes as seven words. -/
def seal50W {n : Nat} (pfx : List UInt8) (msg : WVec n) (domain : UInt8) : SlabM (WVec 7) :=
  ⟨fun s =>
    (⟨(commitPubWords s.nextWord).map WWord.mk, rfl⟩,
      { s with nextWord := s.nextWord + 326, rowsRev := (emitTurboShake12Commit s.nextWord pfx msg.indices domain).reverse ++ s.rowsRev }),
   fun _ => ⟨by simp, fun _ h => List.mem_append_right _ h, ⟨[], by simp⟩, fun _ h => h⟩⟩

@[simp] theorem seal50W_pub {n : Nat} (pfx : List UInt8) (msg : WVec n) (domain : UInt8) (s : SlabSt) :
    ((seal50W pfx msg domain).run s).2.pubIoRev = s.pubIoRev := rfl

theorem seal50W_sound (w : Nat → Word) {n : Nat} (pfx : List UInt8) (msg : WVec n) (domain : UInt8) :
    SlabSound w (seal50W pfx msg domain) fun d => d.vals w = turboShake256Block50 (pfx ++ (msg.vals w).flatMap le8) domain := ⟨by
  intro s sat
  have rows : ∀ r ∈ emitTurboShake12Commit s.nextWord pfx msg.indices domain, r.Sat w :=
    fun r hr => sat.1 r (List.mem_append_left _ (List.mem_reverse.2 hr))
  have h := turboShake12Commit_sound s.nextWord pfx msg.indices domain w rows
  rw [WVec.map_indices] at h
  rw [← h]
  simp [seal50W, WVec.vals, WWord.val, List.map_map, Function.comp_def]⟩

/-- `PORT_TAG`, the first word of a port's seal. -/
def portPfx : List UInt8 := le8 0x554302#64

structure Pub where
  /-- The epoch's two words and the provider's place. -/
  head : WVec 3
  price : WVec 6
  digest : WVec 7
  asset : WVec 4
  cm : WVec 4

def Pub.words (p : Pub) (w : Nat → Word) : List Word := p.head.vals w ++ (p.price.vals w ++ (p.digest.vals w ++ (p.asset.vals w ++ p.cm.vals w)))

/-- Add what cell `k` of the port is worth. -/
def partW (packed : WWord) (price : WVec 6) (k : Nat) (sum : WWord) : SlabM WWord := do
  let cell ← allocPrivWord
  emitRow ⟨packed.shift (.srl (UInt8.ofNat (3 * k))), SlabLin.const 7#64, cell.lin⟩
  let part ← allocPrivWord
  emitMulRow ⟨cell.lin, (price.words.getD k ⟨0⟩).lin, part.lin, SlabLin.zero⟩
  addNoOverflowW sum part

def creditBody (p : Pub) : SlabM Unit := do
  let port ← allocPrivVec 7
  let d ← seal50W portPfx (p.head ++w port) 0x1A
  assertEqVec d p.digest
  let zero ← allocPrivWord
  assertEqConstW zero 0#64
  let amount ← foldRangeM 6 zero (partW (port.words.getD 0 ⟨0⟩) p.price)
  let owner ← allocPrivVec 4
  let tag ← allocPrivVec 4
  assertZeroVec tag
  let salt ← allocPrivVec 3
  let cm ← turboShake1BlockW note5Tag (p.asset ++w (WVec.ofSingle amount ++w (owner ++w (tag ++w salt)))) poolDomain
  assertEqVec cm p.cm

def allocPub : SlabM Pub := do
  let head ← allocPubVec 3
  let price ← allocPubVec 6
  let digest ← allocPubVec 7
  let asset ← allocPubVec 4
  let cm ← allocPubVec 4
  return ⟨head, price, digest, asset, cm⟩

def creditM : SlabM Pub := do
  let p ← allocPub
  creditBody p
  return p

/-- Public: the epoch and the place (3 words), the prices (6), the port's digest (7), the asset (4) and the note's commitment (4). -/
def creditCircuit : SlabCircuit := SlabM.build creditM

/-! ## What it means -/

/-- What bus and period `k` have of a packed port: three bits. -/
def cellOf (packed : Word) (k : Nat) : Nat := packed.toNat / 2 ^ (3 * k) % 8

/-- What the first `n` cells are worth. -/
def due (packed : Word) (price : List Word) : Nat → Nat
  | 0 => 0
  | n + 1 => due packed price n + cellOf packed n * (price.getD n 0#64).toNat

/-- What a provider shows: a port of the digest, and a note of the commitment, whose amount is what the port is worth. -/
structure Credit (head price digest asset cm : List Word) where
  port : List Word
  owner : List Word
  salt : List Word
  amount : Word
  len : port.length = 7
  ownerLen : owner.length = 4
  saltLen : salt.length = 3
  opens : digest = turboShake256Block50 (portPfx ++ (head ++ port).flatMap le8) 0x1A
  worth : amount.toNat = due (port.getD 0 0#64) price 6
  note : cm = note5Commit asset amount owner (List.replicate 4 0#64) salt

theorem getD_vals {n : Nat} (v : WVec n) (w : Nat → Word) {k : Nat} (hk : k < n) : (v.words.getD k ⟨0⟩).val w = (v.vals w).getD k 0#64 := by
  have h : k < v.words.length := by rw [v.len_eq]; exact hk
  simp [WVec.vals, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem partW_sound (w : Nat → Word) (packed : WWord) (price : WVec 6) {k : Nat} (hk : k < 6) (sum : WWord) :
    SlabSound w (partW packed price k sum) fun r =>
      (r.val w).toNat = (sum.val w).toNat + cellOf (packed.val w) k * ((price.vals w).getD k 0#64).toNat := by
  unfold partW
  apply (allocPrivWord_sound w).step; intro cell _
  apply (emitRow_sound w _).step; intro _ hc
  apply (allocPrivWord_sound w).step; intro part _
  apply (emitMulRow_sound w _).step; intro _ hm
  refine (addNoOverflowW_sound w sum part).weaken fun r hr => ?_
  have cellEq : (cell.val w).toNat = cellOf (packed.val w) k := by
    have hu : (UInt8.ofNat (3 * k)).toNat = 3 * k := Dsig.Compiler.SlabKeccak.u8_toNat_ofNat _ (by omega)
    simp only [SlabAndRow.Sat, WWord.eval_shift, WWord.eval_lin, eval_const] at hc
    rw [eval_srl _ _ (by omega), hu, BitVec.xor_eq_zero_iff] at hc
    rw [← hc, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, cellOf]
    exact Nat.and_two_pow_sub_one_eq_mod _ 3
  simp only [SlabMul64Row.Sat, WWord.eval_lin, eval_zero, BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero] at hm
  rw [getD_vals price w hk] at hm
  rw [← hr, ← hm, cellEq]

theorem creditBody_sound (w : Nat → Word) (p : Pub) : SlabSound w (creditBody p) fun _ =>
    Nonempty (Credit (p.head.vals w) (p.price.vals w) (p.digest.vals w) (p.asset.vals w) (p.cm.vals w)) := by
  unfold creditBody
  apply (allocPrivVec_sound w 7).step; intro port _
  apply (seal50W_sound w _ _ _).step; intro d hd
  apply (assertEqVec_sound w _ _).step; intro _ he
  apply (allocPrivWord_sound w).step; intro zero _
  apply (assertEqConstW_sound w _ _).step; intro _ hz
  apply (foldRangeM_sound (w := w) 6 zero (partW (port.words.getD 0 ⟨0⟩) p.price)
    (fun n sum => (sum.val w).toNat = due ((port.vals w).getD 0 0#64) (p.price.vals w) n) (by rw [hz]; rfl) fun k sum hk hs =>
      (partW_sound w _ p.price hk sum).weaken fun r hr => by rw [hr, hs, getD_vals port w (by decide)]; rfl).step
  intro amount ha
  apply (allocPrivVec_sound w 4).step; intro owner _
  apply (allocPrivVec_sound w 4).step; intro tag _
  apply (assertZeroVec_sound w tag).step; intro _ ht
  apply (allocPrivVec_sound w 3).step; intro salt _
  apply (turboShake1BlockW_sound w _ _ _).step; intro cm hcm
  refine (assertEqVec_sound w _ _).weaken fun _ hn => ?_
  refine ⟨⟨port.vals w, owner.vals w, salt.vals w, amount.val w, port.vals_length w, owner.vals_length w, salt.vals_length w, ?_, ha, ?_⟩⟩
  · rw [← he, hd, WVec.vals_append]
  · rw [← hn, hcm]
    simp only [WVec.vals_append, WVec.vals_ofSingle, ht]
    simp only [note5Commit, note5Words, List.append_assoc]
    rfl

theorem creditM_sound (w : Nat → Word) : SlabSoundPub w creditM (fun p => p.words w) fun p =>
    Nonempty (Credit (p.head.vals w) (p.price.vals w) (p.digest.vals w) (p.asset.vals w) (p.cm.vals w)) where
  pub_map s := by
    simp [creditM, allocPub, creditBody, allocPubVec, Pub.words, foldRangeM_pubIoRev, partW]
  sound := by
    unfold creditM
    apply (show SlabSound w allocPub fun _ => True from ⟨fun _ _ => trivial⟩).step
    intro p _
    apply (creditBody_sound w p).step
    intro _ h
    exact SlabSound.pure w p h

/-- **A satisfying trace is a credit.** Nothing is assumed of the hash. -/
theorem creditCircuit_sound {head price digest asset cm : List Word} (h₁ : head.length = 3) (h₂ : price.length = 6) (h₃ : digest.length = 7)
    (h₄ : asset.length = 4) {w : Nat → Word} (sat : creditCircuit.Sat (head ++ (price ++ (digest ++ (asset ++ cm)))) w) :
    Nonempty (Credit head price digest asset cm) := by
  obtain ⟨hio, ok⟩ := SlabM.run_sound (creditM_sound w) sat
  generalize (creditM.run SlabSt.empty).1 = p at hio ok
  obtain ⟨e₁, hio⟩ := List.append_inj hio (by simp [h₁])
  obtain ⟨e₂, hio⟩ := List.append_inj hio (by simp [h₂])
  obtain ⟨e₃, hio⟩ := List.append_inj hio (by simp [h₃])
  obtain ⟨e₄, e₅⟩ := List.append_inj hio (by simp [h₄])
  rw [e₁, e₂, e₃, e₄, e₅]; exact ok

/-! ## One seal, two writings of it -/

open PanZk.WitnessedCall.Text (lanesOf perm_lane turboShake_eq squeeze_eq placed_bit)
open PanZk.Zkvm.SemVmTranscript (xorBytesFrom placed lane_xorBytesFrom)
open Dsig.Emit (KeccakState getLaneKs xorByteKs)
open Dsig.DarkCoord Dsig.DarkCoord.R1csBuilder Dsig.DarkCoord.Dispatch
open ShieldedDispatch

/-- The state of a sponge over one block, padded. -/
def padded (msg : List UInt8) (d : UInt8) : KeccakState := xorByteKs (xorByteKs (xorBytesFrom msg {} 0) msg.length d) 135 0x80

theorem byteAt_eq : ∀ (l : List UInt8) (n : Nat), byteAt l n = l.getD n 0
  | [], _ => by simp [byteAt]
  | b :: _, 0 => by simp [byteAt]
  | _ :: l, n + 1 => by simp [byteAt, byteAt_eq l n]

theorem padded_lane {msg : List UInt8} {d : UInt8} (h : msg.length < 136) {j : Nat} (hj : j < 25) :
    limbOfBytes (padBlockByte msg d) j = lanesOf (padded msg d) j := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  have e : padded msg d = xorBytesFrom [0x80] (xorBytesFrom [d] (xorBytesFrom msg {} 0) msg.length) 135 := rfl
  have z0 : getLaneKs {} j = 0 := by
    have : ∀ j < 25, getLaneKs {} j = 0 := by decide
    exact this j hj
  have l : getLaneKs (padded msg d) j = placed msg 0 j ^^^ placed [d] msg.length j ^^^ placed [0x80] 135 j := by
    rw [e, lane_xorBytesFrom _ _ _ (by simp) j hj, lane_xorBytesFrom _ _ _ (by simp; omega) j hj, lane_xorBytesFrom _ _ _ (by omega) j hj, z0,
      UInt64.zero_xor]
  have p₁ : (64 * j + z) / 8 = 8 * j + z / 8 := by omega
  have p₂ : (64 * j + z) % 8 = z % 8 := by omega
  rw [limbOfBytes_bit _ _ _ hz]
  simp only [lanesOf, l, UInt64.toBitVec_xor, BitVec.getLsbD_xor, placed_bit _ _ _ _ hz, blockBit, p₁, p₂, padBlockByte, UInt8.toNat_xor,
    Nat.testBit_xor, byteAt_eq]
  generalize 8 * j + z / 8 = p
  congr 1
  · congr 1
    · by_cases hp : p < msg.length
      · simp [hp]
      · simp [hp, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hp)]
    · by_cases hp : p = msg.length
      · subst hp; simp
      · have : ¬ (msg.length ≤ p ∧ p < msg.length + 1) := by omega
        simp [hp, this]
  · by_cases hp : p = 135
    · subst hp; simp
    · have : ¬ (135 ≤ p ∧ p < 135 + 1) := by omega
      simp [hp, this]

theorem out_lane {msg : List UInt8} {d : UInt8} (h : msg.length < 136) {j : Nat} (hj : j < 25) :
    turboShakeOut msg d j = lanesOf (Dsig.Emit.keccakP12 (padded msg d)) j :=
  perm_lane (limbOfBytes (padBlockByte msg d)) (padded msg d) (fun _ hk => padded_lane h hk) j hj

/-- Byte `t` of the digest. -/
theorem digest_byte {msg : List UInt8} {d : UInt8} (h : msg.length < 136) {t : Nat} (ht : t < 50) :
    ((Dsig.Emit.turboShake256List msg d 50).getD t 0).toNat = (turboShakeOut msg d (t / 8)).toNat / 2 ^ (8 * (t % 8)) % 256 := by
  have e : Dsig.Emit.turboShake256List msg d 50 = Dsig.Emit.squeezeByteList 50 0 (Dsig.Emit.keccakP12 (padded msg d)) := by
    rw [turboShake_eq, Nat.div_eq_of_lt h]; rfl
  rw [e, squeeze_eq _ _ _ (by decide), out_lane h (by omega), List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]
  simp only [Option.map_some, Option.getD_some, Nat.zero_add, lanesOf]
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have hs : ((t % 8 * 8).toUInt64).toNat % 64 = 8 * (t % 8) := by
    have : (t % 8 * 8).toUInt64.toNat = t % 8 * 8 := Nat.mod_eq_of_lt (by omega)
    rw [this]; omega
  rw [hs]; rfl

/-- Half `l` of seven words. -/
def halfOf (ws : List Word) (l : Nat) : Nat := (ws.getD (l / 2) 0#64).toNat / 2 ^ (32 * (l % 2)) % 2 ^ 32

theorem limbs_are_halves {msg : List UInt8} {d : UInt8} (h : msg.length < 136) {l : Nat} (hl : l < 13) :
    atNat (digestBytesToLimbs (Dsig.Emit.turboShake256List msg d 50)) l = halfOf (turboShake256Block50 msg d) l := by
  have b := fun t (ht : t < 50) => digest_byte (d := d) h ht
  generalize Dsig.Emit.turboShake256List msg d 50 = bytes at b ⊢
  have last : (turboShakeOut msg d 6 &&& 0xFFFF#64).toNat = (turboShakeOut msg d 6).toNat % 65536 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 16
  have small := fun m => (turboShakeOut msg d m).isLt
  have cases_ : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 := by omega
  rcases cases_ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [atNat, digestBytesToLimbs, List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil,
      List.cons_append, List.getD_cons_succ, List.getD_cons_zero, halfOf, turboShake256Block50, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul,
      Nat.reduceAdd, last]
    rw [b _ (by decide), b _ (by decide)]
    try rw [b _ (by decide), b _ (by decide)]
    simp only [Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reducePow]
    first
      | (have := small 0; omega) | (have := small 1; omega) | (have := small 2; omega) | (have := small 3; omega)
      | (have := small 4; omega) | (have := small 5; omega) | (have := small 6; omega)

/-- Two halves as a word. -/
def wordOf (p : Nat × Nat) : Word := BitVec.ofNat 64 (p.1 % 2 ^ 32 + 2 ^ 32 * (p.2 % 2 ^ 32))

theorem wordOf_bytes (p : Nat × Nat) : u32ToLeBytes p.1 ++ u32ToLeBytes p.2 = le8 (wordOf p) := by
  have v : (wordOf p).toNat = p.1 % 2 ^ 32 + 2 ^ 32 * (p.2 % 2 ^ 32) := by
    rw [wordOf, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have one : ∀ {m n : Nat}, m % 256 = n % 256 → UInt8.ofNat m = UInt8.ofNat n := fun h => by
    apply UInt8.toNat_inj.1; simpa [UInt8.toNat_ofNat'] using h
  simp only [u32ToLeBytes, le8, byteOf, v, List.cons_append, List.nil_append, List.cons.injEq, and_true, Nat.reduceMul, Nat.reducePow]
  refine ⟨one ?_, one ?_, one ?_, one ?_, one ?_, one ?_, one ?_, one ?_⟩ <;> omega

theorem pairs_bytes : ∀ l : List (Nat × Nat), (pairsFlat l).flatMap u32ToLeBytes = (l.map wordOf).flatMap le8
  | [] => rfl
  | p :: l => by
    simp only [pairsFlat, List.flatMap_cons, List.map_cons, pairs_bytes l, ← wordOf_bytes, List.append_assoc]

/-- The epoch and the place of a provider, as the credit's statement has them. -/
def headWords (epoch : List Nat) (slot : Nat) : List Word :=
  [wordOf (epoch.getD 0 0, epoch.getD 1 0), wordOf (epoch.getD 2 0, epoch.getD 3 0), wordOf (slot, 0)]

/-- **The seal of the dispatch is the seal of the credit.** -/
theorem seal_words (epoch : List Nat) (slot : Nat) {body : List (Nat × Nat)} (len : body.length = 7) {l : Nat} (hl : l < 13) :
    atNat (sealWordsNat (localHeaderNat epoch slot portTag) body) l =
      halfOf (turboShake256Block50 (portPfx ++ (headWords epoch slot ++ body.map wordOf).flatMap le8) 0x1A) l := by
  have bytes : (pairsFlat (localHeaderNat epoch slot portTag) ++ pairsFlat body).flatMap u32ToLeBytes =
      portPfx ++ (headWords epoch slot ++ body.map wordOf).flatMap le8 := by
    rw [List.flatMap_append, pairs_bytes, pairs_bytes, List.flatMap_append, ← List.append_assoc]
    congr 1
  have short : (portPfx ++ (headWords epoch slot ++ body.map wordOf).flatMap le8).length < 136 := by
    have eight : ∀ ws : List Word, (ws.flatMap le8).length = 8 * ws.length := fun ws => by
      induction ws with
      | nil => rfl
      | cons x ws ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons]; simp [le8]; omega
    rw [List.length_append, eight]
    simp [portPfx, le8, headWords, len]
  rw [← limbs_are_halves short hl, ← bytes]; rfl

/-! ## The credit is the plan's -/

theorem cells_of_plan {v : PlantVals} {q : Nat → Nat} (hb : v.bus ≤ 1) (hq : ∀ t < 3, q t < 8) :
    planInj v q < 2 ^ 32 ∧ ∀ t < 3, ∀ b < 2, planInj v q / 2 ^ (3 * (2 * t + b)) % 8 = puts v q t b := by
  have h0 := hq 0 (by decide)
  have h1 := hq 1 (by decide)
  have h2 := hq 2 (by decide)
  have hbus : v.bus = 0 ∨ v.bus = 1 := by omega
  constructor
  · rcases hbus with e | e <;> simp [planInj, injAdd, e] <;> omega
  · intro t ht b hb'
    obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
    all_goals rcases hbus with e | e <;> simp [planInj, injAdd, puts, e] <;> omega

/-- The words of the port that provider `i`'s proof opened. -/
noncomputable def portWords {a : Ask} {n : Nat} {plants ports : List (List Nat)} (A : Accepted a n plants ports) (i : Nat) (hi : i < n) : List Word :=
  (A.opening i hi).portBody.map wordOf

/-- **A credit is worth what the provider's own plan is.** `c` is what a satisfying trace of `creditCircuit` has for the digest `digest` of port `i`
of an accepted dispatch, at its prices. The note's amount is the plan's credit, which is the plan's part of the demand's worth
(`Dispatched.conserves`); or the seal has one digest for the port `c` opened and the port the provider's dispatch proof opened. -/
theorem credit_is_the_plans {a : Ask} {n : Nat} {plants ports : List (List Nat)} (A : Accepted a n plants ports) {i : Nat} (hi : i < n)
    {price digest asset cm : List Word} (same : ∀ t < 3, ∀ b < 2, ((price.getD (2 * t + b) 0#64).toNat : Int) = a.price t b)
    (named : ∀ l < 13, halfOf digest l = (ports.getD i []).getD l 0) (c : Credit (headWords a.epoch i) price digest asset cm) :
    (c.amount.toNat : Int) = credit (A.plant i) a.price (A.plan i) ∨
      (c.port ≠ portWords A i hi ∧ ∀ l < 13,
        halfOf (turboShake256Block50 (portPfx ++ (headWords a.epoch i ++ c.port).flatMap le8) 0x1A) l =
          halfOf (turboShake256Block50 (portPfx ++ (headWords a.epoch i ++ portWords A i hi).flatMap le8) 0x1A) l) := by
  have spec := Classical.choose_spec (localInst_sound _ (A.localWF hi) _ (A.parts i hi)).1
  have words := (localInst_sound _ (A.localWF hi) _ (A.parts i hi)).2.2
  obtain ⟨ok, runs, _, _, salts, shut⟩ := spec
  have len : (A.opening i hi).portBody.length = 7 := by
    have : (saltPairsNat (A.opening i hi).salts).length = 4 := by
      match h : (A.opening i hi).salts, (show (A.opening i hi).salts.length = 8 from salts) with
      | [_, _, _, _, _, _, _, _], _ => rfl
    simp [LocalOpen.portBody, this]
  by_cases e : c.port = portWords A i hi
  · left
    have plant : A.plant i = (A.opening i hi).plant := by simp [Accepted.plant, hi]
    have plan : A.plan i = (A.opening i hi).q := by simp [Accepted.plan, hi]
    have bus : (A.opening i hi).plant.bus ≤ 1 := ok.1
    obtain ⟨small, cells⟩ := cells_of_plan bus fun t ht => (runs t ht).1
    have first : (c.port.getD 0 0#64).toNat = planInj (A.opening i hi).plant (A.opening i hi).q := by
      rw [e]
      show (wordOf (planInj (A.opening i hi).plant (A.opening i hi).q, 0)).toNat = _
      rw [wordOf, BitVec.toNat_ofNat]
      have : planInj (A.opening i hi).plant (A.opening i hi).q < 2 ^ 32 := small
      omega
    have cell : ∀ t < 3, ∀ b < 2, cellOf (c.port.getD 0 0#64) (2 * t + b) = puts (A.opening i hi).plant (A.opening i hi).q t b := fun t ht b hb => by
      rw [cellOf, first]; exact cells t ht b hb
    rw [plant, plan, c.worth, credit_by_bus bus]
    have c0 := cell 0 (by decide) 0 (by decide)
    have c1 := cell 0 (by decide) 1 (by decide)
    have c2 := cell 1 (by decide) 0 (by decide)
    have c3 := cell 1 (by decide) 1 (by decide)
    have c4 := cell 2 (by decide) 0 (by decide)
    have c5 := cell 2 (by decide) 1 (by decide)
    have s0 := same 0 (by decide) 0 (by decide)
    have s1 := same 0 (by decide) 1 (by decide)
    have s2 := same 1 (by decide) 0 (by decide)
    have s3 := same 1 (by decide) 1 (by decide)
    have s4 := same 2 (by decide) 0 (by decide)
    have s5 := same 2 (by decide) 1 (by decide)
    simp only [Nat.reduceMul, Nat.reduceAdd] at c0 c1 c2 c3 c4 c5 s0 s1 s2 s3 s4 s5
    simp only [due, c0, c1, c2, c3, c4, c5, Int.natCast_add, Int.natCast_mul, s0, s1, s2, s3, s4, s5]
    simp only [Int.mul_comm (a.price _ _)]
    simp
  · refine .inr ⟨e, fun l hl => ?_⟩
    rw [← c.opens, named l hl, portWords, ← seal_words a.epoch i len hl]
    exact ((words l hl).symm.trans (shut l hl))

#assert_std_axioms creditCircuit_sound seal_words credit_is_the_plans

end PanZk.Zkvm.SolanaSquared.DispatchCredit
