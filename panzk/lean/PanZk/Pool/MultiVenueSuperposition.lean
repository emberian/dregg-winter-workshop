-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms
import PanZk.Pool.FlowCurve

/-!
# Cells of one size, and flow curves that do not say which market they are for

Two things on the wire told a filter what it was looking at before anything was opened: how long a sealed payload was, and
the `venue_id` that a flow order named in the clear. This module is of the framing that removes the first and of the
encoding that removes the second (`panzk-zkvm`, `solana_squared::venue_superposition`).

## Part A: cells of 2,496 bytes

A payload of at most `maxPayloadBytes = 2494` bytes goes into a cell of exactly `uniformCellBytes = 2496`: its length in two
bytes, least first, the payload, and zeros. The cell with no payload is cover traffic.

* `padToUniformCell_length`, `unpad_pad_exact`: every such payload gives a cell of that length, and comes back out of it.
* `canonical_padding_unique`: a cell that is accepted is the one cell of its payload. `unpad_rejects_altered_padding`: change
  a byte of the padding and the cell is refused, so no second cell opens to the same payload.
* `uniform_cell_length_indistinguishable`: under any cipher whose ciphertext is its plaintext and a tag, the frames of two
  payloads have the same fields of the same widths and the same length. `unpadded_frame_length_reveals_payload_length`:
  without the cell, two frames have one length exactly when their payloads do.
* `uniform_cell_keystream_view_hiding_bijection`: under a keystream drawn from all strings of 2,496 bytes, the keystreams
  that take the one payload to a ciphertext go one to one to those that take the other to it.

What is not said here: that the cipher of the envelope is such a keystream to whoever lacks its key. That is the cipher's
own assumption. A payload over 2,494 bytes has no cell.

## Part B: `V` venues in one ring element

The 128 ticks of a side are cut into `V` blocks of `ticksPerSide V = 128 / V` for `V` of 1, 2, 4, 8 or 16. A trader for venue
`v` writes its steps into block `v` and zero elsewhere (`embedVenue`), under the one key of the epoch.

* `venue_selector_one_hot`, `superpositionOrderSat_sound`: an order that satisfies the spend relation with a selector of
  bits that add up to one has exactly one venue, the schedule of every other venue is zero, the escrow is the one that the
  spend relation funds, and the ciphertext decrypts to that schedule. `superpositionOrderSat_complete`: a trader with a
  funded note makes such an order for any venue and any schedule.
* `embedVenue_total_buy`, `embedVenue_total_sell`: the lots of the wide schedule are the lots of its one venue, so one
  escrow covers the order and the other `V - 1` venues ask for nothing.
* `superposition_zero_cross_venue_interference`: an order for one venue adds zero at every tick of another.
* `superposition_extracts_exact_per_venue_excess_demand`: the sum of a batch of such ciphertexts less one combined partial
  decryption, rounded, is the sum of the schedules, and its block `v` is the demand and supply of the orders for `v`, for
  every `v` at once. The premises are that each ciphertext decrypts with a noise, that the noises and the flood of the
  partial decryption add up to less than half of `Δ`, and that no step of the sum is above `2 ^ 38` lots.
* `order_decrypts`, `superpositionOrderSat_decrypts`: an order that satisfies the spend relation is such a ciphertext, with
  the noise `orderNoise` of its witness. `passed_batch_extracts_exact_per_venue_excess_demand`: so a batch of orders that
  passed opens to every venue's demand and supply, under the two bounds alone.
* `superposition_hides_target_venue`: with the mask of an order drawn from all of `R_q`, the masks under which an order for
  one venue is a given ciphertext go one to one to the masks under which an order for another venue, or one that asks for
  nothing, is that ciphertext; and the shares of the key that fewer seats than the threshold hold are the shares of any key.

What is not said here: that the mask `⟨b, r⟩ + e₂` of a real ciphertext is to be told from a uniform one only by solving
Module-LWE. The theorem is of the two steps around that one. Nor that the escrow commitment hides its note: that is the
pool's. And once a batch is opened the demand and supply of each venue are public, so a venue with one order in a batch
shows it (`PanZk.Pool.AmbientFlowPrivacy`).
-/

namespace PanZk.Pool.MultiVenueSuperposition

open PanZk.Pool.FlowCurve
open PanZk.Pool.Pool5Spend (note5Commit)

set_option autoImplicit false

/-! ## Part A. Cells of one size -/

abbrev Byte := BitVec 8

/-- Bytes of every cell. -/
def uniformCellBytes : Nat := 2496

/-- Bytes of the longest payload that a cell holds: the cell less the two bytes of its length. -/
def maxPayloadBytes : Nat := 2494

/-- The cell of a payload: its length, least byte first, the payload, and zeros to the end. -/
def padToUniformCell (p : List Byte) : List Byte :=
  BitVec.ofNat 8 (p.length % 256) :: BitVec.ofNat 8 (p.length / 256) ::
    (p ++ List.replicate (maxPayloadBytes - p.length) 0)

/-- The payload of a cell, when the cell is one that `padToUniformCell` makes. -/
def unpadUniformCell : List Byte → Option (List Byte)
  | b0 :: b1 :: body =>
    if body.length = maxPayloadBytes ∧ b0.toNat + 256 * b1.toNat ≤ maxPayloadBytes ∧
        body.drop (b0.toNat + 256 * b1.toNat) =
          List.replicate (maxPayloadBytes - (b0.toNat + 256 * b1.toNat)) 0 then
      some (body.take (b0.toNat + 256 * b1.toNat))
    else none
  | _ => none

private theorem unpad_cons_cons (b0 b1 : Byte) (body : List Byte) :
    unpadUniformCell (b0 :: b1 :: body) =
      if body.length = maxPayloadBytes ∧ b0.toNat + 256 * b1.toNat ≤ maxPayloadBytes ∧
          body.drop (b0.toNat + 256 * b1.toNat) =
            List.replicate (maxPayloadBytes - (b0.toNat + 256 * b1.toNat)) 0 then
        some (body.take (b0.toNat + 256 * b1.toNat))
      else none := rfl

/-- The cell that carries nothing: cover traffic. -/
def chaffCell : List Byte := padToUniformCell []

private theorem length_prefix_decodes {n : Nat} (h : n ≤ maxPayloadBytes) :
    (BitVec.ofNat 8 (n % 256)).toNat + 256 * (BitVec.ofNat 8 (n / 256)).toNat = n := by
  unfold maxPayloadBytes at h
  simp only [BitVec.toNat_ofNat]
  omega

theorem padToUniformCell_length (p : List Byte) (h : p.length ≤ maxPayloadBytes) :
    (padToUniformCell p).length = uniformCellBytes := by
  unfold padToUniformCell uniformCellBytes
  unfold maxPayloadBytes at h ⊢
  simp only [List.length_cons, List.length_append, List.length_replicate]
  omega

/-- **A payload comes back out of its cell.** -/
theorem unpad_pad_exact (p : List Byte) (h : p.length ≤ maxPayloadBytes) :
    unpadUniformCell (padToUniformCell p) = some p := by
  have hlen : (p ++ List.replicate (maxPayloadBytes - p.length) (0 : Byte)).length = maxPayloadBytes := by
    rw [List.length_append, List.length_replicate]; omega
  have hdrop : (p ++ List.replicate (maxPayloadBytes - p.length) (0 : Byte)).drop p.length =
      List.replicate (maxPayloadBytes - p.length) 0 := List.drop_left' rfl
  have htake : (p ++ List.replicate (maxPayloadBytes - p.length) (0 : Byte)).take p.length = p :=
    List.take_left' rfl
  unfold padToUniformCell
  rw [unpad_cons_cons, length_prefix_decodes h, ite_eq_left ⟨hlen, h, hdrop⟩, htake]

/-- **An accepted cell is the cell of its payload**, and of no other bytes: there is one cell to a payload. -/
theorem canonical_padding_unique (c p : List Byte) (h : unpadUniformCell c = some p) :
    c = padToUniformCell p ∧ p.length ≤ maxPayloadBytes := by
  match c, h with
  | [], h => exact absurd h (by simp [unpadUniformCell])
  | [_], h => exact absurd h (by simp [unpadUniformCell])
  | b0 :: b1 :: body, h =>
    rw [unpad_cons_cons] at h
    split at h
    · rename_i hc
      obtain ⟨hlen, hn, hdrop⟩ := hc
      have hp : p = body.take (b0.toNat + 256 * b1.toNat) := (Option.some.inj h).symm
      have hpl : p.length = b0.toNat + 256 * b1.toNat := by
        rw [hp, List.length_take]; omega
      refine ⟨?_, by omega⟩
      have h0 := b0.isLt
      have h1 := b1.isLt
      have e0 : BitVec.ofNat 8 (p.length % 256) = b0 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        omega
      have e1 : BitVec.ofNat 8 (p.length / 256) = b1 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        omega
      unfold padToUniformCell
      rw [e0, e1, hpl, ← hdrop, hp, List.take_append_drop]
    · exact absurd h (by simp)

theorem padToUniformCell_injective {p p' : List Byte} (h : p.length ≤ maxPayloadBytes)
    (h' : p'.length ≤ maxPayloadBytes) (e : padToUniformCell p = padToUniformCell p') : p = p' := by
  have a := unpad_pad_exact p h
  rw [e, unpad_pad_exact p' h'] at a
  exact (Option.some.inj a).symm

/-- **A cell with its padding changed is refused.** A cell that has the length and the payload of `p`'s and is not `p`'s
opens to nothing: the bytes behind the payload are not somebody's to choose. -/
theorem unpad_rejects_altered_padding (p c : List Byte) (hp : p.length ≤ maxPayloadBytes)
    (hpre : c.take (p.length + 2) = (padToUniformCell p).take (p.length + 2)) (hne : c ≠ padToUniformCell p) :
    unpadUniformCell c = none := by
  cases hc : unpadUniformCell c with
  | none => rfl
  | some p' =>
    obtain ⟨hcp, hp'⟩ := canonical_padding_unique c p' hc
    exfalso
    apply hne
    rw [hcp] at hpre ⊢
    unfold padToUniformCell at hpre
    simp only [List.take_succ_cons, List.cons.injEq] at hpre
    obtain ⟨e0, e1, erest⟩ := hpre
    have hlen : p'.length = p.length := by
      have t0 := congrArg BitVec.toNat e0
      have t1 := congrArg BitVec.toNat e1
      simp only [BitVec.toNat_ofNat] at t0 t1
      unfold maxPayloadBytes at hp hp'
      omega
    have hpp : p' = p := by
      have a : (p' ++ List.replicate (maxPayloadBytes - p'.length) (0 : Byte)).take p.length = p' :=
        List.take_left' hlen
      have b : (p ++ List.replicate (maxPayloadBytes - p.length) (0 : Byte)).take p.length = p :=
        List.take_left' rfl
      exact a.symm.trans (erest.trans b)
    rw [hpp]

/-! ### What is on the wire around a cell -/

/-- Bytes of the tag that the cipher of an envelope adds. -/
def aeadTagBytes : Nat := 16

/-- Bytes of a blinded ticket token, when an envelope carries one. -/
def blindTokenBytes : Nat := 84

/-- Bytes of an envelope's committee header: one `c₁` for all, and a wrap for each of `n` seats, of 10 bytes when at least 16
seats open an envelope and of 24 below. -/
def ggmHeaderBytes (n t : Nat) : Nat := 1792 + n * (if 16 ≤ t then 10 else 24)

/-- The widths of a frame's fields in the order of the wire: a mark, the epoch, the slab, the ticket, whether a token follows,
the token, the length of what is sealed, the committee header, and the sealed body. -/
def frameLayout (n t : Nat) (token : Bool) (bodyBytes : Nat) : List Nat :=
  [8, 8, 4, 4, 1, if token then blindTokenBytes else 0, 4, ggmHeaderBytes n t, bodyBytes]

def frameBytes (n t : Nat) (token : Bool) (bodyBytes : Nat) : Nat :=
  (frameLayout n t token bodyBytes).sum

/-- Bytes of every frame that carries a cell, for a committee of `n` of which `t` open. -/
def uniformFrameBytes (n t : Nat) (token : Bool) : Nat :=
  29 + (if token then blindTokenBytes else 0) + ggmHeaderBytes n t + (uniformCellBytes + aeadTagBytes)

/-- **Two payloads in cells give frames that differ in no width.** `seal₁` and `seal₂` are the cipher under the keys of the
two envelopes, of which nothing is asked but that a ciphertext is as long as its plaintext and a tag. A bounty, an intent and
a cell of cover have the same fields of the same widths, and the same number of bytes. -/
theorem uniform_cell_length_indistinguishable (n t : Nat) (token : Bool)
    (seal₁ seal₂ : List Byte → List Byte)
    (h₁ : ∀ m, (seal₁ m).length = m.length + aeadTagBytes)
    (h₂ : ∀ m, (seal₂ m).length = m.length + aeadTagBytes)
    (p₁ p₂ : List Byte) (hp₁ : p₁.length ≤ maxPayloadBytes) (hp₂ : p₂.length ≤ maxPayloadBytes) :
    frameLayout n t token (seal₁ (padToUniformCell p₁)).length =
        frameLayout n t token (seal₂ (padToUniformCell p₂)).length ∧
      frameBytes n t token (seal₁ (padToUniformCell p₁)).length = uniformFrameBytes n t token ∧
      frameBytes n t token (seal₂ (padToUniformCell p₂)).length = uniformFrameBytes n t token := by
  have e₁ : (seal₁ (padToUniformCell p₁)).length = uniformCellBytes + aeadTagBytes := by
    rw [h₁, padToUniformCell_length p₁ hp₁]
  have e₂ : (seal₂ (padToUniformCell p₂)).length = uniformCellBytes + aeadTagBytes := by
    rw [h₂, padToUniformCell_length p₂ hp₂]
  rw [e₁, e₂]
  refine ⟨rfl, ?_, ?_⟩ <;>
    (simp only [frameBytes, frameLayout, uniformFrameBytes, List.sum_cons, List.sum_nil]; omega)

/-- **Without the cell the length of a frame is the length of its payload**: two frames are as long as each other exactly
when their payloads are. This is what a filter read before. -/
theorem unpadded_frame_length_reveals_payload_length (n t : Nat) (token : Bool)
    (seal₁ seal₂ : List Byte → List Byte)
    (h₁ : ∀ m, (seal₁ m).length = m.length + aeadTagBytes)
    (h₂ : ∀ m, (seal₂ m).length = m.length + aeadTagBytes) (p₁ p₂ : List Byte) :
    frameBytes n t token (seal₁ p₁).length = frameBytes n t token (seal₂ p₂).length ↔ p₁.length = p₂.length := by
  simp only [frameBytes, frameLayout, List.sum_cons, List.sum_nil, h₁, h₂]
  omega

/-! ### A cell under a keystream -/

def xorBytes (a b : List Byte) : List Byte := List.zipWith (· ^^^ ·) a b

/-- The keystream under which the cell `c₂` is the ciphertext that `ks` makes of `c₁`. -/
def shiftKeystream (c₁ c₂ ks : List Byte) : List Byte := xorBytes ks (xorBytes c₁ c₂)

private theorem byte_xor_shift (x y z : Byte) : y ^^^ (z ^^^ (x ^^^ y)) = x ^^^ z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

private theorem byte_xor_back (x y z : Byte) : (z ^^^ (x ^^^ y)) ^^^ (y ^^^ x) = z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

private theorem xor_shift : ∀ (a b k : List Byte), a.length = b.length → a.length = k.length →
    xorBytes b (xorBytes k (xorBytes a b)) = xorBytes a k
  | [], [], [], _, _ => rfl
  | x :: a, y :: b, z :: k, h1, h2 => by
    have ih := xor_shift a b k (by simpa using h1) (by simpa using h2)
    simp only [xorBytes, List.zipWith_cons_cons] at ih ⊢
    rw [ih, byte_xor_shift]
  | [], _ :: _, _, h1, _ => by simp at h1
  | _ :: _, [], _, h1, _ => by simp at h1
  | [], [], _ :: _, _, h2 => by simp at h2
  | _ :: _, _ :: _, [], _, h2 => by simp at h2

private theorem xor_back : ∀ (a b k : List Byte), a.length = b.length → a.length = k.length →
    xorBytes (xorBytes k (xorBytes a b)) (xorBytes b a) = k
  | [], [], [], _, _ => rfl
  | x :: a, y :: b, z :: k, h1, h2 => by
    have ih := xor_back a b k (by simpa using h1) (by simpa using h2)
    simp only [xorBytes, List.zipWith_cons_cons] at ih ⊢
    rw [ih, byte_xor_back]
  | [], _ :: _, _, h1, _ => by simp at h1
  | _ :: _, [], _, h1, _ => by simp at h1
  | [], [], _ :: _, _, h2 => by simp at h2
  | _ :: _, _ :: _, [], _, h2 => by simp at h2

/-- **Under a keystream of 2,496 bytes a cell says nothing of its payload.** For two payloads, `shiftKeystream` takes the
keystreams of the cell's length to themselves, one to one, and the second payload under the shifted keystream is the
ciphertext of the first under the given one. This needs the two plaintexts to be as long as each other, which the cell is
for: two payloads of different lengths have no ciphertext in common under any keystreams. -/
theorem uniform_cell_keystream_view_hiding_bijection (p₁ p₂ : List Byte)
    (hp₁ : p₁.length ≤ maxPayloadBytes) (hp₂ : p₂.length ≤ maxPayloadBytes) (ks : List Byte)
    (hks : ks.length = uniformCellBytes) :
    (shiftKeystream (padToUniformCell p₁) (padToUniformCell p₂) ks).length = uniformCellBytes ∧
      shiftKeystream (padToUniformCell p₂) (padToUniformCell p₁)
          (shiftKeystream (padToUniformCell p₁) (padToUniformCell p₂) ks) = ks ∧
      xorBytes (padToUniformCell p₂) (shiftKeystream (padToUniformCell p₁) (padToUniformCell p₂) ks) =
        xorBytes (padToUniformCell p₁) ks := by
  have l₁ := padToUniformCell_length p₁ hp₁
  have l₂ := padToUniformCell_length p₂ hp₂
  refine ⟨?_, ?_, ?_⟩
  · simp only [shiftKeystream, xorBytes, List.length_zipWith, l₁, l₂, hks, Nat.min_self]
  · exact xor_back _ _ ks (l₁.trans l₂.symm) (l₁.trans hks.symm)
  · exact xor_shift _ _ ks (l₁.trans l₂.symm) (l₁.trans hks.symm)

/-! ## Part B. `V` venues in the 256 steps of one ring element -/

/-- Price ticks that each of `V` venues has on a side. -/
def ticksPerSide (V : Nat) : Nat := 128 / V

/-- The numbers of venues that an epoch may have. -/
def VenueCount (V : Nat) : Prop := V = 1 ∨ V = 2 ∨ V = 4 ∨ V = 8 ∨ V = 16

def zeroSchedule : FlowStepSchedule := ⟨fun _ => 0, fun _ => 0⟩

/-- The steps of a venue's schedule in block `v` of a side, and zero in the other blocks. -/
def embedSteps (V v : Nat) (f : Fin 128 → Nat) : Fin 128 → Nat :=
  fun i =>
    if i.val / ticksPerSide V = v then
      f ⟨i.val % ticksPerSide V, Nat.lt_of_le_of_lt (Nat.mod_le _ _) i.isLt⟩
    else 0

/-- Block `v` of a side, read as the steps of a venue: its ticks first and zero behind them. -/
def extractSteps (V v : Nat) (f : Fin 128 → Nat) : Fin 128 → Nat :=
  fun j =>
    if h : j.val < ticksPerSide V ∧ v * ticksPerSide V + j.val < 128 then
      f ⟨v * ticksPerSide V + j.val, h.2⟩
    else 0

/-- What a trader for venue `v` encrypts: the venue's schedule in block `v`, and zero for every other venue. -/
def embedVenue (V v : Nat) (s : FlowStepSchedule) : FlowStepSchedule :=
  ⟨embedSteps V v s.buySteps, embedSteps V v s.sellSteps⟩

/-- Venue `v`'s part of what a batch opens to. -/
def extractVenue (V v : Nat) (w : FlowStepSchedule) : FlowStepSchedule :=
  ⟨extractSteps V v w.buySteps, extractSteps V v w.sellSteps⟩

def NarrowSteps (V : Nat) (f : Fin 128 → Nat) : Prop :=
  ∀ j : Fin 128, ticksPerSide V ≤ j.val → f j = 0

/-- A schedule on a venue's own ticks, the first `ticksPerSide V` of a side. -/
def Narrow (V : Nat) (s : FlowStepSchedule) : Prop :=
  NarrowSteps V s.buySteps ∧ NarrowSteps V s.sellSteps

private theorem sched_ext {s s' : FlowStepSchedule} (hb : s.buySteps = s'.buySteps)
    (hs : s.sellSteps = s'.sellSteps) : s = s' := by
  cases s; cases s'
  simp only at hb hs
  rw [hb, hs]

private theorem block_arith {V : Nat} (hV : VenueCount V) {v j : Nat} (hv : v < V)
    (hj : j < ticksPerSide V) :
    v * ticksPerSide V + j < 128 ∧ (v * ticksPerSide V + j) / ticksPerSide V = v ∧
      (v * ticksPerSide V + j) % ticksPerSide V = j := by
  rcases hV with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [ticksPerSide, Nat.reduceDiv] at hj ⊢; omega)

private theorem slot_arith {V : Nat} (hV : VenueCount V) {i : Nat} (hi : i < 128) :
    i / ticksPerSide V < V ∧ i % ticksPerSide V < ticksPerSide V ∧
      (i / ticksPerSide V) * ticksPerSide V + i % ticksPerSide V = i := by
  rcases hV with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [ticksPerSide, Nat.reduceDiv]; omega)

private theorem ticks_split {V : Nat} (hV : VenueCount V) {v : Nat} (hv : v < V) :
    ticksPerSide V ≤ 128 ∧ v * ticksPerSide V + ticksPerSide V ≤ 128 := by
  rcases hV with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [ticksPerSide, Nat.reduceDiv]; omega)

theorem extractSteps_embedSteps_same {V v : Nat} (hV : VenueCount V) (hv : v < V) (f : Fin 128 → Nat)
    (hf : NarrowSteps V f) : extractSteps V v (embedSteps V v f) = f := by
  funext j
  unfold extractSteps
  by_cases hj : j.val < ticksPerSide V
  · obtain ⟨hlt, hdiv, hmod⟩ := block_arith hV hv hj
    rw [dite_eq_left ⟨hj, hlt⟩]
    unfold embedSteps
    dsimp only
    rw [ite_eq_left hdiv]
    exact congrArg f (Fin.ext hmod)
  · rw [dite_eq_right (fun h => hj h.1)]
    exact (hf j (by omega)).symm

theorem extractSteps_embedSteps_other {V v v' : Nat} (hV : VenueCount V) (hv : v < V) (hne : v ≠ v')
    (f : Fin 128 → Nat) : extractSteps V v (embedSteps V v' f) = fun _ => 0 := by
  funext j
  unfold extractSteps
  by_cases h : j.val < ticksPerSide V ∧ v * ticksPerSide V + j.val < 128
  · rw [dite_eq_left h]
    unfold embedSteps
    dsimp only
    rw [ite_eq_right (by rw [(block_arith hV hv h.1).2.1]; exact hne)]
  · rw [dite_eq_right h]

private theorem extractSteps_add (V v : Nat) (f g : Fin 128 → Nat) (j : Fin 128) :
    extractSteps V v (fun t => f t + g t) j = extractSteps V v f j + extractSteps V v g j := by
  unfold extractSteps
  split <;> rfl

private theorem extractSteps_narrow (V v : Nat) (f : Fin 128 → Nat) : NarrowSteps V (extractSteps V v f) := by
  intro j hj
  unfold extractSteps
  rw [dite_eq_right (fun h => by omega)]

private theorem sumSchedules_cons (s : FlowStepSchedule) (ss : List FlowStepSchedule) :
    sumSchedules (s :: ss) =
      ⟨fun t => s.buySteps t + (sumSchedules ss).buySteps t,
       fun t => s.sellSteps t + (sumSchedules ss).sellSteps t⟩ := rfl

/-- Venue `v`'s part of a sum of schedules is the sum of their parts. -/
theorem extractVenue_sumSchedules (V v : Nat) : ∀ ws : List FlowStepSchedule,
    extractVenue V v (sumSchedules ws) = sumSchedules (ws.map (extractVenue V v))
  | [] => by
    apply sched_ext <;>
      (funext j; simp [extractVenue, extractSteps, sumSchedules])
  | w :: ws => by
    have ih := extractVenue_sumSchedules V v ws
    rw [List.map_cons, sumSchedules_cons, sumSchedules_cons, ← ih]
    apply sched_ext
    · funext j; exact extractSteps_add V v _ _ j
    · funext j; exact extractSteps_add V v _ _ j

theorem embedVenue_zero (V v : Nat) : embedVenue V v zeroSchedule = zeroSchedule := by
  apply sched_ext <;>
    (funext i; simp [embedVenue, embedSteps, zeroSchedule])

/-- **An order for one venue adds zero at every tick of another.** -/
theorem superposition_zero_cross_venue_interference {V v v' : Nat} (hV : VenueCount V) (hv : v < V)
    (hne : v ≠ v') (s : FlowStepSchedule) : extractVenue V v (embedVenue V v' s) = zeroSchedule :=
  sched_ext (extractSteps_embedSteps_other hV hv hne _) (extractSteps_embedSteps_other hV hv hne _)

theorem extractVenue_embedVenue {V v : Nat} (hV : VenueCount V) (hv : v < V) (s : FlowStepSchedule)
    (hs : Narrow V s) : extractVenue V v (embedVenue V v s) = s :=
  sched_ext (extractSteps_embedSteps_same hV hv _ hs.1) (extractSteps_embedSteps_same hV hv _ hs.2)

/-! ### One escrow for one venue -/

private def rangeSum (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => rangeSum g n + g n

private theorem rangeSum_congr {g g' : Nat → Nat} : ∀ n : Nat, (∀ i, i < n → g i = g' i) →
    rangeSum g n = rangeSum g' n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [rangeSum]
    rw [rangeSum_congr n (fun i hi => h i (by omega)), h n (by omega)]

private theorem rangeSum_zero {g : Nat → Nat} (n : Nat) (h : ∀ i, i < n → g i = 0) : rangeSum g n = 0 := by
  rw [rangeSum_congr (g' := fun _ => 0) n h]
  induction n with
  | zero => rfl
  | succ n ih => simp only [rangeSum, Nat.add_zero]; exact ih (fun i hi => h i (by omega))

private theorem rangeSum_add (g : Nat → Nat) (a : Nat) : ∀ n : Nat,
    rangeSum g (a + n) = rangeSum g a + rangeSum (fun i => g (a + i)) n
  | 0 => rfl
  | n + 1 => by
    show rangeSum g (a + n) + g (a + n) = rangeSum g a + (rangeSum (fun i => g (a + i)) n + g (a + n))
    rw [rangeSum_add g a n]; omega

private def stepAt (f : Fin 128 → Nat) (i : Nat) : Nat := if h : i < 128 then f ⟨i, h⟩ else 0

private theorem foldl_finRange_eq : ∀ (n : Nat) (f : Fin n → Nat),
    (List.finRange n).foldl (fun acc t => acc + f t) 0 =
      rangeSum (fun i => if h : i < n then f ⟨i, h⟩ else 0) n
  | 0, _ => rfl
  | n + 1, f => by
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
    simp only [List.foldl_cons, List.foldl_nil, rangeSum]
    rw [foldl_finRange_eq n (fun t => f t.castSucc)]
    have hc : rangeSum (fun i => if h : i < n then f (Fin.castSucc ⟨i, h⟩) else 0) n =
        rangeSum (fun i => if h : i < n + 1 then f ⟨i, h⟩ else 0) n :=
      rangeSum_congr n (fun i hi => by
        rw [dite_eq_left hi, dite_eq_left (by omega : i < n + 1)]; rfl)
    rw [hc, dite_eq_left (Nat.lt_succ_self n)]
    rfl

private theorem sumTicks_eq (f : Fin 128 → Nat) : sumTicks f = rangeSum (stepAt f) 128 :=
  foldl_finRange_eq 128 f

private theorem sumTicks_embedSteps {V v : Nat} (hV : VenueCount V) (hv : v < V) (f : Fin 128 → Nat)
    (hf : NarrowSteps V f) : sumTicks (embedSteps V v f) = sumTicks f := by
  obtain ⟨hT, hB⟩ := ticks_split hV hv
  have hblock : ∀ j, j < ticksPerSide V →
      stepAt (embedSteps V v f) (v * ticksPerSide V + j) = stepAt f j := by
    intro j hj
    obtain ⟨hlt, hdiv, hmod⟩ := block_arith hV hv hj
    unfold stepAt
    rw [dite_eq_left hlt, dite_eq_left (by omega : j < 128)]
    unfold embedSteps
    dsimp only
    rw [ite_eq_left hdiv]
    exact congrArg f (Fin.ext hmod)
  have hoff : ∀ i, i / ticksPerSide V ≠ v → stepAt (embedSteps V v f) i = 0 := by
    intro i hi
    unfold stepAt
    split
    · unfold embedSteps; dsimp only; rw [ite_eq_right hi]
    · rfl
  have hbelow : ∀ i, i < v * ticksPerSide V → i / ticksPerSide V ≠ v := by
    intro i hi e
    rcases hV with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [ticksPerSide, Nat.reduceDiv] at hi e; omega)
  have habove : ∀ i, i < 128 → v * ticksPerSide V + ticksPerSide V ≤ i → i / ticksPerSide V ≠ v := by
    intro i hi128 hi e
    rcases hV with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [ticksPerSide, Nat.reduceDiv] at hi e; omega)
  have hwide : rangeSum (stepAt (embedSteps V v f)) 128 = rangeSum (stepAt f) (ticksPerSide V) := by
    have e128 : 128 = v * ticksPerSide V + (ticksPerSide V + (128 - (v * ticksPerSide V + ticksPerSide V))) := by
      omega
    rw [e128, rangeSum_add, rangeSum_add,
      rangeSum_zero (v * ticksPerSide V) (fun i hi => hoff i (hbelow i hi)),
      rangeSum_congr (ticksPerSide V) hblock,
      rangeSum_zero (128 - (v * ticksPerSide V + ticksPerSide V)) (fun i hi => by
        have := habove (v * ticksPerSide V + (ticksPerSide V + i)) (by omega) (by omega)
        exact hoff _ this)]
    omega
  have hnarrow : rangeSum (stepAt f) 128 = rangeSum (stepAt f) (ticksPerSide V) := by
    have e128 : 128 = ticksPerSide V + (128 - ticksPerSide V) := by omega
    rw [e128, rangeSum_add,
      rangeSum_zero (128 - ticksPerSide V) (fun i hi => by
        unfold stepAt
        rw [dite_eq_left (by omega : ticksPerSide V + i < 128)]
        exact hf ⟨ticksPerSide V + i, by omega⟩ (by show ticksPerSide V ≤ ticksPerSide V + i; omega))]
    omega
  rw [sumTicks_eq, sumTicks_eq, hwide, hnarrow]

/-- **The buy lots of the wide schedule are the buy lots of its venue.** One escrow, as large as the venue's own schedule
asks, funds the order: the other venues ask for nothing. -/
theorem embedVenue_total_buy {V v : Nat} (hV : VenueCount V) (hv : v < V) (s : FlowStepSchedule)
    (hs : Narrow V s) : sumTicks (embedVenue V v s).buySteps = sumTicks s.buySteps :=
  sumTicks_embedSteps hV hv _ hs.1

theorem embedVenue_total_sell {V v : Nat} (hV : VenueCount V) (hv : v < V) (s : FlowStepSchedule)
    (hs : Narrow V s) : sumTicks (embedVenue V v s).sellSteps = sumTicks s.sellSteps :=
  sumTicks_embedSteps hV hv _ hs.2

/-! ### The selector of a venue -/

/-- What the spend relation asks of a selector beside the five products: every `sel v` is a bit, the bits add up to one,
and every step is its own product with the bit of its block, so that a step in a block that is not selected is zero. Among
natural numbers the sum alone says that one of them is one and the others zero; in the field of a circuit it says so of
bits, of which there are fewer than the field has elements. -/
structure VenueSelectorSat (V : Nat) (sel : Fin V → Nat) (wide : FlowStepSchedule) : Prop where
  sel_bool : ∀ v : Fin V, sel v * sel v = sel v
  sel_sum : ((List.finRange V).map sel).sum = 1
  buy_gated : ∀ (i : Fin 128) (v : Fin V), i.val / ticksPerSide V = v.val →
    wide.buySteps i = wide.buySteps i * sel v
  sell_gated : ∀ (i : Fin 128) (v : Fin V), i.val / ticksPerSide V = v.val →
    wide.sellSteps i = wide.sellSteps i * sel v

private theorem one_hot_of_sum {α : Type} (f : α → Nat) : ∀ l : List α, (l.map f).sum = 1 →
    ∃ a, a ∈ l ∧ f a = 1 ∧ ∀ b, b ∈ l → b ≠ a → f b = 0
  | [], h => by simp at h
  | x :: xs, h => by
    rw [List.map_cons, List.sum_cons] at h
    by_cases hx : f x = 0
    · obtain ⟨a, ha, ha1, hrest⟩ := one_hot_of_sum f xs (by omega)
      refine ⟨a, List.mem_cons_of_mem _ ha, ha1, fun b hb hne => ?_⟩
      rcases List.mem_cons.mp hb with hbx | hb'
      · rw [hbx]; exact hx
      · exact hrest b hb' hne
    · have hs : (xs.map f).sum = 0 := by omega
      have hall := List.sum_eq_zero_iff_forall_eq_nat.mp hs
      refine ⟨x, List.mem_cons_self, by omega, fun b hb hne => ?_⟩
      rcases List.mem_cons.mp hb with hbx | hb'
      · exact absurd hbx hne
      · exact hall (f b) (List.mem_map.mpr ⟨b, hb', rfl⟩)

private theorem embed_extract_steps {V : Nat} (hV : VenueCount V) {v : Nat} (f : Fin 128 → Nat)
    (hoff : ∀ i : Fin 128, i.val / ticksPerSide V ≠ v → f i = 0) :
    embedSteps V v (extractSteps V v f) = f := by
  funext i
  unfold embedSteps
  by_cases hi : i.val / ticksPerSide V = v
  · rw [ite_eq_left hi]
    obtain ⟨_, hm, hsum⟩ := slot_arith hV i.isLt
    have hval : v * ticksPerSide V + i.val % ticksPerSide V = i.val := by rw [← hi]; exact hsum
    unfold extractSteps
    dsimp only
    rw [dite_eq_left ⟨hm, by rw [hval]; exact i.isLt⟩]
    exact congrArg f (Fin.ext hval)
  · rw [ite_eq_right hi]
    exact (hoff i hi).symm

private theorem extract_off_steps {V : Nat} (hV : VenueCount V) {v' : Nat} (hv' : v' < V)
    (f : Fin 128 → Nat) (hzero : ∀ i : Fin 128, i.val / ticksPerSide V = v' → f i = 0) :
    extractSteps V v' f = fun _ => 0 := by
  funext j
  unfold extractSteps
  by_cases h : j.val < ticksPerSide V ∧ v' * ticksPerSide V + j.val < 128
  · rw [dite_eq_left h]
    exact hzero _ (block_arith hV hv' h.1).2.1
  · rw [dite_eq_right h]

/-- **A selector of bits that add up to one names one venue**, and the schedule is that venue's alone: it is the venue's
part put back into its block, the venue's part is on the venue's own ticks, and the part of every other venue is zero. -/
theorem venue_selector_one_hot {V : Nat} (hV : VenueCount V) {sel : Fin V → Nat} {wide : FlowStepSchedule}
    (h : VenueSelectorSat V sel wide) :
    ∃ v : Fin V, sel v = 1 ∧
      (∀ v' : Fin V, v' ≠ v → sel v' = 0 ∧ extractVenue V v'.val wide = zeroSchedule) ∧
      Narrow V (extractVenue V v.val wide) ∧
      wide = embedVenue V v.val (extractVenue V v.val wide) := by
  obtain ⟨v, _, hv1, hrest⟩ := one_hot_of_sum sel (List.finRange V) h.sel_sum
  have hoff : ∀ v' : Fin V, v' ≠ v → sel v' = 0 := fun v' hne => hrest v' (List.mem_finRange v') hne
  have hbuy : ∀ (i : Fin 128) (v' : Fin V), v' ≠ v → i.val / ticksPerSide V = v'.val →
      wide.buySteps i = 0 := by
    intro i v' hne hi
    have hg := h.buy_gated i v' hi
    rw [hoff v' hne, Nat.mul_zero] at hg
    exact hg
  have hsell : ∀ (i : Fin 128) (v' : Fin V), v' ≠ v → i.val / ticksPerSide V = v'.val →
      wide.sellSteps i = 0 := by
    intro i v' hne hi
    have hg := h.sell_gated i v' hi
    rw [hoff v' hne, Nat.mul_zero] at hg
    exact hg
  have hbuy' : ∀ i : Fin 128, i.val / ticksPerSide V ≠ v.val → wide.buySteps i = 0 := fun i hi =>
    hbuy i ⟨i.val / ticksPerSide V, (slot_arith hV i.isLt).1⟩ (fun e => hi (congrArg Fin.val e)) rfl
  have hsell' : ∀ i : Fin 128, i.val / ticksPerSide V ≠ v.val → wide.sellSteps i = 0 := fun i hi =>
    hsell i ⟨i.val / ticksPerSide V, (slot_arith hV i.isLt).1⟩ (fun e => hi (congrArg Fin.val e)) rfl
  refine ⟨v, hv1, fun v' hne => ⟨hoff v' hne, ?_⟩, ⟨extractSteps_narrow _ _ _, extractSteps_narrow _ _ _⟩, ?_⟩
  · exact sched_ext (extract_off_steps hV v'.isLt _ (fun i hi => hbuy i v' hne hi))
      (extract_off_steps hV v'.isLt _ (fun i hi => hsell i v' hne hi))
  · exact (sched_ext (embed_extract_steps hV _ hbuy') (embed_extract_steps hV _ hsell')).symm

/-- **The spend relation of a superposition order**: the `flowRank + 1` (`26`) products of `FlowOrderNttSat` on the wide schedule, with the
escrow's tag that of the selected venue and of that venue's own schedule, and the selector's constraints. -/
structure SuperpositionOrderSat (V : Nat)
    (aHat : Fin flowRank → CrtVecFlow) (bAggHat : CrtVecFlow) (collateralPerLot : Nat)
    (expectedAppTag : Fin V → FlowStepSchedule → List (BitVec 64))
    (escrowCm : List (BitVec 64)) (uDecomp : CrtVecFlow) (wDecomp : CrtPoly)
    (rRaw : Fin flowRank → Fin 256 → Int) (e1Tilde : Fin flowRank → Fin 256 → Int) (e2Tilde : Fin 256 → Int)
    (sel : Fin V → Nat) (wide : FlowStepSchedule) (note : EscrowNoteOpening) : Prop where
  selector : VenueSelectorSat V sel wide
  spend : ∀ v : Fin V, sel v = 1 →
    FlowOrderNttSat aHat bAggHat collateralPerLot
      (fun _ => expectedAppTag v (extractVenue V v.val wide))
      escrowCm uDecomp wDecomp rRaw e1Tilde e2Tilde wide note

/-- **Every order that passes names one venue, funds it with one escrow, and decrypts to it.** Under the key
`b̂ = Âᵀ ŝ + ê_pk` there is one venue `v` whose bit is set: the ciphertext carries `v`'s schedule in block `v` and zero for every
other venue, the escrow is the committed note with the tag of `v` and of that schedule, it covers the venue's own buy lots and
sell lots, and `(u, w)` satisfies the decryption identity of `flowOrderNttSat_sound` for the wide schedule. -/
theorem superpositionOrderSat_sound {V : Nat} (hV : VenueCount V)
    (aHat : Fin flowRank → CrtVecFlow) (sHat ePkHat : CrtVecFlow) (collateralPerLot : Nat)
    (expectedAppTag : Fin V → FlowStepSchedule → List (BitVec 64))
    (escrowCm : List (BitVec 64)) (uDecomp : CrtVecFlow) (wDecomp : CrtPoly)
    (rRaw : Fin flowRank → Fin 256 → Int) (e1Tilde : Fin flowRank → Fin 256 → Int) (e2Tilde : Fin 256 → Int)
    (sel : Fin V → Nat) (wide : FlowStepSchedule) (note : EscrowNoteOpening)
    (hsat : SuperpositionOrderSat V aHat (fun j => crtAdd (crtMatTransposeVec aHat sHat j) (ePkHat j))
      collateralPerLot expectedAppTag escrowCm uDecomp wDecomp rRaw e1Tilde e2Tilde sel wide note) :
    ∃ v : Fin V,
      sel v = 1 ∧
      (∀ v' : Fin V, v' ≠ v → sel v' = 0 ∧ extractVenue V v'.val wide = zeroSchedule) ∧
      Narrow V (extractVenue V v.val wide) ∧
      wide = embedVenue V v.val (extractVenue V v.val wide) ∧
      note5Commit note.asset note.amount note.owner note.appTag note.salt = escrowCm ∧
      note.appTag = expectedAppTag v (extractVenue V v.val wide) ∧
      sumTicks (extractVenue V v.val wide).buySteps * collateralPerLot ≤ note.amount.toNat ∧
      sumTicks (extractVenue V v.val wide).sellSteps * collateralPerLot ≤ note.amount.toNat ∧
      crtAdd wDecomp (crtIntt256 (crtDot sHat (fun k => crtNtt256 (encodeIntPoly (e1Tilde k))))) =
        crtAdd (crtIntt256 (crtDot sHat (fun k => crtNtt256 (uDecomp k))))
          (crtAdd (crtAdd (crtIntt256 (crtDot ePkHat (fun k => crtNtt256 (encodeIntPoly (rRaw k)))))
              (encodeIntPoly e2Tilde))
            (encodeScaledSchedule wide)) := by
  obtain ⟨v, hv1, hoff, hnarrow, hwide⟩ := venue_selector_one_hot hV hsat.selector
  have hspend := hsat.spend v hv1
  obtain ⟨hcm, hbuy, hsell, hdec⟩ := flowOrderNttSat_sound aHat sHat ePkHat collateralPerLot _ escrowCm
    uDecomp wDecomp rRaw e1Tilde e2Tilde wide note hspend
  have tb := embedVenue_total_buy hV v.isLt (extractVenue V v.val wide) hnarrow
  have ts := embedVenue_total_sell hV v.isLt (extractVenue V v.val wide) hnarrow
  rw [← hwide] at tb ts
  refine ⟨v, hv1, hoff, hnarrow, hwide, hcm, hspend.app_tag_eq, ?_, ?_, hdec⟩
  · rw [← tb]; exact hbuy
  · rw [← ts]; exact hsell

private theorem sum_indicator {α : Type} [DecidableEq α] (a : α) : ∀ l : List α, l.Nodup → a ∈ l →
    (l.map fun b => if b = a then 1 else 0).sum = 1
  | [], _, h => absurd h List.not_mem_nil
  | x :: xs, hn, h => by
    have hn' := List.nodup_cons.mp hn
    rw [List.map_cons, List.sum_cons]
    by_cases hx : x = a
    · have hz : (xs.map fun b => if b = a then 1 else 0).sum = 0 :=
        List.sum_eq_zero_iff_forall_eq_nat.mpr fun n hmem => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hmem
          have hba : b ≠ a := fun e => hn'.1 (by rw [hx, ← e]; exact hb)
          simp [hba]
      rw [hz]
      simp [hx]
    · have ha : a ∈ xs := by
        rcases List.mem_cons.mp h with e | e
        · exact absurd e.symm hx
        · exact e
      rw [sum_indicator a xs hn'.2 ha]
      simp [hx]

/-- **Whoever has a funded note can make the order for a venue.** A trader for venue `v` writes any schedule into block
`v`, sets the one bit of `v`, and computes the ciphertext from any short `r`, `ẽ₁`, `ẽ₂`: the relation is satisfied for the
note that carries the tag of `v` and of the venue's part of what was written, and covers both sides of it. So
`superpositionOrderSat_sound` and `superpositionOrderSat_decrypts` are of orders that exist. -/
theorem superpositionOrderSat_complete {V : Nat} (v : Fin V)
    (aHat : Fin flowRank → CrtVecFlow) (bAggHat : CrtVecFlow) (collateralPerLot : Nat)
    (expectedAppTag : Fin V → FlowStepSchedule → List (BitVec 64))
    (rRaw e1Tilde : Fin flowRank → Fin 256 → Int) (e2Tilde : Fin 256 → Int)
    (s : FlowStepSchedule) (asset owner salt : List (BitVec 64)) (amount : BitVec 64)
    (buy : sumTicks (embedVenue V v.val s).buySteps * collateralPerLot ≤ amount.toNat)
    (sell : sumTicks (embedVenue V v.val s).sellSteps * collateralPerLot ≤ amount.toNat)
    (hr : ∀ k, IntNormLe 4 (rRaw k)) (h1 : ∀ k, IntNormLe (4 + 2 ^ 15) (e1Tilde k))
    (h2 : IntNormLe (4 + 2 ^ 17) e2Tilde) :
    let wide := embedVenue V v.val s
    let rHat : CrtVecFlow := fun k => crtNtt256 (encodeIntPoly (rRaw k))
    SuperpositionOrderSat V aHat bAggHat collateralPerLot expectedAppTag
      (note5Commit asset amount owner (expectedAppTag v (extractVenue V v.val wide)) salt)
      (fun i => crtAdd (crtIntt256 (crtMatVec aHat rHat i)) (encodeIntPoly (e1Tilde i)))
      (crtAdd (crtAdd (crtIntt256 (crtDot bAggHat rHat)) (encodeIntPoly e2Tilde)) (encodeScaledSchedule wide))
      rRaw e1Tilde e2Tilde (fun v' => if v' = v then 1 else 0) wide
      ⟨asset, amount, owner, expectedAppTag v (extractVenue V v.val wide), salt⟩ := by
  intro wide rHat
  have off : ∀ (f : Fin 128 → Nat) (i : Fin 128) (v' : Fin V), v' ≠ v →
      i.val / ticksPerSide V = v'.val → embedSteps V v.val f i = 0 := by
    intro f i v' hne hi
    have hv : i.val / ticksPerSide V ≠ v.val := fun e => hne (Fin.ext (hi.symm.trans e))
    simp [embedSteps, hv]
  refine ⟨⟨fun v' => ?_, ?_, fun i v' hi => ?_, fun i v' hi => ?_⟩, fun v' hv' => ?_⟩
  · by_cases h : v' = v <;> simp [h]
  · exact sum_indicator v _ (List.nodup_finRange V) (List.mem_finRange v)
  · by_cases h : v' = v
    · simp [h]
    · have hz : wide.buySteps i = 0 := off s.buySteps i v' h hi
      rw [hz]
      simp
  · by_cases h : v' = v
    · simp [h]
    · have hz : wide.sellSteps i = 0 := off s.sellSteps i v' h hi
      rw [hz]
      simp
  · have hv : v' = v := by
      by_cases h : v' = v
      · exact h
      · simp [h] at hv'
    rw [hv]
    exact flowOrderNttSat_of_formulas aHat bAggHat collateralPerLot
      (fun _ => expectedAppTag v (extractVenue V v.val wide)) rRaw e1Tilde e2Tilde wide asset owner salt amount
      buy sell hr h1 h2

/-! ### A batch of orders for many venues -/

/-- One order of a batch: the venue that it is for, its schedule on that venue's ticks, its ciphertext, and the noise that
its ciphertext decrypts with. Only `u` and `w` are on the wire. -/
structure SuperpositionOrder (V : Nat) where
  venue : Fin V
  sched : FlowStepSchedule
  u : CrtVecFlow
  w : CrtPoly
  noise : Fin 256 → Int

/-- What the order encrypts. -/
def SuperpositionOrder.wide {V : Nat} (o : SuperpositionOrder V) : FlowStepSchedule :=
  embedVenue V o.venue.val o.sched

/-- The schedules of the orders of a batch that are for venue `v`. -/
def venueSchedules {V : Nat} (v : Fin V) (orders : List (SuperpositionOrder V)) : List FlowStepSchedule :=
  (orders.filter fun o => decide (o.venue = v)).map (·.sched)

private theorem extractVenue_wide {V : Nat} (hV : VenueCount V) (v : Fin V) (o : SuperpositionOrder V)
    (ho : Narrow V o.sched) :
    extractVenue V v.val o.wide = if o.venue = v then o.sched else zeroSchedule := by
  by_cases h : o.venue = v
  · rw [ite_eq_left h, ← h]
    exact extractVenue_embedVenue hV o.venue.isLt o.sched ho
  · rw [ite_eq_right h]
    exact superposition_zero_cross_venue_interference hV v.isLt
      (fun e => h (Fin.ext e.symm)) o.sched

private theorem sumSchedules_filter {V : Nat} (v : Fin V) : ∀ os : List (SuperpositionOrder V),
    sumSchedules (os.map fun o => if o.venue = v then o.sched else zeroSchedule) =
      sumSchedules (venueSchedules v os)
  | [] => rfl
  | o :: os => by
    have ih := sumSchedules_filter v os
    by_cases h : o.venue = v
    · have e : venueSchedules v (o :: os) = o.sched :: venueSchedules v os := by
        simp [venueSchedules, h]
      rw [e, List.map_cons, ite_eq_left h, sumSchedules_cons, sumSchedules_cons, ih]
    · have e : venueSchedules v (o :: os) = venueSchedules v os := by
        simp [venueSchedules, h]
      rw [e, List.map_cons, ite_eq_right h, sumSchedules_cons, ih]
      apply sched_ext <;> (funext t; exact Nat.zero_add _)

/-- **Venue `v`'s part of the sum of a batch is the sum of the orders for `v`**: the orders for the other venues are not in
it. -/
theorem extractVenue_superposition_sum {V : Nat} (hV : VenueCount V) (v : Fin V)
    (orders : List (SuperpositionOrder V)) (hn : ∀ o ∈ orders, Narrow V o.sched) :
    extractVenue V v.val (sumSchedules (orders.map (·.wide))) = sumSchedules (venueSchedules v orders) := by
  rw [extractVenue_sumSchedules, List.map_map, ← sumSchedules_filter v orders]
  congr 1
  exact List.map_congr_left (fun o ho => extractVenue_wide hV v o (hn o ho))

/-! ### Integers behind residues -/

/-- `p` is the residues of the integers `z`, at each of the 256 places. -/
def Lifts (p : CrtPoly) (z : Fin 256 → Int) : Prop :=
  ∀ i : Fin 256, ((p i).1 : Int) = z i % (q0 : Int) ∧ ((p i).2 : Int) = z i % (q1 : Int)

private theorem res_add {q a b : Nat} {x y : Int} (ha : (a : Int) = x % (q : Int))
    (hb : (b : Int) = y % (q : Int)) : (((a + b) % q : Nat) : Int) = (x + y) % (q : Int) := by
  rw [Int.natCast_emod, Int.natCast_add, ha, hb, ← Int.add_emod]

private theorem res_sub_q0 {a b : Nat} {x y : Int} (ha : (a : Int) = x % (q0 : Int))
    (hb : (b : Int) = y % (q0 : Int)) :
    (((a % q0 + q0 - b % q0) % q0 : Nat) : Int) = (x - y) % (q0 : Int) := by
  unfold q0 at *; omega

private theorem res_sub_q1 {a b : Nat} {x y : Int} (ha : (a : Int) = x % (q1 : Int))
    (hb : (b : Int) = y % (q1 : Int)) :
    (((a % q1 + q1 - b % q1) % q1 : Nat) : Int) = (x - y) % (q1 : Int) := by
  unfold q1 at *; omega

private theorem lifts_add {a b : CrtPoly} {x y : Fin 256 → Int} (ha : Lifts a x) (hb : Lifts b y) :
    Lifts (crtAdd a b) (fun i => x i + y i) :=
  fun i => ⟨res_add (ha i).1 (hb i).1, res_add (ha i).2 (hb i).2⟩

private theorem lifts_sub {a b : CrtPoly} {x y : Fin 256 → Int} (ha : Lifts a x) (hb : Lifts b y) :
    Lifts (crtSub a b) (fun i => x i - y i) :=
  fun i => ⟨res_sub_q0 (ha i).1 (hb i).1, res_sub_q1 (ha i).2 (hb i).2⟩

private theorem lifts_zero : Lifts crtZero (fun _ => 0) :=
  fun _ => ⟨by simp [crtZero], by simp [crtZero]⟩

private theorem lifts_congr {p : CrtPoly} {z z' : Fin 256 → Int} (h : Lifts p z) (hz : ∀ i, z i = z' i) :
    Lifts p z' :=
  fun i => by rw [← hz i]; exact h i

private theorem lifts_encodeInt (e : Fin 256 → Int) : Lifts (encodeIntPoly e) e :=
  fun _ => ⟨Int.toNat_of_nonneg (Int.emod_nonneg _ (by unfold q0; omega)),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by unfold q1; omega))⟩

/-- The step of a schedule at one of the 256 places: the buy steps and then the sell steps. -/
def slotOf (s : FlowStepSchedule) (i : Fin 256) : Nat :=
  if h : i.val < 128 then s.buySteps ⟨i.val, h⟩ else s.sellSteps ⟨i.val - 128, by omega⟩

private theorem lifts_encodeScaled (s : FlowStepSchedule) :
    Lifts (encodeScaledSchedule s) (fun i => (flowDelta : Int) * (slotOf s i : Int)) :=
  fun i => ⟨by
      show ((encodeScaledSchedule s i).1 : Int) = (flowDelta : Int) * (slotOf s i : Int) % (q0 : Int)
      rw [← Int.natCast_mul, ← Int.natCast_emod]; rfl,
    by
      show ((encodeScaledSchedule s i).2 : Int) = (flowDelta : Int) * (slotOf s i : Int) % (q1 : Int)
      rw [← Int.natCast_mul, ← Int.natCast_emod]; rfl⟩

private theorem lifts_of_canonical {p : CrtPoly} (hp : p.Canonical) :
    Lifts p (fun i => (crtReconstruct (p i).1 (p i).2 : Int)) :=
  fun i => ⟨by rw [← Int.natCast_emod, crtReconstruct_mod_q0 (hp i).1],
    by rw [← Int.natCast_emod, crtReconstruct_mod_q1 (hp i).2]⟩

/-! ### The key's mask of a ciphertext, and its sum over a batch -/

def crtVecAdd (a b : CrtVecFlow) : CrtVecFlow := fun k => crtAdd (a k) (b k)

/-- The sum of the `u` of a batch. -/
def crtVecSumBatch : List CrtVecFlow → CrtVecFlow
  | [] => fun _ => crtZero
  | u :: us => crtVecAdd u (crtVecSumBatch us)

/-- `sᵀ u`: what a partial decryption takes off a ciphertext. -/
def keyMask (sHat : CrtVecFlow) (u : CrtVecFlow) : CrtPoly :=
  crtIntt256 (crtDot sHat (fun k => crtNtt256 (u k)))

theorem keyMask_canonical (sHat u : CrtVecFlow) : (keyMask sHat u).Canonical :=
  crtIntt256_canonical _

theorem keyMask_add (sHat a b : CrtVecFlow) :
    keyMask sHat (crtVecAdd a b) = crtAdd (keyMask sHat a) (keyMask sHat b) := by
  show crtIntt256 (crtDot sHat (fun k => crtNtt256 (crtAdd (a k) (b k)))) =
    crtAdd (crtIntt256 (crtDot sHat (fun k => crtNtt256 (a k))))
      (crtIntt256 (crtDot sHat (fun k => crtNtt256 (b k))))
  have h : (fun k => crtNtt256 (crtAdd (a k) (b k))) =
      fun k => crtAdd (crtNtt256 (a k)) (crtNtt256 (b k)) :=
    funext fun k => crtNtt256_add (a k) (b k)
  rw [h, crtDot_add_right, crtIntt256_add]

private theorem keyMask_zero (sHat : CrtVecFlow) : keyMask sHat (fun _ => crtZero) = crtZero := by
  have hz : crtVecAdd (fun _ => crtZero) (fun _ => crtZero) = fun _ => crtZero := by
    funext k i; rfl
  have hadd := keyMask_add sHat (fun _ => crtZero) (fun _ => crtZero)
  rw [hz] at hadd
  funext i
  have hc := keyMask_canonical sHat (fun _ => crtZero) i
  have h1 := congrFun hadd i
  have h10 : (keyMask sHat (fun _ => crtZero) i).1 =
      ((keyMask sHat (fun _ => crtZero) i).1 + (keyMask sHat (fun _ => crtZero) i).1) % q0 :=
    congrArg Prod.fst h1
  have h11 : (keyMask sHat (fun _ => crtZero) i).2 =
      ((keyMask sHat (fun _ => crtZero) i).2 + (keyMask sHat (fun _ => crtZero) i).2) % q1 :=
    congrArg Prod.snd h1
  obtain ⟨c0, c1⟩ := hc
  apply Prod.ext
  · show (keyMask sHat (fun _ => crtZero) i).1 = 0
    unfold q0 at c0 h10; omega
  · show (keyMask sHat (fun _ => crtZero) i).2 = 0
    unfold q1 at c1 h11; omega

/-- **The mask of the sum of a batch is the sum of the masks**: one partial decryption of the sum takes off what a partial
decryption of each order would. -/
theorem keyMask_sumBatch (sHat : CrtVecFlow) : ∀ us : List CrtVecFlow,
    keyMask sHat (crtVecSumBatch us) = crtSumBatch (us.map (keyMask sHat))
  | [] => keyMask_zero sHat
  | u :: us => by
    show keyMask sHat (crtVecAdd u (crtVecSumBatch us)) =
      crtAdd (keyMask sHat u) (crtSumBatch (us.map (keyMask sHat)))
    rw [keyMask_add, keyMask_sumBatch sHat us]

/-- The order's ciphertext decrypts under the key `ŝ` to its wide schedule, with its noise. -/
def SuperpositionOrder.Decrypts {V : Nat} (sHat : CrtVecFlow) (o : SuperpositionOrder V) : Prop :=
  o.w = crtAdd (crtAdd (keyMask sHat o.u) (encodeIntPoly o.noise)) (encodeScaledSchedule o.wide)

/-- The noises of a batch, added up at each place. -/
def noiseSum {V : Nat} : List (SuperpositionOrder V) → Fin 256 → Int
  | [] => fun _ => 0
  | o :: os => fun i => o.noise i + noiseSum os i

private def maskLift {V : Nat} (sHat : CrtVecFlow) : List (SuperpositionOrder V) → Fin 256 → Int
  | [] => fun _ => 0
  | o :: os => fun i =>
    (crtReconstruct (keyMask sHat o.u i).1 (keyMask sHat o.u i).2 : Int) + maskLift sHat os i

private theorem lifts_masks {V : Nat} (sHat : CrtVecFlow) : ∀ os : List (SuperpositionOrder V),
    Lifts (crtSumBatch (os.map fun o => keyMask sHat o.u)) (maskLift sHat os)
  | [] => lifts_zero
  | o :: os => lifts_add (lifts_of_canonical (keyMask_canonical sHat o.u)) (lifts_masks sHat os)

private theorem slotOf_sum_cons (s : FlowStepSchedule) (ss : List FlowStepSchedule) (i : Fin 256) :
    slotOf (sumSchedules (s :: ss)) i = slotOf s i + slotOf (sumSchedules ss) i := by
  unfold slotOf
  split <;> rfl

private theorem lifts_ciphertexts {V : Nat} (sHat : CrtVecFlow) : ∀ os : List (SuperpositionOrder V),
    (∀ o ∈ os, o.Decrypts sHat) →
    Lifts (crtSumBatch (os.map (·.w)))
      (fun i => maskLift sHat os i + noiseSum os i +
        (flowDelta : Int) * (slotOf (sumSchedules (os.map (·.wide))) i : Int))
  | [], _ => lifts_congr lifts_zero (fun i => by
      simp [maskLift, noiseSum, sumSchedules, slotOf])
  | o :: os, h => by
    have ho : o.w = crtAdd (crtAdd (keyMask sHat o.u) (encodeIntPoly o.noise))
        (encodeScaledSchedule o.wide) := h o List.mem_cons_self
    have ih := lifts_ciphertexts sHat os (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))
    have hw := lifts_add (lifts_add (lifts_of_canonical (keyMask_canonical sHat o.u))
      (lifts_encodeInt o.noise)) (lifts_encodeScaled o.wide)
    rw [← ho] at hw
    refine lifts_congr (lifts_add hw ih) (fun i => ?_)
    simp only [maskLift, noiseSum, List.map_cons, slotOf_sum_cons, Int.natCast_add, Int.mul_add]
    omega

/-- The two residues after subtracting the combined partial decryption. -/
theorem lifts_opened {V : Nat} (sHat : CrtVecFlow) (os : List (SuperpositionOrder V))
    (hdec : ∀ o ∈ os, o.Decrypts sHat) (eHint : Fin 256 → Int) :
    Lifts (crtSub (crtSumBatch (os.map (·.w)))
        (crtAdd (keyMask sHat (crtVecSumBatch (os.map (·.u)))) (encodeIntPoly eHint)))
      (fun i => (flowDelta : Int) * (slotOf (sumSchedules (os.map (·.wide))) i : Int) +
        (noiseSum os i - eHint i)) := by
  have hU : keyMask sHat (crtVecSumBatch (os.map (·.u))) =
      crtSumBatch (os.map fun o => keyMask sHat o.u) := by
    rw [keyMask_sumBatch, List.map_map]; rfl
  rw [hU]
  refine lifts_congr (lifts_sub (lifts_ciphertexts sHat os hdec)
    (lifts_add (lifts_masks sHat os) (lifts_encodeInt eHint))) (fun i => ?_)
  omega

/-! ### Opening the sum -/

/-- Most lots that the steps of a batch may add up to at one place: `2 ^ 38`. -/
def flowMaxAggregateLots : Nat := 2 ^ 38

/-- The integer of least size with these residues: in `(-Q/2, Q/2]`. -/
def centeredLift (r : Nat × Nat) : Int :=
  if modulusQ / 2 < crtReconstruct r.1 r.2 then
    (crtReconstruct r.1 r.2 : Int) - (modulusQ : Int)
  else (crtReconstruct r.1 r.2 : Int)

/-- The lots at one place of an opened sum: the nearest multiple of `Δ`. -/
def decodeSlot (r : Nat × Nat) : Nat := (roundDeltaInt (centeredLift r)).toNat

/-- The schedule that a sum less its partial decryption opens to. -/
def decodeAggregate (p : CrtPoly) : FlowStepSchedule :=
  ⟨fun t => decodeSlot (p ⟨t.val, by omega⟩), fun t => decodeSlot (p ⟨128 + t.val, by omega⟩)⟩

/-- The volume and error bounds put the signed plaintext inside the centered CRT interval. -/
theorem centeredLift_scaled (r : Nat × Nat) (m : Nat) (e : Int)
    (h0 : (r.1 : Int) = ((flowDelta : Int) * (m : Int) + e) % (q0 : Int))
    (h1 : (r.2 : Int) = ((flowDelta : Int) * (m : Int) + e) % (q1 : Int))
    (hm : m ≤ flowMaxAggregateLots)
    (hlo : -((flowDelta / 2 : Nat) : Int) ≤ e) (hhi : e < ((flowDelta / 2 : Nat) : Int)) :
    centeredLift r = (flowDelta : Int) * (m : Int) + e := by
  obtain ⟨y, hy⟩ : ∃ y : Int, y = (flowDelta : Int) * (m : Int) + e := ⟨_, rfl⟩
  rw [← hy] at h0 h1
  have hQ : (modulusQ : Int) ≠ 0 := by
    simp only [modulusQ, q0, q1]; omega
  obtain ⟨x, hx⟩ : ∃ x : Nat, (x : Int) = y % (modulusQ : Int) :=
    ⟨(y % (modulusQ : Int)).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hQ)⟩
  have hxlt : x < modulusQ := by
    simp only [modulusQ, q0, q1] at hx ⊢; omega
  have hx0 : x % q0 = r.1 := by
    simp only [modulusQ, q0, q1] at hx h0 ⊢; omega
  have hx1 : x % q1 = r.2 := by
    simp only [modulusQ, q0, q1] at hx h1 ⊢; omega
  have hrec : crtReconstruct r.1 r.2 = x := by
    rw [← hx0, ← hx1]; exact crtReconstruct_of_mods x hxlt
  have hcen : centeredLift r = y := by
    unfold centeredLift
    rw [hrec]
    by_cases hc : modulusQ / 2 < x
    · rw [ite_eq_left hc]
      simp only [modulusQ, q0, q1, flowDelta, flowMaxAggregateLots, Nat.reduceMul, Nat.reducePow,
        Nat.reduceDiv] at hx hy hm hlo hhi hc ⊢
      omega
    · rw [ite_eq_right hc]
      simp only [modulusQ, q0, q1, flowDelta, flowMaxAggregateLots, Nat.reduceMul, Nat.reducePow,
        Nat.reduceDiv] at hx hy hm hlo hhi hc
      omega
  exact hcen.trans hy

/-- **One place opens to its lots.** Residues of `Δ · m + e` with `m` at most `2 ^ 38` and `e` within half of `Δ` round to
`m`. -/
theorem decodeSlot_exact (r : Nat × Nat) (m : Nat) (e : Int)
    (h0 : (r.1 : Int) = ((flowDelta : Int) * (m : Int) + e) % (q0 : Int))
    (h1 : (r.2 : Int) = ((flowDelta : Int) * (m : Int) + e) % (q1 : Int))
    (hm : m ≤ flowMaxAggregateLots)
    (hlo : -((flowDelta / 2 : Nat) : Int) ≤ e) (hhi : e < ((flowDelta / 2 : Nat) : Int)) :
    decodeSlot r = m := by
  rw [decodeSlot, centeredLift_scaled r m e h0 h1 hm hlo hhi,
    roundDelta_exact_of_noise_lt_half m e hlo hhi]
  exact Int.toNat_natCast m

/-- **A sum opens to its schedule.** -/
theorem decodeAggregate_exact {R : CrtPoly} {S : FlowStepSchedule} {E : Fin 256 → Int}
    (hR : Lifts R (fun i => (flowDelta : Int) * (slotOf S i : Int) + E i))
    (hvol : ∀ i : Fin 256, slotOf S i ≤ flowMaxAggregateLots)
    (hnoise : ∀ i : Fin 256,
      -((flowDelta / 2 : Nat) : Int) ≤ E i ∧ E i < ((flowDelta / 2 : Nat) : Int)) :
    decodeAggregate R = S := by
  have key : ∀ i : Fin 256, decodeSlot (R i) = slotOf S i := fun i =>
    decodeSlot_exact (R i) (slotOf S i) (E i) (hR i).1 (hR i).2 (hvol i) (hnoise i).1 (hnoise i).2
  apply sched_ext
  · funext t
    show decodeSlot (R ⟨t.val, _⟩) = S.buySteps t
    rw [key]
    unfold slotOf
    rw [dite_eq_left t.isLt]
  · funext t
    show decodeSlot (R ⟨128 + t.val, _⟩) = S.sellSteps t
    rw [key]
    unfold slotOf
    rw [dite_eq_right (by show ¬ (128 + t.val < 128); omega)]
    exact congrArg S.sellSteps (Fin.ext (by show 128 + t.val - 128 = t.val; omega))

/-- **One partial decryption of the sum of a batch opens every venue's demand and supply at once, exactly.**

`orders` are for any of the `V` venues, each with its schedule on its venue's own ticks, and each ciphertext decrypts under
`ŝ` to its wide schedule with its noise. `U` and `W` are the sums of the ciphertexts, which anybody computes. `D` is the
combined partial decryption of that one sum: `ŝᵀ U`, which is 256 pairs of residues and so 4,096 bytes from each seat, and
the flood `eHint` that the seats add. Where the noises less the flood stay within half of `Δ` and no step of the sum is over
`2 ^ 38` lots, `W - D` rounds to the sum of the wide schedules, and for every venue `v` its block is the sum of the
schedules of the orders for `v`: the buy demand and the sell supply at each tick are those orders' and nobody else's. -/
theorem superposition_extracts_exact_per_venue_excess_demand
    {V : Nat} (hV : VenueCount V) (sHat : CrtVecFlow)
    (orders : List (SuperpositionOrder V))
    (hnarrow : ∀ o ∈ orders, Narrow V o.sched)
    (hdec : ∀ o ∈ orders, o.Decrypts sHat)
    (eHint : Fin 256 → Int)
    (hvol : ∀ i : Fin 256, slotOf (sumSchedules (orders.map (·.wide))) i ≤ flowMaxAggregateLots)
    (hnoise : ∀ i : Fin 256,
      -((flowDelta / 2 : Nat) : Int) ≤ noiseSum orders i - eHint i ∧
        noiseSum orders i - eHint i < ((flowDelta / 2 : Nat) : Int)) :
    let U := crtVecSumBatch (orders.map (·.u))
    let W := crtSumBatch (orders.map (·.w))
    let D := crtAdd (keyMask sHat U) (encodeIntPoly eHint)
    let opened := decodeAggregate (crtSub W D)
    opened = sumSchedules (orders.map (·.wide)) ∧
    ∀ v : Fin V,
      extractVenue V v.val opened = sumSchedules (venueSchedules v orders) ∧
      (∀ t : Fin 128, buyDemandByTick (extractVenue V v.val opened) t =
        sumCurveAt buyDemandByTick (venueSchedules v orders) t) ∧
      (∀ t : Fin 128, sellSupplyByTick (extractVenue V v.val opened) t =
        sumCurveAt sellSupplyByTick (venueSchedules v orders) t) := by
  intro U W D opened
  have hopen : opened = sumSchedules (orders.map (·.wide)) :=
    decodeAggregate_exact (lifts_opened sHat orders hdec eHint) hvol hnoise
  refine ⟨hopen, fun v => ?_⟩
  have hext := extractVenue_superposition_sum hV v orders hnarrow
  have hcurves := prefix_sum_excess_demand_exact_and_monotone (venueSchedules v orders)
  rw [hopen, hext]
  exact ⟨rfl, hcurves.1, hcurves.2.1⟩

/-! ### An order that passed the spend relation is an order of such a batch -/

/-- The numbers of venues are the powers of two up to `2 ^ 4`, which `SuperpositionFlowDirectory::new` takes. -/
theorem venueCount_two_pow {k : Nat} (hk : k ≤ 4) : VenueCount (2 ^ k) := by
  unfold VenueCount
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem lifts_unique {a b : CrtPoly} {z : Fin 256 → Int} (ha : Lifts a z) (hb : Lifts b z) :
    a = b := by
  funext i
  have h0 : ((a i).1 : Int) = ((b i).1 : Int) := (ha i).1.trans (hb i).1.symm
  have h1 : ((a i).2 : Int) = ((b i).2 : Int) := (ha i).2.trans (hb i).2.symm
  exact Prod.ext (by omega) (by omega)

private theorem lifts_centered {p : CrtPoly} (hp : p.Canonical) : Lifts p (fun i => centeredLift (p i)) :=
  fun i => by
    obtain ⟨h0, h1⟩ := lifts_of_canonical hp i
    show ((p i).1 : Int) = centeredLift (p i) % (q0 : Int) ∧
      ((p i).2 : Int) = centeredLift (p i) % (q1 : Int)
    unfold centeredLift
    by_cases hc : modulusQ / 2 < crtReconstruct (p i).1 (p i).2
    · rw [ite_eq_left hc]
      constructor
      · simp only [modulusQ, q0, q1] at h0 ⊢; omega
      · simp only [modulusQ, q0, q1] at h1 ⊢; omega
    · rw [ite_eq_right hc]
      exact ⟨h0, h1⟩

/-- The noise that an order's ciphertext decrypts with, `⟨e_pk, r⟩ + ẽ₂ - ⟨s, ẽ₁⟩`: each product as its integers of least
size, so that short `r`, `ẽ₁`, `ẽ₂` under a short key give a noise that is short as an integer. -/
def orderNoise (sHat ePkHat : CrtVecFlow) (rRaw e1Tilde : Fin flowRank → Fin 256 → Int)
    (e2Tilde : Fin 256 → Int) : Fin 256 → Int :=
  fun i => centeredLift (keyMask ePkHat (fun k => encodeIntPoly (rRaw k)) i) + e2Tilde i -
    centeredLift (keyMask sHat (fun k => encodeIntPoly (e1Tilde k)) i)

private theorem decrypts_of_parts {X P E w m S : CrtPoly} {e2 δ : Fin 256 → Int}
    (hX : X.Canonical) (hP : P.Canonical) (hE : E.Canonical) (hS : Lifts S δ)
    (hw : w = crtAdd (crtAdd (crtAdd X P) (encodeIntPoly e2)) S) (hm : m = crtAdd X E) :
    w = crtAdd (crtAdd m (encodeIntPoly (fun i => centeredLift (P i) + e2 i - centeredLift (E i)))) S := by
  subst hw hm
  refine lifts_unique
    (z := fun i => (crtReconstruct (X i).1 (X i).2 : Int) + centeredLift (P i) + e2 i + δ i) ?_ ?_
  · exact lifts_congr (lifts_add (lifts_add (lifts_add (lifts_of_canonical hX) (lifts_centered hP))
      (lifts_encodeInt e2)) hS) (fun _ => rfl)
  · exact lifts_congr (lifts_add (lifts_add (lifts_add (lifts_of_canonical hX) (lifts_centered hE))
      (lifts_encodeInt _)) hS) (fun i => by first | omega | (dsimp only; omega))

/-- **The ciphertext of the order relation decrypts.** Under the key `b̂ = Âᵀ ŝ + ê_pk`, the `u` and `w` that
`FlowOrderNttSat` computes from `r`, `ẽ₁`, `ẽ₂` and a schedule are `w = sᵀ u + noise + Δ · δ` with the noise `orderNoise`:
the cancellation of `flowOrderNttSat_sound` with the noise on one side, which is the form `SuperpositionOrder.Decrypts`
and the opening of a batch read. -/
theorem order_decrypts (aHat : Fin flowRank → CrtVecFlow) (sHat ePkHat : CrtVecFlow)
    (uDecomp : CrtVecFlow) (wDecomp : CrtPoly) (rRaw e1Tilde : Fin flowRank → Fin 256 → Int)
    (e2Tilde : Fin 256 → Int) (sched : FlowStepSchedule)
    (hu : ∀ i : Fin flowRank, uDecomp i =
      crtAdd (crtIntt256 (crtMatVec aHat (fun k => crtNtt256 (encodeIntPoly (rRaw k))) i))
        (encodeIntPoly (e1Tilde i)))
    (hw : wDecomp =
      crtAdd (crtAdd (crtIntt256 (crtDot (fun j => crtAdd (crtMatTransposeVec aHat sHat j) (ePkHat j))
          (fun k => crtNtt256 (encodeIntPoly (rRaw k))))) (encodeIntPoly e2Tilde))
        (encodeScaledSchedule sched)) :
    wDecomp = crtAdd (crtAdd (keyMask sHat uDecomp)
        (encodeIntPoly (orderNoise sHat ePkHat rRaw e1Tilde e2Tilde)))
      (encodeScaledSchedule sched) := by
  have huHat : (fun k => crtNtt256 (uDecomp k)) = fun i =>
      crtAdd (crtMatVec aHat (fun k => crtNtt256 (encodeIntPoly (rRaw k))) i)
        (crtNtt256 (encodeIntPoly (e1Tilde i))) :=
    funext fun i => by
      (rw [hu i, crtNtt256_add,
        crtNtt256_crtIntt256 (crtMatVec aHat _ i) (crtDot_canonical (aHat i) _)]) <;> rfl
  have hm : keyMask sHat uDecomp =
      crtAdd (crtIntt256 (crtDot (crtMatTransposeVec aHat sHat)
          (fun k => crtNtt256 (encodeIntPoly (rRaw k)))))
        (keyMask sHat (fun k => encodeIntPoly (e1Tilde k))) := by
    show crtIntt256 (crtDot sHat (fun k => crtNtt256 (uDecomp k))) = _
    rw [huHat, crtDot_add_right, crtDot_matVec_eq_transpose]
    exact crtIntt256_add _ _
  have hb : crtIntt256 (crtDot (fun j => crtAdd (crtMatTransposeVec aHat sHat j) (ePkHat j))
        (fun k => crtNtt256 (encodeIntPoly (rRaw k)))) =
      crtAdd (crtIntt256 (crtDot (crtMatTransposeVec aHat sHat)
          (fun k => crtNtt256 (encodeIntPoly (rRaw k)))))
        (keyMask ePkHat (fun k => encodeIntPoly (rRaw k))) := by
    rw [crtDot_add_left]
    exact crtIntt256_add _ _
  rw [hb] at hw
  exact decrypts_of_parts (crtIntt256_canonical _) (keyMask_canonical _ _) (keyMask_canonical _ _)
    (lifts_encodeScaled sched) hw hm

/-- The order of a batch that a satisfied spend relation is, for the venue `v` that its selector names: the venue's part of
the wide schedule, the ciphertext, and the noise of its witness. -/
def satOrder {V : Nat} (sHat ePkHat : CrtVecFlow) (v : Fin V) (wide : FlowStepSchedule)
    (uDecomp : CrtVecFlow) (wDecomp : CrtPoly) (rRaw e1Tilde : Fin flowRank → Fin 256 → Int)
    (e2Tilde : Fin 256 → Int) : SuperpositionOrder V :=
  ⟨v, extractVenue V v.val wide, uDecomp, wDecomp, orderNoise sHat ePkHat rRaw e1Tilde e2Tilde⟩

/-- **Every order that passes is an order that a batch can open.** Under the key `b̂ = Âᵀ ŝ + ê_pk` the selector names one
venue `v`, and the order `satOrder` of that venue has its schedule on the venue's own ticks, encrypts the wide schedule of
the relation, and decrypts under `ŝ` with the noise `orderNoise` of its witness. -/
theorem superpositionOrderSat_decrypts {V : Nat} (hV : VenueCount V)
    (aHat : Fin flowRank → CrtVecFlow) (sHat ePkHat : CrtVecFlow) (collateralPerLot : Nat)
    (expectedAppTag : Fin V → FlowStepSchedule → List (BitVec 64))
    (escrowCm : List (BitVec 64)) (uDecomp : CrtVecFlow) (wDecomp : CrtPoly)
    (rRaw : Fin flowRank → Fin 256 → Int) (e1Tilde : Fin flowRank → Fin 256 → Int) (e2Tilde : Fin 256 → Int)
    (sel : Fin V → Nat) (wide : FlowStepSchedule) (note : EscrowNoteOpening)
    (hsat : SuperpositionOrderSat V aHat (fun j => crtAdd (crtMatTransposeVec aHat sHat j) (ePkHat j))
      collateralPerLot expectedAppTag escrowCm uDecomp wDecomp rRaw e1Tilde e2Tilde sel wide note) :
    ∃ v : Fin V, sel v = 1 ∧
      Narrow V (satOrder sHat ePkHat v wide uDecomp wDecomp rRaw e1Tilde e2Tilde).sched ∧
      (satOrder sHat ePkHat v wide uDecomp wDecomp rRaw e1Tilde e2Tilde).wide = wide ∧
      (satOrder sHat ePkHat v wide uDecomp wDecomp rRaw e1Tilde e2Tilde).Decrypts sHat := by
  obtain ⟨v, hv1, _, hnarrow, hwide⟩ := venue_selector_one_hot hV hsat.selector
  have hspend := hsat.spend v hv1
  refine ⟨v, hv1, hnarrow, hwide.symm, ?_⟩
  show wDecomp = crtAdd (crtAdd (keyMask sHat uDecomp)
      (encodeIntPoly (orderNoise sHat ePkHat rRaw e1Tilde e2Tilde)))
    (encodeScaledSchedule (embedVenue V v.val (extractVenue V v.val wide)))
  rw [← hwide]
  exact order_decrypts aHat sHat ePkHat uDecomp wDecomp rRaw e1Tilde e2Tilde wide
    hspend.u_ntt_rel hspend.w_ntt_rel

private theorem passed_order {V : Nat} (hV : VenueCount V)
    (aHat : Fin flowRank → CrtVecFlow) (sHat ePkHat : CrtVecFlow) (collateralPerLot : Nat)
    (expectedAppTag : Fin V → FlowStepSchedule → List (BitVec 64)) (o : SuperpositionOrder V)
    (h : ∃ (escrowCm : List (BitVec 64)) (rRaw e1Tilde : Fin flowRank → Fin 256 → Int)
        (e2Tilde : Fin 256 → Int) (sel : Fin V → Nat) (wide : FlowStepSchedule) (note : EscrowNoteOpening),
      SuperpositionOrderSat V aHat (fun j => crtAdd (crtMatTransposeVec aHat sHat j) (ePkHat j))
        collateralPerLot expectedAppTag escrowCm o.u o.w rRaw e1Tilde e2Tilde sel wide note ∧
      sel o.venue = 1 ∧ o.sched = extractVenue V o.venue.val wide ∧
      o.noise = orderNoise sHat ePkHat rRaw e1Tilde e2Tilde) :
    Narrow V o.sched ∧ o.Decrypts sHat := by
  obtain ⟨escrowCm, rRaw, e1Tilde, e2Tilde, sel, wide, note, hsat, hsel, hsched, hnoise⟩ := h
  obtain ⟨v, _, hoff, hnarrow, hwide⟩ := venue_selector_one_hot hV hsat.selector
  have hv : o.venue = v := by
    by_cases e : o.venue = v
    · exact e
    · have h0 := (hoff o.venue e).1
      omega
  subst hv
  have hspend := hsat.spend o.venue hsel
  have hdec := order_decrypts aHat sHat ePkHat o.u o.w rRaw e1Tilde e2Tilde wide
    hspend.u_ntt_rel hspend.w_ntt_rel
  refine ⟨by rw [hsched]; exact hnarrow, ?_⟩
  show o.w = crtAdd (crtAdd (keyMask sHat o.u) (encodeIntPoly o.noise))
    (encodeScaledSchedule (embedVenue V o.venue.val o.sched))
  rw [hnoise, hsched, ← hwide]
  exact hdec

/-- **A batch of orders that passed opens to every venue's demand and supply.** The orders of
`superposition_extracts_exact_per_venue_excess_demand` with nothing asked of them but what a verifier of their spend proofs
has: each satisfied `SuperpositionOrderSat` under the key `b̂ = Âᵀ ŝ + ê_pk` with its `u` and `w`, is for the venue that its
selector names, and has that venue's part of its wide schedule and the noise of its witness. What is left to whoever opens
is the two bounds: the noises less the flood within half of `Δ`, and no step of the sum over `2 ^ 38` lots. -/
theorem passed_batch_extracts_exact_per_venue_excess_demand
    {V : Nat} (hV : VenueCount V) (aHat : Fin flowRank → CrtVecFlow) (sHat ePkHat : CrtVecFlow)
    (collateralPerLot : Nat) (expectedAppTag : Fin V → FlowStepSchedule → List (BitVec 64))
    (orders : List (SuperpositionOrder V))
    (hpass : ∀ o ∈ orders,
      ∃ (escrowCm : List (BitVec 64)) (rRaw e1Tilde : Fin flowRank → Fin 256 → Int)
        (e2Tilde : Fin 256 → Int) (sel : Fin V → Nat) (wide : FlowStepSchedule) (note : EscrowNoteOpening),
      SuperpositionOrderSat V aHat (fun j => crtAdd (crtMatTransposeVec aHat sHat j) (ePkHat j))
        collateralPerLot expectedAppTag escrowCm o.u o.w rRaw e1Tilde e2Tilde sel wide note ∧
      sel o.venue = 1 ∧ o.sched = extractVenue V o.venue.val wide ∧
      o.noise = orderNoise sHat ePkHat rRaw e1Tilde e2Tilde)
    (eHint : Fin 256 → Int)
    (hvol : ∀ i : Fin 256, slotOf (sumSchedules (orders.map (·.wide))) i ≤ flowMaxAggregateLots)
    (hnoise : ∀ i : Fin 256,
      -((flowDelta / 2 : Nat) : Int) ≤ noiseSum orders i - eHint i ∧
        noiseSum orders i - eHint i < ((flowDelta / 2 : Nat) : Int)) :
    let U := crtVecSumBatch (orders.map (·.u))
    let W := crtSumBatch (orders.map (·.w))
    let D := crtAdd (keyMask sHat U) (encodeIntPoly eHint)
    let opened := decodeAggregate (crtSub W D)
    opened = sumSchedules (orders.map (·.wide)) ∧
    ∀ v : Fin V,
      extractVenue V v.val opened = sumSchedules (venueSchedules v orders) ∧
      (∀ t : Fin 128, buyDemandByTick (extractVenue V v.val opened) t =
        sumCurveAt buyDemandByTick (venueSchedules v orders) t) ∧
      (∀ t : Fin 128, sellSupplyByTick (extractVenue V v.val opened) t =
        sumCurveAt sellSupplyByTick (venueSchedules v orders) t) :=
  superposition_extracts_exact_per_venue_excess_demand hV sHat orders
    (fun o ho => (passed_order hV aHat sHat ePkHat collateralPerLot expectedAppTag o (hpass o ho)).1)
    (fun o ho => (passed_order hV aHat sHat ePkHat collateralPerLot expectedAppTag o (hpass o ho)).2)
    eHint hvol hnoise

/-! ### What is seen of one order before its batch is opened -/

/-- What fewer seats than the threshold see of one order before its batch is opened: the directory of the epoch's venues,
which every order of the epoch names, the ciphertext, and their own shares of the key. -/
structure CoalitionView where
  directory : List (BitVec 64)
  u : CrtVecFlow
  w : CrtPoly
  keyShares : List Nat

/-- The view of an order whose mask is `pad`, a member of all of `R_q`, in place of `⟨b, r⟩ + e₂`. -/
def paddedOrderView (directory : List (BitVec 64)) (u : CrtVecFlow) (wide : FlowStepSchedule)
    (pad : CanonicalCrtPad) (keyShares : List Nat) : CoalitionView :=
  ⟨directory, u, crtAdd (encodeScaledSchedule wide) (padToCrtPoly pad), keyShares⟩

/-- **Before the batch is opened an order does not say which venue it is for.**

Two orders under the one key of the epoch and the one directory: the first for venue `v₁` with schedule `s₁`, the second for
`v₂` with `s₂`. With the mask of an order drawn from all of `R_q`, `padFwd` takes the masks to themselves one to one, and the
second order under the shifted mask is the view that the first gives under the given one: the same directory, the same `u`,
the same `w`, so the same bytes in any encoding. With it, `randFwd` takes the dealer's randomness to itself one to one and
leaves the shares of every seat of a coalition of at most `d` as they were, whichever of two keys was shared: what the
coalition holds of the key is what it would hold of any other, and takes no mask off.

`s₂` may be the schedule that asks for nothing (`superposition_cover_has_no_venue`). -/
theorem superposition_hides_target_venue
    {V : Nat} (v₁ v₂ : Fin V) (s₁ s₂ : FlowStepSchedule)
    (directory : List (BitVec 64)) (u : CrtVecFlow)
    {q : Nat} (hq : 1 < q) (d : Nat) (alphas invs : List Nat)
    (hlen_eq : alphas.length = invs.length) (hcorrupt_le : invs.length ≤ d)
    (hinv_pairs : ∀ p ∈ alphas.zip invs, (p.2 * p.1) % q = 1)
    (key₁ key₂ : Nat) :
    let wide₁ := embedVenue V v₁.val s₁
    let wide₂ := embedVenue V v₂.val s₂
    let padFwd := shiftBatchHintPad (encodeScaledSchedule wide₁) (encodeScaledSchedule wide₂)
    let padBwd := shiftBatchHintPad (encodeScaledSchedule wide₂) (encodeScaledSchedule wide₁)
    let randFwd := shiftShamirRand q hq (d := d) invs key₁ key₂
    let randBwd := shiftShamirRand q hq (d := d) invs key₂ key₁
    Function.LeftInverse padBwd padFwd ∧ Function.RightInverse padBwd padFwd ∧
    Function.LeftInverse randBwd randFwd ∧ Function.RightInverse randBwd randFwd ∧
    ∀ (pad : CanonicalCrtPad) (rand : Fin d → Fin q),
      paddedOrderView directory u wide₂ (padFwd pad)
          (alphas.map (shamirShareMod q d key₂ (randFwd rand))) =
        paddedOrderView directory u wide₁ pad (alphas.map (shamirShareMod q d key₁ rand)) := by
  intro wide₁ wide₂ padFwd padBwd randFwd randBwd
  obtain ⟨pl, pr, pview⟩ :=
    batch_hint_pad_view_hiding_bijection (encodeScaledSchedule wide₁) (encodeScaledSchedule wide₂)
  obtain ⟨rl, rr, rview⟩ :=
    shamir_collusion_view_hiding_bijection hq d alphas invs hlen_eq hcorrupt_le hinv_pairs key₁ key₂
  refine ⟨pl, pr, rl, rr, fun pad rand => ?_⟩
  have hshares : alphas.map (shamirShareMod q d key₂ (randFwd rand)) =
      alphas.map (shamirShareMod q d key₁ rand) :=
    List.map_congr_left (fun alpha hmem => rview rand alpha hmem)
  unfold paddedOrderView
  rw [hshares, pview pad]

/-- **An order that asks for nothing is for no venue**: whichever block it is written into, it is the zero schedule, and
`superposition_hides_target_venue` with it for `s₂` says that a cover is not told from an order. -/
theorem superposition_cover_has_no_venue (V : Nat) (v v' : Nat) :
    embedVenue V v zeroSchedule = embedVenue V v' zeroSchedule := by
  rw [embedVenue_zero, embedVenue_zero]

#assert_std_axioms
  padToUniformCell_length
  unpad_pad_exact
  canonical_padding_unique
  padToUniformCell_injective
  unpad_rejects_altered_padding
  uniform_cell_length_indistinguishable
  unpadded_frame_length_reveals_payload_length
  uniform_cell_keystream_view_hiding_bijection
  extractSteps_embedSteps_same
  extractSteps_embedSteps_other
  extractVenue_sumSchedules
  embedVenue_zero
  superposition_zero_cross_venue_interference
  extractVenue_embedVenue
  embedVenue_total_buy
  embedVenue_total_sell
  venue_selector_one_hot
  superpositionOrderSat_sound
  superpositionOrderSat_complete
  extractVenue_superposition_sum
  keyMask_canonical
  keyMask_add
  keyMask_sumBatch
  lifts_opened centeredLift_scaled
  decodeSlot_exact
  decodeAggregate_exact
  superposition_extracts_exact_per_venue_excess_demand
  venueCount_two_pow
  order_decrypts
  superpositionOrderSat_decrypts
  passed_batch_extracts_exact_per_venue_excess_demand
  superposition_hides_target_venue
  superposition_cover_has_no_venue

end PanZk.Pool.MultiVenueSuperposition
