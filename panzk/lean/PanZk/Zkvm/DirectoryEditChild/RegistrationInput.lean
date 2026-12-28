-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryEditChild.Auth
import PanZk.Zkvm.MlDsa44Book.Bytes

/-!
# Registration signatures from a certificate

`owner_iff` specializes the byte/arena equivalence to the three registration
branches of `EditAuthOk`. The global branch still needs its original roster
predicate. `Receipts.toGlobal` proves that predicate from the signatures in
one exact DRGCER04 frame, with the replies ordered by set seat number.

The converse for the owner does not identify *which* receipt frame was
used. `GlobalCertOk` existentially quantifies the mask, digest and arenas.
`authorize` uses a checked opening of the complete payload, including that
frame. The caller still has to authenticate the payload against the upload.
-/
namespace PanZk.Zkvm.SolanaSquared.DirectoryEditChild.RegistrationInput

open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.MlDsaBook (arrBytes arrBytes_getD arrBytes_length RootsOk)
open Dsig.Emit.MlDsa (shakePad shake256)
open PanZk.Zkvm.MlDsa44Book

set_option autoImplicit false

/-- The installed registration branches. Web attestations and updates
have separate statements and are outside this decoder. -/
inductive Kind where
  | scopedSecret
  | scopedPublic
  | globalHandle

def Kind.mode : Kind → Word
  | .scopedSecret => 0#64
  | .scopedPublic => 1#64
  | .globalHandle => 2#64

def Kind.ctx : Kind → List UInt8
  | .scopedSecret => strBytes "DRGNAME/SSEC/REGISTER/v3"
  | .scopedPublic => strBytes "DRGNAME/SPUB/REGISTER/v3"
  | .globalHandle => strBytes "DRGNAME/GLOBAL/REGISTER/v1"

def formatted (ctx msg : List UInt8) : List UInt8 :=
  [0, UInt8.ofNat ctx.length] ++ ctx ++ msg

private theorem pure_iff {mem : Heap} {b : Word} {raw : List UInt8}
    (checked : matchesArena44 mem b raw = true) (pk msg ctx : List UInt8) (short : ctx.length ≤ 255) :
    mldsa44Pure pk msg ctx (signatureAt44 mem b) ↔ ValidBytes44 pk (formatted ctx msg) raw := by
  simp only [valid_iff_arena44 checked, formatted, mldsa44Pure, short, true_and]

def policy (P : Permutation) (mem : Heap) (roster : ReceiptRosterVal)
    (top key path : D50) (pk : List UInt8) : Kind → Prop
  | .scopedSecret => scopedSecretKey P pk = key
  | .scopedPublic => hashSpubKey P (principalPin P pk) path = key
  | .globalHandle => GlobalCertOk P mem roster top key pk

variable {P : Permutation} {mem : Heap} {b op : Word} {roster : ReceiptRosterVal}
  {top stmt key path : D50} {old : Dg}

/-- Register, EnqueueForced and DrainForced all check the same owner
signature. Both the operation and mode must select a registration branch. -/
theorem owner_iff (k : Kind) {raw : List UInt8}
    (reg : op = 0#64 ∨ op = 1#64 ∨ op = 2#64)
    (checked : matchesArena44 mem b raw = true) :
    EditAuthOk P mem b roster op k.mode top stmt key path old ↔
      ValidBytes44 (arrBytes mem b 1312) (formatted k.ctx (d50Bytes stmt)) raw ∧
      policy P mem roster top key path (arrBytes mem b 1312) k := by
  have noUpdate : op ≠ 3#64 := by rcases reg with rfl | rfl | rfl <;> decide
  have pure := pure_iff checked (arrBytes mem b 1312) (d50Bytes stmt) k.ctx
    (by cases k <;> decide)
  rw [← pure]
  cases k <;> simp [EditAuthOk, noUpdate, reg, Kind.mode, Kind.ctx, policy]

/-- A DRGCER04 frame following the owner signature. Replies are packed
in increasing order of the selected seat indices. -/
structure Receipts where
  mask : Word
  digest : Dg
  replies : List UInt8

def Receipts.bytes (c : Receipts) : List UInt8 :=
  strBytes "DRGCER04" ++ leBytesN 2 c.mask ++ dgBytes c.digest ++ c.replies

def Receipts.signature (c : Receipts) (i : Fin 10) : List UInt8 :=
  (c.replies.drop (popcountBits c.mask i.val * sigBytes44)).take sigBytes44

/-- The signer arenas are advice. Check every selected signature against
the corresponding slice, and require that the frame ends at the last one. -/
def Receipts.matches (c : Receipts) (mem : Heap) (seat : Fin 10 → Word) : Bool :=
  decide (c.mask.toNat < 2 ^ 10) &&
  (c.replies.length == popcountBits c.mask 10 * sigBytes44) &&
  (List.finRange 10).all fun i =>
    !c.mask.getLsbD i.val || matchesArena44 mem (seat i) (c.signature i)

/-- The exact roster, statement and issuance checks of the global branch,
specialized to the indicated mask, digest, signer keys and reply bytes. -/
def Receipts.Valid (c : Receipts) (P : Permutation) (mem : Heap) (roster : ReceiptRosterVal)
    (top key : D50) (pk : List UInt8) (seat : Fin 10 → Word) : Prop :=
  2 ≤ roster.threshold.toNat ∧
  roster.threshold.toNat ≤ roster.totalSeats.toNat ∧
  roster.totalSeats.toNat ≤ 10 ∧
  (∀ i j : Fin 10, i.val < j.val → j.val < roster.totalSeats.toNat → roster.rk i ≠ roster.rk j) ∧
  c.mask.toNat < 2 ^ roster.totalSeats.toNat ∧
  roster.threshold.toNat ≤ popcountBits c.mask 10 ∧
  ∀ i : Fin 10, c.mask.getLsbD i.val = true →
    i.val < roster.totalSeats.toNat ∧
    receiptKeyHash P (arrBytes mem (seat i) 1312) = roster.rk i ∧
    ValidBytes44 (arrBytes mem (seat i) 1312) (formatted (strBytes "DRGTOPRF/ISSUED/v4")
      (dgBytes (receiptMsg P top key c.mask pk c.digest))) (c.signature i)

theorem Receipts.toGlobal {c : Receipts} {seat : Fin 10 → Word} {pk : List UInt8}
    (checked : c.matches mem seat = true) (ok : c.Valid P mem roster top key pk seat) :
    GlobalCertOk P mem roster top key pk := by
  obtain ⟨lo, le, hi, unique, bound, count, replies⟩ := ok
  refine ⟨lo, le, hi, unique, c.mask, c.digest, bound, count, ?_⟩
  intro i selected
  obtain ⟨index, pin, sig⟩ := replies i selected
  simp only [Receipts.matches, Bool.and_eq_true] at checked
  have h := List.all_eq_true.mp checked.2 i (List.mem_finRange i)
  have matchSeat : matchesArena44 mem (seat i) (c.signature i) = true := by simpa [selected] using h
  exact ⟨index, seat i, pin, (pure_iff matchSeat (arrBytes mem (seat i) 1312)
    (dgBytes (receiptMsg P top key c.mask pk c.digest)) (strBytes "DRGTOPRF/ISSUED/v4")
    (by decide)).mpr sig⟩

/-- Signature after the one-byte mode and the 1,312-byte public key. -/
def ownerSignature (payload : List UInt8) : List UInt8 :=
  (payload.drop (1 + pkBytes44)).take sigBytes44

def Kind.suffix (path : D50) (c : Receipts) : Kind → List UInt8
  | .scopedSecret => []
  | .scopedPublic => d50Bytes path
  | .globalHandle => c.bytes

/-- Require an exact opening, including mode, key, and every byte of the
suffix. A supplied receipt mask must fit the ten-seat roster. -/
def opens (payload : List UInt8) (mem : Heap) (b : Word) (k : Kind) (path : D50)
    (c : Receipts) (seat : Fin 10 → Word) : Bool :=
  let raw := ownerSignature payload
  (payload == (leBytesN 1 k.mode ++ arrBytes mem b pkBytes44 ++ raw ++ k.suffix path c)) &&
    matchesArena44 mem b raw &&
    match k with
    | .scopedSecret => true
    | .scopedPublic => decide (path.g.toNat < 2 ^ 16)
    | .globalHandle => c.matches mem seat

theorem opens_exact {payload : List UInt8} {k : Kind} {c : Receipts} {seat : Fin 10 → Word}
    (opened : opens payload mem b k path c seat = true) :
    payload = leBytesN 1 k.mode ++ arrBytes mem b pkBytes44 ++ ownerSignature payload ++ k.suffix path c ∧
    payload.length = match k with
      | .scopedSecret => 3733
      | .scopedPublic => 3783
      | .globalHandle => 3775 + popcountBits c.mask 10 * sigBytes44 := by
  simp only [opens, Bool.and_eq_true, beq_iff_eq] at opened
  obtain ⟨σ, dec, _⟩ := matchesArena44_iff.mp opened.1.2
  have len := congrArg List.length opened.1.1
  simp only [List.length_append, leBytesN_length, arrBytes_length, (decoded_fields44 dec).1] at len
  refine ⟨opened.1.1, ?_⟩
  cases k with
  | scopedSecret => exact len
  | scopedPublic =>
    rw [Kind.suffix, d50Bytes_length] at len
    exact len
  | globalHandle =>
    have checked : c.matches mem seat = true := opened.2
    simp only [Receipts.matches, Bool.and_eq_true, beq_iff_eq] at checked
    have replyLen := checked.1.2
    simp only [Kind.suffix, Receipts.bytes, List.length_append, leBytesN_length, dgBytes_length,
      show (strBytes "DRGCER04").length = 8 by decide, replyLen, pkBytes44, sigBytes44] at len
    change payload.length = 3775 + popcountBits c.mask 10 * 2420
    omega

/-- In the comparison variant, the owner part of the registration verdict
is exactly equality to the challenge on the wire. Keep the other policy
checks, the validated roots and the complete two-block message binding. -/
theorem compared_owner_iff {payload : List UInt8} {k : Kind} {c : Receipts}
    {seat : Fin 10 → Word} {roots ret : Word}
    (reg : op = 0#64 ∨ op = 1#64 ∨ op = 2#64)
    (opened : opens payload mem b k path c seat = true)
    (ran : sig44Result false mem b roots [2#64] ret) (table : RootsOk mem roots)
    (padded : shakePad 136 (shake256 (arrBytes mem b 1312) 64 ++ formatted k.ctx (d50Bytes stmt)) =
      arrBytes mem (b + w64 aMu44) 272) :
    EditAuthOk P mem b roster op k.mode top stmt key path old ↔
      computed44 mem b = (ownerSignature payload).take ctildeBytes44 ∧
      policy P mem roster top key path (arrBytes mem b 1312) k := by
  simp only [opens, Bool.and_eq_true] at opened
  have size : (64 + (formatted k.ctx (d50Bytes stmt)).length) / 136 + 1 = 2 := by
    simp only [formatted, List.length_append, d50Bytes_length, List.length_cons, List.length_nil]
    cases k <;> decide
  rw [owner_iff k reg opened.1.2, valid_iff_challenge44 opened.1.2 ran table _ size
    (fun i hi => by rw [padded]; exact arrBytes_getD _ _ _ _ hi)]

/-- Exact certificate opening plus raw signature verification implies
the original validator's authorization over the full registration digest.
All key derivations, receipt checks and contexts are retained. -/
theorem authorize {payload : List UInt8} {k : Kind} {c : Receipts} {seat : Fin 10 → Word}
    (home : D50) (owner ct blob : Dg) (lease : Word) (fee : Dg)
    (reg : op = 0#64 ∨ op = 1#64 ∨ op = 2#64)
    (opened : opens payload mem b k path c seat = true)
    (signed : ValidBytes44 (arrBytes mem b 1312)
      (formatted k.ctx (d50Bytes (hashRegister P home top key k.mode owner ct blob lease fee)))
      (ownerSignature payload))
    (keys : match k with
      | .scopedSecret => scopedSecretKey P (arrBytes mem b 1312) = key
      | .scopedPublic => hashSpubKey P (principalPin P (arrBytes mem b 1312)) path = key
      | .globalHandle => c.Valid P mem roster top key (arrBytes mem b 1312) seat) :
    EditAuthOk P mem b roster op k.mode top
      (hashRegister P home top key k.mode owner ct blob lease fee) key path old := by
  simp only [opens, Bool.and_eq_true] at opened
  refine (owner_iff k reg opened.1.2).mpr ⟨signed, ?_⟩
  cases k with
  | scopedSecret => exact keys
  | scopedPublic => exact keys
  | globalHandle => exact Receipts.toGlobal opened.2 keys

/- Seat 2 receives the second signature when seat 1 is absent. -/
#guard (Receipts.mk 5#64 Dg.zero (List.replicate 2420 0 ++ List.replicate 2420 1)).signature
  ⟨2, by decide⟩ == List.replicate 2420 1

#assert_std_axioms pure_iff owner_iff Receipts.toGlobal opens_exact compared_owner_iff authorize

end PanZk.Zkvm.SolanaSquared.DirectoryEditChild.RegistrationInput
