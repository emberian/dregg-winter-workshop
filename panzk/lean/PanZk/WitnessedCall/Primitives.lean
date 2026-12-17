import PanZk.WitnessedCall.Statement
import PanZk.ZkTls.ChaChaPolyEmit
import PanZk.Passkey.Sha256
import PanZk.Keccak.Keccak256Slab
import Dsig.Emit.TurboShake

/-! # `PanZk.WitnessedCall.Primitives` — the standard functions a witnessed call reads

`Statement.Primitives` leaves the four functions the relation reads as parameters. This module
gives each its standard definition on byte strings (`Bytes`, a list of byte values) and collects
them in `realPrimitives`, the instance every theorem about the circuits is stated with.

* `keccak256Bytes`: Keccak-256 with the original padding (`0x01`), the 32 bytes of
  `PanZk.Keccak.Keccak256Slab.keccak256Words` (little-endian words). `pqtlsn_wire::Keccak` is
  this function.
* `hkdfExpandLabel`: RFC 8446 §7.1 `HKDF-Expand-Label` over SHA-256: RFC 5869 `HKDF-Expand`
  of the `HkdfLabel` structure, with `PanZk.Passkey.hmacSha256` (RFC 2104 over the FIPS 180-4
  `PanZk.Passkey.sha256`).
* `chacha20Block`, `poly1305`, `aeadOpen`: RFC 8439 §2.3, §2.5 and §2.8. The block function is
  `ChaChaPolyEmit`'s: the state is packed two 32-bit words to a 64-bit word
  (`chachaInitBV`, `chacha20RoundsBV`, `add32Pair`), the form the emitted circuits are proved
  against (`chacha20EncBlock_sound`), here read and written as bytes. Poly1305 is the
  arithmetic of §2.5 on natural numbers.
* `valueCommit`: `TurboSHAKE256(salt ‖ value, 0x2A)[0..32]`.

Known-answer checks (`#guard`, evaluated when the module is checked): RFC 8439 §2.3.2 (block),
§2.5.2 (Poly1305), §2.8.2 (AEAD tag and the first ciphertext bytes, and opening the sealed
record); RFC 8448 §3 (the server application traffic key and IV of the example handshake). -/

namespace PanZk.WitnessedCall

open PanZk.ZkTls.ChaChaPolyEmit (chachaInitBV chacha20RoundsBV add32Pair)

set_option autoImplicit false

/-! ## Evaluation

`chacha20RoundsBV` keeps its state as a function, so evaluating it recomputes every earlier round
at each read. `chacha20RoundsFast` is equal and keeps each round's words; `@[csimp]` makes compiled
code (the checks at the end, and any program computing these specifications) use it. -/

/-- A ChaCha20 state's eight words. -/
def stVec (st : Fin 8 → BitVec 64) : Vector (BitVec 64) 8 := Vector.ofFn st

/-- The state of eight words. -/
def vecSt (v : Vector (BitVec 64) 8) : Fin 8 → BitVec 64 := fun i => v[i]

theorem vecSt_stVec (st : Fin 8 → BitVec 64) : vecSt (stVec st) = st := by
  funext i
  simp [vecSt, stVec]

/-- `chacha20RoundsBV` on states held as their words. -/
def chacha20RoundsVec : Nat → Vector (BitVec 64) 8 → Vector (BitVec 64) 8
  | 0, v => v
  | k + 1, v => chacha20RoundsVec k (stVec (PanZk.ZkTls.ChaChaPolyEmit.chacha20DoubleRoundBV (vecSt v)))

/-- `chacha20RoundsBV`, computing each round's words once. -/
def chacha20RoundsFast (n : Nat) (st : Fin 8 → BitVec 64) : Fin 8 → BitVec 64 :=
  vecSt (chacha20RoundsVec n (stVec st))

theorem chacha20RoundsVec_eq : ∀ (n : Nat) (st : Fin 8 → BitVec 64),
    vecSt (chacha20RoundsVec n (stVec st)) = chacha20RoundsBV n st
  | 0, st => vecSt_stVec st
  | k + 1, st => by
    simp only [chacha20RoundsVec, chacha20RoundsBV, vecSt_stVec]
    exact chacha20RoundsVec_eq k _

@[csimp] theorem chacha20RoundsBV_eq_fast : @chacha20RoundsBV = @chacha20RoundsFast := by
  funext n st
  exact (chacha20RoundsVec_eq n st).symm

/-- Bytes as `UInt8`s. -/
def toU8 (b : Bytes) : List UInt8 := b.map UInt8.ofNat

/-- `UInt8`s as bytes. -/
def ofU8 (b : List UInt8) : Bytes := b.map (·.toNat)

/-- The eight little-endian bytes of a word. -/
def wordBytes (w : BitVec 64) : Bytes := leBytes 8 w.toNat

/-- The words of a byte string, eight little-endian bytes each (the last one zero-padded). -/
def leWords : Nat → Bytes → List (BitVec 64)
  | 0, _ => []
  | n + 1, b => BitVec.ofNat 64 (leNat (b.take 8)) :: leWords n (b.drop 8)

/-! ## Keccak-256 and the value commitment -/

/-- Keccak-256 (original padding) of a byte string. -/
def keccak256Bytes (m : Bytes) : Bytes :=
  (PanZk.Keccak.Keccak256Slab.keccak256Words (toU8 m)).flatMap wordBytes

/-- `TurboSHAKE256(salt ‖ value, 0x2A)`, its first 32 bytes. -/
def valueCommitBytes (salt value : Bytes) : Bytes :=
  ofU8 (Dsig.Emit.turboShake256List (toU8 (salt ++ value)) 0x2A 32)

/-! ## HKDF-Expand-Label over SHA-256 (RFC 5869 §2.3, RFC 8446 §7.1) -/

/-- `HMAC-SHA256(key, msg)`. -/
def hmac (key msg : Bytes) : Bytes := ofU8 (PanZk.Passkey.hmacSha256 (toU8 key) (toU8 msg))

/-- `T(1) ‖ … ‖ T(n)` of RFC 5869 §2.3 from `T(i-1)` (`prev`) and the counter `i`. -/
def hkdfBlocks (prk info : Bytes) : Nat → Bytes → Nat → Bytes
  | 0, _, _ => []
  | n + 1, prev, i =>
    let t := hmac prk (prev ++ info ++ [i])
    t ++ hkdfBlocks prk info n t (i + 1)

/-- RFC 5869 `HKDF-Expand(PRK, info, L)` over SHA-256 (`L ≤ 255 · 32`). -/
def hkdfExpand (prk info : Bytes) (len : Nat) : Bytes :=
  (hkdfBlocks prk info ((len + 31) / 32) [] 1).take len

/-- RFC 8446 §7.1 `HkdfLabel`: the length (2 bytes, big-endian), `"tls13 " ‖ label` and the
context, each with a one-byte length. -/
def hkdfLabel (label ctx : Bytes) (len : Nat) : Bytes :=
  beBytes 2 len ++ [6 + label.length] ++ ascii "tls13 " ++ label ++ [ctx.length] ++ ctx

/-- RFC 8446 §7.1 `HKDF-Expand-Label(secret, label, context, length)` over SHA-256. -/
def hkdfExpandLabel (secret label ctx : Bytes) (len : Nat) : Bytes :=
  hkdfExpand secret (hkdfLabel label ctx len) len

/-! ## ChaCha20-Poly1305 (RFC 8439) -/

/-- The ChaCha20 block (RFC 8439 §2.3) of a 32-byte key, a block counter and a 12-byte nonce:
its 64 bytes. -/
def chacha20Block (key : Bytes) (ctr : Nat) (nonce : Bytes) : Bytes :=
  let ks := leWords 4 key
  let n := leWords 2 (leBytes 4 ctr ++ nonce)
  let ins : Nat → BitVec 64 := fun i => (ks ++ n).getD i 0#64
  (List.range 8).flatMap fun i =>
    if h : i < 8 then
      wordBytes (add32Pair (chacha20RoundsBV 10 (chachaInitBV ins) ⟨i, h⟩) (chachaInitBV ins ⟨i, h⟩))
    else []

/-- RFC 8439 §2.4: the keystream from block counter `ctr`, `n` blocks. -/
def chacha20Stream (key : Bytes) (nonce : Bytes) : Nat → Nat → Bytes
  | 0, _ => []
  | n + 1, ctr => chacha20Block key ctr nonce ++ chacha20Stream key nonce n (ctr + 1)

/-- RFC 8439 §2.4 encryption (and decryption) from block counter `1`. -/
def chacha20Xor (key nonce msg : Bytes) : Bytes :=
  (msg.zip (chacha20Stream key nonce ((msg.length + 63) / 64) 1)).map fun p => p.1 ^^^ p.2

/-- The Poly1305 prime `2^130 - 5`. -/
def polyP : Nat := 2 ^ 130 - 5

/-- RFC 8439 §2.5.1: `r` with its clamped bits cleared. -/
def polyClamp (r : Nat) : Nat := r &&& 0x0ffffffc0ffffffc0ffffffc0fffffff

/-- The Poly1305 accumulator after the 16-byte blocks of `msg` (the last one shorter when the
message is), each with its high bit, from `acc`. -/
def polyAcc (r : Nat) : Nat → Bytes → Nat → Nat
  | 0, _, acc => acc
  | n + 1, msg, acc =>
    if msg = [] then acc else
    let blk := msg.take 16
    polyAcc r n (msg.drop 16) ((acc + leNat blk + 2 ^ (8 * blk.length)) * r % polyP)

/-- RFC 8439 §2.5 Poly1305 of `msg` under the 32-byte one-time key `r ‖ s`: 16 bytes. -/
def poly1305 (key msg : Bytes) : Bytes :=
  let r := polyClamp (leNat (key.take 16))
  let s := leNat (slice key 16 16)
  leBytes 16 ((polyAcc r ((msg.length + 15) / 16) msg 0 + s) % 2 ^ 128)

/-- Zero bytes up to the next multiple of 16. -/
def pad16 (b : Bytes) : Bytes := List.replicate ((16 - b.length % 16) % 16) 0

/-- RFC 8439 §2.8 tag of additional data and ciphertext under key and nonce. -/
def aeadTag (key nonce aad ct : Bytes) : Bytes :=
  let otk := (chacha20Block key 0 nonce).take 32
  poly1305 otk (aad ++ pad16 aad ++ ct ++ pad16 ct ++ leBytes 8 aad.length ++ leBytes 8 ct.length)

/-- RFC 8439 §2.8 `AEAD_CHACHA20_POLY1305` decryption of ciphertext-with-tag: `none` when the
tag does not verify. -/
def aeadOpen (key nonce aad sealed : Bytes) : Option Bytes :=
  if sealed.length < 16 then none else
  let ct := sealed.take (sealed.length - 16)
  if sealed.drop (sealed.length - 16) = aeadTag key nonce aad ct then some (chacha20Xor key nonce ct)
  else none

/-- RFC 8439 §2.8 encryption: ciphertext followed by its tag. -/
def aeadSeal (key nonce aad pt : Bytes) : Bytes :=
  let ct := chacha20Xor key nonce pt
  ct ++ aeadTag key nonce aad ct

/-! ## The instance -/

/-- The standard primitives. -/
def realPrimitives : Primitives where
  keccak256 := keccak256Bytes
  hkdfExpandLabel := hkdfExpandLabel
  chachaPolyOpen := aeadOpen
  valueCommit := valueCommitBytes

/-! ## Known answers -/

/-- Lowercase hexadecimal of bytes. -/
def hexOf (b : Bytes) : String :=
  String.join (b.map fun x => String.ofList [Nat.digitChar (x / 16), Nat.digitChar (x % 16)])

/-- Bytes of a hexadecimal string. -/
def ofHex (s : String) : Bytes :=
  let v (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
  let rec go : List Char → Bytes
    | a :: b :: rest => (16 * v a + v b) :: go rest
    | _ => []
  go s.toList

-- RFC 8439 §2.3.2.
#guard hexOf (chacha20Block (List.range 32) 1 (ofHex "000000090000004a00000000")) =
  "10f1e7e4d13b5915500fdd1fa32071c4c7d1f4c733c068030422aa9ac3d46c4e" ++
  "d2826446079faa0914c2d705d98b02a2b5129cd1de164eb9cbd083e8a2503c4e"

-- RFC 8439 §2.5.2.
#guard hexOf (poly1305 (ofHex "85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b")
    (ascii "Cryptographic Forum Research Group")) = "a8061dc1305136c6c22b8baf0c0127a9"

/-- RFC 8439 §2.8.2's plaintext. -/
def sunscreen : Bytes :=
  ascii "Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it."

-- RFC 8439 §2.8.2: the tag, the first sixteen ciphertext bytes, and opening what was sealed.
#guard
  let key := (List.range 32).map (0x80 + ·)
  let nonce := ofHex "070000004041424344454647"
  let aad := ofHex "50515253c0c1c2c3c4c5c6c7"
  let sealed := aeadSeal key nonce aad sunscreen
  hexOf (sealed.drop (sealed.length - 16)) = "1ae10b594f09e26a7e902ecbd0600691" ∧
    hexOf (sealed.take 16) = "d31a8d34648e60db7b86afbc53ef7ec2" ∧
    aeadOpen key nonce aad sealed = some sunscreen ∧
    aeadOpen key nonce (ofHex "50515253c0c1c2c3c4c5c6c8") sealed = none

-- RFC 8448 §3: the server application traffic key and IV (the vector is for a 16-byte key).
#guard
  let sats := ofHex "a11af9f05531f856ad47116b45a950328204b4f44bfb6b3a4b4f1f3fcb631643"
  hexOf (hkdfExpandLabel sats (ascii "key") [] 16) = "9f02283b6c9c07efc26bb9f2ac92e356" ∧
    hexOf (hkdfExpandLabel sats (ascii "iv") [] 12) = "cf782b88dd83549aadf1e984"

end PanZk.WitnessedCall
