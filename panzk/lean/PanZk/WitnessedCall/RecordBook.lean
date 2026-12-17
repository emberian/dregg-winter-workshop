import PanZk.WitnessedCall.Primitives
import PanZk.Zkvm.SemVmChaCha
import PanZk.ZkTls.HkdfSha256Emit

/-! # `PanZk.WitnessedCall.RecordBook` — opening one direction of a witnessed call's records in `sem_vm`

The record layer of a witnessed call as a `sem_vm` book (`recordBook`, emitted as
`witnessed_records.sembook`). One root call opens the records of one direction of a TLS 1.3
session under `TLS_CHACHA20_POLY1305_SHA256` (`Statement.appStream`): from a hidden traffic secret
it derives the record key and IV (RFC 8446 §7.3, `Statement.trafficKeyIv`), opens every record at
its sequence number (`Statement.recordNonce`) with its Poly1305 tag checked, splits each inner
plaintext into content, type and zero padding (`Statement.innerSplit`), follows a `KeyUpdate` to
the next secret (`Statement.nextSecret`) and ends at the peer's `close_notify`. The content of the
application-data records is the direction's plaintext stream, which it binds, byte for byte, to
the stream cells the text regions read (`certcall-text`'s convention: 16 bytes a cell, two
little-endian words, from a base cell).

## What is public

The record ciphertexts are public inputs in this cut: the book hashes every cell of the record
area into a chain digest (the book's one-block sponge, TurboSHAKE's `Keccak-p[1600, 12]`, two
cells per hash), and the verifier, who holds the records and recomputes pqtlsn's record
commitments from them with pqtlsn's own functions, recomputes the chain. The root returns a hash
record whose four words are the statement's `settled_root`: the book sponge's hash of the
secret's commitment `C` (`Keccak-256(prefix ‖ secret)`, 24 rounds through the hosted `kfBlock`,
the prefix `pqtlsn/sats` for the response (`arg1 = 0`) and `pqtlsn/cats` for the request
(`arg1 = 1`)) and the chain digest `D`. So a verifier learns the
records (their lengths among them) and the statement's commitment; not the secret, the keys, or
the plaintext.

## Arena layout (cells are pairs of words)

* Root advice at `arg0`: `(sec0, sec1) (sec2, sec3)` the secret's little-endian words; the key
  `(k0, k1) (k2, k3)`; `(ivLo, ivHi)` (IV bytes `0..4` as the low half of `ivLo`, bytes `4..12`
  as `ivHi`); the next secret `(n0, n1) (n2, n3)`; `(recPtr, base)`; `(streamLen, adv)`; the
  chain digest `(d0, d1) (d2, d3)`.
* The record area at `recPtr`, record after record: a header cell `(hdr, ctLen)` (the five
  header bytes, little-endian, and the ciphertext length without the tag), the ciphertext cells
  (16 bytes each, zero past the ciphertext, padded with zero cells to a multiple of four), the tag
  cell; after the last record a zero cell (read only by a direction that may end without
  `close_notify`).
* Per-record advice at `adv`, six cells a record: `(L, type)` the content length and the content
  type, then for a `KeyUpdate` the next key, IV and next-next secret (as at the root).
* The stream cells from `base`.

## Regions

`dir_root` (0), `kdf` (1, checks a key, IV and next secret against a secret by eight hosted
SHA-256 compressions), `rec_start` (2, the record's nonce, one-time key, the additional data's
Poly1305 block), `chunk` (3, four ciphertext cells: one hosted ChaCha20 block, four Poly1305
steps, eight plaintext words checked against the stream and the padding), `rec_end` (4, the tag,
the content type, a `KeyUpdate`, the final checks at `close_notify`). The record regions pass the
direction's state to one another as carried inputs and continue by calling the next region. -/

namespace PanZk.WitnessedCall.RecordBook

open PanZk.Zkvm.WordCompile (ShiftOp WordCircuit WordAndRow)
open PanZk.Zkvm.SemVmRegionsEmit

set_option autoImplicit false

/-! ## 1. The hosted SHA-256 compression -/

/-- The chaining value's words in `sha256CompressProg` (`sha256Compress_input_words`). -/
def shaCvWords : List Nat := [211, 210, 209, 208, 279, 278, 277, 276]

/-- Word `p` of `sha256CompressProg` in the hosted order: the block `0..16`, then the chaining
value `16..24` (swapped with the words it displaces); the output stays at `920..928`. -/
def shaPerm (p : Nat) : Nat :=
  match shaCvWords.idxOf? p with
  | some i => 16 + i
  | none => if 16 ≤ p ∧ p < 24 then shaCvWords.getD (p - 16) p else p

/-- The SHA-256 compression with its inputs first. -/
def shaCircuit : WordCircuit where
  numWords := 936
  inputWords := 24
  outputOffset := 920
  outputWords := 8
  andRows := PanZk.ZkTls.HkdfSha256Emit.sha256CompressProg.rows.map (WordAndRow.rename shaPerm)
  mulRows := []

def shaBlock : HostedCircuit := ⟨shaCircuit, rfl⟩

theorem shaCircuit_sat_iff (w : Nat → BitVec 64) :
    shaCircuit.Sat w ↔ PanZk.ZkTls.HkdfSha256Emit.sha256CompressProg.Sat (w ∘ shaPerm) := by
  constructor
  · intro h r hr
    exact (WordAndRow.sat_rename _ r w).mp (h.1 _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
  · intro h
    refine ⟨fun r hr => ?_, fun r hr => nomatch hr⟩
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    exact (WordAndRow.sat_rename _ r' w).mpr (h r' hr')

theorem shaPerm_cv : ∀ i < 8, shaPerm (PanZk.Passkey.Sha256Slab.sIdx 0 0 i) = 16 + i := by decide
theorem shaPerm_blk : ∀ j < 16, shaPerm (PanZk.Passkey.Sha256Slab.wIdx 0 j) = j := by decide
theorem shaPerm_out : ∀ i < 8, shaPerm (PanZk.Passkey.Sha256Slab.oIdx 0 i) = 920 + i := by decide

open PanZk.Passkey.Sha256Slab (u) in
/-- **The hosted compression computes SHA-256's.** A satisfying assignment of `shaCircuit` holds,
in the low halves of its output words `920 .. 928`, the FIPS 180-4 compression of the chaining
value in the low halves of words `16 .. 24` and the block in the low halves of words `0 .. 16`. -/
theorem shaBlock_sound (w : Nat → BitVec 64) (h : shaCircuit.Sat w) (H : Vector UInt32 8)
    (M : Vector UInt32 16) (hH : ∀ (i : Nat) (hi : i < 8), u (w (16 + i)) = H[i])
    (hM : ∀ (j : Nat) (hj : j < 16), u (w j) = M[j]) :
    ∀ (i : Nat) (hi : i < 8), u (w (920 + i)) = (Dsig.Emit.RealCrypto.sha256Compress H M)[i] := by
  intro i hi
  have := PanZk.ZkTls.HkdfSha256Emit.sha256Compress_sound (w ∘ shaPerm) H M ((shaCircuit_sat_iff w).mp h)
    (fun k hk => by simp only [Function.comp_apply, shaPerm_cv k hk]; exact hH k hk)
    (fun k hk => by simp only [Function.comp_apply, shaPerm_blk k hk]; exact hM k hk) i hi
  simpa only [Function.comp_apply, shaPerm_out i hi] using this

/-! ## 1b. The hosted `Keccak-f[1600]`

The book's sponge is TurboSHAKE's `Keccak-p[1600, 12]` (`hashKind := .turboShake12`, the kind the
value commitments of the composed book use), while the statement's secret commitments are
Keccak-256 (24 rounds). `kfBlock` hosts the 24 rounds as word rows: the 600 chi rows of
`PanZk.Keccak.Keccak256Slab.emitKeccakF 0`, the input state at words `0 .. 25`, the output at
`600 .. 625`. -/

/-- `Keccak-f[1600]` as a word circuit. -/
def kfCircuit : WordCircuit where
  numWords := 625
  inputWords := 25
  outputOffset := 600
  outputWords := 25
  andRows := (PanZk.Keccak.Keccak256Slab.emitKeccakF 0).map PanZk.Zkvm.WordCompile.slabRowToWord
  mulRows := []

def kfBlock : HostedCircuit := ⟨kfCircuit, rfl⟩

/-- **The hosted permutation computes `Keccak-f[1600]`.** A satisfying assignment of `kfCircuit`
holds at words `600 .. 625` the 24-round permutation of words `0 .. 25`. -/
theorem kfBlock_sound (w : Nat → BitVec 64) (h : kfCircuit.Sat w) :
    ∀ i, i < 25 → w (600 + i) = PanZk.Keccak.Keccak256Slab.keccakF w i := by
  have hp : PanZk.Keccak.Keccak256Slab.PermOk w 0 := fun r hr =>
    (PanZk.Zkvm.WordCompile.slabRowToWord_sat_iff r w).mp (h.1 _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
  intro i hi
  have := hp.out i hi
  simp only [Nat.zero_add] at this
  exact this

/-! ## 2. Word helpers -/

abbrev V := Nat

def kc (c : Nat) : SP V := SP.const (BitVec.ofNat 64 c)
def onesW : SP V := SP.const (BitVec.allOnes 64)
def andK (a : V) (c : Nat) : SP V := do let k ← kc c; SP.and a k
/-- The mask of bit `i` of `a`. -/
def bitM (a : V) (i : Nat) : SP V := do
  let s ← if i = 0 then pure a else SP.shr a i.toUInt8
  SP.bit0 s
/-- `a + b` and its carry (`0` or `1`). -/
def addc (a b : V) : SP (V × V) := do
  let s ← SP.add a b
  let c ← SP.ltu s a
  let c1 ← SP.shr c 63
  return (s, c1)
def eqM (a b : V) : SP V := SP.eq a b
def neM (a b : V) : SP V := do let x ← SP.xor a b; SP.neZero x
def notM (a : V) : SP V := SP.not a
def andM (a b : V) : SP V := SP.and a b
def orM (a b : V) : SP V := SP.or a b

/-- `x` shifted left by `8 s` bits, `s < 8` given by the masks of its bits. -/
def shlVar (x : V) (s : V × V × V) : SP V := do
  let x1 ← SP.shl x 8
  let y1 ← SP.mux s.1 x1 x
  let x2 ← SP.shl y1 16
  let y2 ← SP.mux s.2.1 x2 y1
  let x3 ← SP.shl y2 32
  SP.mux s.2.2 x3 y2

/-- `x` shifted right by `8 (7 - s)` bits. -/
def shrVarInv (x : V) (s : V × V × V) : SP V := do
  let x1 ← SP.shr x 8
  let y1 ← SP.mux s.1 x x1
  let x2 ← SP.shr y1 16
  let y2 ← SP.mux s.2.1 y1 x2
  let x3 ← SP.shr y2 32
  SP.mux s.2.2 y2 x3

/-- The mask of the bytes `b < 8` of a word with `y + b < A`. -/
def lowBytesClamp (a y : V) : SP V := do
  let y8 ← SP.addK y 8#64
  let notAll ← SP.ltu a y8
  let nonEmpty ← SP.ltu y a
  let t ← SP.sub a y
  let t0 ← bitM t 0
  let t1 ← bitM t 1
  let t2 ← bitM t 2
  let ones ← onesW
  let sh ← shlVar ones (t0, t1, t2)
  let part ← SP.not sh
  let z ← kc 0
  let m ← SP.mux nonEmpty part z
  SP.mux notAll m ones

/-- The four bytes of the low half of `x`, reversed (a 32-bit byte swap). -/
def bswap32 (x : V) : SP V := do
  let b0 ← andK x 0xff
  let x8 ← SP.shr x 8
  let b1 ← andK x8 0xff
  let x16 ← SP.shr x 16
  let b2 ← andK x16 0xff
  let x24 ← SP.shr x 24
  let b3 ← andK x24 0xff
  let c0 ← SP.shl b0 24
  let c1 ← SP.shl b1 16
  let c2 ← SP.shl b2 8
  let r ← SP.xor c0 c1
  let r ← SP.xor r c2
  SP.xor r b3

/-- The eight bytes of `x`, reversed. -/
def bswap64 (x : V) : SP V := do
  let lo ← bswap32 x
  let hi ← SP.shr x 32
  let hs ← bswap32 hi
  let l ← SP.shl lo 32
  SP.xor l hs

/-! ## 3. Poly1305 -/

/-- One Poly1305 step: `(h + m + 2^128) · r`, partly reduced, on limbs `h = h0 + 2^64 h1 + 2^128 h2`
(`h2 ≤ 4`), `m = m0 + 2^64 m1`, `r = r0 + 2^64 r1` clamped and `s1 = r1 + r1 / 4`. -/
def polyStep (h0 h1 h2 r0 r1 s1 m0 m1 : V) : SP (V × V × V) := do
  let (a0, c0) ← addc h0 m0
  let (t, c1) ← addc h1 m1
  let (a1, c2) ← addc t c0
  let a2 ← SP.addK h2 1#64
  let a2 ← SP.add a2 c1
  let a2 ← SP.add a2 c2
  let (p00l, p00h) ← SP.mul a0 r0
  let (p11l, p11h) ← SP.mul a1 s1
  let (d0l, k0) ← addc p00l p11l
  let d0h ← SP.add p00h p11h
  let d0h ← SP.add d0h k0
  let (p01l, p01h) ← SP.mul a0 r1
  let (p10l, p10h) ← SP.mul a1 r0
  let (q2, _) ← SP.mul a2 s1
  let (e1, k1) ← addc p01l p10l
  let (d1l, k2) ← addc e1 q2
  let d1h ← SP.add p01h p10h
  let d1h ← SP.add d1h k1
  let d1h ← SP.add d1h k2
  let (q3, _) ← SP.mul a2 r0
  let (n1, k3) ← addc d1l d0h
  let hh ← SP.add q3 d1h
  let hh ← SP.add hh k3
  let hiq ← andK hh (2 ^ 64 - 4)
  let hq ← SP.shr hh 2
  let c5 ← SP.add hiq hq
  let n2 ← andK hh 3
  let (o0, k4) ← addc d0l c5
  let (o1, k5) ← addc n1 k4
  let o2 ← SP.add n2 k5
  return (o0, o1, o2)

/-- The tag of a Poly1305 accumulator `h < 2 p` and the key half `s`. -/
def polyTag (h0 h1 h2 s0 s1 : V) : SP (V × V) := do
  let (g0, c0) ← addc h0 (← kc 5)
  let (g1, c1) ← addc h1 c0
  let g2 ← SP.add h2 c1
  let big ← SP.shr g2 2
  let ge ← SP.neZero big
  let f0 ← SP.mux ge g0 h0
  let f1 ← SP.mux ge g1 h1
  let (t0, c) ← addc f0 s0
  let t1 ← SP.add f1 s1
  let t1 ← SP.add t1 c
  return (t0, t1)

/-! ## 4. The direction's state -/

/-- Positions of the carried state the record regions pass on. -/
def iKey : Nat := 0      -- 4 words
def iIvLo : Nat := 4
def iIvHi : Nat := 5
def iSeq : Nat := 6
def iNxt : Nat := 7      -- 4 words: the next secret
def iDg : Nat := 11      -- 4 words: the chain digest so far
def iBase : Nat := 15
def iPos : Nat := 16     -- stream bytes written before this record
def iSlen : Nat := 17
def iDx : Nat := 18      -- 4 words: the chain digest the root returns
def iAdv : Nat := 22
def iH : Nat := 23       -- 3 words: the Poly1305 accumulator
def iR0 : Nat := 26
def iR1 : Nat := 27
def iS1 : Nat := 28
def iSk : Nat := 29      -- 2 words: the tag key half `s`
def iCt : Nat := 31
def iL : Nat := 32
def iTyp : Nat := 33
def iNlo : Nat := 34
def iNhi : Nat := 35
def iCtr : Nat := 36
def iY : Nat := 37
def iPrev : Nat := 38
def iSb : Nat := 39      -- 3 words: masks of the bits of `pos mod 8`
def iK0 : Nat := 42      -- stream word of the record's first content byte
def iLowM : Nat := 43
def iOn : Nat := 44
def iTypAcc : Nat := 45
def iPt0 : Nat := 46
def iHdr : Nat := 47
def iLs : Nat := 48      -- `L + pos mod 8`
def iL1 : Nat := 49      -- `L + 1`
def iClose : Nat := 50   -- mask: the direction must end with `close_notify`
def nState : Nat := 51

/-- The incoming state of a record region: its carried inputs. -/
def inState : Array V := (Array.range nState).map (2 + ·)

/-- `st` with `xs` written from position `i`. -/
def setAt (st : Array V) (i : Nat) (xs : List V) : Array V :=
  (xs.zipIdx i).foldl (fun a (x, j) => a.set! j x) st

def get (st : Array V) (i : Nat) : V := st.getD i 0

/-! ## 5. The regions -/

def ridRoot : Nat := 0
def ridKdf : Nat := 1
def ridStart : Nat := 2
def ridChunk : Nat := 3
def ridEnd : Nat := 4

/-- The SHA-256 initial value. -/
def shaIv : List Nat := (List.range 8).map fun i => (Dsig.Emit.RealCrypto.shaH0[i]!).toNat

/-- A one-block message as sixteen big-endian 32-bit words after `prefixLen` bytes of earlier
blocks: `msg ‖ 0x80 ‖ 0* ‖ bit length`. -/
def padBlockWords (msg : Bytes) (prefixLen : Nat) : List Nat :=
  let blk := msg ++ [0x80] ++ List.replicate (56 - msg.length - 1) 0 ++ beBytes 8 (8 * (prefixLen + msg.length))
  (List.range 16).map fun j => leNat ((slice blk (4 * j) 4).reverse)

/-- The HMAC message block of `HKDF-Expand-Label(·, label, "", len)`'s first output block. -/
def labelBlock (label : String) (len : Nat) : List Nat :=
  padBlockWords (hkdfLabel (ascii label) [] len ++ [1]) 64

def shaCall (blk : List V) (cv : List V) : SP (List V) := do
  let outs ← SP.block shaBlock (blk ++ cv)
  outs.mapM fun o => andK o 0xffffffff

/-- `kdf` (region 1): carried `secret (4), key (4), ivLo, ivHi, next (4)`. Traps unless the key,
IV and next secret are those of the secret: `HKDF-Expand-Label(secret, "key" | "iv" |
"traffic upd", "", 32 | 12 | 32)`. -/
def kdfSrc : SemSrc := SP.regionC ridKdf "kdf" 1 14 do
  let sec := (List.range 4).map (2 + ·)
  let mut kbe : List V := []
  for w in sec do
    let lo ← bswap32 w
    let h ← SP.shr w 32
    let hi ← bswap32 h
    kbe := kbe ++ [lo, hi]
  let ipadK ← kc 0x36363636
  let opadK ← kc 0x5c5c5c5c
  let ip ← kbe.mapM fun k => SP.xor k ipadK
  let op ← kbe.mapM fun k => SP.xor k opadK
  let iv0 ← shaIv.mapM kc
  let ist ← shaCall (ip ++ List.replicate 8 ipadK) iv0
  let ost ← shaCall (op ++ List.replicate 8 opadK) iv0
  let outerTail ← (padBlockWords (List.replicate 32 0) 64).drop 8 |>.mapM kc
  let hmac (label : String) (len : Nat) : SP (List V) := do
    let lb ← (labelBlock label len).mapM kc
    let inner ← shaCall lb ist
    shaCall (inner ++ outerTail) ost
  let toLe (be : List V) : SP (List V) := do
    (List.range (be.length / 2)).mapM fun i => do
      let lo ← bswap32 (be.getD (2 * i) 0)
      let hi ← bswap32 (be.getD (2 * i + 1) 0)
      let hs ← SP.shl hi 32
      SP.xor lo hs
  let key ← hmac "key" 32
  let iv ← hmac "iv" 12
  let upd ← hmac "traffic upd" 32
  let keyLe ← toLe key
  let nxtLe ← toLe upd
  let ivLo ← bswap32 (iv.getD 0 0)
  let ivHiL ← bswap32 (iv.getD 1 0)
  let ivHiH ← bswap32 (iv.getD 2 0)
  let ivHiS ← SP.shl ivHiH 32
  let ivHi ← SP.xor ivHiL ivHiS
  let claims := (List.range 4).map (6 + ·) ++ [10, 11] ++ (List.range 4).map (12 + ·)
  let got := keyLe ++ [ivLo, ivHi] ++ nxtLe
  let mut bad ← kc 0
  for (g, c) in got.zip claims do
    let d ← SP.xor g c
    bad ← SP.or bad d
  let b ← SP.neZero bad
  SP.trapIf b
  kc 0

/-- `rec_start` (region 2) on the header cell `arg0`: the record's nonce and one-time key, the
additional data's Poly1305 block, the stream parameters; continues with `chunk`. A zero header
word instead ends the direction's records (`Statement.appStream` without `closed`), allowed only
when the state's `iClose` mask is clear, with the stream whole and the chain digest final. -/
def recStartSrc : SemSrc := SP.regionC ridStart "rec_start" 1 nState do
  let st := inState
  let p ← SP.arg0
  let tru ← onesW
  let z ← kc 0
  let (hdr, ctLen) ← SP.consRead tru p
  let (l, typ) ← SP.consRead tru (get st iAdv)
  -- a zero header word ends the records: allowed when the direction need not end with
  -- `close_notify`, with the stream whole and the chain digest the root's
  let isEnd ← SP.isZero hdr
  let live ← notM isEnd
  let posEnd ← neM (get st iPos) (get st iSlen)
  let mut endBad ← andK (get st iClose) 1
  endBad ← orM endBad posEnd
  for i in [0:4] do
    let e ← neM (get st (iDg + i)) (get st (iDx + i))
    endBad ← orM endBad e
  let endTrap ← andM isEnd endBad
  SP.trapIf endTrap
  -- the header: application data, TLS 1.2 version, length `ctLen + 16 < 2^16`
  let len ← SP.addK ctLen 16#64
  let lhi ← SP.shr len 8
  let llo ← andK len 0xff
  let e1 ← SP.shl lhi 24
  let e2 ← SP.shl llo 32
  let base ← kc 0x030317
  let ex ← SP.xor base e1
  let ex ← SP.xor ex e2
  let b1 ← neM ex hdr
  let lok ← SP.ltu ctLen (← kc (2 ^ 16 - 16))
  let b2 ← notM lok
  -- the content type is one of the three the stream knows, with its byte inside the record
  let t21 ← eqM typ (← kc 21)
  let t22 ← eqM typ (← kc 22)
  let t23 ← eqM typ (← kc 23)
  let tok ← orM t21 t22
  let tok ← orM tok t23
  let b3 ← notM tok
  let lin ← SP.ltu l ctLen
  let b4 ← notM lin
  let bad ← orM b1 b2
  let bad ← orM bad b3
  let bad ← orM bad b4
  let bad ← andM bad live
  SP.trapIf bad
  -- nonce: the IV xor the big-endian sequence number
  let nlo ← SP.shl (get st iIvLo) 32
  let bs ← bswap64 (get st iSeq)
  let nhi ← SP.xor (get st iIvHi) bs
  let keyW := (List.range 4).map fun i => get st (iKey + i)
  let otk ← SP.block PanZk.Zkvm.SemVmChaCha.chachaBlock (keyW ++ [nlo, nhi] ++ List.replicate 8 z)
  let r0 ← andK (otk.getD 0 0) 0x0ffffffc0fffffff
  let r1 ← andK (otk.getD 1 0) 0x0ffffffc0ffffffc
  let r1q ← SP.shr r1 2
  let s1 ← SP.add r1 r1q
  let (h0, h1, h2) ← polyStep z z z r0 r1 s1 hdr z
  -- the stream: this record's content starts at byte `pos`
  let pos := get st iPos
  let sb0 ← bitM pos 0
  let sb1 ← bitM pos 1
  let sb2 ← bitM pos 2
  let k0 ← SP.shr pos 3
  let ones ← onesW
  let lowM ← shlVar ones (sb0, sb1, sb2)
  let s7 ← andK pos 7
  let ls ← SP.add l s7
  let l1 ← SP.addK l 1#64
  let one ← kc 1
  let st' := setAt st iH [h0, h1, h2, r0, r1, s1, otk.getD 2 0, otk.getD 3 0, ctLen, l, typ, nlo, nhi, one,
    z, z, sb0, sb1, sb2, k0, lowM, t23, z, z, hdr, ls, l1]
  let c63 ← SP.addK ctLen 63#64
  let nch ← SP.shr c63 6
  let p1 ← SP.addK p 1#64
  let cid ← kc ridChunk
  SP.callC live cid p1 nch st'.toList

/-- Checks of one plaintext word `pt` (record bytes `y .. y + 8`) and the stream word it fills:
the stream bytes the record's content covers equal it (shifted by `pos mod 8`), the padding bytes
after the type byte are zero; returns the failures, the type byte in place, and the mask of the
word's bytes inside the ciphertext. -/
def checkWord (st : Array V) (pt prev y : V) : SP (V × V × V) := do
  let sb := (get st iSb, get st (iSb + 1), get st (iSb + 2))
  let a ← shlVar pt sb
  let pv ← SP.shr prev 8
  let b ← shrVarInv pv sb
  let e ← SP.xor a b
  let hm ← lowBytesClamp (get st iLs) y
  let y0 ← SP.isZero y
  let ones ← onesW
  let lm ← SP.mux y0 (get st iLowM) ones
  let m ← SP.and hm lm
  let m ← SP.and m (get st iOn)
  let y3 ← SP.shr y 3
  let kw ← SP.add (get st iK0) y3
  let kh ← SP.shr kw 1
  let cell ← SP.add (get st iBase) kh
  let rd ← SP.neZero m
  let (f, s) ← SP.consRead rd cell
  let odd ← bitM kw 0
  let w ← SP.mux odd s f
  let diff ← SP.xor w e
  let bad1 ← SP.and diff m
  let gtL ← lowBytesClamp (get st iL1) y
  let ltCt ← lowBytesClamp (get st iCt) y
  let atL ← lowBytesClamp (get st iL) y
  let ngt ← SP.not gtL
  let zm ← SP.and ngt ltCt
  let bad2 ← SP.and pt zm
  let natL ← SP.not atL
  let tm ← SP.and gtL natL
  let tb ← SP.and pt tm
  let bad ← SP.or bad1 bad2
  return (bad, tb, ltCt)

/-- `chunk` (region 3) on the ciphertext cells `arg0 .. arg0 + 4`, `arg1` chunks left in the
record: one ChaCha20 block, four Poly1305 steps (those inside the ciphertext), the chain digest,
the eight plaintext words checked, the ciphertext bytes past the ciphertext's length zero (so the
cells are the ciphertext padded as RFC 8439 §2.8 pads it for the tag); continues with `chunk` or
`rec_end`. -/
def chunkSrc : SemSrc := SP.regionC ridChunk "chunk" 1 nState do
  let st := inState
  let p ← SP.arg0
  let m ← SP.arg1
  let tru ← onesW
  let mut cts : Array V := #[]
  for i in [0:4] do
    let a ← if i = 0 then pure p else SP.addK p (BitVec.ofNat 64 i)
    let (x, y) ← SP.consRead tru a
    cts := (cts.push x).push y
  let n0 ← SP.xor (get st iNlo) (get st iCtr)
  let keyW := (List.range 4).map fun i => get st (iKey + i)
  let pt ← SP.block PanZk.Zkvm.SemVmChaCha.chachaBlock (keyW ++ [n0, get st iNhi] ++ cts.toList)
  -- Poly1305 over the cells inside the ciphertext
  let mut h0 := get st iH
  let mut h1 := get st (iH + 1)
  let mut h2 := get st (iH + 2)
  let y := get st iY
  for i in [0:4] do
    let yi ← if i = 0 then pure y else SP.addK y (BitVec.ofNat 64 (16 * i))
    let inside ← SP.ltu yi (get st iCt)
    let (o0, o1, o2) ← polyStep h0 h1 h2 (get st iR0) (get st iR1) (get st iS1) (cts[2 * i]!) (cts[2 * i + 1]!)
    h0 ← SP.mux inside o0 h0
    h1 ← SP.mux inside o1 h1
    h2 ← SP.mux inside o2 h2
  -- the chain digest
  let dg := (List.range 4).map fun i => get st (iDg + i)
  let (a0, a1, a2, a3) ← SP.hash64 tru (dg ++ (cts.toList.take 4))
  let (d0, d1, d2, d3) ← SP.hash64 tru ([a0, a1, a2, a3] ++ (cts.toList.drop 4))
  -- the plaintext words
  let mut prev := get st iPrev
  let mut bad ← kc 0
  let mut typAcc := get st iTypAcc
  for i in [0:8] do
    let yi ← if i = 0 then pure y else SP.addK y (BitVec.ofNat 64 (8 * i))
    let w := pt.getD i 0
    let (b, tb, inCt) ← checkWord st w prev yi
    -- the ciphertext word is zero past the ciphertext
    let outCt ← SP.not inCt
    let pad ← SP.and (cts[i]!) outCt
    bad ← SP.or bad b
    bad ← SP.or bad pad
    typAcc ← SP.or typAcc tb
    prev := w
  let nb ← SP.neZero bad
  SP.trapIf nb
  let y0 ← SP.isZero y
  let pt0 ← SP.mux y0 (pt.getD 0 0) (get st iPt0)
  let ctr ← SP.addK (get st iCtr) 1#64
  let y' ← SP.addK y 64#64
  let st' := setAt (setAt (setAt (setAt st iH [h0, h1, h2]) iDg [d0, d1, d2, d3]) iCtr [ctr, y', prev])
    iTypAcc [typAcc, pt0]
  let m1 ← SP.subK m 1#64
  let more ← SP.neZero m1
  let last ← SP.isZero m1
  let p4 ← SP.addK p 4#64
  let cid ← kc ridChunk
  let eid ← kc ridEnd
  let z ← kc 0
  let r1 ← SP.callC more cid p4 m1 st'.toList
  let r2 ← SP.callC last eid p4 z st'.toList
  SP.xor r1 r2

/-- `rec_end` (region 4) on the tag cell `arg0`: the last stream word, the lengths block, the tag,
the content type, the chain digest; a `KeyUpdate` moves to the next secret; `close_notify` ends
the direction (the chain digest is the root's, the stream is whole); otherwise continues with
`rec_start` on the next record. -/
def recEndSrc : SemSrc := SP.regionC ridEnd "rec_end" 1 nState do
  let st := inState
  let p ← SP.arg0
  let tru ← onesW
  let z ← kc 0
  let (t0, t1) ← SP.consRead tru p
  let y := get st iY
  let (b0, tb, _) ← checkWord st z (get st iPrev) y
  let typAcc ← SP.or (get st iTypAcc) tb
  let five ← kc 5
  let (h0, h1, h2) ← polyStep (get st iH) (get st (iH + 1)) (get st (iH + 2)) (get st iR0) (get st iR1)
    (get st iS1) five (get st iCt)
  let (g0, g1) ← polyTag h0 h1 h2 (get st iSk) (get st (iSk + 1))
  let bt0 ← neM g0 t0
  let bt1 ← neM g1 t1
  -- the type byte sits at `L` and is the record's type
  let l := get st iL
  let typ := get st iTyp
  let lb0 ← bitM l 0
  let lb1 ← bitM l 1
  let lb2 ← bitM l 2
  let tw ← shlVar typ (lb0, lb1, lb2)
  let bty ← neM tw typAcc
  let nb0 ← SP.neZero b0
  let bad ← orM nb0 bt0
  let bad ← orM bad bt1
  let bad ← orM bad bty
  -- the chain digest over the header and tag cells
  let dg := (List.range 4).map fun i => get st (iDg + i)
  let (d0, d1, d2, d3) ← SP.hash64 tru (dg ++ [get st iHdr, get st iCt, t0, t1])
  let is21 ← eqM typ (← kc 21)
  let is22 ← eqM typ (← kc 22)
  let is23 ← eqM typ (← kc 23)
  -- a handshake record is one KeyUpdate (`24 0 0 1 x`, `x ≤ 1`), which moves to the next secret,
  -- or one NewSessionTicket (`4`, a 24-bit length, the body), which is passed over;
  -- close_notify is `1 0`
  let pt0 := get st iPt0
  let ku ← andK pt0 0xfeffffffff
  let kuEq ← eqM ku (← kc 0x01000018)
  let l5 ← eqM l five
  let isKu ← andM kuEq l5
  let isKu ← andM isKu is22
  let m0 ← andK pt0 0xff
  let nstT ← eqM m0 (← kc 4)
  let b1 ← SP.shr pt0 8
  let b1 ← andK b1 0xff
  let b2 ← SP.shr pt0 16
  let b2 ← andK b2 0xff
  let b3 ← SP.shr pt0 24
  let b3 ← andK b3 0xff
  let c1 ← SP.shl b1 16
  let c2 ← SP.shl b2 8
  let nl ← SP.xor c1 c2
  let nl ← SP.xor nl b3
  let l4 ← SP.subK l 4#64
  let nlEq ← eqM nl l4
  let lge4 ← SP.ltu (← kc 3) l
  let isNst ← andM nstT nlEq
  let isNst ← andM isNst lge4
  let hsOk ← orM isKu isNst
  let hsBad ← notM hsOk
  let kuB ← andM hsBad is22
  let cn ← andK pt0 0xffff
  let cnBad ← neM cn (← kc 0x0001)
  let l2 ← neM l (← kc 2)
  let cnB ← orM cnBad l2
  -- at close_notify the direction is complete
  let pos := get st iPos
  let posL ← SP.add pos l
  let pos' ← SP.mux is23 posL pos
  -- the stream position stays within the stream (`pos ≤ pos' ≤ streamLen`, no wrap) and the
  -- sequence number below `2^64 - 1`
  let wrap ← SP.ltu pos' pos
  let past ← SP.ltu (get st iSlen) pos'
  let seqTop ← SP.isZero (← SP.addK (get st iSeq) 1#64)
  let bounds ← orM wrap past
  let bounds ← orM bounds seqTop
  let posBad ← neM pos' (get st iSlen)
  let mut dxBad := posBad
  for (d, x) in [d0, d1, d2, d3].zip ((List.range 4).map fun i => get st (iDx + i)) do
    let e ← neM d x
    dxBad ← orM dxBad e
  let fin ← orM cnB dxBad
  let fin ← andM fin is21
  let bad ← orM bad kuB
  let bad ← orM bad fin
  let bad ← orM bad bounds
  SP.trapIf bad
  -- the next key, IV and secret on a KeyUpdate
  let adv := get st iAdv
  let mut nk : Array V := #[]
  for i in [1:6] do
    let a ← SP.addK adv (BitVec.ofNat 64 i)
    let (x, y) ← SP.consRead isKu a
    nk := (nk.push x).push y
  let nxt := (List.range 4).map fun i => get st (iNxt + i)
  let kid ← kc ridKdf
  let _ ← SP.callC isKu kid z z (nxt ++ nk.toList)
  let mut st' := st
  for i in [0:4] do
    let k ← SP.mux isKu (nk[i]!) (get st (iKey + i))
    st' := setAt st' (iKey + i) [k]
  let ivLo ← SP.mux isKu (nk[4]!) (get st iIvLo)
  let ivHi ← SP.mux isKu (nk[5]!) (get st iIvHi)
  let seq1 ← SP.addK (get st iSeq) 1#64
  let seq' ← SP.mux isKu z seq1
  st' := setAt st' iIvLo [ivLo, ivHi, seq']
  for i in [0:4] do
    let n ← SP.mux isKu (nk[6 + i]!) (get st (iNxt + i))
    st' := setAt st' (iNxt + i) [n]
  let adv6 ← SP.addK adv 6#64
  st' := setAt st' iDg [d0, d1, d2, d3]
  st' := setAt st' iPos [pos']
  st' := setAt st' iAdv [adv6]
  let go ← notM is21
  let p1 ← SP.addK p 1#64
  let sid ← kc ridStart
  SP.callC go sid p1 z st'.toList

/-- The eight bytes `pqtlsn/s` (response) and `pqtlsn/c` (request) as little-endian words, and
`ats` with the first secret bytes shifted in. -/
def prefixWord (b : Bytes) : Nat := leNat b

/-- `dir_root` (region 0) on the root advice `arg0` and the direction `arg1` (`0` response, `1`
request): the secret's commitment `Keccak-256(pqtlsn/sats|cats ‖ secret)` (one hosted
`Keccak-f[1600]`), the key, IV and next secret checked by `kdf`, the records opened from
`rec_start`; returns the hash record of the book sponge's hash of the commitment and the chain
digest. -/
def rootSrc : SemSrc := SP.region ridRoot "dir_root" 1 do
  let d ← SP.arg0
  let dir ← SP.arg1
  let tru ← onesW
  let mut ws : Array V := #[]
  for i in [0:11] do
    let a ← if i = 0 then pure d else SP.addK d (BitVec.ofNat 64 i)
    let (x, y) ← SP.consRead tru a
    ws := (ws.push x).push y
  let sec := (List.range 4).map fun i => ws[i]!
  -- Keccak-256(prefix ‖ secret): 43 bytes, one block
  let reqM ← SP.bit0 dir
  let ps ← kc (prefixWord (ascii "pqtlsn/s"))
  let pc ← kc (prefixWord (ascii "pqtlsn/c"))
  let w0 ← SP.mux reqM pc ps
  let ats ← kc (prefixWord (ascii "ats"))
  let mut lanes : Array V := #[w0]
  let mut carry := ats
  for i in [0:4] do
    let sh ← SP.shl (sec.getD i 0) 24
    let w ← SP.xor carry sh
    lanes := lanes.push w
    carry ← SP.shr (sec.getD i 0) 40
  let pad1 ← kc (2 ^ 24)
  let w5 ← SP.xor carry pad1
  lanes := lanes.push w5
  let z ← kc 0
  for _ in [6:16] do lanes := lanes.push z
  let pad2 ← kc (0x80 * 2 ^ 56)
  lanes := lanes.push pad2
  for _ in [17:25] do lanes := lanes.push z
  let out ← SP.block kfBlock lanes.toList
  -- the key schedule of the secret
  let kid ← kc ridKdf
  let _ ← SP.callC tru kid z z (sec ++ (List.range 10).map fun i => ws[4 + i]!)
  -- the records
  let st0 : Array V := Array.replicate nState z
  let st0 := setAt st0 iKey ((List.range 6).map fun i => ws[4 + i]!)
  let st0 := setAt st0 iSeq [z]
  let st0 := setAt st0 iNxt ((List.range 4).map fun i => ws[10 + i]!)
  let st0 := setAt st0 iBase [ws[15]!]
  let st0 := setAt st0 iPos [z]
  let st0 := setAt st0 iSlen [ws[16]!]
  let st0 := setAt st0 iDx ((List.range 4).map fun i => ws[18 + i]!)
  let st0 := setAt st0 iAdv [ws[17]!]
  let closedM ← notM reqM
  let st0 := setAt st0 iClose [closedM]
  let sid ← kc ridStart
  let _ ← SP.callC tru sid (ws[14]!) z st0.toList
  let (h0, h1, h2, h3) ← SP.hash64 tru ((List.range 4).map (out.getD · 0) ++ (List.range 4).map fun i => ws[18 + i]!)
  SP.hashAlloc tru h0 h1 h2 h3

/-- The book. -/
def recordBook : SemBook :=
  { name := "witnessed_records", hashKind := .turboShake12, rootMode := .arenaHashPtr,
    srcs := [rootSrc, kdfSrc, recStartSrc, chunkSrc, recEndSrc] }

theorem recordBook_costs : ∀ src ∈ recordBook.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64 := by
  decide +kernel

/-- Write `witnessed_records.sembook` into `outDir`. -/
def emitRecordBook (outDir : String) : IO Unit := do
  IO.FS.createDirAll outDir
  let bytes := encodeSemBook recordBook
  IO.FS.writeBinFile s!"{outDir}/witnessed_records.sembook" bytes
  IO.println s!"SEMBOOK {outDir}/witnessed_records.sembook (regions={recordBook.regions.length}, bytes={bytes.size})"
  for r in recordBook.regions do
    IO.println s!"  region {r.src.name}: words={r.circuit.numWords}, andRows={r.circuit.andRows.length}, mulRows={r.circuit.mulRows.length}, effects={r.effects.length}"

end PanZk.WitnessedCall.RecordBook
