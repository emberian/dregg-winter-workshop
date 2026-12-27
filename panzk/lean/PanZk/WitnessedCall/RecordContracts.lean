import PanZk.WitnessedCall.RecordBook
import PanZk.WitnessedCall.TextRegions

/-! # `PanZk.WitnessedCall.RecordContracts` — what each region of the record book establishes

The contract table of `recordBook` (`recordContracts`), in the method of `SemBookWP`: a region's
contract is what a status-0 run of it establishes about the heap, its arguments and its carried
words, given that every call it made satisfied the callee's contract. When every region satisfies
its contract (`RegionSatisfiesContract`), `prove_sembook_sound` gives the entry's contract for
every status-0 root record of the book.

The specification is `Statement.appStream` over `realPrimitives` (RFC 8446 record protection with
`TLS_CHACHA20_POLY1305_SHA256`), the records read from the heap (`RecordsAt`), the plaintext
stream as `Text.streamBytes`, and the chain digest of the record area under the book sponge `H`
(`chainDigest`).

* `kdf`: the key, IV and next secret it is given are those of the secret it is given (`kdfC`).
* `rec_start` on a record's header cell: from there, the records in the heap open under the
  secret from the sequence number, their application data is the stream from the position to the
  stream's length, and their chain digest from the carried one is the carried final one
  (`DirTail`).
* `chunk` and `rec_end`: the same conclusion from the current record's header, given the state
  invariant `RecSoFar` of what the record's earlier cells established.
* `dir_root`: the secret's commitment, the whole direction from the first record, and the root's
  hash record.

`RecSoFar` is internal to the record regions (no caller outside them sees it); `kdfC`,
`DirTail` and `rootC` are the interfaces. -/

namespace PanZk.WitnessedCall.RecordBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemBookWP (Heap SpongeRel BookContracts RegionContract)
open PanZk.WitnessedCall.Text (streamBytes streamByte byteOf)

set_option autoImplicit false

/-! ## 1. Words, secrets and keys -/

/-- Word `i` of the carried words (zero past the end). -/
abbrev cw (cs : List (BitVec 64)) (i : Nat) : BitVec 64 := cs.getD i 0#64

/-- Words `i .. i + n` of the carried words. -/
def cws (cs : List (BitVec 64)) (i n : Nat) : List (BitVec 64) := (List.range n).map fun k => cw cs (i + k)

/-- The 32 bytes of four little-endian words. -/
def bytesOfWords (ws : List (BitVec 64)) : Bytes := ws.flatMap wordBytes

/-- A 32-byte traffic secret. -/
def Secret32 (s : Bytes) : Prop := s.length = 32 ∧ ByteRange s

/-- The key schedule of a traffic secret as the record regions carry it: the key's four words,
`ivLo` (IV bytes `0 .. 4`), `ivHi` (IV bytes `4 .. 12`), the next secret's four words. -/
def keyState (s : Bytes) : List (BitVec 64) :=
  let kv := trafficKeyIv realPrimitives s
  leWords 4 kv.1 ++ [BitVec.ofNat 64 (leNat (kv.2.take 4)), BitVec.ofNat 64 (leNat (kv.2.drop 4))] ++
    leWords 4 (nextSecret realPrimitives s)

/-- The carried words hold the key schedule of `s` (key and IV at `iKey .. iIvHi`, the next secret
at `iNxt`). -/
def KeyIn (cs : List (BitVec 64)) (s : Bytes) : Prop :=
  cws cs iKey 6 ++ cws cs iNxt 4 = keyState s

/-- Executable check for `KeyIn`. -/
def checkKeyIn (cs : List (BitVec 64)) (s : Bytes) : Bool :=
  decide (cws cs iKey 6 ++ cws cs iNxt 4 = keyState s)

theorem checkKeyIn_ok {cs : List (BitVec 64)} {s : Bytes} (h : checkKeyIn cs s = true) :
    KeyIn cs s := by
  unfold KeyIn
  exact of_decide_eq_true h

/-! ## 2. Records in the heap and the chain digest -/

/-- The book sponge as a function: four words of eight. -/
abbrev Hash8 := List (BitVec 64) → List (BitVec 64)

/-- The sponge relation of `H`: a one-block query (eight words and their four-word reply) is `H`
of the eight words; other queries (the 50-word permutation instances of `val_commit_block`) are
left to the relation that admits them. The relation `trace_sound_real` exports for a
`turboShake12` book implies this one for `H = spongeOutOf 12 0x1F` (`CallSound.real_spongeOf`). -/
def spongeOf (H : Hash8) : SpongeRel := fun l => l.length = 12 → l.drop 8 = H (l.take 8)

/-- The ciphertext length of a protected record: without its header and tag. -/
def ctLenOf (rec : Bytes) : Nat := rec.length - 21

/-- Cells of a ciphertext of `n` bytes: four per 64-byte chunk. -/
def ctCells (n : Nat) : Nat := 4 * ((n + 63) / 64)

/-- The header cell's first word: the five header bytes, little-endian. -/
def hdrWord (rec : Bytes) : BitVec 64 := BitVec.ofNat 64 (leNat (rec.take 5))

/-- The ciphertext of a record, zero-padded to its cells. -/
def ctPadded (rec : Bytes) : Bytes :=
  let ct := slice rec 5 (ctLenOf rec)
  ct ++ List.replicate (16 * ctCells (ctLenOf rec) - ct.length) 0

/-- `rec` (header, ciphertext, tag) is laid out at cell `p`: the header cell (header word,
ciphertext length), the ciphertext cells (zero past the ciphertext), the tag cell. -/
def RecordAt (mem : Heap) (p : BitVec 64) (rec : Bytes) : Prop :=
  21 < rec.length ∧ ctLenOf rec < 2 ^ 16 - 16 ∧ ByteRange rec ∧
  mem p = (hdrWord rec, BitVec.ofNat 64 (ctLenOf rec)) ∧
  streamBytes mem (p + 1) 0 (16 * ctCells (ctLenOf rec)) = ctPadded rec ∧
  streamBytes mem (p + 1 + BitVec.ofNat 64 (ctCells (ctLenOf rec))) 0 16 = rec.drop (rec.length - 16)

/-- The cell after a record. -/
def nextRec (p : BitVec 64) (rec : Bytes) : BitVec 64 :=
  p + BitVec.ofNat 64 (2 + ctCells (ctLenOf rec))

/-- The records `recs` are laid out one after another from cell `p`. -/
def RecordsAt (mem : Heap) : BitVec 64 → List Bytes → Prop
  | _, [] => True
  | p, rec :: rest => RecordAt mem p rec ∧ RecordsAt mem (nextRec p rec) rest

/-- Eight words of 64 bytes, little-endian. -/
def chunkWords (b : Bytes) : List (BitVec 64) := leWords 8 b

/-- The chain digest through the first `k` 64-byte chunks of padded ciphertext bytes `pad`: two
sponge hashes per chunk, of the digest and two cells each. -/
def chainChunks (H : Hash8) (d : List (BitVec 64)) (pad : Bytes) (k : Nat) : List (BitVec 64) :=
  (List.range k).foldl (fun d j =>
    let ws := chunkWords (slice pad (64 * j) 64)
    H (H (d ++ ws.take 4) ++ ws.drop 4)) d

/-- The chain digest through one record: its ciphertext chunks, then one hash of the digest, the
header word, the ciphertext length and the tag's two words. -/
def recChain (H : Hash8) (d : List (BitVec 64)) (rec : Bytes) : List (BitVec 64) :=
  H (chainChunks H d (ctPadded rec) (ctCells (ctLenOf rec) / 4) ++
    [hdrWord rec, BitVec.ofNat 64 (ctLenOf rec)] ++ leWords 2 (rec.drop (rec.length - 16)))

/-- The chain digest of a list of records from `d`. -/
def chainDigest (H : Hash8) (d : List (BitVec 64)) (recs : List Bytes) : List (BitVec 64) :=
  recs.foldl (recChain H) d

/-! ## 3. The interfaces -/

/-- **The rest of a direction, from cell `p`.** The records laid out from `p` open under the
traffic secret `s` from sequence number `seq` (`Statement.appStream`, ending with `close_notify`
when `closed`), their application data is the stream's bytes from `pos` to `slen`, and their
chain digest from `dg` is `dx`. -/
def DirTail (H : Hash8) (mem : Heap) (closed : Bool) (p : BitVec 64) (s : Bytes) (seq pos : Nat)
    (base : BitVec 64) (slen : Nat) (dg dx : List (BitVec 64)) : Prop :=
  pos ≤ slen ∧ ∃ recs, RecordsAt mem p recs ∧ chainDigest H dg recs = dx ∧
    appStream realPrimitives closed s seq recs = some (streamBytes mem base pos (slen - pos))

/-- `kdf`'s contract: its carried words are a secret's four words, then that secret's key, IV and
next secret (`keyState`). -/
def kdfC : RegionContract := fun _ _ _ cs _ =>
  cs.drop 4 = keyState (bytesOfWords (cs.take 4))

/-- `rec_start`'s contract on the header cell `a0`: for the secret whose key schedule the state
carries, the rest of the direction from `a0` (`DirTail`), from the state's sequence number,
stream position, stream base and length and chain digests. -/
def startC (H : Hash8) : RegionContract := fun mem a0 _ cs _ =>
  ∀ s, Secret32 s → KeyIn cs s →
    DirTail H mem ((cw cs iClose).getLsbD 0) a0 s (cw cs iSeq).toNat (cw cs iPos).toNat (cw cs iBase) (cw cs iSlen).toNat
      (cws cs iDg 4) (cws cs iDx 4)

/-! ## 4. The state inside a record -/

/-- The record nonce's words as the regions carry them: `nlo` holds nonce bytes `0 .. 4` in its
high half (the block counter goes in the low half), `nhi` nonce bytes `4 .. 12`. -/
def nonceWords (iv : Bytes) (seq : Nat) : BitVec 64 × BitVec 64 :=
  let n := recordNonce iv seq
  (BitVec.ofNat 64 (leNat (n.take 4) * 2 ^ 32), BitVec.ofNat 64 (leNat (n.drop 4)))

/-- The value of a Poly1305 accumulator held as three limbs. -/
def polyVal (h0 h1 h2 : BitVec 64) : Nat := h0.toNat + 2 ^ 64 * h1.toNat + 2 ^ 128 * h2.toNat

/-- Byte `i` of the padded ciphertext cells of the record whose header cell is `hp`. -/
def ctByte (mem : Heap) (hp : BitVec 64) (i : Nat) : Nat := streamByte mem (hp + 1) i

/-- Byte `i` of the record's padded plaintext: the ciphertext byte xor the ChaCha20 keystream from
block counter 1. -/
def ptByte (mem : Heap) (hp : BitVec 64) (key nonce : Bytes) (i : Nat) : Nat :=
  ctByte mem hp i ^^^ (chacha20Block key (1 + i / 64) nonce).getD (i % 64) 0

/-- Plaintext word `t` (bytes `8 t .. 8 t + 8`). -/
def ptWord (mem : Heap) (hp : BitVec 64) (key nonce : Bytes) (t : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (leNat ((List.range 8).map fun k => ptByte mem hp key nonce (8 * t + k)))

/-- **What a record's earlier cells established**, for `chunk` (at the next chunk's first cell) and
`rec_end` (at the tag cell) under the state `cs`, with the record's header cell
`hp = p - 1 - y / 16` (`y = cw cs iY` the ciphertext bytes done, a multiple of 64), the secret
`s` and the chain digest `dg0` before the record:

* the header cell holds the header word and the ciphertext length `n < 2^16 - 16`, the header is
  `23 3 3` and `n + 16` big-endian; `L < n` and the type is 21, 22 or 23;
* the nonce is the record's (`nonceWords`), the Poly1305 key `r`, `5 r / 4` and `s` halves are
  those of the one-time key (block 0), the block counter is `1 + y / 64`;
* the accumulator is congruent to Poly1305 over the header block and the first `y` bytes of the
  padded ciphertext, its top limb at most 4;
* the chain digest is `dg0` chained through the record's first `y / 64` chunks;
* every stream byte of content byte `i < L` whose stream word is done (`(pos % 8 + i) / 8 < y / 8`)
  is the plaintext byte (for application data); every plaintext byte after the type byte, before
  `min n y`, is zero; every ciphertext byte past `n` before `y` is zero; the type accumulator holds
  the type byte at its place once `L < y`; `prev` is plaintext word `y / 8 - 1` (zero at `y = 0`),
  `pt0` plaintext word 0 (zero at `y = 0`);
* the stream-shift words are those of `pos` and `L` (`sb` the masks of the bits of `pos % 8`,
  `k0 = pos / 8`, `lowM` the bytes at and above `pos % 8`, `on` the mask of `typ = 23`,
  `ls = L + pos % 8`, `l1 = L + 1`). -/
def RecSoFar (H : Hash8) (mem : Heap) (p : BitVec 64) (cs : List (BitVec 64)) (s : Bytes) (dg0 : List (BitVec 64)) :
    Prop :=
  let y := (cw cs iY).toNat
  let hp := p - BitVec.ofNat 64 (1 + y / 16)
  let n := (cw cs iCt).toNat
  let L := (cw cs iL).toNat
  let typ := (cw cs iTyp).toNat
  let pos := (cw cs iPos).toNat
  let kv := trafficKeyIv realPrimitives s
  let nonce := recordNonce kv.2 (cw cs iSeq).toNat
  let otk := chacha20Block kv.1 0 nonce
  let r := polyClamp (leNat (otk.take 16))
  let hdr := [23, 3, 3, (n + 16) / 256, (n + 16) % 256]
  let msgSoFar := hdr ++ List.replicate 11 0 ++ (List.range (min y (16 * ((n + 15) / 16)))).map (ctByte mem hp)
  let pt := ptByte mem hp kv.1 nonce
  y % 64 = 0 ∧ y ≤ 16 * ctCells n ∧ n < 2 ^ 16 - 16 ∧ L < n ∧ (typ = 21 ∨ typ = 22 ∨ typ = 23) ∧
  mem hp = (cw cs iHdr, cw cs iCt) ∧ cw cs iHdr = BitVec.ofNat 64 (leNat hdr) ∧
  (cw cs iNlo, cw cs iNhi) = nonceWords kv.2 (cw cs iSeq).toNat ∧
  (cw cs iCtr).toNat = 1 + y / 64 ∧
  cw cs iR0 = BitVec.ofNat 64 (r % 2 ^ 64) ∧ cw cs iR1 = BitVec.ofNat 64 (r / 2 ^ 64) ∧
  cw cs iS1 = BitVec.ofNat 64 (r / 2 ^ 64 + r / 2 ^ 64 / 4) ∧
  cws cs iSk 2 = leWords 2 (slice otk 16 16) ∧
  polyVal (cw cs iH) (cw cs (iH + 1)) (cw cs (iH + 2)) % polyP = polyAcc r (1 + y / 16) msgSoFar 0 % polyP ∧
  (cw cs (iH + 2)).toNat ≤ 4 ∧
  cws cs iDg 4 = chainChunks H dg0 ((List.range y).map (ctByte mem hp)) (y / 64) ∧
  (typ = 23 → ∀ i < L, (pos % 8 + i) / 8 < y / 8 → streamByte mem (cw cs iBase) (pos + i) = pt i) ∧
  (∀ i, L < i → i < min n y → pt i = 0) ∧
  (∀ i, n ≤ i → i < y → ctByte mem hp i = 0) ∧
  cw cs iTypAcc = (if L < y then BitVec.ofNat 64 (pt L * 2 ^ (8 * (L % 8))) else 0#64) ∧
  cw cs iPrev = (if y = 0 then 0#64 else ptWord mem hp kv.1 nonce (y / 8 - 1)) ∧
  cw cs iPt0 = (if y = 0 then 0#64 else ptWord mem hp kv.1 nonce 0) ∧
  (∀ j < 3, cw cs (iSb + j) = if (pos % 8).testBit j then BitVec.allOnes 64 else 0#64) ∧
  (cw cs iK0).toNat = pos / 8 ∧
  cw cs iLowM = BitVec.allOnes 64 <<< (8 * (pos % 8)) ∧
  cw cs iOn = (if typ = 23 then BitVec.allOnes 64 else 0#64) ∧
  (cw cs iLs).toNat = L + pos % 8 ∧ (cw cs iL1).toNat = L + 1

/-- Executable check for `RecSoFar`. -/
def checkRecSoFar (H : Hash8) (mem : Heap) (p : BitVec 64) (cs : List (BitVec 64)) (s : Bytes)
    (dg0 : List (BitVec 64)) : Bool :=
  let y := (cw cs iY).toNat
  let hp := p - BitVec.ofNat 64 (1 + y / 16)
  let n := (cw cs iCt).toNat
  let L := (cw cs iL).toNat
  let typ := (cw cs iTyp).toNat
  let pos := (cw cs iPos).toNat
  let kv := trafficKeyIv realPrimitives s
  let nonce := recordNonce kv.2 (cw cs iSeq).toNat
  let otk := chacha20Block kv.1 0 nonce
  let r := polyClamp (leNat (otk.take 16))
  let hdr := [23, 3, 3, (n + 16) / 256, (n + 16) % 256]
  let msgSoFar := hdr ++ List.replicate 11 0 ++ (List.range (min y (16 * ((n + 15) / 16)))).map (ctByte mem hp)
  let pt := ptByte mem hp kv.1 nonce
  decide (y % 64 = 0) &&
  decide (y ≤ 16 * ctCells n) &&
  decide (n < 2 ^ 16 - 16) &&
  decide (L < n) &&
  decide (typ = 21 ∨ typ = 22 ∨ typ = 23) &&
  decide (mem hp = (cw cs iHdr, cw cs iCt)) &&
  decide (cw cs iHdr = BitVec.ofNat 64 (leNat hdr)) &&
  decide ((cw cs iNlo, cw cs iNhi) = nonceWords kv.2 (cw cs iSeq).toNat) &&
  decide ((cw cs iCtr).toNat = 1 + y / 64) &&
  decide (cw cs iR0 = BitVec.ofNat 64 (r % 2 ^ 64)) &&
  decide (cw cs iR1 = BitVec.ofNat 64 (r / 2 ^ 64)) &&
  decide (cw cs iS1 = BitVec.ofNat 64 (r / 2 ^ 64 + r / 2 ^ 64 / 4)) &&
  decide (cws cs iSk 2 = leWords 2 (slice otk 16 16)) &&
  decide (polyVal (cw cs iH) (cw cs (iH + 1)) (cw cs (iH + 2)) % polyP = polyAcc r (1 + y / 16) msgSoFar 0 % polyP) &&
  decide ((cw cs (iH + 2)).toNat ≤ 4) &&
  decide (cws cs iDg 4 = chainChunks H dg0 ((List.range y).map (ctByte mem hp)) (y / 64)) &&
  (decide (typ ≠ 23) ||
    (List.range L).all fun i =>
      !(decide ((pos % 8 + i) / 8 < y / 8)) || decide (streamByte mem (cw cs iBase) (pos + i) = pt i)) &&
  ((List.range (min n y)).all fun i => !(decide (L < i)) || decide (pt i = 0)) &&
  ((List.range y).all fun i => !(decide (n ≤ i)) || decide (ctByte mem hp i = 0)) &&
  decide (cw cs iTypAcc = (if L < y then BitVec.ofNat 64 (pt L * 2 ^ (8 * (L % 8))) else 0#64)) &&
  decide (cw cs iPrev = (if y = 0 then 0#64 else ptWord mem hp kv.1 nonce (y / 8 - 1))) &&
  decide (cw cs iPt0 = (if y = 0 then 0#64 else ptWord mem hp kv.1 nonce 0)) &&
  ((List.range 3).all fun j => decide (cw cs (iSb + j) = if (pos % 8).testBit j then BitVec.allOnes 64 else 0#64)) &&
  decide ((cw cs iK0).toNat = pos / 8) &&
  decide (cw cs iLowM = BitVec.allOnes 64 <<< (8 * (pos % 8))) &&
  decide (cw cs iOn = (if typ = 23 then BitVec.allOnes 64 else 0#64)) &&
  decide ((cw cs iLs).toNat = L + pos % 8) &&
  decide ((cw cs iL1).toNat = L + 1)

theorem checkRecSoFar_ok {H : Hash8} {mem : Heap} {p : BitVec 64} {cs : List (BitVec 64)}
    {s : Bytes} {dg0 : List (BitVec 64)} (h : checkRecSoFar H mem p cs s dg0 = true) :
    RecSoFar H mem p cs s dg0 := by
  unfold checkRecSoFar at h
  dsimp only at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.mem_range, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩, h27⟩, h28⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, ?_, ?_, ?_, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩
  · intro ht i hi hy
    rcases h17 with hnt | hall
    · exact False.elim (hnt ht)
    · rcases hall i hi with hny | heq
      · exact False.elim (hny hy)
      · exact heq
  · intro i hLi hiy
    rcases h18 i hiy with hnL | heq
    · exact False.elim (hnL hLi)
    · exact heq
  · intro i hni hiy
    rcases h19 i hiy with hnn | heq
    · exact False.elim (hnn hni)
    · exact heq

/-- The record's header cell under the state `cs` at cell `p` (`RecSoFar`). -/
def hdrCell (p : BitVec 64) (cs : List (BitVec 64)) : BitVec 64 :=
  p - BitVec.ofNat 64 (1 + (cw cs iY).toNat / 16)

/-- The direction's tail from the current record's header, under the state `cs`. -/
def StateTail (H : Hash8) (mem : Heap) (hp : BitVec 64) (cs : List (BitVec 64)) (s : Bytes)
    (dg0 : List (BitVec 64)) : Prop :=
  DirTail H mem ((cw cs iClose).getLsbD 0) hp s (cw cs iSeq).toNat (cw cs iPos).toNat (cw cs iBase)
    (cw cs iSlen).toNat dg0
    (cws cs iDx 4)

/-- `chunk`'s contract on the chunk's first cell `a0` with `a1 ≥ 1` chunks left in the record:
given what the record's earlier cells established (`RecSoFar`), the direction's tail from the
record's header. (`rec_start` passes `⌈n / 64⌉ ≥ 1` chunks since `L < n`; with `a1 = 0` the region
would call itself with `2^64 - 1` chunks left.) -/
def chunkC (H : Hash8) : RegionContract := fun mem a0 a1 cs _ =>
  ∀ s dg0, Secret32 s → KeyIn cs s → RecSoFar H mem a0 cs s dg0 → 0 < a1.toNat →
    a1.toNat + (cw cs iY).toNat / 64 = ctCells (cw cs iCt).toNat / 4 →
    StateTail H mem (hdrCell a0 cs) cs s dg0

/-- `rec_end`'s contract on the tag cell `a0`: given what the record's ciphertext cells
established, all of them done, the direction's tail from the record's header. -/
def endC (H : Hash8) : RegionContract := fun mem a0 _ cs _ =>
  ∀ s dg0, Secret32 s → KeyIn cs s → RecSoFar H mem a0 cs s dg0 →
    (cw cs iY).toNat = 16 * ctCells (cw cs iCt).toNat →
    StateTail H mem (hdrCell a0 cs) cs s dg0

/-- Word `i` of the root advice at cell `d` (two words a cell). -/
def adviceWord (mem : Heap) (d : BitVec 64) (i : Nat) : BitVec 64 :=
  let c := mem (d + BitVec.ofNat 64 (i / 2))
  if i % 2 = 0 then c.1 else c.2

/-- The commitment prefix of a direction: `pqtlsn/cats` for the request (`dir` bit 0 set),
`pqtlsn/sats` for the response. -/
def commitPrefix (dir : BitVec 64) : Bytes :=
  ascii (if dir.getLsbD 0 then "pqtlsn/cats" else "pqtlsn/sats")

/-- **`dir_root`'s contract** on the root advice `a0` and the direction `a1`: some traffic secret
`s`, whose words are the advice's first four, opens the whole direction (ending with
`close_notify` for the response, `a1` bit 0 clear) from the record pointer
(advice word 14) from sequence number 0 and stream position 0, its application data is the
stream at the base (word 15) of the length (word 16), the records' chain digest from zero is the
advice's final digest `dx` (words 18 .. 22), and the returned hash record holds the book
sponge's hash of the secret's commitment `Keccak-256(prefix ‖ s)` and `dx`. -/
def rootC (H : Hash8) : RegionContract := fun mem a0 a1 _ ret =>
  let w := adviceWord mem a0
  let dx := (List.range 4).map fun i => w (18 + i)
  ∃ s, Secret32 s ∧ (List.range 4).map w = leWords 4 s ∧
    DirTail H mem (!a1.getLsbD 0) (w 14) s 0 0 (w 15) (w 16).toNat (List.replicate 4 0#64) dx ∧
    let hs := H (PanZk.Keccak.Keccak256Slab.keccak256Words (toU8 (commitPrefix a1 ++ s)) ++ dx)
    mem ret = (hs.getD 0 0#64, hs.getD 1 0#64) ∧ mem (ret ^^^ 1#64) = (hs.getD 2 0#64, hs.getD 3 0#64)

/-- The record book's contract table. -/
def recordContracts (H : Hash8) : BookContracts recordBook := fun r =>
  if r = ridRoot then rootC H
  else if r = ridKdf then kdfC
  else if r = ridStart then startC H
  else if r = ridChunk then chunkC H
  else if r = ridEnd then endC H
  else fun _ _ _ _ _ => True

end PanZk.WitnessedCall.RecordBook
