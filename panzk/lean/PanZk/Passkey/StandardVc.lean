import PanZk.Passkey.VcDecode

/-!
# A circuit for credentials whose issuer does nothing new: SD-JWT and ISO 18013-5 mDL

The holder of a credential that an issuer signed with P-256 over SHA-256 proves statements about it
without showing it. The circuit is the same for both formats; `Size.b64` says whether the signed
text is base64url of JSON (an SD-JWT, RFC 9901) or the CBOR itself (an mDL's mobile security
object).

**The issuer's template.** One issuer writes all its credentials of one type the same way: the same
members in the same order, with the holder's values at the same places. The verifier knows that
text with its holes (the *template*) and gives it to the circuit as public words: for each byte, a
literal or "free", and which free bytes are inside a JSON string. The circuit checks that the signed text
agrees with the template at its literal bytes and is plain where marked (`Fits`). What such a text means as
JSON or CBOR is not stated in Lean here: `PanZk.WitnessedCall.parse_render` says it for JSON templates
whose holes are string values, and this module does not yet connect `Fits` to it. The public words show
the lengths of the holes. A template is data: one circuit serves every issuer.

**What a satisfying trace establishes** (`core_sound`):
* the SHA-256 digest `e` of the signed message, whose first blocks (a JWT's header, the same for all of an
  issuer's credentials) are hashed outside and enter as a public midstate;
* the signed text is base64url of a document that fits the template;
* for each opened claim, a disclosure (an SD-JWT's `[salt, name, value]`, an mDL's
  `IssuerSignedItem`) that fits its own template and whose SHA-256 digest is written in the
  document at one of the public digest places; which place is not public;
* numbers read from the document (issue and expiry times) and from the opened claims (an integer, or
  a date `YYYY-MM-DD` read as `YYYYMMDD`) lie in public ranges;
* the holder's key, read from the document;
* the outputs of `PanZk.Authmesh.UniformBlindVc`: a pseudonym for a scope (`vcScopeNullifier`) and a
  `DRGLINK/BUS/v1` port (`vcBusCommit`) over an attribute leaf (`vcAttrLeaf`) that holds the numbers read. The
  blinding words both use are a hash of 32 bytes of the first opened claim, which hold the issuer's
  salt, and of the holder's key: the holder cannot choose them, so one credential has one pseudonym
  per scope.

The two ECDSA verifications (the issuer's on `e`, the holder's on a public digest) are not part of this
circuit. They are to be `dsig-sidecar` proofs tied to this trace by the MAC link, as the passkey's is in
`PanZk.Passkey.SidecarPasskeySound`; that composition is not stated here.
-/

namespace PanZk.Passkey.StandardVc

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Emit.RealCrypto (shaH0)
open PanZk.Passkey.Sha256Slab (u wd u_ofNat andRow_eq)
open PanZk.Passkey.Sha256Words
open PanZk.Passkey.Sha256Chain (h0L)
open PanZk.Passkey.VcGadgets
open PanZk.Authmesh.UniformBlindVc
open PanZk.Pool.PoolSpend (hash32Lo)
open PanZk.Pool.CoReceiptFill (busPortLinkTag turboShake1Block32_eq_hash32Lo)

set_option autoImplicit false

/-! ## Sizes and the public statement -/

/-- The capacity of a circuit. -/
structure Size where
  /-- The signed text and the disclosures are base64url. -/
  b64 : Bool
  /-- SHA-256 blocks of the signed message after the public midstate. -/
  K : Nat
  /-- Groups of twelve document bytes. -/
  Q : Nat
  /-- SHA-256 blocks of a disclosure. -/
  Ki : Nat
  /-- Groups of twelve bytes of a decoded disclosure. -/
  Qi : Nat
  deriving DecidableEq, Repr

/-- Words of the document. -/
def Size.W (z : Size) : Nat := 3 * z.Q
def Size.Wi (z : Size) : Nat := 3 * z.Qi
/-- Words of the signed text. -/
def Size.nc (z : Size) : Nat := if z.b64 then 4 * z.Q else 3 * z.Q
def Size.nci (z : Size) : Nat := if z.b64 then 4 * z.Qi else 3 * z.Qi

/-- SD-JWT: up to 2,048 bytes of signed message after the header's whole blocks, a payload of up to
1,476 bytes, disclosures of up to 183 characters. -/
def sdJwtSize : Size := ⟨true, 32, 123, 3, 12⟩
/-- mDL: a security object of up to 2,496 bytes and signed items of up to 183 bytes. -/
def mdlSize : Size := ⟨false, 40, 208, 3, 16⟩

/-- A byte template: `some v` is a literal, `none` a free byte. -/
abbrev Lits := Nat → Option UInt8

/-- A number read from twenty bytes at `off`: the digits `act` marks, in `[lo, hi]`. -/
structure Num where
  off : Nat
  act : Nat → Bool
  lo : Nat
  hi : Nat

/-- An opened claim. -/
structure Item where
  /-- Length of the hashed text. -/
  len : Nat
  lits : Lits
  plain : Nat → Bool
  num : Num

structure Stmt where
  /-- The message words of the `a` blocks hashed outside. -/
  pre : Nat → UInt32
  a : Nat
  /-- The message bytes after them: `start` literal bytes `head`, then `textLen` bytes of signed text. -/
  start : Nat
  head : Nat → UInt8
  textLen : Nat
  lits : Lits
  plain : Nat → Bool
  /-- Where the document holds digests. -/
  slots : Nat → Nat
  xOff : Nat
  yOff : Nat
  nums : Nat → Num
  items : Nat → Item
  /-- Where the first opened claim holds the issuer's salt. -/
  saltOff : Nat
  issuerPkDigest : List (BitVec 64)
  schemaId : BitVec 64
  issuerEpoch : BitVec 64
  scope : List (BitVec 64)
  scopeTag : List (BitVec 64)
  leafHolder : List (BitVec 64)
  effBudget : BitVec 64
  effOps : BitVec 64
  busSchema : BitVec 64
  busPortCommit : List (BitVec 64)
  /-- The issuer's key and the digest the holder signs, 32 bytes each. -/
  issuerX : Nat → UInt8
  issuerY : Nat → UInt8
  holderE : Nat → UInt8

/-- Numbers read from the document. -/
def docNums : Nat := 3
/-- Opened claims. -/
def itemCount : Nat := 2
/-- Digest places: `2 ^ slotBits`. -/
def slotBits : Nat := 6
/-- Bits of an offset into the document, and into a disclosure. -/
def offBits : Nat := 12
def itemOffBits : Nat := 8

def Stmt.msgLen (s : Stmt) : Nat := s.start + s.textLen

/-- The blocks a message of `L` bytes takes. -/
def blocksOf (L : Nat) : Nat := (L + 8) / 64 + 1

/-- The literal bytes of the message: what comes before the signed text, and SHA-256's padding. -/
def Stmt.msgLits (s : Stmt) : Lits := fun p =>
  if p < s.start then some (s.head p)
  else if p < s.msgLen then none
  else if p < 64 * (blocksOf (64 * s.a + s.msgLen) - s.a) then
    some (padByte (64 * s.a + s.msgLen) (blocksOf (64 * s.a + s.msgLen)) (64 * s.a + p))
  else none

def Item.msgLits (i : Item) : Lits := fun p =>
  if p < i.len then none else if p < 64 * blocksOf i.len then some (padByte i.len (blocksOf i.len) p) else none

/-! ## Public words -/

/-- Four bytes as a word. -/
def packBytes (f : Nat → UInt8) (j : Nat) : BitVec 64 :=
  BitVec.ofNat 64 ((((f (4 * j)).toNat * 256 + (f (4 * j + 1)).toNat) * 256 + (f (4 * j + 2)).toNat) * 256 + (f (4 * j + 3)).toNat)

/-- A template word: the literal bytes low, their mask high. -/
def packLits (l : Lits) (j : Nat) : BitVec 64 :=
  packBytes (fun p => (l p).getD 0) j ||| (packBytes (fun p => if (l p).isSome then 255 else 0) j) <<< 32

def packMask (act : Nat → Bool) (j : Nat) : BitVec 64 := packBytes (fun p => if act p then 255 else 0) j

/-- A block of public words. -/
abbrev Region := Nat × (Nat → BitVec 64)

def regionWord : List Region → Nat → BitVec 64
  | [], _ => 0#64
  | (n, f) :: r, i => if i < n then f i else regionWord r (i - n)

def regionBase : List Nat → Nat → Nat
  | [], _ => 0
  | _, 0 => 0
  | n :: r, k + 1 => n + regionBase r k

theorem regionWord_at : ∀ (rs : List Region) (k j : Nat) (r : Region), rs[k]? = some r → j < r.1 →
    regionWord rs (regionBase (rs.map (·.1)) k + j) = r.2 j
  | [], k, j, r, h, _ => by simp at h
  | (n, f) :: rs, 0, j, r, h, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.map_cons, regionBase, Nat.zero_add, regionWord]
    rw [ite_eq_left hj]
  | (n, f) :: rs, k + 1, j, r, h, hj => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.map_cons, regionBase, regionWord]
    rw [ite_eq_right (by omega), show n + regionBase (rs.map (·.1)) k + j - n = regionBase (rs.map (·.1)) k + j by omega]
    exact regionWord_at rs k j r h hj

def numWords (n : Num) (j : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (if j = 0 then n.off else if j = 1 then n.lo else n.hi)

def oneHot (J j : Nat) : BitVec 64 := if j = J then BitVec.allOnes 64 else 0#64

def itemRegions (z : Size) (i : Item) : List Region :=
  [(16 * z.Ki, packLits i.msgLits),
   (z.Ki, oneHot (blocksOf i.len - 1)),
   (z.nci, packMask fun p => decide (p < i.len)),
   (z.Wi, packLits i.lits),
   (z.Wi, packMask i.plain),
   (3, numWords i.num),
   (5, packMask i.num.act)]

/-- The public words, in order. -/
def Stmt.regions (z : Size) (s : Stmt) : List Region :=
  [(16 * z.K, packLits s.msgLits),
   (z.K, oneHot (blocksOf (64 * s.a + s.msgLen) - s.a - 1)),
   (z.nc, packMask fun p => decide (p < s.textLen)),
   (z.W, packLits s.lits),
   (z.W, packMask s.plain),
   (2 ^ slotBits, fun j => BitVec.ofNat 64 (s.slots j)),
   (8, fun j => BitVec.ofNat 64 (vget (iterW s.pre s.a shaH0) j).toNat),
   (4, fun j => BitVec.ofNat 64 (if j = 0 then s.start else if j = 1 then s.xOff else if j = 2 then s.yOff else s.saltOff)),
   (3, numWords (s.nums 0)), (5, packMask (s.nums 0).act),
   (3, numWords (s.nums 1)), (5, packMask (s.nums 1).act),
   (3, numWords (s.nums 2)), (5, packMask (s.nums 2).act)] ++
  itemRegions z (s.items 0) ++ itemRegions z (s.items 1) ++
  [(4, fun j => s.issuerPkDigest.getD j 0#64),
   (2, fun j => if j = 0 then s.schemaId else s.issuerEpoch),
   (4, fun j => s.scope.getD j 0#64),
   (4, fun j => s.scopeTag.getD j 0#64),
   (4, fun j => s.leafHolder.getD j 0#64),
   (3, fun j => if j = 0 then s.effBudget else if j = 1 then s.effOps else s.busSchema),
   (4, fun j => s.busPortCommit.getD j 0#64),
   (8, packBytes s.issuerX), (8, packBytes s.issuerY), (8, packBytes s.holderE)]

/-- The regions' lengths, which depend on the size alone. -/
def lens (z : Size) : List Nat :=
  let it := [16 * z.Ki, z.Ki, z.nci, z.Wi, z.Wi, 3, 5]
  [16 * z.K, z.K, z.nc, z.W, z.W, 2 ^ slotBits, 8, 4, 3, 5, 3, 5, 3, 5] ++ it ++ it ++
    [4, 2, 4, 4, 4, 3, 4, 8, 8, 8]

theorem regions_lens (z : Size) (s : Stmt) : (s.regions z).map (·.1) = lens z := rfl

/-- Where region `k` starts. -/
def R (z : Size) (k : Nat) : Nat := regionBase (lens z) k

def pubCount (z : Size) : Nat := (lens z).sum

/-- The statement as the circuit's public words. -/
def Stmt.pubIo (z : Size) (s : Stmt) : List (BitVec 64) :=
  (List.range (pubCount z)).map (regionWord (s.regions z))

/-! ## The circuit -/

/-- `"DRGVC/CSEC/v1"`: the tag under which a credential's own secret becomes its blinding words. -/
def credSecretTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x56, 0x43, 0x2F, 0x43, 0x53, 0x45, 0x43, 0x2F, 0x76, 0x31]

/-- The table of digest places. -/
def slotTable (z : Size) : ShoutTableDecl := ⟨slotBits, 1, .witnessSlice (R z 5)⟩

def vcTables (z : Size) : Tables := tables ++ [slotTable z]

/-- A mask with bytes `0 .. 42` of forty-four. -/
def mask43 (j : Nat) : SlabLin := packMask (fun p => decide (p < 43)) j |> SlabLin.const

/-- The thirty-two bytes the document writes at the offset in word `o`. -/
def field (z : Size) (J : Src) (o : Nat) : G Src :=
  if z.b64 then do
    let V ← window o 11 offBits J
    let C ← gate V mask43 65 11
    let D ← b64Dec C 11
    emit [.row (SlabAndRow.eqLin (D.lin 8 .id) SlabLin.zero)]
    pure D
  else window o 8 offBits J

/-- The document a text of `Q` groups writes. -/
def decode (b64 : Bool) (X : Src) (act : Nat) (Q : Nat) : G Src :=
  if b64 then do
    let C ← gate X (Src.id (at' act (4 * Q))) 65 (4 * Q)
    b64Dec C (4 * Q)
  else pure X

/-- Two words of a stream as one 64-bit word. -/
def pairLin (X : Src) (j : Nat) : SlabLin :=
  (X.lin (2 * j) (.sll 32)).xor (X.lin (2 * j + 1) (.rsm 0 0 ⟨6, 0, 31⟩))

def pairs (X : Src) (n : Nat) : G Nat :=
  words n fun b j => [.row (SlabAndRow.eqLin (SlabLin.word (b + j)) (pairLin X j))]

/-- A number and its range. `r` is the region of its offset and bounds, `d` that of its digit mask. -/
def numIn (X : Src) (r d bits : Nat) : G Nat := do
  let V ← window r 5 bits X
  let n ← number V (d + ·) 5
  liftM (assertLeW ⟨r + 1⟩ ⟨n⟩)
  liftM (assertLeW ⟨n⟩ ⟨r + 2⟩)
  pure n

/-- What opening a claim gives: its decoded bytes and its number. -/
structure Opened where
  bytes : Src
  num : Nat
  /-- Its message words, private place index and offset (the prover's inputs). -/
  msg : Nat
  place : Nat

/-- Open a claim whose regions start at region `r`. -/
def openItem (z : Size) (J : Src) (h0 r : Nat) : G Opened := do
  let M ← words (16 * z.Ki) fun _ _ => []
  emit (litRows (at' M (16 * z.Ki)) (R z r + ·) (16 * z.Ki))
  let e ← hashSel (h0 + ·) M z.Ki (R z (r + 1) + ·)
  let I ← decode z.b64 (at' M (z.nci)) (R z (r + 2)) z.Qi
  emit (litRows I (R z (r + 3) + ·) z.Wi)
  plainCheck I (at' (R z (r + 4)) z.Wi) z.Wi
  let p ← words 2 fun _ _ => []
  emit [.read ⟨2, SlabLin.word p, [SlabLin.word (p + 1)]⟩]
  let D ← field z J (p + 1)
  emit ((List.range 8).map fun j =>
    .row ⟨(D.lin j .id).xor (SlabLin.word (e + j)), SlabLin.const 0xFFFFFFFF#64, SlabLin.zero⟩)
  let n ← numIn I (R z (r + 5)) (R z (r + 6)) itemOffBits
  pure ⟨I, n, M, p⟩

/-- A vector of consecutive words. -/
def vec (b n : Nat) : WVec n := ⟨allocRangeWords b n, allocRangeWords_length b n⟩

/-- One-block TurboSHAKE256 of `tag` and `msg` in fresh words. -/
def hash1 {n : Nat} (tag : List UInt8) (msg : WVec n) : G (WVec 4) := do
  let b ← words 325 fun _ _ => []
  emit [.perm b]
  liftM (absorbIntoSlotW b tag msg)

/-- The word indices the MAC link reads and the prover fills. -/
structure Out where
  /-- The digest of the signed message, and the holder's key, eight words each, four bytes a word. -/
  e : Nat
  x : Src
  y : Src
  msg : Nat
  items : List Opened
  busSalt : Nat
  /-- Six mask words per link. -/
  macs : Nat

def credential (z : Size) (I : Src) (x y : Src) (n0 n1 m0 m1 m2 salt : Nat) : G Unit := do
  let S ← window (R z 7 + 3) 8 itemOffBits I
  let s ← pairs S 4
  let kx ← pairs x 4
  let ky ← pairs y 4
  let blind ← hash1 credSecretTag ((vec s 4 ++w vec kx 4) ++w vec ky 4)
  let zero ← words 1 fun b _ => [.row (SlabAndRow.eqLin (SlabLin.word b) SlabLin.zero)]
  let hb : WVec 3 := ⟨blind.words.take 3, by simp [blind.len_eq]⟩
  let attrs : WVec 6 := ⟨[⟨n0⟩, ⟨n1⟩, ⟨m0⟩, ⟨m1⟩, ⟨m2⟩, ⟨zero⟩], rfl⟩
  let leaf ← hash1 vcAttrTag (((vec (R z 29) 2 ++w vec (R z 28) 4) ++w attrs) ++w hb)
  let tag ← hash1 vcScopeTag ((vec (R z 29) 1 ++w hb) ++w vec (R z 30) 4)
  liftM (assertEqVec tag (vec (R z 31) 4))
  let bus ← hash1 busPortLinkTag
    (((vec (R z 33 + 2) 1 ++w leaf) ++w (vec (R z 32) 4 ++w vec (R z 33) 2)) ++w vec salt 4)
  liftM (assertEqVec bus (vec (R z 34) 4))

/-- The circuit over the public words `0 .. pubCount z - 1`. -/
def core (z : Size) : G Out := do
  let M ← words (16 * z.K) fun _ _ => []
  let salt ← words 4 fun _ _ => []
  let macs ← words 12 fun _ _ => []
  emit (litRows (at' M (16 * z.K)) (R z 0 + ·) (16 * z.K))
  let e ← hashSel (R z 6 + ·) M z.K (R z 1 + ·)
  let X ← window (R z 7) z.nc 6 (at' M (16 * z.K))
  let J ← decode z.b64 X (R z 2) z.Q
  emit (litRows J (R z 3 + ·) z.W)
  plainCheck J (at' (R z 4) z.W) z.W
  let x ← field z J (R z 7 + 1)
  let y ← field z J (R z 7 + 2)
  let m0 ← numIn J (R z 8) (R z 9) offBits
  let m1 ← numIn J (R z 10) (R z 11) offBits
  let m2 ← numIn J (R z 12) (R z 13) offBits
  let h0 ← words 8 fun b i => [.row (SlabAndRow.eqLin (SlabLin.word (b + i)) (h0L i))]
  let i0 ← openItem z J h0 14
  let i1 ← openItem z J h0 21
  credential z i0.bytes x y i0.num i1.num m0 m1 m2 salt
  pure ⟨e, x, y, M, [i0, i1], salt, macs⟩

end PanZk.Passkey.StandardVc
