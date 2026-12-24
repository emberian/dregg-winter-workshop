import PanZk.Passkey.VcPad

/-!
# A circuit for credentials whose issuer does nothing new: SD-JWT and ISO 18013-5 mDL

The holder of a credential that an issuer signed with P-256 over SHA-256 proves statements about it
without showing it. The circuit is the same for both formats; `Size.b64` says whether the signed
text is base64url of JSON (an SD-JWT, RFC 9901) or the CBOR itself (an mDL's mobile security
object).

**The issuer's form.** One issuer writes all its credentials of one type the same way: the same
members in the same order, with the holder's values at the same places. The verifier knows that
text with a cell for each value (`Form`), and gives it to the circuit as public words. A cell has a width. A value
of a fixed length fills its cell; a value of any other length sits at the right end of a cell that is wide
enough, behind a filler of `0` characters. So everything has a public place in this *padded* text, and the public words are
a function of the form: they say how wide the cells are and nothing of how long the values in them are. The
trace holds the lengths of the fillers, takes the fillers out, and checks that what is left is what the issuer
signed (`readText`). The lengths of the signed text, of its blocks and of its padding are words of the trace.

**What a satisfying trace establishes** (`core_sound`):
* the SHA-256 digest `e` of the signed message, whose first blocks (a JWT's header, the same for all of an
  issuer's credentials) are hashed outside and enter as a public midstate;
* the signed text is base64url of a document that is the form with its cells filled, where a string's cell
  holds bytes that cannot end the string;
* for each opened claim, a disclosure (an SD-JWT's `[salt, name, value]`, an mDL's
  `IssuerSignedItem`) that fills its own form and whose SHA-256 digest is written in the
  document at one of the public digest places; which place is not public;
* numbers read from the document (issue and expiry times) and from the opened claims (an integer, or
  a date `YYYY-MM-DD` read as `YYYYMMDD`) lie in public ranges;
* the holder's key, read from the document;
* the outputs of `PanZk.Authmesh.UniformBlindVc`: a pseudonym for a scope (`vcScopeNullifier`) and a
  `DRGLINK/BUS/v1` port (`vcBusCommit`) over an attribute leaf (`vcAttrLeaf`) that holds the numbers read. The
  blinding words both use are a hash of 32 bytes of the first opened claim, which hold the issuer's
  salt, and of the holder's key: the holder cannot choose them, so one credential has one pseudonym
  per scope.

What such a document says as JSON or CBOR is `PanZk.Passkey.StandardVcMeaning`.

The two ECDSA verifications (the issuer's on `e`, the holder's on a public digest) are not part of this
circuit: they are `dsig-sidecar` copies tied to this trace by the MAC link
(`PanZk.Passkey.StandardVcPresentation.presentation_sound`).

**An mDL's lengths.** CBOR writes the length of a value before it. The security object has no value of the
person: it is digests, a key and dates, each of a length the standard fixes, so its length is that of its form
and is public, in the head of the signed structure. A signed item has two lengths that depend on its value, that of a
text in the text's head and that of the item in the byte string around it. Both are cells here, and the
circuit checks them against the lengths it holds.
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

/-! ## Sizes -/

/-- The capacity for one text. -/
structure Shape where
  /-- SHA-256 blocks of its message after the public midstate. -/
  K : Nat
  /-- Groups of twelve bytes. -/
  Q : Nat
  /-- Bits of the message's length. -/
  r : Nat
  /-- Values of a hidden length. -/
  V : Nat
  /-- Bits of a filler's length. -/
  gb : Nat
  deriving DecidableEq, Repr

/-- The capacity of a circuit. -/
structure Size where
  /-- The signed text and the disclosures are base64url. -/
  b64 : Bool
  doc : Shape
  item : Shape
  deriving DecidableEq, Repr

/-- Words of a document. -/
def Shape.W (h : Shape) : Nat := 3 * h.Q
/-- Words of a set of places in a document. -/
def Shape.bw (h : Shape) : Nat := (h.W + 15) / 16
/-- Words of the text a document is written as. -/
def Shape.nc (h : Shape) (b64 : Bool) : Nat := if b64 then 4 * h.Q else 3 * h.Q

/-- SD-JWT: up to 2,048 bytes of signed message after the header's whole blocks, a payload of up to
1,476 bytes, disclosures of up to 183 characters; two values of hidden lengths in each. -/
def sdJwtSize : Size := ⟨true, ⟨32, 123, 11, 2, 7⟩, ⟨3, 12, 8, 2, 7⟩⟩
/-- mDL: a security object of up to 2,496 bytes and signed items of up to 183 bytes, one text of a hidden length in each item. -/
def mdlSize : Size := ⟨false, ⟨40, 208, 12, 0, 0⟩, ⟨3, 16, 8, 1, 7⟩⟩

/-! ## Forms -/

/-- A part of a document as its issuer writes it. -/
inductive Cell where
  /-- A byte that is the same in every credential. -/
  | lit (c : UInt8)
  /-- The inside of a JSON string or a part of it, of `width` bytes, or of at most `width` when `any`. -/
  | text (width : Nat) (any : Bool)
  /-- The digits of a JSON number, likewise. -/
  | digits (width : Nat) (any : Bool)
  /-- `width` bytes of a CBOR item whose head is literal, or the length byte of the byte string around it. -/
  | raw (width : Nat)
  /-- A CBOR text with its head, of at most `width` bytes together. -/
  | cborText (width : Nat)
  deriving DecidableEq, Repr

abbrev Form := List Cell

def Cell.width : Cell → Nat
  | .lit _ => 1 | .text n _ => n | .digits n _ => n | .raw n => n | .cborText n => n

/-- The longest filler of a cell whose value has a hidden length. A text may be empty; a number and a CBOR head are not. -/
def Cell.most : Cell → Option Nat
  | .text n true => some n
  | .digits n true => some (n - 1)
  | .cborText n => some (n - 1)
  | _ => none

/-- What stands at one place of a padded text. -/
inductive Pad where
  | lit (c : UInt8)
  | text
  | digits
  | raw
  deriving DecidableEq, Repr

def Cell.pads : Cell → List Pad
  | .lit c => [.lit c]
  | .text n _ => List.replicate n .text
  | .digits n _ => List.replicate n .digits
  | .raw n => List.replicate n .raw
  | .cborText n => List.replicate n .raw

def Form.pads (F : Form) : List Pad := F.flatMap Cell.pads
def Form.len (F : Form) : Nat := F.pads.length

/-- Where a value of a hidden length has its cell, and its longest filler. -/
structure Gap where
  start : Nat
  most : Nat
  deriving DecidableEq, Repr

/-- The cells of values of hidden lengths, from the place `o` on. -/
def Form.gapsFrom : Form → Nat → List Gap
  | [], _ => []
  | c :: r, o => match c.most with
    | some m => ⟨o, m⟩ :: Form.gapsFrom r (o + c.width)
    | none => Form.gapsFrom r (o + c.width)

/-- The `v`th; past the last, an empty one at the end. -/
def Form.gap (F : Form) (v : Nat) : Gap := (F.gapsFrom 0).getD v ⟨F.len, 0⟩

/-- A byte template: `some v` is a literal, `none` a free byte. -/
abbrev Lits := Nat → Option UInt8

/-- The literal bytes of the padded text; zero past its end. -/
def Form.lits (F : Form) : Lits := fun p => match F.pads[p]? with
  | some (.lit c) => some c
  | some _ => none
  | none => some 0

/-- The places inside strings. -/
def Form.strs (F : Form) (p : Nat) : Bool := F.pads[p]? = some .text

/-! ## The public statement -/

/-- A number read from twenty bytes of a padded text at `off`: the digits `act` marks, in `[lo, hi]`. -/
structure Num where
  off : Nat
  act : Nat → Bool
  lo : Nat
  hi : Nat

/-- An opened claim. -/
structure Item where
  form : Form
  num : Num

structure Stmt where
  /-- The message words of the `a` blocks hashed outside. -/
  pre : Nat → UInt32
  a : Nat
  /-- The message bytes between them and the signed text. -/
  head : List UInt8
  form : Form
  /-- Where the padded document holds digests. -/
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

/-! ## Public words -/

/-- Four bytes as a word. -/
def packBytes (f : Nat → UInt8) (j : Nat) : BitVec 64 :=
  BitVec.ofNat 64 ((((f (4 * j)).toNat * 256 + (f (4 * j + 1)).toNat) * 256 + (f (4 * j + 2)).toNat) * 256 + (f (4 * j + 3)).toNat)

/-- A template word: the literal bytes low, their mask high. -/
def packLits (l : Lits) (j : Nat) : BitVec 64 :=
  packBytes (fun p => (l p).getD 0) j ||| (packBytes (fun p => if (l p).isSome then 255 else 0) j) <<< 32

def packMask (act : Nat → Bool) (j : Nat) : BitVec 64 := packBytes (fun p => if act p then 255 else 0) j

/-- The number whose bits below `n` are `f`. -/
def bitsNat (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => bitsNat f n + (f n).toNat * 2 ^ n

/-- Sixty-four places of a set as a word. -/
def packBits (f : Nat → Bool) (j : Nat) : BitVec 64 := BitVec.ofNat 64 (bitsNat (fun i => f (64 * j + i)) 64)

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

/-- The words of a form, for a message whose text starts at `start` after `a` blocks. -/
def sheetRegions (h : Shape) (F : Form) (start a : Nat) : List Region :=
  [(h.W, packLits F.lits),
   (h.bw, packBits F.strs),
   (h.V, fun v => BitVec.ofNat 64 (F.gap v).most),
   (h.V * h.bw, fun j => packBits (fun p => decide ((F.gap (j / h.bw)).start ≤ p)) (j % h.bw)),
   (3, fun j => BitVec.ofNat 64 (if j = 0 then F.len else if j = 1 then start else 512 * a))]

/-- Whether the first value of a hidden length is a CBOR text; its place and its width. -/
def Form.cborCell (F : Form) : Option (Nat × Nat) :=
  let rec go : Form → Nat → Option (Nat × Nat)
    | [], _ => none
    | .cborText n :: _, o => some (o, n)
    | c :: r, o => go r (o + c.width)
  go F 0

def cborWords (F : Form) (j : Nat) : BitVec 64 := match F.cborCell with
  | some (o, n) => if j = 0 then BitVec.allOnes 64 else BitVec.ofNat 64 (if j = 1 then o else n)
  | none => 0#64

def itemRegions (z : Size) (i : Item) : List Region :=
  sheetRegions z.item i.form 0 0 ++ [(3, numWords i.num), (5, packMask i.num.act), (3, cborWords i.form)]

/-- The public words, in order. -/
def Stmt.regions (z : Size) (s : Stmt) : List Region :=
  [(16, packLits fun p => s.head[p]?)] ++ sheetRegions z.doc s.form s.head.length s.a ++
  [(2 ^ slotBits, fun j => BitVec.ofNat 64 (s.slots j)),
   (8, fun j => BitVec.ofNat 64 (vget (iterW s.pre s.a shaH0) j).toNat),
   (3, fun j => BitVec.ofNat 64 (if j = 0 then s.xOff else if j = 1 then s.yOff else s.saltOff)),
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
  let sh := fun h : Shape => [h.W, h.bw, h.V, h.V * h.bw, 3]
  let it := sh z.item ++ [3, 5, 3]
  [16] ++ sh z.doc ++ [2 ^ slotBits, 8, 3, 3, 5, 3, 5, 3, 5] ++ it ++ it ++ [4, 2, 4, 4, 4, 3, 4, 8, 8, 8]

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
def slotTable (z : Size) : ShoutTableDecl := ⟨slotBits, 1, .witnessSlice (R z 6)⟩

/-- The head of a CBOR text of `m` bytes, head and text together: its bytes and their mask as a template word. No text has zero or
twenty-five; those entries have bit 0 set. -/
def headWord (m : Nat) : BitVec 64 :=
  if m = 0 ∨ m = 25 then 1#64
  else if m ≤ 24 then BitVec.ofNat 64 ((95 + m) * 2 ^ 24 + 0xFF000000 * 2 ^ 32)
  else BitVec.ofNat 64 (0x78 * 2 ^ 24 + (m - 2) * 2 ^ 16 + 0xFFFF0000 * 2 ^ 32)

/-- Entry 0 constrains nothing, for a claim without a CBOR text. -/
def headTable : ShoutTableDecl :=
  ⟨8, 1, .publicTable ((List.range 256).map fun m => [if m = 0 then 0#64 else headWord m])⟩

def vcTables (z : Size) : Tables := tables ++ [slotTable z, headTable]

/-- A mask with bytes `0 .. 42` of forty-four. -/
def mask43 (j : Nat) : SlabLin := packMask (fun p => decide (p < 43)) j |> SlabLin.const

/-- The thirty-two bytes the document writes at the offset in word `o`. -/
def field (z : Size) (J : Src) (o : Nat) : G Src :=
  if z.b64 then do
    let V ← window o 11 offBits J
    let C ← gate V mask43 65 11
    let D ← b64Dec C 11
    -- the thirty-third byte; above its thirty-two bits a word of `b64Dec` holds what its shifts left there
    emit [.row ⟨D.lin 8 .id, ones32, SlabLin.zero⟩]
    pure D
  else window o 8 offBits J

/-- The words of `gate`. -/
def gateW (X : Src) (A : Nat → SlabLin) (s : UInt8) (m : Nat) : G Nat :=
  words m fun b j => [.row (muxRow (A j) (X.lin j .id) (SlabLin.const (rep s)) (SlabLin.word (b + j)))]

/-- The fillers of the first `v` values of hidden lengths, whose lengths are the words from `g`: none longer than it may be, all
of `0` characters. -/
def fillers (h : Shape) (P : Src) (g most cuts : Nat) : Nat → G Unit
  | 0 => pure ()
  | v + 1 => do
    fillers h P g most cuts v
    liftM (assertLeW ⟨g + v⟩ ⟨most + v⟩)
    let C := at' (cuts + v * h.bw) h.bw
    let F ← up (g + v) h.bw h.gb C
    emit ((List.range h.W).map fun j =>
      .row ⟨(P.lin j .id).xor (SlabLin.const (rep 48)), (spread C 0 j).xor (spread F 0 j), SlabLin.zero⟩)

/-- The padded text without the fillers of the first `v` values, the last one first. -/
def dropAll (h : Shape) (g cuts : Nat) : Nat → Src → G Src
  | 0, X => pure X
  | v + 1, X => do
    let Y ← drop (g + v) h.W h.gb (at' (cuts + v * h.bw) h.bw) X
    dropAll h g cuts v Y

/-- Word `a` and the first `v` words from `g`. -/
def total (g a : Nat) : Nat → G Nat
  | 0 => pure a
  | v + 1 => do
    let b ← total g a v
    add b (g + v)

/-- Characters of the text of a document of as many bytes as word `L` says: `t` with `3 t + r = 4 L + 2`, `r < 3`. -/
def b64Len (L : Nat) : G Nat := do
  let t ← words 1 fun b _ => [.row ⟨SlabLin.word b, SlabLin.const (~~~ 0xFFFF#64), SlabLin.zero⟩]
  let r ← words 1 fun b _ => [.row ⟨SlabLin.word b, SlabLin.const (~~~ 3#64), SlabLin.zero⟩,
    .row ⟨bitMask b 0, bitMask b 1, SlabLin.zero⟩]
  let t3 ← words 1 fun b _ => [.row (addRow1 (sll t 0) (sll t 1) (sll t 1) (sll t 2) b)]
  let s ← add t3 r
  emit [.row (SlabAndRow.eqLin (SlabLin.word s) ((sll L 2).xor (SlabLin.const 2#64)))]
  pure t

/-- The length of the text a document of word `L` bytes is written as. -/
def charsOf (b64 : Bool) (L : Nat) : G Nat := if b64 then b64Len L else pure L

/-- The text after what comes before it in its block. -/
def textFrom (shift : Bool) (start nc : Nat) (Y : Src) : G Src := if shift then window start nc 6 Y else pure Y

/-- The document a text of `Q` groups writes. -/
def decode (b64 : Bool) (X : Src) (Q : Nat) : G Src := if b64 then b64Dec X (4 * Q) else pure X

/-- A text that was read. -/
structure TextOut where
  /-- Its digest, eight words. -/
  e : Nat
  /-- The padded text. -/
  P : Nat
  /-- The document as it was signed or hashed. -/
  J : Src
  /-- The prover's inputs: the message, the fillers' lengths, the document's length, and for base64url two words of `b64Len`. -/
  msg : Nat
  gaps : Nat
  L : Nat
  chars : Nat
  /-- Where a backslash is open in a string (`strCheck`). -/
  esc : Nat

/-- Read a text whose form is in the public words `S`, whose SHA-256 chain starts at `hv`. With `shift`, the text starts inside a block. -/
def readText (b64 : Bool) (h : Shape) (S : Nat → Nat) (hv : Nat → Nat) (shift : Bool) : G TextOut := do
  let M ← words (16 * h.K) fun _ _ => []
  let P ← words h.W fun _ _ => []
  let g ← words h.V fun _ _ => []
  let L ← words 1 fun _ _ => []
  -- the padded text
  emit (litRows (at' P h.W) (S 0 + ·) h.W)
  fillers h (at' P h.W) g (S 2) (S 3) h.V
  let H := at' (S 1) h.bw
  let y ← gateW (at' P h.W) (spread H 0) 48 h.W
  let esc ← strCheck y h.W H
  let n ← total g L h.V
  emit [.row (SlabAndRow.eqLin (SlabLin.word n) (SlabLin.word (S 4)))]
  -- the message
  let t ← charsOf b64 L
  let l ← add (S 4 + 1) t
  let N ← words 1 fun b _ => [.row (addRow1 (sll l 3) (sll (S 4 + 2) 0) (sll l 4) (sll (S 4 + 2) 1) b)]
  let out ← hashText hv M h.K h.r l N (if b64 then 65 else 0)
  let X ← textFrom shift (S 4 + 1) (h.nc b64) out.2
  let J ← decode b64 X h.Q
  -- the two are one
  let D ← dropAll h g (S 3) h.V (at' P h.W)
  emit ((List.range h.W).map fun j =>
    .row ⟨(D.lin j .id).xor (J.lin j .id), ones32, SlabLin.zero⟩)
  pure ⟨out.1, P, J, M, g, L, t, esc⟩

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

/-- What opening a claim gives: its padded text and its number. -/
structure Opened where
  text : TextOut
  num : Nat
  /-- Its private place, index and offset, and the length of its CBOR text (the prover's inputs). -/
  place : Nat
  head : Nat

/-- The lengths CBOR writes in a signed item: `D8 18 58 n` before its `n` bytes, and the head of the text whose cell the public words
from `c` name. -/
def cborLengths (t : TextOut) (c : Nat) : G Nat := do
  let k := 0xD8185800 - 4
  let s ← words 1 fun b _ => [.row (addRow1 (sll t.L 0) (SlabLin.const (BitVec.ofNat 64 k)) (sll t.L 1)
    (SlabLin.const (BitVec.ofNat 64 (2 * k))) b)]
  emit [.row ⟨(t.J.lin 0 .id).xor (SlabLin.word s), ones32, SlabLin.zero⟩]
  let m ← words 1 fun _ _ => []
  let v ← add m t.gaps
  emit [.row ⟨(SlabLin.word v).xor (SlabLin.word (c + 2)), SlabLin.word c, SlabLin.zero⟩]
  let i ← words 1 fun b _ => [.row ⟨SlabLin.word m, SlabLin.word c, SlabLin.word b⟩]
  let e ← words 1 fun b _ => [.read ⟨3, SlabLin.word i, [SlabLin.word b]⟩]
  let D ← window (c + 1) 1 itemOffBits t.J
  emit (litRows D (e + ·) 1)
  emit [.row ⟨SlabLin.word e, SlabLin.const 1#64, SlabLin.zero⟩]
  pure m

def lengthsOf (b64 : Bool) (t : TextOut) (c : Nat) : G Nat := if b64 then pure 0 else cborLengths t c

/-- Open a claim whose regions start at region `r`. -/
def openItem (z : Size) (doc : Src) (h0 r : Nat) : G Opened := do
  let t ← readText z.b64 z.item (fun i => R z (r + i)) (h0 + ·) false
  let p ← words 2 fun _ _ => []
  emit [.read ⟨2, SlabLin.word p, [SlabLin.word (p + 1)]⟩]
  let D ← field z doc (p + 1)
  emit ((List.range 8).map fun j =>
    .row ⟨(D.lin j .id).xor (SlabLin.word (t.e + j)), SlabLin.const 0xFFFFFFFF#64, SlabLin.zero⟩)
  let n ← numIn (at' t.P z.item.W) (R z (r + 5)) (R z (r + 6)) itemOffBits
  let m ← lengthsOf z.b64 t (R z (r + 7))
  pure ⟨t, n, p, m⟩

/-- A vector of consecutive words. -/
def vec (b n : Nat) : WVec n := ⟨allocRangeWords b n, allocRangeWords_length b n⟩

/-- One-block TurboSHAKE256 of `tag` and `msg` in fresh words. -/
def hash1 {n : Nat} (tag : List UInt8) (msg : WVec n) : G (WVec 4) := do
  let b ← words 325 fun _ _ => []
  emit [.perm b]
  liftM (absorbIntoSlotW b tag msg)

/-- The word indices the MAC link reads and the prover fills. -/
structure Out where
  doc : TextOut
  /-- The holder's key, eight words each, four bytes a word. -/
  x : Src
  y : Src
  items : List Opened
  busSalt : Nat
  /-- Six mask words per link. -/
  macs : Nat

def credential (z : Size) (I : Src) (x y : Src) (n0 n1 m0 m1 m2 salt : Nat) : G Unit := do
  let S ← window (R z 8 + 2) 8 itemOffBits I
  let s ← pairs S 4
  let kx ← pairs x 4
  let ky ← pairs y 4
  let blind ← hash1 credSecretTag ((vec s 4 ++w vec kx 4) ++w vec ky 4)
  let z0 ← words 1 fun b _ => [.row (SlabAndRow.eqLin (SlabLin.word b) SlabLin.zero)]
  let hb : WVec 3 := ⟨blind.words.take 3, by simp [blind.len_eq]⟩
  let attrs : WVec 6 := ⟨[⟨n0⟩, ⟨n1⟩, ⟨m0⟩, ⟨m1⟩, ⟨m2⟩, ⟨z0⟩], rfl⟩
  let leaf ← hash1 vcAttrTag (((vec (R z 32) 2 ++w vec (R z 31) 4) ++w attrs) ++w hb)
  let tag ← hash1 vcScopeTag ((vec (R z 32) 1 ++w hb) ++w vec (R z 33) 4)
  liftM (assertEqVec tag (vec (R z 34) 4))
  let bus ← hash1 busPortLinkTag
    (((vec (R z 36 + 2) 1 ++w leaf) ++w (vec (R z 35) 4 ++w vec (R z 36) 2)) ++w vec salt 4)
  liftM (assertEqVec bus (vec (R z 37) 4))

/-- The circuit over the public words `0 .. pubCount z - 1`. -/
def core (z : Size) : G Out := do
  let salt ← words 4 fun _ _ => []
  let macs ← words 12 fun _ _ => []
  let t ← readText z.b64 z.doc (fun i => R z (1 + i)) (R z 7 + ·) true
  emit (litRows (at' t.msg 16) (R z 0 + ·) 16)
  let P := at' t.P z.doc.W
  let x ← field z P (R z 8)
  let y ← field z P (R z 8 + 1)
  let m0 ← numIn P (R z 9) (R z 10) offBits
  let m1 ← numIn P (R z 11) (R z 12) offBits
  let m2 ← numIn P (R z 13) (R z 14) offBits
  let h0 ← words 8 fun b i => [.row (SlabAndRow.eqLin (SlabLin.word (b + i)) (h0L i))]
  let i0 ← openItem z P h0 15
  let i1 ← openItem z P h0 23
  credential z (at' i0.text.P z.item.W) x y i0.num i1.num m0 m1 m2 salt
  pure ⟨t, x, y, [i0, i1], salt, macs⟩

end PanZk.Passkey.StandardVc
