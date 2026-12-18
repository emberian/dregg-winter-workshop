import Dsig.Emit.TurboShake
import Dsig.Tactics.StdAxioms

/-! # `Dsig.Emit.Duplex` — the word duplex transcript, each call a `TurboSHAKE256` block

The transcript of the binary proof system's word format (`dsig-v2/notes/wire.md` 2.1;
`dsig_field::duplex::Duplex`): a duplex over `Keccak-p[1600, 12]` at capacity 512 in 64-bit words.
A call takes at most 16 message words, xors them into the state, the pad byte `0x30` after them and
`0x80` at byte 135, permutes, and exposes the 136 rate bytes (17 words). `absorb` queues a word and
closes a full block first; `draw` reads the next rate word, closing the pending block (or making a
call with no words once 17 words are read).

The model computes on the sponge pieces of `Dsig.Emit.TurboShake` (a call absorbs the words' bytes
with `absorbByteList`), and records the calls it made (`Duplex.calls`) so that the statement can
name them. The statements:

* `absorb_padBlock`: absorbing a call's padded block `bytes(sigma) | 0x30 | 0.. | 0x80` (136 bytes,
  `|sigma| ≤ 16`) as `TurboSHAKE256` does is the call;
* `call_output_eq_turboShake256`: the output of a call after the calls `pre` is the first 136 bytes
  of `TurboSHAKE256(B_0 | ... | B_(n-1) | bytes(sigma), 0x30)`, `B_j` the padded blocks of `pre`;
* `draw_eq_turboShake256`: on every reachable transcript, the word `draw` returns is word `pos` of
  that output for its last call, the earlier calls' blocks before it.

**The permutation is a parameter.** Every definition that permutes takes an instance of
`Permutation`: a permutation of the 1600-bit state and the sponge hash over it
(`Permutation.sponge_eq`: `sponge` is `spongeWith perm`, `TurboSHAKE256`'s absorb, pad and squeeze
over `perm`). The global instance `Permutation.keccak` is `Keccak-p[1600, 12]` with
`turboShake256List`, so a name used without the argument is the deployed duplex and unfolds to it
definitionally; `Permutation.of p` is the duplex over any `p` (`keccak_eq_of`: the deployed
instance is `of keccakP12`). The statements are proved for every instance (`call_output_eq_sponge`,
`draw_eq_sponge`; the two above are their `keccak` instances), which is what a statement over a
random permutation (`Dsig.Spine.FiatShamir`) reads.

`Dsig.Emit.DuplexKat` checks the model against `dsig_field::duplex::Duplex` on the schedules its
Rust test writes.
-/
namespace Dsig.Emit.Duplex

open Dsig.Emit

set_option autoImplicit false

/-- The pad byte of a call (`keccak::DOMAIN_DUPLEX`). -/
def domain : UInt8 := 0x30

/-- Message words a call takes. -/
def blockWords : Nat := 16

/-- Words a call exposes. -/
def rateWords : Nat := 17

/-- A word's eight bytes, little-endian. -/
def wordBytes (w : UInt64) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
   (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8]

def wordsBytes : List UInt64 → List UInt8
  | [] => []
  | w :: ws => wordBytes w ++ wordsBytes ws

/-- The block a call permutes: the words, the pad byte, zeros, and `0x80` at byte 135. -/
def padBlock (sigma : List UInt64) : List UInt8 :=
  wordsBytes sigma ++ [domain] ++ List.replicate (keccakRate - 2 - 8 * sigma.length) 0 ++ [0x80]

/-- The padded blocks of calls, in order: the sponge input that the calls stand for. -/
def blocks : List (List UInt64) → List UInt8
  | [] => []
  | s :: ss => padBlock s ++ blocks ss

/-! ## The permutation and the sponge over it -/

/-- `absorbByteList` over a permutation `p`: xor each byte into the rate, permute when it is full. -/
def absorbWith (p : KeccakState → KeccakState) : List UInt8 → KeccakState → Nat → KeccakState × Nat
  | [], st, pos => (st, pos)
  | b :: bs, st, pos =>
    let st' := xorByteKs st pos b
    let pos' := pos + 1
    if pos' == keccakRate then absorbWith p bs (p st') 0
    else absorbWith p bs st' pos'

/-- `squeezeByteList` over a permutation `p`. -/
def squeezeWith (p : KeccakState → KeccakState) : Nat → Nat → KeccakState → List UInt8
  | 0, _, _ => []
  | rem + 1, pos, st =>
    let lane := getLaneKs st (pos / 8)
    let shift := ((pos % 8) * 8).toUInt64
    let outB := (lane >>> shift).toUInt8
    let pos' := pos + 1
    if pos' == keccakRate && rem > 0 then outB :: squeezeWith p rem 0 (p st)
    else outB :: squeezeWith p rem pos' st

/-- `TurboSHAKE256`'s sponge over a permutation `p`: absorb, the domain byte, `0x80` at byte 135,
permute, squeeze. -/
def spongeWith (p : KeccakState → KeccakState) (bytes : List UInt8) (dom : UInt8) (outLen : Nat) :
    List UInt8 :=
  let (st, pos) := absorbWith p bytes {} 0
  let stPad := xorByteKs (xorByteKs st pos dom) (keccakRate - 1) 0x80
  squeezeWith p outLen 0 (p stPad)

theorem absorbWith_keccakP12 : absorbWith keccakP12 = absorbByteList := by
  funext l
  induction l with
  | nil => rfl
  | cons b bs ih => funext st pos; simp only [absorbWith, absorbByteList, ih]

theorem squeezeWith_keccakP12 : squeezeWith keccakP12 = squeezeByteList := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => funext pos st; simp only [squeezeWith, squeezeByteList, ih]

theorem spongeWith_keccakP12 : spongeWith keccakP12 = turboShake256List := by
  funext bytes dom outLen
  simp only [spongeWith, turboShake256List, absorbWith_keccakP12, squeezeWith_keccakP12]

/-- Keccak-f[1600]: rounds `0 .. 11`, then `keccakP12` (rounds `12 .. 23`). -/
def _root_.Dsig.Emit.keccakF1600 (s0 : KeccakState) : KeccakState :=
  let s1  := keccakRound s0  0x0000000000000001
  let s2  := keccakRound s1  0x0000000000008082
  let s3  := keccakRound s2  0x800000000000808A
  let s4  := keccakRound s3  0x8000000080008000
  let s5  := keccakRound s4  0x000000000000808B
  let s6  := keccakRound s5  0x0000000080000001
  let s7  := keccakRound s6  0x8000000080008081
  let s8  := keccakRound s7  0x8000000000008009
  let s9  := keccakRound s8  0x000000000000008A
  let s10 := keccakRound s9  0x0000000000000088
  let s11 := keccakRound s10 0x0000000080008009
  let s12 := keccakRound s11 0x000000008000000A
  keccakP12 s12

/-- Keccak-256: the sponge over `keccakF1600` at rate `136`, domain byte `0x01`, `32` bytes out. -/
def _root_.Dsig.Emit.keccak256 (bytes : List UInt8) : List UInt8 :=
  spongeWith keccakF1600 bytes 0x01 32

/-- The hashes the binary proof system calls: the permutation the duplex and the TurboSHAKE256
Merkle trees call and the sponge hash over it, and the Keccak-256 the chain transcript
(`Dsig.Emit.KeccakChain`) and the Keccak Merkle suite call. -/
class Permutation where
  perm : KeccakState → KeccakState
  sponge : List UInt8 → UInt8 → Nat → List UInt8
  sponge_eq : sponge = spongeWith perm
  /-- Keccak-256 (`keccak256` when deployed; any function of byte strings in a random-oracle
  statement, `Permutation.ofOracle`). -/
  hash : List UInt8 → List UInt8

/-- The deployed permutation: `Keccak-p[1600, 12]`, its sponge `TurboSHAKE256`. -/
instance Permutation.keccak : Permutation :=
  ⟨keccakP12, turboShake256List, spongeWith_keccakP12.symm, Dsig.Emit.keccak256⟩

/-- The duplex and the hashes over a permutation `p`. -/
@[instance_reducible] def Permutation.of (p : KeccakState → KeccakState) : Permutation :=
  ⟨p, spongeWith p, rfl, Dsig.Emit.keccak256⟩

/-- The hashes over a permutation `p` with `h` as Keccak-256: a statement over a random oracle
takes `h` uniformly. -/
@[instance_reducible] def Permutation.ofOracle (p : KeccakState → KeccakState)
    (h : List UInt8 → List UInt8) : Permutation :=
  ⟨p, spongeWith p, rfl, h⟩

/-- The deployed instance's Keccak-256 is `keccak256`. -/
@[simp] theorem keccak_hash : @Permutation.hash Permutation.keccak = Dsig.Emit.keccak256 := rfl

theorem keccak_eq_of : Permutation.keccak = Permutation.of keccakP12 := by
  have ext : ∀ a b : Permutation, a.perm = b.perm → a.sponge = b.sponge → a.hash = b.hash → a = b := by
    intro a b h1 h2 h3
    rcases a with ⟨p1, s1, e1, k1⟩
    rcases b with ⟨p2, s2, e2, k2⟩
    simp only at h1 h2 h3
    subst h1 h2 h3
    rfl
  exact ext _ _ rfl spongeWith_keccakP12.symm rfl

/-! ## The duplex -/

/-- `call(sigma)`: absorb the words' bytes, the pad byte after them, `0x80` at byte 135, permute.
The words' bytes end before byte 135 when `sigma` has at most 16 words, as every call has, so
`absorbByteList` permutes nothing here (`absorbWith_lt`). -/
def call [H : Permutation] (st : KeccakState) (sigma : List UInt64) : KeccakState :=
  let (s1, pos) := absorbByteList (wordsBytes sigma) st 0
  H.perm (xorByteKs (xorByteKs s1 pos domain) (keccakRate - 1) 0x80)

/-- The state after `calls` from `st`. -/
def chain [Permutation] : List (List UInt64) → KeccakState → KeccakState
  | [], st => st
  | s :: ss, st => chain ss (call st s)

/-- The 136 rate bytes of a state. -/
def output (st : KeccakState) : List UInt8 := squeezeByteList keccakRate 0 st

/-- Word `i` of a byte string, little-endian (missing bytes read as zero). -/
def wordAt (bytes : List UInt8) (i : Nat) : UInt64 :=
  ((bytes.drop (8 * i)).take 8).foldr (fun b acc => (acc <<< 8) ||| b.toUInt64) 0

/-- The transcript: the state after the last call, the calls made (oldest first), the pending
words, the mode, and how many words of the last call's output were read. -/
structure Duplex where
  st : KeccakState
  calls : List (List UInt64)
  pending : List UInt64
  squeezing : Bool
  pos : Nat

def init : Duplex := ⟨{}, [], [], false, 0⟩

/-- Make a call with `sigma` and record it. -/
def Duplex.doCall [Permutation] (d : Duplex) (sigma : List UInt64) : Duplex :=
  { d with st := call d.st sigma, calls := d.calls ++ [sigma] }

/-- `absorb(w)`: after a draw, the unread output is dropped; a full pending block is called first. -/
def absorb [Permutation] (d : Duplex) (w : UInt64) : Duplex :=
  let d := if d.squeezing then { d with squeezing := false, pending := [] } else d
  let d := if d.pending.length = blockWords then { d.doCall d.pending with pending := [] } else d
  { d with pending := d.pending ++ [w] }

/-- The duplex before the word `draw` reads: the pending block called (when absorbing), or a call
with no words (when all 17 words of the last call were read). -/
def drawCall [Permutation] (d : Duplex) : Duplex :=
  if !d.squeezing then { d.doCall d.pending with pending := [], squeezing := true, pos := 0 }
  else if d.pos = rateWords then { d.doCall [] with pos := 0 }
  else d

/-- `draw()`: the next rate word. -/
def draw [Permutation] (d : Duplex) : UInt64 × Duplex :=
  let e := drawCall d
  (wordAt (output e.st) e.pos, { e with pos := e.pos + 1 })

/-- A schedule's step. -/
inductive Op where
  | absorb (w : UInt64)
  | draw

/-- Run a schedule: the words drawn and the final transcript. -/
def run [Permutation] : List Op → Duplex → List UInt64 × Duplex
  | [], d => ([], d)
  | .absorb w :: ops, d => run ops (absorb d w)
  | .draw :: ops, d =>
    let (w, d') := draw d
    let (ws, d'') := run ops d'
    (w :: ws, d'')

/-! ## Each call is a `TurboSHAKE256` block -/

theorem absorbByteList_append (l₁ l₂ : List UInt8) (st : KeccakState) (pos : Nat) :
    absorbByteList (l₁ ++ l₂) st pos =
      absorbByteList l₂ (absorbByteList l₁ st pos).1 (absorbByteList l₁ st pos).2 := by
  induction l₁ generalizing st pos with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, absorbByteList]
    split <;> exact ih _ _

/-- Bytes that end before the rate boundary are absorbed without a permutation. -/
theorem absorbByteList_pos (l : List UInt8) (st : KeccakState) (pos : Nat)
    (h : pos + l.length < keccakRate) : (absorbByteList l st pos).2 = pos + l.length := by
  induction l generalizing st pos with
  | nil => rfl
  | cons b bs ih =>
    have hne : (pos + 1 == keccakRate) = false := by
      simp only [List.length_cons] at h; simp only [beq_eq_false_iff_ne]; omega
    simp only [absorbByteList, hne, Bool.false_eq_true, ↓reduceIte]
    rw [ih _ _ (by simp only [List.length_cons] at h; omega)]
    simp only [List.length_cons]; omega

theorem xorLaneKs_zero (s : KeccakState) (lane : Nat) : xorLaneKs s lane 0 = s := by
  unfold xorLaneKs; split <;> simp

theorem xorByteKs_zero (s : KeccakState) (pos : Nat) : xorByteKs s pos 0 = s := by
  simp [xorByteKs, xorLaneKs_zero]

/-- Zero bytes before the rate boundary change nothing but the position. -/
theorem absorbByteList_zeros (n : Nat) (st : KeccakState) (pos : Nat) (h : pos + n < keccakRate) :
    absorbByteList (List.replicate n 0) st pos = (st, pos + n) := by
  induction n generalizing pos with
  | zero => rfl
  | succ n ih =>
    have hne : (pos + 1 == keccakRate) = false := by simp only [beq_eq_false_iff_ne]; omega
    simp only [List.replicate_succ, absorbByteList, xorByteKs_zero, hne, Bool.false_eq_true, ↓reduceIte]
    rw [ih _ (by omega)]
    simp only [Prod.mk.injEq, true_and]; omega

theorem wordsBytes_length (ws : List UInt64) : (wordsBytes ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [wordsBytes, List.length_append, ih, List.length_cons]; simp [wordBytes]; omega

/-- The bytes of a call before its last one: the words, the pad byte, zeros up to byte 135. -/
theorem absorbByteList_body (st : KeccakState) (sigma : List UInt64) (h : sigma.length ≤ blockWords) :
    absorbByteList (wordsBytes sigma ++ [domain] ++
        List.replicate (keccakRate - 2 - 8 * sigma.length) 0) st 0 =
      (xorByteKs (absorbByteList (wordsBytes sigma) st 0).1 (absorbByteList (wordsBytes sigma) st 0).2
        domain, keccakRate - 1) := by
  have hk := wordsBytes_length sigma
  have hr : keccakRate = 136 := rfl
  unfold blockWords at h
  have hpos : (absorbByteList (wordsBytes sigma) st 0).2 = 8 * sigma.length := by
    rw [absorbByteList_pos _ _ _ (by omega)]; omega
  simp only [List.append_assoc, absorbByteList_append]
  generalize hs : absorbByteList (wordsBytes sigma) st 0 = r at hpos
  obtain ⟨s1, p⟩ := r
  simp only at hpos
  subst hpos
  have hne : (8 * sigma.length + 1 == keccakRate) = false := by simp only [beq_eq_false_iff_ne]; omega
  simp only [absorbByteList, hne, Bool.false_eq_true, ↓reduceIte]
  rw [absorbByteList_zeros _ _ _ (by omega)]
  have hend : 8 * sigma.length + 1 + (keccakRate - 2 - 8 * sigma.length) = keccakRate - 1 := by omega
  rw [hend]

theorem absorbWith_append (p : KeccakState → KeccakState) (l₁ l₂ : List UInt8) (st : KeccakState)
    (pos : Nat) :
    absorbWith p (l₁ ++ l₂) st pos =
      absorbWith p l₂ (absorbWith p l₁ st pos).1 (absorbWith p l₁ st pos).2 := by
  induction l₁ generalizing st pos with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, absorbWith]
    split <;> exact ih _ _

/-- Bytes that end before the rate boundary are absorbed without a permutation, whichever it is. -/
theorem absorbWith_lt (p q : KeccakState → KeccakState) (l : List UInt8) (st : KeccakState)
    (pos : Nat) (h : pos + l.length < keccakRate) : absorbWith p l st pos = absorbWith q l st pos := by
  induction l generalizing st pos with
  | nil => rfl
  | cons b bs ih =>
    have hne : (pos + 1 == keccakRate) = false := by
      simp only [List.length_cons] at h; simp only [beq_eq_false_iff_ne]; omega
    simp only [absorbWith, hne, Bool.false_eq_true, ↓reduceIte]
    exact ih _ _ (by simp only [List.length_cons] at h; omega)

/-- Bytes squeezed within the first rate block are read without a permutation, whichever it is. -/
theorem squeezeWith_lt (p q : KeccakState → KeccakState) :
    ∀ (n pos : Nat) (st : KeccakState), pos + n ≤ keccakRate →
      squeezeWith p n pos st = squeezeWith q n pos st
  | 0, _, _, _ => rfl
  | n + 1, pos, st, h => by
    have hb : (pos + 1 == keccakRate && decide (n > 0)) = false := by
      by_cases hn : n = 0
      · subst hn; simp
      · have hne : (pos + 1 == keccakRate) = false := by simp only [beq_eq_false_iff_ne]; omega
        rw [hne, Bool.false_and]
    simp only [squeezeWith, hb, Bool.false_eq_true, ↓reduceIte]
    rw [squeezeWith_lt p q n (pos + 1) st (by omega)]

/-- Absorbing a call's padded block, as the sponge over the instance's permutation absorbs a full
block, is the call. -/
theorem absorbWith_padBlock [H : Permutation] (st : KeccakState) (sigma : List UInt64)
    (h : sigma.length ≤ blockWords) : absorbWith H.perm (padBlock sigma) st 0 = (call st sigma, 0) := by
  have hk := wordsBytes_length sigma
  have hr : keccakRate = 136 := rfl
  have h' := h
  unfold blockWords at h'
  have hlen : (wordsBytes sigma ++ [domain] ++
      List.replicate (keccakRate - 2 - 8 * sigma.length) 0).length = keccakRate - 1 := by
    simp only [List.length_append, List.length_singleton, List.length_replicate, hk]; omega
  have hsplit : padBlock sigma = (wordsBytes sigma ++ [domain] ++
      List.replicate (keccakRate - 2 - 8 * sigma.length) 0) ++ [0x80] := rfl
  rw [hsplit, absorbWith_append, absorbWith_lt H.perm keccakP12 (wordsBytes sigma ++ [domain] ++
      List.replicate (keccakRate - 2 - 8 * sigma.length) 0) st 0 (by rw [hlen]; omega),
    absorbWith_keccakP12, absorbByteList_body st sigma h]
  have heq : (keccakRate - 1 + 1 == keccakRate) = true := by simp only [beq_iff_eq]; omega
  simp only [absorbWith, heq, ↓reduceIte, call]

theorem absorbWith_blocks [H : Permutation] (pre : List (List UInt64)) (st : KeccakState)
    (h : ∀ s ∈ pre, s.length ≤ blockWords) :
    absorbWith H.perm (blocks pre) st 0 = (chain pre st, 0) := by
  induction pre generalizing st with
  | nil => rfl
  | cons s ss ih =>
    simp only [blocks, absorbWith_append, absorbWith_padBlock st s (h s (by simp)), chain]
    exact ih _ (fun t ht => h t (by simp [ht]))

/-- **Each call is a block of the sponge over the permutation.** For every instance, after the
calls `pre` (at most 16 words each), the output of `call(sigma)` (at most 16 words) is the first
136 bytes of the instance's sponge with domain byte `0x30` of the earlier calls' padded blocks
followed by this call's words. -/
theorem call_output_eq_sponge [H : Permutation] (pre : List (List UInt64)) (sigma : List UInt64)
    (h : ∀ s ∈ pre, s.length ≤ blockWords) (hs : sigma.length ≤ blockWords) :
    output (call (chain pre {}) sigma) = H.sponge (blocks pre ++ wordsBytes sigma) domain keccakRate := by
  have hk := wordsBytes_length sigma
  have hr : keccakRate = 136 := rfl
  unfold blockWords at hs
  rw [H.sponge_eq]
  simp only [spongeWith, absorbWith_append, absorbWith_blocks pre {} h]
  rw [absorbWith_lt H.perm keccakP12 _ _ _ (by omega), absorbWith_keccakP12]
  simp only [output, call]
  generalize absorbByteList (wordsBytes sigma) (chain pre {}) 0 = r
  obtain ⟨s1, pos⟩ := r
  simp only
  rw [squeezeWith_lt H.perm keccakP12 keccakRate 0 _ (by omega), squeezeWith_keccakP12]

/-- Absorbing a call's padded block, as `TurboSHAKE256` absorbs a full block, is the call. -/
theorem absorb_padBlock (st : KeccakState) (sigma : List UInt64) (h : sigma.length ≤ blockWords) :
    absorbByteList (padBlock sigma) st 0 = (call st sigma, 0) := by
  rw [← absorbWith_keccakP12]
  exact absorbWith_padBlock st sigma h

theorem absorb_blocks (pre : List (List UInt64)) (st : KeccakState)
    (h : ∀ s ∈ pre, s.length ≤ blockWords) : absorbByteList (blocks pre) st 0 = (chain pre st, 0) := by
  induction pre generalizing st with
  | nil => rfl
  | cons s ss ih =>
    simp only [blocks, absorbByteList_append, absorb_padBlock st s (h s (by simp)), chain]
    exact ih _ (fun t ht => h t (by simp [ht]))

/-- **Each call is a `TurboSHAKE256` block.** After the calls `pre` (at most 16 words each), the
output of `call(sigma)` is the first 136 bytes of `TurboSHAKE256` with domain byte `0x30` of the
earlier calls' padded blocks followed by this call's words. -/
theorem call_output_eq_turboShake256 (pre : List (List UInt64)) (sigma : List UInt64)
    (h : ∀ s ∈ pre, s.length ≤ blockWords) :
    output (call (chain pre {}) sigma) =
      turboShake256List (blocks pre ++ wordsBytes sigma) domain keccakRate := by
  simp only [turboShake256List, absorbByteList_append, absorb_blocks pre {} h, output, call]
  rfl

/-! ## The transcript draws those outputs -/

theorem chain_append [Permutation] (pre : List (List UInt64)) (sigma : List UInt64) (st : KeccakState) :
    chain (pre ++ [sigma]) st = call (chain pre st) sigma := by
  induction pre generalizing st with
  | nil => rfl
  | cons s ss ih => exact ih _

/-- What every transcript reached from `init` satisfies: its state is the chain of its calls, each
call took at most 16 words, at most 16 words are pending, and it has made a call once it draws. -/
structure Inv [Permutation] (d : Duplex) : Prop where
  st_eq : d.st = chain d.calls {}
  calls_le : ∀ s ∈ d.calls, s.length ≤ blockWords
  pending_le : d.pending.length ≤ blockWords
  squeezing_calls : d.squeezing = true → d.calls ≠ []

theorem Inv.doCall [Permutation] {d : Duplex} (h : Inv d) (sigma : List UInt64) (hs : sigma.length ≤ blockWords) :
    (d.doCall sigma).st = chain (d.doCall sigma).calls {} ∧
      ∀ s ∈ (d.doCall sigma).calls, s.length ≤ blockWords := by
  refine ⟨?_, ?_⟩
  · simp only [Duplex.doCall, chain_append, h.st_eq]
  · intro s hm
    simp only [Duplex.doCall, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact h.calls_le s hm
    · exact hs

theorem inv_init [Permutation] : Inv init :=
  ⟨rfl, fun _ h => by simp [init] at h, by simp [init, blockWords], by simp [init]⟩

theorem inv_absorb [Permutation] {d : Duplex} (h : Inv d) (w : UInt64) : Inv (absorb d w) := by
  -- the output dropped
  have h1 : Inv (if d.squeezing then { d with squeezing := false, pending := [] } else d) := by
    split
    · exact ⟨h.st_eq, h.calls_le, by simp [blockWords], by simp⟩
    · exact h
  -- a full block called
  have h2 : ∀ d1 : Duplex, Inv d1 →
      Inv (if d1.pending.length = blockWords then { d1.doCall d1.pending with pending := [] } else d1) ∧
      (if d1.pending.length = blockWords then
          ({ d1.doCall d1.pending with pending := [] } : Duplex) else d1).pending.length < blockWords := by
    intro d1 h1
    split
    · obtain ⟨hst, hcl⟩ := h1.doCall d1.pending h1.pending_le
      exact ⟨⟨hst, hcl, by simp [blockWords], fun _ => by simp [Duplex.doCall]⟩, by simp [blockWords]⟩
    · rename_i hnot
      exact ⟨h1, by have := h1.pending_le; omega⟩
  -- the word queued
  have h3 : ∀ d2 : Duplex, Inv d2 → d2.pending.length < blockWords →
      Inv { d2 with pending := d2.pending ++ [w] } := fun d2 h2 hlt =>
    ⟨h2.st_eq, h2.calls_le, by simp only [List.length_append, List.length_singleton]; omega,
      h2.squeezing_calls⟩
  obtain ⟨a, b⟩ := h2 _ h1
  exact h3 _ a b

theorem absorb_squeezing [Permutation] (d : Duplex) (w : UInt64) : (absorb d w).squeezing = false := by
  simp only [absorb]
  split <;> split <;> simp_all [Duplex.doCall]

/-- `drawCall` makes the transcript squeeze, keeps the invariant, and reads within the 17 words. -/
theorem inv_drawCall [Permutation] {d : Duplex} (h : Inv d) (hpos : d.squeezing = true → d.pos ≤ rateWords) :
    Inv (drawCall d) ∧ (drawCall d).squeezing = true ∧ (drawCall d).pos < rateWords := by
  unfold drawCall
  split
  · rename_i hsq
    obtain ⟨hst, hcl⟩ := h.doCall d.pending h.pending_le
    exact ⟨⟨hst, hcl, by simp [blockWords], fun _ => by simp [Duplex.doCall]⟩, rfl, by simp [rateWords]⟩
  · rename_i hsq
    have hs : d.squeezing = true := by simpa using hsq
    split
    · obtain ⟨hst, hcl⟩ := h.doCall [] (by simp [blockWords])
      exact ⟨⟨hst, hcl, h.pending_le, fun _ => by simp [Duplex.doCall]⟩, hs, by simp [rateWords]⟩
    · rename_i hne
      exact ⟨h, hs, by have := hpos hs; omega⟩

/-- The transcripts a schedule reaches from `init`. -/
inductive Reachable [Permutation] : Duplex → Prop where
  | init : Reachable init
  | absorb {d : Duplex} (w : UInt64) : Reachable d → Reachable (absorb d w)
  | draw {d : Duplex} : Reachable d → Reachable (draw d).2

theorem reachable_inv [Permutation] {d : Duplex} (h : Reachable d) :
    Inv d ∧ (d.squeezing = true → d.pos ≤ rateWords) := by
  induction h with
  | init => exact ⟨inv_init, by simp [init]⟩
  | absorb w _ ih =>
    exact ⟨inv_absorb ih.1 w, fun hsq => by simp [absorb_squeezing] at hsq⟩
  | draw _ ih =>
    obtain ⟨hinv, hsq, hlt⟩ := inv_drawCall ih.1 ih.2
    exact ⟨⟨hinv.st_eq, hinv.calls_le, hinv.pending_le, fun _ => hinv.squeezing_calls hsq⟩,
      fun _ => by simp only [draw]; omega⟩

/-- **The transcript draws the sponge's output.** For every instance, on every transcript a schedule
reaches, the word `draw` returns is word `pos < 17` of the first 136 bytes of the instance's sponge
with domain byte `0x30` of the padded blocks of every call before the last, followed by the last
call's words. -/
theorem draw_eq_sponge [H : Permutation] {d : Duplex} (h : Reachable d) :
    ∃ pre sigma, (drawCall d).calls = pre ++ [sigma] ∧ (drawCall d).pos < rateWords ∧
      (draw d).1 = wordAt (H.sponge (blocks pre ++ wordsBytes sigma) domain keccakRate)
        (drawCall d).pos := by
  obtain ⟨hinv, hsq, hlt⟩ := inv_drawCall (reachable_inv h).1 (reachable_inv h).2
  obtain ⟨pre, sigma, hcalls⟩ : ∃ pre sigma, (drawCall d).calls = pre ++ [sigma] := by
    have hne := hinv.squeezing_calls hsq
    exact ⟨(drawCall d).calls.dropLast, (drawCall d).calls.getLast hne,
      (List.dropLast_concat_getLast hne).symm⟩
  refine ⟨pre, sigma, hcalls, hlt, ?_⟩
  have hpre : ∀ s ∈ pre, s.length ≤ blockWords :=
    fun s hs => hinv.calls_le s (by rw [hcalls]; simp [hs])
  have hsig : sigma.length ≤ blockWords := hinv.calls_le sigma (by rw [hcalls]; simp)
  rw [← call_output_eq_sponge pre sigma hpre hsig, ← chain_append, ← hcalls, ← hinv.st_eq]
  rfl

/-- **The transcript draws `TurboSHAKE256` output.** On every transcript a schedule reaches, the
word `draw` returns is word `pos < 17` of the first 136 bytes of `TurboSHAKE256` with domain byte
`0x30` of the padded blocks of every call before the last, followed by the last call's words. -/
theorem draw_eq_turboShake256 {d : Duplex} (h : Reachable d) :
    ∃ pre sigma, (drawCall d).calls = pre ++ [sigma] ∧ (drawCall d).pos < rateWords ∧
      (draw d).1 = wordAt (turboShake256List (blocks pre ++ wordsBytes sigma) domain keccakRate)
        (drawCall d).pos :=
  draw_eq_sponge h

#assert_std_axioms absorbWith_keccakP12 squeezeWith_keccakP12 spongeWith_keccakP12 keccak_eq_of
  absorbWith_padBlock call_output_eq_sponge draw_eq_sponge
#assert_std_axioms absorb_padBlock call_output_eq_turboShake256 draw_eq_turboShake256

end Dsig.Emit.Duplex
