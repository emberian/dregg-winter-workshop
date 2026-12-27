import PanZk.Solana.MerkleSlab

/-!
# The proof-of-history circuit

A proof-of-history hash step is one SHA-256 compression: `hash(h)` of a 32-byte `h` is one
padded block, the eight words of `h` then the constant words `0x80000000, 0, …, 0, 256`, from
the initial hash value (`sha256_block32`). A mixin step `hashv(h, m)` is two: the block `h ‖ m`
from the initial hash value, then the constant block `0x80000000, 0, …, 0, 512`
(`sha256_block64`).

`segCircuit c none` is a `SlabCall.Circuit` of `c` hash steps: one `chainFamily` of
`Sha256Arx.prog` instances (state `r` at words `40 + 8 r ..`, instance `r` reading it between the
initial hash value and the padding words and writing state `r + 1`). `segCircuit c (some s)` is
`c` hash steps and then the mixin step of an entry whose transactions carry `s` signatures: its
mixin is computed in the circuit, the Merkle root of the signatures (`MerkleSlab`, laid out after
the mixin step's output), and the two compressions of the mixin step read the root's words. AND
rows pin the initial hash value and the padding words. Public words: the start hash, then (with a
mixin) the `s` signatures, sixteen words each, then the end hash (`pubBytes`, `pubSigs`: the low
halves, big-endian).

`segCircuit_sound`: on every satisfying trace the end hash is `seg c` of the start hash, with the
mixin `Poh.merkleRoot` of the public signatures when there is one. `segCircuit_wf`: every
segment, of any length and signature count, passes the loader's checks. A segment of `c` steps
commits `40 + 8 (c + 1)` words and `c` compressions in one family; with `s` signatures
`+ 8 + MerkleSlab.size s` words and `2 + 2 MerkleSlab.tot s` compressions in three more families
(two for `s = 0`, whose mixin is the zero hash), and `MerkleSlab.blocks` row blocks.

## Chunks, entries, slots

A tick of `n` hashes is `seg n none`; an entry with transactions is `seg (n - 1) (some mixin)`
(`nextHash_seg`). A long run is cut into segments: `n = c₁ + … + c_k` hash steps are segments of
`c₁, …, c_{k-1}` steps without a mixin and a last of `c_k` steps with the entry's mixin
(`chunked`, `run_chunked`, `entry_of_chunks`). Segments join by compared public words: segment
`i + 1`'s start words are segment `i`'s end words, which the receiver compares (or a fold's state
carries); within one circuit a run is one strided family whatever its length, so a chunk's length
is a prover's choice (a mainnet Tower BFT slot is 4,000,000 steps, an Alpenglow slot one mixin
step per transaction entry and one hash step). `receipts_run` turns satisfied segment circuits
joined that way into the run of their segments, and `verify_of_receipts` turns receipts for every
entry, from the parent's last blockhash, into `Poh.verify` of the slot's entries. What a receiver
compares for an entry with transactions is its last receipt's public signatures against the
signatures of the entry's transactions, in order (`entrySigs`), the signatures replay executed;
the mixin is the circuit's. With the structure the receiver holds (`num_hashes`, which entries are
ticks) `Poh.ticksOk` is a direct check, so the two give `Poh.SlotOk`.
-/

namespace PanZk.Solana.PohSlab

open PanZk.Solana.Poh
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabCall (Circuit CallBlock Family arxCo chainFamily chainFamily_inWords
  chainFamily_outWords)
open Dsig.Emit.RealCrypto (sha256Compress shaH0)
open PanZk.Passkey (sha256 digestBytes)
open PanZk.Passkey.Sha256Slab (u wd)
open PanZk.Passkey.Sha256Words
open PanZk.Passkey.Sha256ArxChain (ShaSat inst inst_sound)
open PanZk.Solana.MerkleSlab (pinRow pinRow_u pinRow_bounded shaSat_of_rel inst_words wordBytes)

set_option autoImplicit false

/-! ## The two blocks -/

/-- Words `8 .. 15` of the block of a 32-byte message. -/
def pad32 (j : Nat) : UInt32 := if j = 0 then 0x80000000 else if j = 7 then 256 else 0

/-- The second block of a 64-byte message. -/
def pad64 (j : Nat) : UInt32 := if j = 0 then 0x80000000 else if j = 15 then 512 else 0

theorem pad32_bytes : ∀ p, p < 64 → 32 ≤ p → beByte (pad32 (p / 4 - 8)) (p % 4) = padByte 32 1 p := by
  decide

theorem pad64_bytes : ∀ p, p < 128 → 64 ≤ p → beByte (pad64 (p / 4 - 16)) (p % 4) = padByte 64 2 p := by
  decide

theorem stream_take {f : Nat → UInt32} {a : Nat} (b : Nat) : (stream f (a + b)).take (4 * a) = stream f a := by
  rw [stream_add, List.take_left' (length_stream f a)]

/-- **`hash(h)` is one compression.** -/
theorem sha256_block32 (H : Vector UInt32 8) :
    sha256 (digestBytes H) = digestBytes (sha256Compress shaH0
      (Vector.ofFn fun j : Fin 16 => if j.val < 8 then vget H j.val else pad32 (j.val - 8))) := by
  let f : Nat → UInt32 := fun j => if j < 8 then vget H j else pad32 (j - 8)
  have take : (stream f (16 * 1)).take 32 = digestBytes H := by
    rw [digestBytes_stream, show 16 * 1 = 8 + 8 from rfl, show 32 = 4 * 8 from rfl, stream_take]
    exact stream_congr 8 fun j hj => by simp [f, hj]
  have pad : ∀ p, 32 ≤ p → p < 64 * 1 → (stream f (16 * 1)).getD p 0 = padByte 32 1 p := by
    intro p h1 h2
    rw [stream_getD _ _ p (by omega)]
    simp only [f, show ¬ p / 4 < 8 by omega, ↓reduceIte]
    exact pad32_bytes p h2 h1
  rw [← take, sha256_of_stream f 32 1 rfl pad]
  rfl

/-- **`hashv(h, m)` is two compressions.** -/
theorem sha256_block64 (H M : Vector UInt32 8) :
    sha256 (digestBytes H ++ digestBytes M) = digestBytes (sha256Compress
      (sha256Compress shaH0
        (Vector.ofFn fun j : Fin 16 => if j.val < 8 then vget H j.val else vget M (j.val - 8)))
      (Vector.ofFn fun j : Fin 16 => pad64 j.val)) := by
  let f : Nat → UInt32 := fun j =>
    if j < 8 then vget H j else if j < 16 then vget M (j - 8) else pad64 (j - 16)
  have take : (stream f (16 * 2)).take 64 = digestBytes H ++ digestBytes M := by
    rw [digestBytes_stream, digestBytes_stream, show 16 * 2 = 16 + 16 from rfl,
      show 64 = 4 * 16 from rfl, stream_take, show 16 = 8 + 8 from rfl, stream_add]
    congr 1
  have pad : ∀ p, 64 ≤ p → p < 64 * 2 → (stream f (16 * 2)).getD p 0 = padByte 64 2 p := by
    intro p h1 h2
    rw [stream_getD _ _ p (by omega)]
    simp only [f, show ¬ p / 4 < 8 by omega, show ¬ p / 4 < 16 by omega, ↓reduceIte]
    exact pad64_bytes p h2 h1
  rw [← take, sha256_of_stream f 64 2 rfl pad]
  show digestBytes (sha256Compress (sha256Compress shaH0 _) _) = _
  congr 2

/-! ## Segments -/

/-- `c` hash steps, then the mixin step when there is a mixin. -/
def seg (c : Nat) : Option Bytes → Bytes → Bytes
  | none, s => hashes c s
  | some m, s => mixStep (hashes c s) m

/-- The hash steps of an entry before its mixin step: all of a tick's, all but one otherwise. -/
def plainCount (n : Nat) (txs : List (List Bytes)) : Nat := if txs = [] then n else n - 1

theorem nextHash_seg (s : Bytes) (n : Nat) (txs : List (List Bytes)) :
    nextHash s n txs = seg (plainCount n txs) (mixinOf txs) s := by
  by_cases h : txs = []
  · subst h; simp [plainCount, mixinOf, seg, nextHash_tick]
  · simp [plainCount, mixinOf, seg, nextHash_txs s n h, h]

/-! ## The circuit -/

def ivW (i : Nat) : Nat := i
def p32W (j : Nat) : Nat := 8 + j
def p64W (j : Nat) : Nat := 16 + j
def midW (i : Nat) : Nat := 32 + i

/-- The base of the chain's states: state `r` is words `stateBase + 8 r ..`. -/
def stateBase : Nat := 40

def stW (r i : Nat) : Nat := stateBase + r * 8 + i

/-- The mixin step's outputs, after state `c`. -/
def outBase (c : Nat) : Nat := stateBase + (c + 1) * 8

/-- The Merkle region, after the mixin step's outputs. -/
def merkleBase (c : Nat) : Nat := outBase c + 8

/-- The words of the mixin: the root of the `s` signatures. -/
def mixW (c s i : Nat) : Nat := MerkleSlab.rootW (merkleBase c) s i

def pinRows (mix : Bool) : List SlabAndRow :=
  (List.range 8).map (fun i => pinRow (ivW i) (vget shaH0 i)) ++
    (List.range 8).map (fun j => pinRow (p32W j) (pad32 j)) ++
    (if mix then (List.range 16).map (fun j => pinRow (p64W j) (pad64 j)) else [])

/-- The first block of the mixin step: the last state, then the mixin. -/
def mixMsg (c s j : Nat) : Nat := if j < 8 then stW c j else mixW c s (j - 8)

/-- The chain of `c` hash steps. -/
def chain (c : Nat) : Family :=
  chainFamily stateBase 8 c ((List.range 8).map ivW) ((List.range 8).map p32W)

def mixFamilies (c s : Nat) : List Family :=
  [Family.one (inst ivW (mixMsg c s) 32).1 (inst ivW (mixMsg c s) 32).2,
    Family.one (inst midW p64W (outBase c)).1 (inst midW p64W (outBase c)).2]

/-- How many public words: the start and end hashes, and sixteen per signature. -/
def pubLen : Option Nat → Nat
  | none => 16
  | some s => 16 + 16 * s

theorem pubLen_some (s : Nat) : pubLen (some s) = 16 + 16 * s := rfl

/-- Public word `k`: the start hash, the signatures (with a mixin), the end hash. -/
def pubWord (c : Nat) : Option Nat → Nat → Nat
  | none, k => if k < 8 then stW 0 k else stW c (k - 8)
  | some s, k =>
    if k < 8 then stW 0 k
    else if k < 8 + 16 * s then MerkleSlab.sigW (merkleBase c) 0 (k - 8)
    else outBase c + (k - 8 - 16 * s)

def segWords (c : Nat) : Option Nat → Nat
  | none => outBase c
  | some s => merkleBase c + MerkleSlab.size s

def segRows (c : Nat) : Option Nat → List SlabAndRow
  | none => pinRows false
  | some _ => pinRows true ++ MerkleSlab.pinRows (merkleBase c)

def segBlocks (c : Nat) : Option Nat → List UniformRowBlock
  | none => []
  | some s => MerkleSlab.blocks (merkleBase c) s

def segFamilies (c : Nat) : Option Nat → List Family
  | none => [chain c]
  | some s => chain c :: (mixFamilies c s ++ MerkleSlab.families (merkleBase c) s)

/-- **A segment**: `c` hash steps, then, with `some s`, the mixin step whose mixin is the Merkle
root of `s` signatures. -/
def segCircuit (c : Nat) (mix : Option Nat) : Circuit where
  base :=
    { numWords := segWords c mix
      pubIoWords := (List.range (pubLen mix)).map (pubWord c mix)
      andRows := segRows c mix
      blocks := segBlocks c mix }
  calls := [⟨arxCo 32 Dsig.Curves.Sha256Arx.prog, segFamilies c mix⟩]

/-- The 32 bytes eight public words carry from position `8 k`: their low halves, big-endian. -/
def pubBytes (pubIo : List (BitVec 64)) (k : Nat) : Bytes :=
  digestBytes (Vector.ofFn fun i : Fin 8 => u (pubIo.getD (8 * k + i.val) 0))

/-- Signature `i` as the public words spell it: the sixteen words from `8 + 16 i`. -/
def pubSig (pubIo : List (BitVec 64)) (i : Nat) : Bytes :=
  stream (fun m => u (pubIo.getD (8 + 16 * i + m) 0)) 16

def pubSigs (pubIo : List (BitVec 64)) (s : Nat) : List Bytes := (List.range s).map (pubSig pubIo)

/-- Where the end hash is among the public words (in eights). -/
def endAt : Option Nat → Nat
  | none => 1
  | some s => 1 + 2 * s

/-! ## Soundness -/

theorem vget_ofFn (g : Fin 8 → UInt32) (j : Nat) (hj : j < 8) : vget (Vector.ofFn g) j = g ⟨j, hj⟩ := by
  simp [vget, hj]

theorem chain_inWords (c r : Nat) :
    (chain c).inWords r = (inst ivW (fun j => if j < 8 then stW r j else p32W (j - 8)) (outBase r)).1 := by
  rw [chain, chainFamily_inWords]
  simp only [inst, List.append_assoc]
  congr 1

theorem chain_outWords (c r : Nat) : (chain c).outWords r = (inst ivW (fun _ => 0) (outBase r)).2 := by
  rw [chain, chainFamily_outWords]
  simp only [inst, outBase, stateBase]

/-- The trace's chaining value is the initial hash value and its padding words are pinned. -/
structure Pins (w : Nat → BitVec 64) : Prop where
  iv : ∀ i, i < 8 → u (w (ivW i)) = vget shaH0 i
  p32 : ∀ j, j < 8 → u (w (p32W j)) = pad32 j

theorem pins_of_rows {w : Nat → BitVec 64} {mix : Bool} (h : ∀ r ∈ pinRows mix, r.Sat w) : Pins w :=
  ⟨fun i hi => pinRow_u (h _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))),
    fun j hj => pinRow_u (h _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))))⟩

/-- **One hash step.** An instance reading state `r` between the pinned words writes `hash` of
it as state `r + 1`. -/
theorem step_sound {w : Nat → BitVec 64} (pins : Pins w) (r : Nat)
    (h : ShaSat w (inst ivW (fun j => if j < 8 then stW r j else p32W (j - 8)) (outBase r))) :
    wordBytes w (stW (r + 1)) = hashStep (wordBytes w (stW r)) := by
  have out := inst_sound w _ _ _ h shaH0 (fun i hi => by rw [pins.iv i hi]; simp [vget, hi])
  have msg : (Vector.ofFn fun j : Fin 16 => u (w (if j.val < 8 then stW r j.val else p32W (j.val - 8)))) =
      Vector.ofFn fun j : Fin 16 => if j.val < 8 then vget (Vector.ofFn fun i : Fin 8 => u (w (stW r i.val))) j.val
        else pad32 (j.val - 8) := by
    ext j hj
    simp only [Vector.getElem_ofFn]
    by_cases j8 : j < 8
    · simp only [j8, ↓reduceIte]
      rw [vget_ofFn _ j j8]
    · simp only [j8, ↓reduceIte]
      exact pins.p32 (j - 8) (by omega)
  have e : (Vector.ofFn fun i : Fin 8 => u (w (stW (r + 1) i.val))) = sha256Compress shaH0
      (Vector.ofFn fun j : Fin 16 => if j.val < 8 then vget (Vector.ofFn fun i : Fin 8 => u (w (stW r i.val))) j.val
        else pad32 (j.val - 8)) := by
    ext i hi
    rw [Vector.getElem_ofFn, ← msg]
    exact out i hi
  simp only [hashStep, wordBytes]
  rw [sha256_block32, e]

/-- **The chain.** State `r ≤ c` holds `r` hash steps of state `0`. -/
theorem chain_sound {w : Nat → BitVec 64} (pins : Pins w) (c : Nat)
    (h : ∀ r, r < c → ShaSat w (inst ivW (fun j => if j < 8 then stW r j else p32W (j - 8)) (outBase r))) :
    ∀ r, r ≤ c → wordBytes w (stW r) = hashes r (wordBytes w (stW 0))
  | 0, _ => rfl
  | r + 1, hr => by
    rw [step_sound pins r (h r (by omega)), chain_sound pins c h r (by omega)]
    rfl

/-- **The mixin step.** The two compressions on the last state and the mixin words write
`hashv(state, mixin)`. -/
theorem mix_sound {w : Nat → BitVec 64} (pins : Pins w) (c s : Nat)
    (p64 : ∀ j, j < 16 → u (w (p64W j)) = pad64 j)
    (h1 : ShaSat w (inst ivW (mixMsg c s) 32)) (h2 : ShaSat w (inst midW p64W (outBase c))) :
    wordBytes w (outBase c + ·) = mixStep (wordBytes w (stW c)) (wordBytes w (mixW c s)) := by
  have o1 := inst_sound w _ _ _ h1 shaH0 (fun i hi => by rw [pins.iv i hi]; simp [vget, hi])
  have o2 := inst_sound w _ _ _ h2 _ (fun i hi => by rw [midW, o1 i hi])
  have m1 : (Vector.ofFn fun j : Fin 16 => u (w (mixMsg c s j.val))) =
      Vector.ofFn fun j : Fin 16 => if j.val < 8 then vget (Vector.ofFn fun i : Fin 8 => u (w (stW c i.val))) j.val
        else vget (Vector.ofFn fun i : Fin 8 => u (w (mixW c s i.val))) (j.val - 8) := by
    ext j hj
    simp only [Vector.getElem_ofFn, mixMsg]
    by_cases j8 : j < 8
    · simp only [j8, ↓reduceIte]
      rw [vget_ofFn _ j j8]
    · simp only [j8, ↓reduceIte]
      rw [vget_ofFn _ (j - 8) (by omega)]
  have m2 : (Vector.ofFn fun j : Fin 16 => u (w (p64W j.val))) = Vector.ofFn fun j : Fin 16 => pad64 j.val := by
    ext j hj
    simp only [Vector.getElem_ofFn]
    exact p64 j hj
  have e : (Vector.ofFn fun i : Fin 8 => u (w (outBase c + i.val))) = sha256Compress
      (sha256Compress shaH0 (Vector.ofFn fun j : Fin 16 =>
        if j.val < 8 then vget (Vector.ofFn fun i : Fin 8 => u (w (stW c i.val))) j.val
        else vget (Vector.ofFn fun i : Fin 8 => u (w (mixW c s i.val))) (j.val - 8)))
      (Vector.ofFn fun j : Fin 16 => pad64 j.val) := by
    ext i hi
    rw [Vector.getElem_ofFn, ← m1, ← m2]
    exact o2 i hi
  simp only [mixStep, wordBytes]
  rw [sha256_block64, e]

theorem pub_getD {c : SlabCircuit} {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (h : c.Sat pubIo w) (k : Nat) (hk : k < c.pubIoWords.length) :
    pubIo.getD k 0 = w (c.pubIoWords.getD k 0) := by
  obtain ⟨len, val, _⟩ := h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, val]

theorem pubBytes_eq {c : SlabCircuit} {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (h : c.Sat pubIo w) (k : Nat) (f : Nat → Nat) (hk : 8 * k + 8 ≤ c.pubIoWords.length)
    (hf : ∀ i, i < 8 → c.pubIoWords.getD (8 * k + i) 0 = f i) : pubBytes pubIo k = wordBytes w f := by
  unfold pubBytes wordBytes
  congr 1
  ext i hi
  simp only [Vector.getElem_ofFn]
  rw [pub_getD h _ (by omega), hf i hi]

theorem pubWords_getD (c : Nat) (mix : Option Nat) (k : Nat) (hk : k < pubLen mix) :
    ((List.range (pubLen mix)).map (pubWord c mix)).getD k 0 = pubWord c mix k := by
  simp [List.getD_eq_getElem?_getD, hk]

/-- **What the segment circuit says.** On every trace satisfying `segCircuit c mix`, the end
hash its public words carry is `seg c` of the start hash, with, when `mix = some s`, the mixin
`Poh.merkleRoot` of the `s` signatures its public words carry. -/
theorem segCircuit_sound (c : Nat) (mix : Option Nat) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : (segCircuit c mix).Sat pubIo w) :
    pubBytes pubIo (endAt mix) =
      seg c (mix.map fun s => merkleRoot (pubSigs pubIo s)) (pubBytes pubIo 0) := by
  obtain ⟨base, calls⟩ := h
  have blk := calls _ (List.mem_singleton_self _)
  have plen : (segCircuit c mix).base.pubIoWords.length = pubLen mix := by simp [segCircuit]
  have pwc : ∀ k, k < pubLen mix → (segCircuit c mix).base.pubIoWords.getD k 0 = pubWord c mix k :=
    pubWords_getD c mix
  have start : pubBytes pubIo 0 = wordBytes w (stW 0) :=
    pubBytes_eq base 0 _ (by rw [plen]; cases mix <;> simp [pubLen] <;> omega)
      (fun i hi => by rw [pwc _ (by cases mix <;> simp [pubLen] <;> omega)]; cases mix <;> simp [pubWord, hi])
  have hchain : ∀ r, r < c → ShaSat w (inst ivW (fun j => if j < 8 then stW r j else p32W (j - 8)) (outBase r)) :=
    fun r hr => by
      have := blk (chain c) (by cases mix <;> simp [segFamilies]) r hr
      rw [chain_inWords, chain_outWords] at this
      exact shaSat_of_rel this
  have rows := base.2.2.1
  cases mix with
  | none =>
    have pins := pins_of_rows (mix := false) fun r hr => rows r (List.mem_append_right _ hr)
    have ch := chain_sound pins c hchain
    have fin : pubBytes pubIo 1 = wordBytes w (stW c) :=
      pubBytes_eq base 1 _ (by rw [plen]; simp [pubLen])
        (fun i hi => by
          rw [pwc _ (by show _ < 16; omega)]
          simp [pubWord, show ¬ 8 + i < 8 by omega])
    simp only [endAt, Option.map_none, seg]
    rw [fin, start, ch c (Nat.le_refl _)]
  | some s =>
    have andRow : ∀ r ∈ pinRows true ++ MerkleSlab.pinRows (merkleBase c), r.Sat w :=
      fun r hr => rows r (List.mem_append_right _ hr)
    have pins := pins_of_rows (mix := true) fun r hr => andRow r (List.mem_append_left _ hr)
    have ch := chain_sound pins c hchain
    have region : MerkleSlab.Holds w (merkleBase c) s :=
      ⟨fun r hr => andRow r (List.mem_append_right _ hr),
        fun b hb r hr => rows r (List.mem_append_left _ (List.mem_flatMap.2 ⟨b, hb, hr⟩)),
        MerkleSlab.comps_of_call blk fun f hf => by simp [segFamilies, hf]⟩
    have root := MerkleSlab.region_sound region
    have sigsEq : pubSigs pubIo s = MerkleSlab.sigs w (merkleBase c) s := by
      unfold pubSigs MerkleSlab.sigs
      refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.1 hi
      unfold pubSig MerkleSlab.sigBytes
      refine stream_congr 16 fun m hm => ?_
      rw [pub_getD base _ (by rw [plen, pubLen_some]; omega), pwc _ (by rw [pubLen_some]; omega)]
      have e : MerkleSlab.sigW (merkleBase c) 0 (8 + 16 * i + m - 8) = MerkleSlab.sigW (merkleBase c) i m := by
        simp only [MerkleSlab.sigW]; omega
      simp only [pubWord, show ¬ 8 + 16 * i + m < 8 by omega, show 8 + 16 * i + m < 8 + 16 * s by omega,
        ↓reduceIte, e]
    have fin : pubBytes pubIo (1 + 2 * s) = wordBytes w (outBase c + ·) :=
      pubBytes_eq base _ _ (by rw [plen, pubLen_some]; omega)
        (fun i hi => by
          rw [pwc _ (by rw [pubLen_some]; omega)]
          simp only [pubWord, show ¬ 8 * (1 + 2 * s) + i < 8 by omega,
            show ¬ 8 * (1 + 2 * s) + i < 8 + 16 * s by omega, ↓reduceIte]
          congr 1
          omega)
    have p64 : ∀ j, j < 16 → u (w (p64W j)) = pad64 j := fun j hj =>
      pinRow_u (andRow (pinRow (p64W j) (pad64 j)) (List.mem_append_left _ (List.mem_append_right _
        (by simp only [↓reduceIte]; exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))))
    have m1 := blk (Family.one (inst ivW (mixMsg c s) 32).1 (inst ivW (mixMsg c s) 32).2)
      (by simp [segFamilies, mixFamilies]) 0 Nat.zero_lt_one
    have m2 := blk (Family.one (inst midW p64W (outBase c)).1 (inst midW p64W (outBase c)).2)
      (by simp [segFamilies, mixFamilies]) 0 Nat.zero_lt_one
    rw [Family.one_inWords, Family.one_outWords] at m1 m2
    simp only [endAt, Option.map_some, seg]
    rw [fin, start, mix_sound pins c s p64 (shaSat_of_rel m1) (shaSat_of_rel m2), ch c (Nat.le_refl _),
      sigsEq, ← root]
    rfl

/-! ## Well-formed for every length -/

theorem pinRows_bounded {mix : Bool} {n : Nat} (hn : 32 ≤ n) : ∀ r ∈ pinRows mix, r.Bounded n := by
  intro r hr
  simp only [pinRows, List.mem_append, List.mem_map, List.mem_range] at hr
  rcases hr with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | h
  · exact pinRow_bounded (by simp only [ivW]; omega)
  · exact pinRow_bounded (by simp only [p32W]; omega)
  · cases mix
    · simp at h
    · simp only [↓reduceIte, List.mem_map, List.mem_range] at h
      obtain ⟨i, hi, rfl⟩ := h
      exact pinRow_bounded (by simp only [p64W]; omega)

theorem chain_wf (c n : Nat) (hn : outBase c ≤ n) :
    (chain c).ins.length = 24 ∧ (chain c).outs.length = 8 ∧
      ∀ r, r < (chain c).count → ∀ i ∈ (chain c).inWords r ++ (chain c).outWords r, i < n := by
  refine ⟨by simp [chain, chainFamily], by simp [chain, chainFamily], ?_⟩
  intro r hr
  rw [chain_inWords, chain_outWords]
  have hr' : r < c := hr
  intro i hi
  simp only [inst, List.mem_append, List.mem_map, List.mem_range] at hi
  simp only [outBase, stateBase] at hn
  rcases hi with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
  · simp only [ivW]; omega
  · simp only [stW, p32W, stateBase]; split <;> omega
  · simp only [outBase, stateBase]; omega

/-- **The loader's checks hold for every segment.** -/
theorem segCircuit_wf (c : Nat) (mix : Option Nat) : (segCircuit c mix).WF := by
  have ins : (arxCo 32 Dsig.Curves.Sha256Arx.prog).ins = 24 := rfl
  have outs : (arxCo 32 Dsig.Curves.Sha256Arx.prog).outs = 8 := rfl
  have big : 32 ≤ outBase c := by simp only [outBase, stateBase]; omega
  cases mix with
  | none =>
    refine ⟨⟨?_, ?_, by simp [segCircuit], by simp [segCircuit], by
      simp [segCircuit, segBlocks, SlabCircuit.allShoutReads]⟩, ?_⟩
    · intro idx h
      simp only [segCircuit, pubLen, List.mem_map, List.mem_range] at h
      obtain ⟨k, hk, rfl⟩ := h
      simp only [segCircuit, segWords, pubWord, stW, outBase, stateBase]
      split <;> omega
    · intro r hr
      simp only [segCircuit, segBlocks, segRows, SlabCircuit.allAndRows, List.flatMap_nil, List.nil_append] at hr
      exact pinRows_bounded big r hr
    · intro b hb f hf
      simp only [segCircuit, List.mem_singleton] at hb
      subst hb
      simp only [segFamilies, List.mem_singleton] at hf
      subst hf
      rw [ins, outs]
      exact chain_wf c _ (Nat.le_refl _)
  | some s =>
    have N : (segCircuit c (some s)).base.numWords = merkleBase c + MerkleSlab.size s := rfl
    obtain ⟨mpins, mblocks⟩ := MerkleSlab.region_rows_bounded (b := merkleBase c) (n := s) (Nat.le_refl _)
    refine ⟨⟨?_, ?_, by simp [segCircuit], by simp [segCircuit], ?_⟩, ?_⟩
    · intro idx h
      simp only [segCircuit, pubLen, List.mem_map, List.mem_range] at h
      obtain ⟨k, hk, rfl⟩ := h
      simp only [segCircuit, segWords, pubWord, MerkleSlab.sigW, merkleBase, MerkleSlab.size, stW, outBase,
        stateBase]
      split
      · omega
      · split <;> omega
    · intro r hr
      simp only [segCircuit, segBlocks, segRows, SlabCircuit.allAndRows, List.mem_append,
        List.mem_flatMap] at hr
      rcases hr with ⟨b, hb, hr⟩ | hr | hr
      · exact mblocks b hb r hr
      · exact andRow_bounded_mono (pinRows_bounded big r hr) (by rw [N]; simp only [merkleBase]; omega)
      · exact mpins r hr
    · intro rd hrd
      simp only [segCircuit, segBlocks, SlabCircuit.allShoutReads, List.mem_append, List.mem_flatMap] at hrd
      rcases hrd with ⟨b, hb, hrd⟩ | hrd
      · rcases MerkleSlab.mem_blocks hb with rfl | ⟨k, -, rfl | ⟨-, rfl⟩⟩ <;>
          simp [UniformRowBlock.unrollReads, MerkleSlab.leafBlock, MerkleSlab.pairBlock, MerkleSlab.dupBlock,
            MerkleSlab.hashBlock] at hrd
      · simp at hrd
    · intro b hb f hf
      simp only [segCircuit, List.mem_singleton] at hb
      subst hb
      simp only [ins, outs]
      rw [N]
      simp only [segFamilies, List.mem_cons, List.mem_append] at hf
      rcases hf with rfl | hf | hf
      · exact chain_wf c _ (by simp only [merkleBase]; omega)
      · simp only [mixFamilies, List.mem_cons, List.not_mem_nil, or_false] at hf
        have root : ∀ i, i < 8 → mixW c s i < merkleBase c + MerkleSlab.size s :=
          fun i hi => MerkleSlab.rootW_lt _ _ i hi
        rcases hf with rfl | rfl
        all_goals refine ⟨by simp [Family.one, inst], by simp [Family.one, inst], ?_⟩
        all_goals intro r hr
        all_goals obtain rfl : r = 0 := by simp [Family.one] at hr; omega
        all_goals rw [Family.one_inWords, Family.one_outWords]
        · exact inst_words (fun i hi => by simp only [ivW, merkleBase]; omega)
            (fun j hj => by
              simp only [mixMsg]
              split
              · simp only [stW, merkleBase, outBase, stateBase]; omega
              · exact root _ (by omega))
            (by simp only [merkleBase]; omega)
        · exact inst_words (fun i hi => by simp only [midW, merkleBase]; omega)
            (fun j hj => by simp only [p64W, merkleBase]; omega)
            (by simp only [merkleBase]; omega)
      · exact MerkleSlab.region_families_wf (Nat.le_refl _) f hf

/-! ## Chunks, entries and the slot -/

/-- Segments one after another. -/
def runSegs : List (Nat × Option Bytes) → Bytes → Bytes
  | [], s => s
  | (c, m) :: rest, s => runSegs rest (seg c m s)

/-- An entry's hash steps cut into chunks of `cs` steps: every chunk but the last without its
last step's payload `m`, the last with it. -/
def chunked {α : Type} : List Nat → Option α → List (Nat × Option α)
  | [], _ => []
  | [c], m => [(c, m)]
  | c :: c' :: cs, m => (c, none) :: chunked (c' :: cs) m

theorem chunked_map {α β : Type} (f : α → β) : ∀ (cs : List Nat) (m : Option α),
    (chunked cs m).map (fun p => (p.1, p.2.map f)) = chunked cs (m.map f)
  | [], _ => rfl
  | [_], _ => rfl
  | c :: c' :: cs, m => by
    rw [chunked, List.map_cons, chunked_map f (c' :: cs) m, chunked]
    rfl

theorem seg_add (a b : Nat) (m : Option Bytes) (s : Bytes) : seg (a + b) m s = seg b m (hashes a s) := by
  cases m <;> simp [seg, hashes_add]

theorem run_chunked : ∀ (cs : List Nat) (m : Option Bytes) (s : Bytes), cs ≠ [] →
    runSegs (chunked cs m) s = seg cs.sum m s
  | [], _, _, h => absurd rfl h
  | [c], m, s, _ => by simp [chunked, runSegs]
  | c :: c' :: cs, m, s, _ => by
    rw [chunked, runSegs, run_chunked (c' :: cs) m _ (List.cons_ne_nil _ _)]
    show seg (c' :: cs).sum m (hashes c s) = seg (c + (c' :: cs).sum) m s
    rw [seg_add]

/-- **An entry from its chunks.** Chunks of `cs` hash steps summing to the entry's steps before
its mixin, the last with its mixin, from `s` to the entry's hash: the entry's hash is `next_hash`
of `s`. -/
theorem entry_of_chunks {s : Bytes} {e : Entry} {cs : List Nat} (ne : cs ≠ [])
    (sum : cs.sum = plainCount e.numHashes e.transactions) (run : e.hash = runSegs (chunked cs e.mixin) s) :
    e.hash = nextHash s e.numHashes e.transactions := by
  rw [run, run_chunked cs _ s ne, sum, nextHash_seg]
  rfl

/-- The signatures of an entry's transactions, in order, when it has transactions. -/
def entrySigs (e : Entry) : Option (List Bytes) :=
  if e.transactions = [] then none else some e.transactions.flatten

theorem mixin_entrySigs (e : Entry) : e.mixin = (entrySigs e).map merkleRoot := by
  unfold Entry.mixin mixinOf entrySigs hashTransactions
  split <;> rfl

/-- A satisfied segment circuit, by its length, kind and public words. -/
structure Receipt where
  c : Nat
  mix : Option Nat
  pubIo : List (BitVec 64)

def Receipt.Holds (x : Receipt) : Prop := ∃ w, (segCircuit x.c x.mix).Sat x.pubIo w
def Receipt.start (x : Receipt) : Bytes := pubBytes x.pubIo 0
def Receipt.stop (x : Receipt) : Bytes := pubBytes x.pubIo (endAt x.mix)
/-- The signatures a receipt with a mixin step carries in its public words. -/
def Receipt.sigs (x : Receipt) : Option (List Bytes) := x.mix.map (pubSigs x.pubIo)
def Receipt.seg (x : Receipt) : Nat × Option Bytes := (x.c, x.sigs.map merkleRoot)

/-- Receipts joined by their public words: each starts where the previous one stops. -/
def Joined : Bytes → List Receipt → Bytes → Prop
  | s, [], t => s = t
  | s, x :: xs, t => x.Holds ∧ x.start = s ∧ Joined x.stop xs t

/-- **Joined receipts run their segments.** -/
theorem receipts_run : ∀ {s t : Bytes} {xs : List Receipt}, Joined s xs t → t = runSegs (xs.map Receipt.seg) s
  | _, _, [], h => h.symm
  | s, t, x :: xs, ⟨⟨w, hw⟩, st, rest⟩ => by
    rw [receipts_run rest, List.map_cons, runSegs]
    congr 1
    rw [Receipt.stop, segCircuit_sound x.c x.mix x.pubIo w hw, ← Receipt.start, st, Receipt.seg,
      Receipt.sigs, Option.map_map]
    rfl

/-- What a slot's receipts must be: per entry, a nonempty list joined from the previous entry's
hash to this entry's, whose counts sum to the entry's steps before its mixin, the last alone
carrying signatures, and those the signatures of the entry's transactions in order. -/
def SlotReceipts : Bytes → List Entry → List (List Receipt) → Prop
  | _, [], [] => True
  | s, e :: es, xs :: xss =>
    xs ≠ [] ∧ xs.map (fun x => (x.c, x.sigs)) = chunked (xs.map (·.c)) (entrySigs e) ∧
      (xs.map (·.c)).sum = plainCount e.numHashes e.transactions ∧ Joined s xs e.hash ∧
      SlotReceipts e.hash es xss
  | _, _, _ => False

/-- **The slot's entries verify.** Receipts for every entry, joined by public words from the
parent's last blockhash, whose public signatures are the entries' transaction signatures:
`Poh.verify` holds of the entries. -/
theorem verify_of_receipts : ∀ {s : Bytes} {es : List Entry} {xss : List (List Receipt)},
    SlotReceipts s es xss → verify s es = true
  | _, [], [], _ => rfl
  | s, e :: es, xs :: xss, ⟨ne, sigs, sum, joined, rest⟩ => by
    have h := receipts_run joined
    have segs : xs.map Receipt.seg = chunked (xs.map (·.c)) e.mixin := by
      rw [mixin_entrySigs, ← chunked_map, ← sigs, List.map_map]
      rfl
    rw [segs] at h
    have e1 := entry_of_chunks (cs := xs.map (·.c)) (by simpa using ne) sum h
    simp only [verify, Bool.and_eq_true, beq_iff_eq]
    exact ⟨e1, verify_of_receipts rest⟩
  | _, [], _ :: _, h => nomatch h
  | _, _ :: _, [], h => nomatch h

/-- **What the receipts give the bank.** Receipts for every entry from the parent's last
blockhash, and the slot rules on the entries' structure (`ticksOk`, a check of `num_hashes` and
which entries are ticks): the slot's entries give its bank the hash they end at as last blockhash
(`Poh.slot_last`: its last tick's), and their signature count. -/
theorem gives_of_receipts {r : Regime} {p : Bytes} {es : List Entry} {xss : List (List Receipt)}
    (h : SlotReceipts p es xss) (ticks : ticksOk r es = true) {n : UInt64}
    (count : n.toNat = signatureCount es) : Gives r p es (final p es) n :=
  ⟨by simp [SlotOk, verify_of_receipts h, ticks], rfl, count⟩

/-! ## The public joins, beside the proofs of the individual circuits -/

/-- Carry the end words forward only after comparing the next start. -/
def joinEnd : Bytes → List Receipt → Option Bytes
  | s, [] => some s
  | s, x :: xs => if x.start = s then joinEnd x.stop xs else none

theorem joined_of_joinEnd (trace : Receipt → Nat → BitVec 64) :
    ∀ {s t : Bytes} {xs : List Receipt}, joinEnd s xs = some t →
      (∀ x ∈ xs, (segCircuit x.c x.mix).Sat x.pubIo (trace x)) → Joined s xs t
  | _, _, [], h, _ => Option.some.inj h
  | _, _, x :: xs, h, sat => by
    rw [joinEnd] at h
    split at h
    · rename_i start
      exact ⟨⟨trace x, sat x List.mem_cons_self⟩, start,
        joined_of_joinEnd trace h (fun y hy => sat y (List.mem_cons_of_mem _ hy))⟩
    · contradiction

/-- Compare the public segment counts, signature payloads and endpoints with the
entries in order. Reject missing or trailing groups, including a missing zero-step tick. -/
def checkGroups : Bytes → List Entry → List (List Receipt) → Bool
  | _, [], [] => true
  | s, e :: es, xs :: xss =>
    let counts := xs.map Receipt.c
    (!xs.isEmpty) &&
      (xs.map (fun x => (x.c, x.sigs)) == chunked counts (entrySigs e)) &&
      (counts.sum == plainCount e.numHashes e.transactions) &&
      (joinEnd s xs == some e.hash) && checkGroups e.hash es xss
  | _, _, _ => false

theorem slotReceipts_of_check (trace : Receipt → Nat → BitVec 64) :
    ∀ {s : Bytes} {es : List Entry} {xss : List (List Receipt)}, checkGroups s es xss = true →
      (∀ x ∈ xss.flatten, (segCircuit x.c x.mix).Sat x.pubIo (trace x)) → SlotReceipts s es xss
  | _, [], [], _, _ => trivial
  | _, [], _ :: _, h, _ | _, _ :: _, [], h, _ => by simp [checkGroups] at h
  | _, _ :: _, xs :: xss, h, sat => by
    simp only [checkGroups, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨ne, sigs⟩, sum⟩, joined⟩, rest⟩ := h
    rw [List.flatten_cons] at sat
    exact ⟨ne, sigs, sum, joined_of_joinEnd trace joined (fun x hx => sat x (List.mem_append_left _ hx)),
      slotReceipts_of_check trace rest (fun x hx => sat x (List.mem_append_right _ hx))⟩

/-- With segment traces established separately, these are all the public
comparisons against a bank's last blockhash and 64-bit signature count. -/
def checkSlot (r : Regime) (p : Bytes) (es : List Entry) (xss : List (List Receipt))
    (last : Bytes) (n : UInt64) : Bool :=
  ticksOk r es && (signatureCount es == n.toNat) && (final p es == last) && checkGroups p es xss

theorem gives_of_checkSlot {r : Regime} {p last : Bytes} {es : List Entry}
    {xss : List (List Receipt)} {n : UInt64} (trace : Receipt → Nat → BitVec 64)
    (sat : ∀ x ∈ xss.flatten, (segCircuit x.c x.mix).Sat x.pubIo (trace x))
    (ok : checkSlot r p es xss last n = true) : Gives r p es last n := by
  simp only [checkSlot, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨ticks, count⟩, rfl⟩, groups⟩ := ok
  exact gives_of_receipts (slotReceipts_of_check trace groups sat) ticks count.symm

end PanZk.Solana.PohSlab
