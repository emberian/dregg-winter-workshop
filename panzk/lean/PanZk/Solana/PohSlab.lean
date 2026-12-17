import PanZk.Solana.Poh
import PanZk.Passkey.Sha256ArxChain
import Dsig.Compiler.SlabCallChain

/-!
# The proof-of-history circuit

A proof-of-history hash step is one SHA-256 compression: `hash(h)` of a 32-byte `h` is one
padded block, the eight words of `h` then the constant words `0x80000000, 0, …, 0, 256`, from
the initial hash value (`sha256_block32`). A mixin step `hashv(h, m)` is two: the block `h ‖ m`
from the initial hash value, then the constant block `0x80000000, 0, …, 0, 512`
(`sha256_block64`).

`segCircuit c mix` is a `SlabCall.Circuit`: `c` hash steps as one `chainFamily` of
`Sha256Arx.prog` instances (state `r` at words `48 + 8 r ..`, instance `r` reading it between the
initial hash value and the padding words and writing state `r + 1`), then, when `mix`, the two
compressions of a mixin step on the last state and eight mixin words. AND rows pin the initial
hash value and the padding words. Its public words are the start hash, the mixin (when `mix`)
and the end hash, eight 32-bit words each (`pubBytes`: the low halves, big-endian).
`segCircuit_sound`: on every satisfying trace the end hash is `seg c m start`, the
specification's `c` hash steps followed by the mixin step when there is one.
`segCircuit_wf`: every segment, of any length, passes the loader's checks. The circuit commits
`48 + 8 (c + 1)` words (`+ 8` with a mixin) and `c` (`c + 2`) compressions, as one family
(three).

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
entry, from the parent's last blockhash, into `Poh.verify` of the slot's entries. With the
structure the receiver holds (`num_hashes`, which entries are ticks) `Poh.ticksOk` is a direct
check, so the two give `Poh.SlotOk`.

The mixin words are public: that they are `Poh.hashTransactions` of the entry's signatures is
what the receiver checks against the signatures, or a Merkle circuit over them would state.
-/

namespace PanZk.Solana.PohSlab

open PanZk.Solana.Poh
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabCall (Circuit CallBlock Family arxCo chainFamily chainFamily_inWords
  chainFamily_outWords)
open Dsig.Compiler.SlabArx (low)
open Dsig.Emit.RealCrypto (sha256Compress shaH0)
open PanZk.Passkey (sha256 digestBytes)
open PanZk.Passkey.Sha256Slab (u wd u_ofNat)
open PanZk.Passkey.Sha256Words
open PanZk.Passkey.Sha256ArxChain (ShaSat inst inst_sound)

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
def mixW (i : Nat) : Nat := 32 + i
def midW (i : Nat) : Nat := 40 + i

/-- The base of the chain's states: state `r` is words `stateBase + 8 r ..`. -/
def stateBase : Nat := 48

def stW (r i : Nat) : Nat := stateBase + r * 8 + i

/-- The mixin step's outputs, after state `c`. -/
def outBase (c : Nat) : Nat := stateBase + (c + 1) * 8

/-- The end hash's words. -/
def endW (c : Nat) (mix : Bool) (i : Nat) : Nat := if mix then outBase c + i else stW c i

/-- `word = v`. -/
def pinRow (word : Nat) (v : UInt32) : SlabAndRow :=
  SlabAndRow.eqLin (wd word) (SlabLin.const (BitVec.ofNat 64 v.toNat))

def constRows (mix : Bool) : List SlabAndRow :=
  (List.range 8).map (fun i => pinRow (ivW i) (vget shaH0 i)) ++
    (List.range 8).map (fun j => pinRow (p32W j) (pad32 j)) ++
    (if mix then (List.range 16).map (fun j => pinRow (p64W j) (pad64 j)) else [])

/-- The first block of the mixin step: the last state, then the mixin. -/
def mixMsg (c j : Nat) : Nat := if j < 8 then stW c j else mixW (j - 8)

/-- The chain of `c` hash steps. -/
def chain (c : Nat) : Family :=
  chainFamily stateBase 8 c ((List.range 8).map ivW) ((List.range 8).map p32W)

def mixFamilies (c : Nat) : List Family :=
  [Family.one (inst ivW (mixMsg c) 40).1 (inst ivW (mixMsg c) 40).2,
    Family.one (inst midW p64W (outBase c)).1 (inst midW p64W (outBase c)).2]

/-- Public word `k`: the start hash, the mixin when `mix`, the end hash. -/
def pubWord (c : Nat) (mix : Bool) (k : Nat) : Nat :=
  if k < 8 then stW 0 k
  else if mix then (if k < 16 then mixW (k - 8) else endW c mix (k - 16))
  else endW c mix (k - 8)

def pubWords (c : Nat) (mix : Bool) : List Nat :=
  (List.range (if mix then 24 else 16)).map (pubWord c mix)

/-- **A segment**: `c` hash steps, then a mixin step when `mix`. -/
def segCircuit (c : Nat) (mix : Bool) : Circuit where
  base :=
    { numWords := outBase c + (if mix then 8 else 0)
      pubIoWords := pubWords c mix
      andRows := constRows mix }
  calls := [⟨arxCo 32 Dsig.Curves.Sha256Arx.prog, chain c :: (if mix then mixFamilies c else [])⟩]

/-- The 32 bytes eight public words carry from position `8 k`: their low halves, big-endian. -/
def pubBytes (pubIo : List (BitVec 64)) (k : Nat) : Bytes :=
  digestBytes (Vector.ofFn fun i : Fin 8 => u (pubIo.getD (8 * k + i.val) 0))

/-- The 32 bytes words `f 0 .. f 7` carry. -/
def wordBytes (w : Nat → BitVec 64) (f : Nat → Nat) : Bytes :=
  digestBytes (Vector.ofFn fun i : Fin 8 => u (w (f i.val)))

/-! ## Soundness -/

theorem shaSat_of_rel {w : Nat → BitVec 64} {x : List Nat × List Nat}
    (h : (arxCo 32 Dsig.Curves.Sha256Arx.prog).Rel (x.1.map w) (x.2.map w)) : ShaSat w x := by
  have e : ∀ l : List Nat, (l.map w).map (·.setWidth 32) = l.map (low 32 w) := fun l => by
    simp [low, List.map_map, Function.comp_def]
  unfold ShaSat
  rw [← e, ← e]
  exact h

theorem pinRow_u {w : Nat → BitVec 64} {i : Nat} {v : UInt32} (h : (pinRow i v).Sat w) : u (w i) = v := by
  have e := (eqLin_sat_iff w _ _).1 h
  rw [eval_word, eval_const] at e
  rw [e, u_ofNat, UInt32.ofNat_toNat]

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

theorem pins_of_rows {w : Nat → BitVec 64} {mix : Bool} (h : ∀ r ∈ constRows mix, r.Sat w) : Pins w :=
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
theorem mix_sound {w : Nat → BitVec 64} (pins : Pins w) (c : Nat)
    (p64 : ∀ j, j < 16 → u (w (p64W j)) = pad64 j)
    (h1 : ShaSat w (inst ivW (mixMsg c) 40)) (h2 : ShaSat w (inst midW p64W (outBase c))) :
    wordBytes w (outBase c + ·) = mixStep (wordBytes w (stW c)) (wordBytes w mixW) := by
  have o1 := inst_sound w _ _ _ h1 shaH0 (fun i hi => by rw [pins.iv i hi]; simp [vget, hi])
  have o2 := inst_sound w _ _ _ h2 _ (fun i hi => by rw [midW, o1 i hi])
  have m1 : (Vector.ofFn fun j : Fin 16 => u (w (mixMsg c j.val))) =
      Vector.ofFn fun j : Fin 16 => if j.val < 8 then vget (Vector.ofFn fun i : Fin 8 => u (w (stW c i.val))) j.val
        else vget (Vector.ofFn fun i : Fin 8 => u (w (mixW i.val))) (j.val - 8) := by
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
        else vget (Vector.ofFn fun i : Fin 8 => u (w (mixW i.val))) (j.val - 8)))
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

/-- **What the segment circuit says.** On every trace satisfying `segCircuit c mix`, the end
hash its public words carry is `seg c` of the start hash, with the mixin its public words carry
when `mix`. -/
theorem segCircuit_sound (c : Nat) (mix : Bool) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : (segCircuit c mix).Sat pubIo w) :
    pubBytes pubIo (if mix then 2 else 1) =
      seg c (if mix then some (pubBytes pubIo 1) else none) (pubBytes pubIo 0) := by
  obtain ⟨base, calls⟩ := h
  have blk := calls _ (List.mem_singleton_self _)
  have pins := pins_of_rows base.2.2.1
  have hchain : ∀ r, r < c → ShaSat w (inst ivW (fun j => if j < 8 then stW r j else p32W (j - 8)) (outBase r)) :=
    fun r hr => by
      have := blk (chain c) (List.mem_cons_self ..) r hr
      rw [chain_inWords, chain_outWords] at this
      exact shaSat_of_rel this
  have ch := chain_sound pins c hchain
  have pw : ∀ k, k < (if mix then 24 else 16) → (segCircuit c mix).base.pubIoWords.getD k 0 = pubWord c mix k :=
    fun k hk => by simp [segCircuit, pubWords, List.getD_eq_getElem?_getD, hk]
  have plen : (segCircuit c mix).base.pubIoWords.length = if mix then 24 else 16 := by
    simp [segCircuit, pubWords]
  have start : pubBytes pubIo 0 = wordBytes w (stW 0) :=
    pubBytes_eq base 0 _ (by rw [plen]; split <;> omega)
      (fun i hi => by rw [pw _ (by split <;> omega)]; simp [pubWord, hi])
  cases mix with
  | false =>
    have fin : pubBytes pubIo 1 = wordBytes w (stW c) :=
      pubBytes_eq base 1 _ (by rw [plen]; simp)
        (fun i hi => by
          rw [pw _ (by simp; omega)]
          simp [pubWord, endW, show ¬ 8 + i < 8 by omega])
    simp only [Bool.false_eq_true, ↓reduceIte, seg]
    rw [fin, start, ch c (Nat.le_refl _)]
  | true =>
    have mid : pubBytes pubIo 1 = wordBytes w mixW :=
      pubBytes_eq base 1 _ (by rw [plen]; simp)
        (fun i hi => by
          rw [pw _ (by simp; omega)]
          simp [pubWord, show ¬ 8 + i < 8 by omega, show 8 + i < 16 by omega])
    have fin : pubBytes pubIo 2 = wordBytes w (outBase c + ·) :=
      pubBytes_eq base 2 _ (by rw [plen]; simp)
        (fun i hi => by
          rw [pw _ (by simp; omega)]
          simp [pubWord, endW, show ¬ 16 + i < 8 by omega, show ¬ 16 + i < 16 by omega])
    have p64 : ∀ j, j < 16 → u (w (p64W j)) = pad64 j := fun j hj =>
      pinRow_u (base.2.2.1 (pinRow (p64W j) (pad64 j))
        (List.mem_append_right ((List.range 8).map (fun i => pinRow (ivW i) (vget shaH0 i)) ++
            (List.range 8).map (fun j => pinRow (p32W j) (pad32 j)))
          (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)))
    have m1 := blk _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) 0 Nat.zero_lt_one
    have m2 := blk _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) 0
      Nat.zero_lt_one
    rw [Family.one_inWords, Family.one_outWords] at m1 m2
    simp only [↓reduceIte, seg]
    rw [fin, mid, start, mix_sound pins c p64 (shaSat_of_rel m1) (shaSat_of_rel m2),
      ch c (Nat.le_refl _)]

/-! ## Well-formed for every length -/

theorem pinRow_bounded {n i : Nat} {v : UInt32} (h : i < n) : (pinRow i v).Bounded n := by
  refine ⟨fun t ht => by simp [pinRow, SlabAndRow.eqLin, SlabLin.zero] at ht,
    fun t ht => by simp [pinRow, SlabAndRow.eqLin, SlabLin.zero] at ht, fun t ht => ?_⟩
  simp [pinRow, SlabAndRow.eqLin, SlabLin.xor, SlabLin.word, SlabLin.const, wd] at ht
  rw [ht]
  exact h

theorem inst_words {hv mw : Nat → Nat} {ob n : Nat} (hh : ∀ i, i < 8 → hv i < n)
    (hm : ∀ j, j < 16 → mw j < n) (ho : ob + 8 ≤ n) :
    ∀ i ∈ (inst hv mw ob).1 ++ (inst hv mw ob).2, i < n := by
  intro i hi
  simp only [inst, List.mem_append, List.mem_map, List.mem_range] at hi
  rcases hi with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
  · exact hh j hj
  · exact hm j hj
  · omega

/-- **The loader's checks hold for every segment.** -/
theorem segCircuit_wf (c : Nat) (mix : Bool) : (segCircuit c mix).WF := by
  have nw : (segCircuit c mix).base.numWords = outBase c + (if mix then 8 else 0) := rfl
  refine ⟨⟨?_, ?_, by simp [segCircuit], by simp [segCircuit], by
    simp [segCircuit, SlabCircuit.allShoutReads]⟩, ?_⟩
  · intro idx h
    simp only [segCircuit, pubWords, List.mem_map, List.mem_range] at h
    obtain ⟨k, hk, rfl⟩ := h
    rw [nw]
    cases mix <;> simp only [pubWord, endW, stW, mixW, outBase, stateBase, Bool.false_eq_true,
      ↓reduceIte] at hk ⊢ <;> repeat' split
    all_goals omega
  · intro r hr
    simp only [segCircuit, SlabCircuit.allAndRows, List.flatMap_nil, List.nil_append, constRows,
      List.mem_append, List.mem_map, List.mem_range] at hr
    rw [nw]
    have big : 32 ≤ outBase c := by simp only [outBase, stateBase]; omega
    rcases hr with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | h
    · exact pinRow_bounded (by simp only [ivW]; omega)
    · exact pinRow_bounded (by simp only [p32W]; omega)
    · cases mix
      · simp at h
      · simp only [↓reduceIte, List.mem_map, List.mem_range] at h
        obtain ⟨i, hi, rfl⟩ := h
        exact pinRow_bounded (by simp only [p64W]; omega)
  · intro b hb
    simp only [segCircuit, List.mem_singleton] at hb
    subst hb
    intro f hf
    simp only [nw]
    have ins : (arxCo 32 Dsig.Curves.Sha256Arx.prog).ins = 24 := rfl
    have outs : (arxCo 32 Dsig.Curves.Sha256Arx.prog).outs = 8 := rfl
    rcases List.mem_cons.1 hf with rfl | hf
    · refine ⟨by simp [chain, chainFamily, ins], by simp [chain, chainFamily, outs], ?_⟩
      intro r hr
      rw [chain_inWords, chain_outWords]
      have hr' : r < c := hr
      intro i hi
      simp only [inst, List.mem_append, List.mem_map, List.mem_range] at hi
      rcases hi with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
      · simp only [ivW]; split <;> simp only [outBase, stateBase] <;> omega
      · simp only [stW, p32W, outBase, stateBase]; split <;> split <;> omega
      · simp only [outBase, stateBase]; split <;> omega
    · cases mix
      · simp at hf
      · simp only [↓reduceIte, mixFamilies, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        all_goals refine ⟨by simp [Family.one, inst, ins], by simp [Family.one, inst, outs], ?_⟩
        all_goals intro r hr
        all_goals obtain rfl : r = 0 := by simp [Family.one] at hr; omega
        all_goals rw [Family.one_inWords, Family.one_outWords]
        · exact inst_words (fun i hi => by simp [ivW, outBase, stateBase] <;> omega)
            (fun j hj => by simp only [mixMsg, stW, mixW]; split <;> simp [outBase, stateBase] <;> omega)
            (by simp [outBase, stateBase] <;> omega)
        · exact inst_words (fun i hi => by simp [midW, outBase, stateBase] <;> omega)
            (fun j hj => by simp [p64W, outBase, stateBase] <;> omega)
            (by simp)

/-! ## Chunks, entries and the slot -/

/-- Segments one after another. -/
def runSegs : List (Nat × Option Bytes) → Bytes → Bytes
  | [], s => s
  | (c, m) :: rest, s => runSegs rest (seg c m s)

/-- An entry's hash steps cut into chunks of `cs` steps: every chunk but the last without a
mixin, the last with the entry's. -/
def chunked : List Nat → Option Bytes → List (Nat × Option Bytes)
  | [], _ => []
  | [c], m => [(c, m)]
  | c :: c' :: cs, m => (c, none) :: chunked (c' :: cs) m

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

/-- A satisfied segment circuit, by its length, kind and public words. -/
structure Receipt where
  c : Nat
  mix : Bool
  pubIo : List (BitVec 64)

def Receipt.Holds (x : Receipt) : Prop := ∃ w, (segCircuit x.c x.mix).Sat x.pubIo w
def Receipt.start (x : Receipt) : Bytes := pubBytes x.pubIo 0
def Receipt.stop (x : Receipt) : Bytes := pubBytes x.pubIo (if x.mix then 2 else 1)
def Receipt.seg (x : Receipt) : Nat × Option Bytes :=
  (x.c, if x.mix then some (pubBytes x.pubIo 1) else none)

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
    rw [Receipt.stop, segCircuit_sound x.c x.mix x.pubIo w hw, ← Receipt.start, st]
    rfl

/-- What a slot's receipts must be: per entry, a nonempty list joined from the previous entry's
hash to this entry's, whose counts sum to the entry's steps before its mixin, the last alone
carrying a mixin, the entry's. -/
def SlotReceipts : Bytes → List Entry → List (List Receipt) → Prop
  | _, [], [] => True
  | s, e :: es, xs :: xss =>
    xs ≠ [] ∧ xs.map Receipt.seg = chunked (xs.map (·.c)) e.mixin ∧
      (xs.map (·.c)).sum = plainCount e.numHashes e.transactions ∧ Joined s xs e.hash ∧
      SlotReceipts e.hash es xss
  | _, _, _ => False

/-- **The slot's entries verify.** Receipts for every entry, joined by public words from the
parent's last blockhash: `Poh.verify` holds of the entries. -/
theorem verify_of_receipts : ∀ {s : Bytes} {es : List Entry} {xss : List (List Receipt)},
    SlotReceipts s es xss → verify s es = true
  | _, [], [], _ => rfl
  | s, e :: es, xs :: xss, ⟨ne, segs, sum, joined, rest⟩ => by
    have h := receipts_run joined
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

end PanZk.Solana.PohSlab
