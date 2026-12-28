-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.LastProofSteps
import PanZk.Zkvm.TransparentOpeningNative
import Dsig.LastProof.KeccakSponge

/-!
# The streams of a last proof's table are a transcript's and its trees'

`PanZk.Zkvm.LastProofSteps` lays the calls a proof's transcript and trees make in the rows after the programs' (`Hashing`), and names the
address of every word of every stream (`Circuit.words`). `Dsig.LastProof.KeccakSponge` says what a table is of whose rows satisfy the
equations of their kinds (`Hashed`). Here the two meet:

* `Hashing.Q`: the kind of every row, which the table's fixed cells hold.
* `Hashing.ok`, `Hashing.placed`: two checks an emitter runs: the kinds are those of the calls laid end to end, and the streams' words are
  the calls' words.
* `transcript_of_hashed`: where both hold of a hashed table, its streams are a transcript's (`Transcript`): stream 1 has, 17 words a call
  that is drawn from, the first lanes of the word duplex's state after that call, from the zero state on the blocks of stream 0.
* `trees_of_hashed`: and its trees' (`Trees`): of each sponge, the 17 words of stream 3 after its message are the first 136 bytes of
  `TurboSHAKE256` of the message's bytes with the sponge's domain byte.
* `Hashing.placed_alone`: a word of stream 5 is the word of stream 3 it is named for, at one address, or is at address 0.

`emit` writes the rows of a binary proof's whole verifier: the programs of its runs and its claim batch (`SolanaSquared.Fold.shape`) and the
program of its opening (`opening`, `TransparentOpeningWhole.openingWholeProg` at the native wire's places), with the transcript's calls and the
trees' sponges that the opening's shape has (`TransparentOpeningNative.sponges`).
-/

namespace PanZk.Zkvm.LastProofSteps

open PanZk.Zkvm.TransparentRun
open Dsig.BinField Dsig.LastProof Dsig.Emit
open Dsig.Emit.Duplex (wordsBytes)

set_option autoImplicit false

/-! ## What the streams are said to be -/

/-- Words `off .. off + n - 1` of stream `s`. -/
def streamList (S : Streams) (s off n : Nat) : List UInt64 := (List.range n).map fun j => ⟨S s (off + j)⟩

/-- The words before those of call `i`, for calls of the lengths `lens`. -/
def before (lens : List Nat) (i : Nat) : Nat := (lens.take i).sum

/-- The first `n` blocks that a transcript whose calls absorb `lens` words takes from stream 0. -/
def blocks (S : Streams) (lens : List Nat) (n : Nat) : List (List UInt64) :=
  (List.range n).map fun i => streamList S 0 (before lens i) (lens.getD i 0)

/-- Calls before call `n` that are drawn from. -/
def drawnBefore (calls : List (Nat × Bool)) (n : Nat) : Nat := ((calls.take n).filter (·.2)).length

/-- **The streams are a transcript's.** For every call that is drawn from, the 17 words stream 1 has for it are the first 17 lanes of the
state of the word duplex (`Dsig.Emit.Duplex`, `Keccak-p[1600, 12]`) after that call, from the zero state, on the blocks of stream 0. -/
def Transcript (S : Streams) (calls : List (Nat × Bool)) : Prop :=
  ∀ n, n < calls.length → (calls.getD n (0, false)).2 = true → ∀ j, j < 17 →
    S 1 (17 * drawnBefore calls n + j) = (getLaneKs (Duplex.chain (blocks S (calls.map (·.1)) (n + 1)) {}) j).toBitVec

/-- The word of stream 3 at which sponge `t` begins: each sponge has its message and then 17 words. -/
def spongeAt (sponges : List (List Nat × Nat)) (t : Nat) : Nat := ((sponges.take t).map fun p => p.1.sum + 17).sum

/-- **The streams are the trees'.** Of every sponge, the 17 words of stream 3 after its message are the first 136 bytes of `TurboSHAKE256` of
the message's bytes under the sponge's domain byte, word `i` being bytes `8 i .. 8 i + 7`, little-endian. -/
def Trees (S : Streams) (sponges : List (List Nat × Nat)) : Prop :=
  ∀ t, t < sponges.length → ∀ i, i < 17 →
    let p := sponges.getD t ([], 0)
    (⟨S 3 (spongeAt sponges t + p.1.sum + i)⟩ : UInt64) =
      Duplex.wordAt (turboShake256List (wordsBytes (streamList S 3 (spongeAt sponges t) p.1.sum)) (UInt8.ofNat p.2) 136) i

/-! ## The kinds of the rows -/

/-- A row that hashes nothing. -/
def plainRow : HashRow := ⟨.none, false, 0, 0⟩

/-- The rows of a call of `len` words: the row of its words unless it is the first of its chain, its first state, and the 25 rows of its
twelve rounds, each constant in the row that reads it. -/
def callKinds (fc : Bool) (len : Nat) (fin : Bool) (dom : Nat) : List HashRow :=
  (if fc then [] else [plainRow]) ++
    [⟨if fc then .first else .absorb, fin, len, dom⟩, ⟨.theta0, false, 0, 0⟩, ⟨.sigma0, false, 0, 0⟩] ++
    (List.range 11).flatMap (fun j => [⟨.theta, false, 0, (rc12.getD j 0).toNat⟩, ⟨.sigma, false, 0, 0⟩]) ++
    [⟨.out, false, 0, (rc12.getD 11 0).toNat⟩]

namespace Hashing

variable (H : Hashing)

/-- The kinds of the rows after the programs': the leading rows, the transcript's calls, the sponges'. A sponge's domain byte is in the
first state of its last block only. -/
def kinds : Array HashRow := Id.run do
  let mut out := Array.replicate H.lead plainRow
  for ((len, _), i) in H.calls.zipIdx do out := out ++ callKinds (i == 0) len true Duplex.domain.toNat
  for (lens, dom) in H.sponges do
    for (len, i) in lens.zipIdx do out := out ++ callKinds (i == 0) len (i + 1 == lens.length) (if i + 1 == lens.length then dom else 0)
  return out

end Hashing

/-- The kind of row `r`, the kinds of the rows from `base` on being `ks`. -/
def kindAt (ks : Array HashRow) (base r : Nat) : HashRow := if r < base then plainRow else ks.getD (r - base) plainRow

/-- **The kind of every row** of a table whose rows after the programs' start at `base`. -/
def Hashing.Q (H : Hashing) (base : Nat) : Nat → HashRow := kindAt H.kinds base

/-- `IsCall`, decided. -/
def isCall (Q : Nat → HashRow) (s len : Nat) (fc : Bool) : Bool :=
  decide ((Q s).kind = if fc then HashKind.first else HashKind.absorb) && decide ((Q s).len = len) &&
    decide ((Q (s + 1)).kind = HashKind.theta0) && decide ((Q (s + 2)).kind = HashKind.sigma0) &&
    (List.range 11).all (fun j => decide ((Q (s + 2 * j + 3)).kind = HashKind.theta) && decide ((Q (s + 2 * j + 4)).kind = HashKind.sigma)) &&
    decide ((Q (s + 25)).kind = HashKind.out) &&
    (List.range 12).all (fun j => decide ((Q (s + 2 * j + 3)).kappa = (rc12.getD j 0).toNat)) && (fc || decide (2 ≤ s))

theorem isCall_sound {Q : Nat → HashRow} {s len : Nat} {fc : Bool} (h : isCall Q s len fc = true) : IsCall Q s len fc := by
  simp only [isCall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, fun j hj => (h5 j hj).1, fun j hj => (h5 j hj).2, h6, h7, fun hf => by
    rcases h8 with h8 | h8
    · rw [hf] at h8; cases h8
    · exact h8⟩

namespace Hashing

variable (H : Hashing)

/-- The transcript's calls and the sponges' are the rows' kinds, in a table of `2^k` rows whose rows after the programs' start at `base`. -/
def ok (base k : Nat) : Bool :=
  -- The start offsets are common to every sponge. Build the list once.
  let offsets := H.spongeRows.1
  let ks := H.kinds
  let Q := kindAt ks base
  let s0 := base + H.lead
  (List.range H.calls.length).all (fun i =>
    let len := (H.calls.getD i (0, false)).1
    isCall Q (s0 + 27 * i) len (decide (i = 0)) && (Q (s0 + 27 * i)).fin && decide ((Q (s0 + 27 * i)).dom = Duplex.domain) &&
      decide (len ≤ 16) && decide (s0 + 27 * i + 25 < 2 ^ k)) &&
  (List.range H.sponges.length).all (fun t =>
    let p := H.sponges.getD t ([], 0)
    let s := base + offsets.getD t 0
    decide (0 < p.1.length) &&
      (List.range p.1.length).all (fun i => isCall Q (s + 27 * i) (p.1.getD i 0) (decide (i = 0))) &&
      (List.range (p.1.length - 1)).all (fun i => !(Q (s + 27 * i)).fin && decide (p.1.getD i 0 = 17)) &&
      (Q (s + 27 * (p.1.length - 1))).fin && decide (p.1.getD (p.1.length - 1) 0 ≤ 16) &&
      decide ((Q (s + 27 * (p.1.length - 1))).dom = UInt8.ofNat p.2) && decide (s + 27 * (p.1.length - 1) + 25 < 2 ^ k)) &&
  ks.all fun h => h.ok && decide (h.kappa < 2 ^ 64)

/-- The rows that hash come after the programs', and the streams' words are the calls' words: stream 0 the transcript's blocks, stream 1
the first 17 words of the last state of each call that is drawn from, stream 3 each sponge's blocks and then the first 17 words of its last
state; stream 5 the words of stream 3 that its list names, and zero words. -/
def placed (C : Circuit) : Bool :=
  let offsets := H.spongeRows.1
  let s0 := C.base + H.lead
  let lens := H.calls.map (·.1)
  decide (C.rows.size ≤ C.base) &&
  (List.range H.calls.length).all (fun i =>
    let a := before lens i
    let d := 17 * drawnBefore H.calls i
    (List.range (lens.getD i 0)).all (fun j => C.wordAddr 0 (a + j) == 32 * (if i = 0 then s0 else s0 + 27 * i - 1) + j) &&
    (!(H.calls.getD i (0, false)).2 || (List.range 17).all fun j => C.wordAddr 1 (d + j) == 32 * (s0 + 27 * i + 25) + j)) &&
  (List.range H.sponges.length).all (fun t =>
    let p := H.sponges.getD t ([], 0)
    let s := C.base + offsets.getD t 0
    let a := spongeAt H.sponges t
    (List.range p.1.length).all (fun i =>
      let b := a + before p.1 i
      (List.range (p.1.getD i 0)).all fun j => C.wordAddr 3 (b + j) == 32 * (if i = 0 then s else s + 27 * i - 1) + j) &&
    (List.range 17).all fun j => C.wordAddr 3 (a + p.1.sum + j) == 32 * (s + 27 * (p.1.length - 1) + 25) + j) &&
  (List.range H.aliases.length).all fun i =>
    C.wordAddr 5 i == match H.aliases.getD i none with
      | some a => C.wordAddr 3 a
      | none => 0

end Hashing

/-! ## What a hashed table's streams are -/

section Hashed

variable {E : Type} [Dsig.Piop.LawfulIntegralDomain E] [DecidableEq E]

/-- A word of a stream of a table is the table's word at its address. -/
theorem stream_wordU (C : Circuit) (T : Nat → E) (s off : Nat) :
    (⟨C.streams (memWord T) s off⟩ : UInt64) = wordU T (C.wordAddr s off) := rfl

/-- A list by index over lengths laid end to end, block by block. -/
theorem range_blocks {α : Type} : ∀ (f : Nat → α) (lens : List Nat),
    (List.range lens.sum).map f =
      ((List.range lens.length).map fun i => (List.range (lens.getD i 0)).map fun j => f (before lens i + j)).flatten
  | _, [] => rfl
  | f, l :: ls => by
    have ih := range_blocks (fun j => f (l + j)) ls
    rw [List.sum_cons, List.range_add, List.map_append, List.map_map, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map, List.flatten_cons]
    show List.map f (List.range l) ++ List.map (fun j => f (l + j)) (List.range ls.sum) = _
    rw [ih]
    congr 1
    · apply List.map_congr_left
      intro j _
      show f j = f (before (l :: ls) 0 + j)
      rw [show before (l :: ls) 0 = 0 from rfl, Nat.zero_add]
    · congr 1
      apply List.map_congr_left
      intro i _
      show (List.range (ls.getD i 0)).map (fun j => f (l + (before ls i + j))) =
        (List.range ((l :: ls).getD (i + 1) 0)).map fun j => f (before (l :: ls) (i + 1) + j)
      rw [show (l :: ls).getD (i + 1) 0 = ls.getD i 0 from rfl, show before (l :: ls) (i + 1) = l + before ls i from by
        unfold before; rw [List.take_succ_cons, List.sum_cons]]
      apply List.map_congr_left
      intro j _
      rw [Nat.add_assoc]

/-- Words of a stream that are next to one another in a row are a call's words. -/
theorem streamList_call (C : Circuit) (T : Nat → E) (s off n m : Nat) (h : ∀ j, j < n → C.wordAddr s (off + j) = 32 * m + j) :
    streamList (C.streams (memWord T)) s off n = callWords T m n := by
  unfold streamList callWords
  apply List.map_congr_left
  intro j hj
  rw [stream_wordU, h j (List.mem_range.mp hj)]

/-- Words of a stream that are blocks of calls, each block next to one another in a row, are the calls' words end to end. -/
theorem streamList_blocks (C : Circuit) (T : Nat → E) (s a : Nat) (lens : List Nat) (rows : Nat → Nat)
    (h : ∀ b, b < lens.length → ∀ j, j < lens.getD b 0 → C.wordAddr s (a + before lens b + j) = 32 * rows b + j) :
    streamList (C.streams (memWord T)) s a lens.sum =
      ((List.range lens.length).map fun b => callWords T (rows b) (lens.getD b 0)).flatten := by
  generalize hS : C.streams (memWord T) = S
  have hcall : ∀ b, b < lens.length → streamList S s (a + before lens b) (lens.getD b 0) = callWords T (rows b) (lens.getD b 0) :=
    fun b hb => by rw [← hS]; exact streamList_call C T s _ _ _ (h b hb)
  have e := range_blocks (fun j => UInt64.ofBitVec (S s (a + j))) lens
  refine Eq.trans e (congrArg List.flatten (List.map_congr_left fun b hb => ?_))
  refine Eq.trans ?_ (hcall b (List.mem_range.mp hb))
  exact List.map_congr_left fun j _ => by rw [Nat.add_assoc]

variable {k : Nat} {T : Nat → E}

/-- The kinds are a transcript's chain. -/
theorem Hashing.chain_of_ok (H : Hashing) (base : Nat) (h : H.ok base k = true) :
    IsChain (H.Q base) (base + H.lead) (H.calls.map (·.1)) ∧
      ∀ i, i < H.calls.length → base + H.lead + 27 * i + 25 < 2 ^ k := by
  simp only [Hashing.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨hc, _⟩, _⟩ := h
  refine ⟨fun i hi => ?_, fun i hi => (hc i hi).2⟩
  rw [List.length_map] at hi
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩ := hc i hi
  have hl : (H.calls.map (·.1)).getD i 0 = (H.calls.getD i (0, false)).1 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl
  rw [hl]
  exact ⟨isCall_sound h1, h2, h3, h4⟩

/-- The programs' rows are before the rows that hash. -/
theorem Hashing.placed_base (H : Hashing) (C : Circuit) (hp : H.placed C = true) : C.rows.size ≤ C.base := by
  simp only [Hashing.placed, Bool.and_eq_true, decide_eq_true_eq] at hp
  exact hp.1.1.1

/-- A word of stream 5 is at the address of the word of stream 3 it is named for, or at address 0. -/
theorem Hashing.placed_alone (H : Hashing) (C : Circuit) (hp : H.placed C = true) (i : Nat) (hi : i < H.aliases.length) :
    C.wordAddr 5 i = match H.aliases.getD i none with
      | some a => C.wordAddr 3 a
      | none => 0 := by
  simp only [Hashing.placed, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hp
  exact hp.2 i hi

/-- Every row's kind takes at most 17 words, and at most 16 in a last block; and its constant is a word. -/
theorem Hashing.rows_ok (H : Hashing) (base : Nat) (h : H.ok base k = true) :
    ∀ r, (H.Q base r).ok = true ∧ (H.Q base r).kappa < 2 ^ 64 := by
  simp only [Hashing.ok, Bool.and_eq_true] at h
  intro r
  show (kindAt H.kinds base r).ok = true ∧ (kindAt H.kinds base r).kappa < 2 ^ 64
  unfold kindAt
  split
  · exact ⟨rfl, by decide⟩
  · by_cases hr : r - base < H.kinds.size
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr]
      have h2 := Array.all_eq_true.mp h.2 (r - base) hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact h2
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
      exact ⟨rfl, by decide⟩

/-- **The streams of a hashed table are a transcript's.** -/
theorem transcript_of_hashed (H : Hashing) (C : Circuit) (hH : Hashed k (H.Q C.base) T) (hok : H.ok C.base k = true)
    (hp : H.placed C = true) : Transcript (C.streams (memWord T)) H.calls := by
  obtain ⟨hchain, hfit⟩ := H.chain_of_ok C.base hok
  simp only [Hashing.placed, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hp
  obtain ⟨⟨⟨_, hcalls⟩, _⟩, _⟩ := hp
  intro n hn hsq j hj
  have hlen : n < (H.calls.map (·.1)).length := by rw [List.length_map]; exact hn
  have hst := chain_of_hashed hH (C.base + H.lead) (H.calls.map (·.1)) hchain n hlen (hfit n hn)
  have hblocks : chainWords T (C.base + H.lead) (H.calls.map (·.1)) (n + 1) =
      blocks (C.streams (memWord T)) (H.calls.map (·.1)) (n + 1) := by
    unfold chainWords blocks
    apply List.map_congr_left
    intro i hi
    have hi' : i < H.calls.length := by have := List.mem_range.mp hi; omega
    exact (streamList_call C T 0 _ _ _ fun j hj => (hcalls i hi').1 j hj).symm
  have hdraw : C.wordAddr 1 (17 * drawnBefore H.calls n + j) = 32 * (C.base + H.lead + 27 * n + 25) + j := by
    rcases (hcalls n hn).2 with h | h
    · rw [hsq] at h; cases h
    · exact h j hj
  show C.streams (memWord T) 1 (17 * drawnBefore H.calls n + j) = _
  rw [← hblocks, ← hst]
  have e : (⟨C.streams (memWord T) 1 (17 * drawnBefore H.calls n + j)⟩ : UInt64) =
      getLaneKs (rowState T (C.base + H.lead + 27 * n + 25)) j := by
    rw [stream_wordU, hdraw]
    exact (getLaneKs_stateOfLanes (fun l => wordU T (32 * (C.base + H.lead + 27 * n + 25) + l)) j (by omega)).symm
  exact congrArg UInt64.toBitVec e

/-- **The streams of a hashed table are its trees'.** -/
theorem trees_of_hashed (H : Hashing) (C : Circuit) (hH : Hashed k (H.Q C.base) T) (hok : H.ok C.base k = true)
    (hp : H.placed C = true) : Trees (C.streams (memWord T)) H.sponges := by
  simp only [Hashing.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, Bool.not_eq_true'] at hok
  obtain ⟨⟨_, hsp⟩, _⟩ := hok
  simp only [Hashing.placed, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq] at hp
  obtain ⟨⟨_, hpl⟩, _⟩ := hp
  intro t ht i hi
  obtain ⟨⟨⟨⟨⟨⟨hpos, hcall⟩, hfull⟩, hfin⟩, hlast⟩, hdom⟩, hfit⟩ := hsp t ht
  obtain ⟨hmsg, hout⟩ := hpl t ht
  generalize hpe : H.sponges.getD t ([], 0) = p at hpos hcall hfull hfin hlast hdom hfit hmsg hout ⊢
  generalize hse : C.base + H.spongeRows.1.getD t 0 = s at hcall hfull hfin hlast hdom hfit hmsg hout
  have hS : IsSponge (H.Q C.base) s p.1 (UInt8.ofNat p.2) :=
    ⟨hpos, fun i hi => isCall_sound (hcall i hi), fun i hi => ⟨(hfull i (by omega)).1, (hfull i (by omega)).2⟩, hfin, hlast, hdom⟩
  have h1 := sponge_of_hashed hH s p.1 (UInt8.ofNat p.2) hS hfit 17 i (Nat.le_refl _) hi
  have hwords : streamList (C.streams (memWord T)) 3 (spongeAt H.sponges t) p.1.sum = spongeWords T s p.1 :=
    streamList_blocks C T 3 (spongeAt H.sponges t) p.1 (fun b => if b = 0 then s else s + 27 * b - 1) hmsg
  show (⟨C.streams (memWord T) 3 (spongeAt H.sponges t + p.1.sum + i)⟩ : UInt64) = _
  rw [stream_wordU, hout i hi, h1, hwords]
  rfl

end Hashed

/-! ## The file -/

/-- The lines of a file as numbers, comments and empty lines left out. -/
def numbers (path : String) : IO (List (List Nat)) := do
  (PanZk.Zkvm.TransparentEmit.rows (← IO.FS.readFile path)).mapM fun l => l.mapM fun w =>
    match w.toNat? with
    | some n => pure n
    | none => throw (IO.userError s!"{path}: {w} is no number")

open PanZk.Zkvm.TransparentOpeningPlan (Shape) in
/-- The opening's parameters, from `shape.txt`: the lines `opening_folds <rounds of each stage>`, `opening_final_vars`,
`opening_log_inv_rate`, `opening_queries`, `opening_grinding_bits`, `opening_canopy_depth` and `opening_digest_words`, a number each. A
digest of the native wire at `bin192` is four words, which the steps read as two values, of words 0 to 2 and of words 1 to 3. -/
def openingShape (dir : String) : IO Shape := do
  let shape := PanZk.Zkvm.TransparentEmit.rows (← IO.FS.readFile s!"{dir}/shape.txt")
  let line := fun (key : String) => match PanZk.Zkvm.TransparentEmit.shapeLine shape [key] with
    | some ns => pure ns
    | none => throw (IO.userError s!"shape.txt: no {key} line of numbers")
  let one := fun (key : String) => do
    match ← line key with
    | [n] => pure n
    | _ => throw (IO.userError s!"shape.txt: {key} takes one number")
  let folds ← line "opening_folds"
  let sh : Shape := ⟨folds, ← one "opening_final_vars", ← one "opening_log_inv_rate", ← one "opening_queries",
    ← one "opening_grinding_bits", ← one "opening_canopy_depth", 2⟩
  unless (← one "opening_digest_words") == bin192.words + 1 do
    throw (IO.userError "shape.txt: a digest of the native wire over bin192 is 4 words")
  unless !folds.isEmpty ∧ folds.all (0 < ·) ∧ (List.range folds.length).all (fun s => sh.canopy ≤ sh.height s) ∧ 0 < sh.queries ∧
      sh.placeBits < 64 do
    throw (IO.userError "shape.txt: an opening has a stage, a query, trees no lower than their canopy, and places of fewer than 64 bits")
  return sh

/-- What a proof of the shape in `dir` hashes: `calls.txt` has a line `<words> <drawn from: 0 or 1>` for each call of its transcript, the
opening's too, and its trees are those of an opening of the shape `sh` with the native wire. -/
def hashing (dir : String) (sh : PanZk.Zkvm.TransparentOpeningPlan.Shape) : IO Hashing := do
  let calls ← (← numbers s!"{dir}/calls.txt").mapM fun
    | [len, sq] => if len ≤ 16 ∧ sq ≤ 1 then pure (len, sq == 1) else throw (IO.userError "calls.txt: a call of more than 16 words")
    | _ => throw (IO.userError "calls.txt: expected <words> <drawn from>")
  return { lead := 64, calls, sponges := PanZk.Zkvm.TransparentOpeningNative.sponges bin192 sh,
           aliases := PanZk.Zkvm.TransparentOpeningNative.aliases bin192 sh }

/-- The word of the exports stream at which given value `j` starts, the first at `g`: eight values in 25 words, so that from a multiple of
25 each value's three words are in one row of the rows `compile` gives the stream. -/
def givenAt (g j : Nat) : Nat := g + 25 * (j / 8) + 3 * (j % 8)

open PanZk.Zkvm.TransparentOpeningPlan (Shape) in
open PanZk.Zkvm.TransparentOpeningRounds (Form stagesWords) in
/-- **Where the words of the opening of a proof are**, of an opening of the shape `sh` that starts at the absorbed word `a` with `b` blocks
drawn: the coins of fold `t` are the first values of drawn block `b + 1 + t`, the grinding word the first of the block after the last
rounds'; a tree's root is the commitment root at absorbed word `rootPos` or the root absorbed after the stage before; the given values are
from word `g` of the exports stream on; and the stream of single words is stream 5. -/
def openingPlaces (sh : Shape) (rootPos rootLen a b g : Nat) : PanZk.Zkvm.TransparentOpeningNative.Places where
  drawn := 17 * (b + 1 + sh.folds.sum + sh.final)
  coin t := 17 * (b + 1 + t)
  given := givenAt g
  root s := if s = 0 then rootPos else a + 64 * bin192.words + stagesWords bin192.words rootLen (sh.folds.take s)
  alias := 5

open PanZk.Zkvm.TransparentOpeningPlan (Shape) in
open PanZk.Zkvm.TransparentOpeningRounds (Form) in
/-- The data of the opening at those places: the weight's constants are `dualZ192`, and the column words are stream 4. -/
def openingRest (sh : Shape) (rootPos rootLen a b g : Nat) : PanZk.Zkvm.TransparentOpeningWhole.Rest bin192 :=
  PanZk.Zkvm.TransparentOpeningNative.rest sh (openingPlaces sh rootPos rootLen a b g) PanZk.Zkvm.TransparentOpeningWeight.dualZ192 4 0

open PanZk.Zkvm.TransparentOpeningPlan (Shape) in
open PanZk.Zkvm.TransparentOpeningRounds (Form) in
/-- **The opening's program**: `openingWholeProg` from the duplex position `cur`, for the claim of `n` coordinates at word `claimOff` of the
exports stream. -/
def opening (sh : Shape) (rootPos rootLen g : Nat) (cur : PanZk.Zkvm.TransparentVm.Cursor) (epos claimOff n : Nat) :
    PanZk.Zkvm.TransparentVm.St bin192 :=
  ((PanZk.Zkvm.TransparentOpeningWhole.openingWholeProg ⟨sh.folds, rootLen, sh.final⟩
    (openingRest sh rootPos rootLen cur.apos cur.sblocks g) cur.sblocks n claimOff).run { cur, epos }).2

open PanZk.Zkvm.SolanaSquared (Fold.shape) in
open PanZk.Zkvm.SolanaSquared.L1 (u8 u32 u64) in
/-- `ssq-lastproof-emit <dir> [custody]`: the rows of the verifier of a proof over `bin192` of the shape in `dir`, to `<dir>/lastproof.rows`: the
programs' rows; of each stream how many words are read and the address of each word; what the rows after the programs' hash, from
which row on; the statement's places; the lanes' rows; and of each word of stream 5 the word of stream 3 it is, or `2^32 - 1` for the zero
word. `said` says which of the statement's words are the table's public ones, and what holds the others. -/
def emit (dir : String) (said : Option Shown := none) (compact : Bool := false) : IO Unit := do
  let { verifier, places, words, .. } ← Fold.shape bin192 dir
  let shown := said.getD (.all words)
  unless shown.order.length ≤ 39 do throw (IO.userError s!"{shown.order.length} words are more than the public rows hold")
  unless shown.covers words do
    throw (IO.userError s!"the statement has {words} words, and those that are to be shown, fixed or left to the proof are {shown.names}")
  let runs := verifier.steps.map (·.prog)
  let sh ← openingShape dir
  let start := verifier.openStart
  -- The given values come after every word of the exports stream that a run reads.
  let g := ((streamWords runs []).getD 2 0 + 24) / 25 * 25
  let op := opening sh verifier.rootPos verifier.rootLen g start.cur start.epos verifier.claimOff verifier.claimVars
  unless 6 ≤ verifier.claimVars do throw (IO.userError "the claim's point has fewer than six coordinates")
  unless op.cur.apos == verifier.close.cur.apos && op.cur.sblocks == verifier.close.cur.sblocks do
    throw (IO.userError s!"the opening ends at {repr op.cur}, the transcript at {repr verifier.close.cur}")
  unless op.calls == verifier.allCalls.drop start.ncalls do
    throw (IO.userError s!"the opening's {op.calls.length} duplex calls are not the native verifier's calls from {start.ncalls} on: {op.calls}")
  unless op.epos == start.epos do throw (IO.userError "the opening takes words of the exports stream in order")
  unless 17 * op.cur.sblocks == 17 * (start.cur.sblocks + 1 + sh.folds.sum + sh.final) + 17 * ((sh.queries + 17) / 17) do
    throw (IO.userError "the grinding word is not the first drawn after the rounds")
  let progs := runs ++ [op.prog] ++ (if shown.fixed.isEmpty then [] else [shown.prog places.header])
  let H ← hashing dir sh
  let (C, count) := compile progs places.header words shown.order places.wiring H.layout H.rows (some start.cur.apos) compact
  unless C.header == places.header && C.stmt == shown.order.map (places.header + ·) do
    throw (IO.userError "the public words are not those that are to be shown")
  unless C.check progs do throw (IO.userError "the rows do not say what the programs check")
  unless C.lanes.map (·.1) == some start.cur.apos do throw (IO.userError "the lanes' rows are not of the opening's lanes")
  unless C.inOrder do throw (IO.userError "a row reads a later one")
  unless H.ok C.base C.k do throw (IO.userError "the rows' kinds are not the calls'")
  unless H.placed C do throw (IO.userError "a stream's word is not where its call has it")
  let mut b := ByteArray.emptyWithCapacity (25 * C.rows.size + 4 * (C.words.foldl (· + ·.size) 0) + 4096)
  b := "LPROWS04".toUTF8.toList.foldl (fun b c => b.push c) b
  b := u32 (u32 (u32 b C.k) C.nch) C.rows.size
  for g in C.rows do
    b := u32 (u32 (u32 (u32 (u64 b g.kappa) g.a0) g.a1) g.a2) g.a3
    b := u8 b ((if g.sv then 1 else 0) + (if g.cp then 2 else 0) + (if g.cm then 4 else 0))
  b := u32 b C.words.size
  for (ws, c) in C.words.toList.zip count.toList do
    b := ws.foldl u32 (u32 (u32 b c) ws.size)
  b := u32 (u32 (u32 b C.base) H.rows) H.lead
  b := H.calls.foldl (fun b (len, sq) => u8 (u8 b len) (if sq then 1 else 0)) (u32 b H.calls.length)
  b := H.sponges.foldl (fun b (lens, dom) => lens.foldl u8 (u32 (u8 b dom) lens.length)) (u32 b H.sponges.length)
  b := C.stmt.foldl u32 (u32 b C.stmt.length)
  b := match C.lanes with
    | some (off, R) => u32 (u32 (u32 b 1) off) R
    | none => u32 b 0
  b := H.aliases.foldl (fun b a => u32 b (a.getD (2 ^ 32 - 1))) (u32 b H.aliases.length)
  IO.FS.writeBinFile s!"{dir}/lastproof.rows" b
  let kind := fun (p : Gate → Bool) => (C.rows.toList.filter p).length
  let product := fun (g : Gate) => g.a0 != 0 && g.a1 != 0
  let plain := fun (g : Gate) => !g.cp && !g.cm
  IO.println (s!"{C.rows.size} rows of programs, {H.rows} that hash from row {C.base} ({H.calls.length} calls, {H.sponges.length} sponges), " ++
    s!"{(C.words.foldl (fun m ws => ws.foldl max m) 0) / 32 + 1} rows in all, " ++
    s!"k = {C.k}, streams of {count.toList} words; " ++
    s!"{kind (·.cp)} copy, {kind (·.cm)} compare, {kind fun g => plain g && g.sv && product g} products with a value, " ++
    s!"{kind fun g => plain g && g.sv && !product g} sums with a value, {kind fun g => plain g && !g.sv && product g} products and " ++
    s!"{kind fun g => plain g && !g.sv && !product g && g != default} sums that are zero; " ++
    s!"the opening is {op.prog.length} steps, its given values {PanZk.Zkvm.TransparentOpeningNative.givenCount bin192 sh} from exports word {g}")

def main (args : List String) : IO Unit :=
  match args with
  | [dir] => emit dir
  | [dir, "custody"] => emit dir (some .custody) (compact := true)
  | [dir, "custody-span"] => emit dir (some .custodySpan)
  | _ => throw (IO.userError "usage: ssq-lastproof-emit <dir> [custody|custody-span]")

#assert_std_axioms isCall_sound Hashing.chain_of_ok Hashing.rows_ok Hashing.placed_alone transcript_of_hashed trees_of_hashed main

end PanZk.Zkvm.LastProofSteps
