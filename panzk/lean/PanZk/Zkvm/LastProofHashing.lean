-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.LastProofSteps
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
  let ks := H.kinds
  let Q := kindAt ks base
  let s0 := base + H.lead
  (List.range H.calls.length).all (fun i =>
    let len := (H.calls.getD i (0, false)).1
    isCall Q (s0 + 27 * i) len (decide (i = 0)) && (Q (s0 + 27 * i)).fin && decide ((Q (s0 + 27 * i)).dom = Duplex.domain) &&
      decide (len ≤ 16) && decide (s0 + 27 * i + 25 < 2 ^ k)) &&
  (List.range H.sponges.length).all (fun t =>
    let p := H.sponges.getD t ([], 0)
    let s := base + H.spongeRows.1.getD t 0
    decide (0 < p.1.length) &&
      (List.range p.1.length).all (fun i => isCall Q (s + 27 * i) (p.1.getD i 0) (decide (i = 0))) &&
      (List.range (p.1.length - 1)).all (fun i => !(Q (s + 27 * i)).fin && decide (p.1.getD i 0 = 17)) &&
      (Q (s + 27 * (p.1.length - 1))).fin && decide (p.1.getD (p.1.length - 1) 0 ≤ 16) &&
      decide ((Q (s + 27 * (p.1.length - 1))).dom = UInt8.ofNat p.2) && decide (s + 27 * (p.1.length - 1) + 25 < 2 ^ k)) &&
  H.kinds.all fun h => h.ok && decide (h.kappa < 2 ^ 64)

/-- The rows that hash come after the programs', and the streams' words are the calls' words: stream 0 the transcript's blocks, stream 1
the first 17 words of the last state of each call that is drawn from, stream 3 each sponge's blocks and then the first 17 words of its last
state. -/
def placed (C : Circuit) : Bool :=
  let s0 := C.base + H.lead
  let lens := H.calls.map (·.1)
  decide (C.rows.size ≤ C.base) &&
  (List.range H.calls.length).all (fun i =>
    let a := before lens i
    let d := 17 * drawnBefore H.calls i
    (List.range (lens.getD i 0)).all (fun j => C.wordAddr 0 (a + j) == 32 * (if i = 0 then s0 else s0 + 27 * i - 1) + j) &&
    (!(H.calls.getD i (0, false)).2 || (List.range 17).all fun j => C.wordAddr 1 (d + j) == 32 * (s0 + 27 * i + 25) + j)) &&
  (List.range H.sponges.length).all fun t =>
    let p := H.sponges.getD t ([], 0)
    let s := C.base + H.spongeRows.1.getD t 0
    let a := spongeAt H.sponges t
    (List.range p.1.length).all (fun i =>
      let b := a + before p.1 i
      (List.range (p.1.getD i 0)).all fun j => C.wordAddr 3 (b + j) == 32 * (if i = 0 then s else s + 27 * i - 1) + j) &&
    (List.range 17).all fun j => C.wordAddr 3 (a + p.1.sum + j) == 32 * (s + 27 * (p.1.length - 1) + 25) + j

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
  exact hp.1.1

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
  obtain ⟨⟨_, hcalls⟩, _⟩ := hp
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
  obtain ⟨_, hpl⟩ := hp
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

/-- What a proof of the shape in `dir` hashes: `calls.txt` has a line `<words> <drawn from: 0 or 1>` for each call of its transcript, and
`trees.txt`, where there is one, a line `<domain byte> <words of each block>` for each sponge of its trees. -/
def hashing (dir : String) : IO Hashing := do
  let calls ← (← numbers s!"{dir}/calls.txt").mapM fun
    | [len, sq] => if len ≤ 16 ∧ sq ≤ 1 then pure (len, sq == 1) else throw (IO.userError "calls.txt: a call of more than 16 words")
    | _ => throw (IO.userError "calls.txt: expected <words> <drawn from>")
  let trees := s!"{dir}/trees.txt"
  let sponges ← if ← System.FilePath.pathExists trees then
      (← numbers trees).mapM fun
        | dom :: lens =>
          if dom < 256 ∧ !lens.isEmpty ∧ lens.dropLast.all (· == 17) ∧ lens.getLast?.all (· ≤ 16) then pure (lens, dom)
          else throw (IO.userError "trees.txt: a sponge's blocks are of 17 words but the last, of at most 16")
        | _ => throw (IO.userError "trees.txt: expected <domain> <words> ..")
    else pure []
  return { lead := if sponges.isEmpty then 0 else 64, calls, sponges }

open PanZk.Zkvm.SolanaSquared (Fold.shape) in
open PanZk.Zkvm.SolanaSquared.L1 (u8 u32 u64) in
/-- `ssq-lastproof-emit <dir>`: the rows of the verifier of a proof over `bin192` of the shape in `dir`, to `<dir>/lastproof.rows`: the
programs' rows; of each stream how many words are read and the address of each word; what the rows after the programs' hash, from
which row on; the statement's places; and the lanes' rows where the opening has them. -/
def emit (dir : String) : IO Unit := do
  let { verifier, places, words, .. } ← Fold.shape bin192 dir
  unless words ≤ 39 do throw (IO.userError s!"a statement of {words} words is more than the public rows hold")
  let progs := verifier.steps.map (·.prog)
  let H ← hashing dir
  let (C, count) := compile progs places.header words places.wiring H.layout H.rows
  unless C.check progs do throw (IO.userError "the rows do not say what the programs check")
  unless C.inOrder do throw (IO.userError "a row reads a later one")
  unless H.ok C.base C.k do throw (IO.userError "the rows' kinds are not the calls'")
  unless H.placed C do throw (IO.userError "a stream's word is not where its call has it")
  let mut b := ByteArray.emptyWithCapacity (25 * C.rows.size + 4 * (C.words.foldl (· + ·.size) 0) + 4096)
  b := "LPROWS03".toUTF8.toList.foldl (fun b c => b.push c) b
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
  IO.FS.writeBinFile s!"{dir}/lastproof.rows" b
  let kind := fun (p : Gate → Bool) => (C.rows.toList.filter p).length
  let product := fun (g : Gate) => g.a0 != 0 && g.a1 != 0
  let plain := fun (g : Gate) => !g.cp && !g.cm
  IO.println (s!"{C.rows.size} rows of programs, {H.rows} that hash from row {C.base} ({H.calls.length} calls, {H.sponges.length} sponges), " ++
    s!"{(C.words.foldl (fun m ws => ws.foldl max m) 0) / 32 + 1} rows in all, " ++
    s!"k = {C.k}, streams of {count.toList} words; " ++
    s!"{kind (·.cp)} copy, {kind (·.cm)} compare, {kind fun g => plain g && g.sv && product g} products with a value, " ++
    s!"{kind fun g => plain g && g.sv && !product g} sums with a value, {kind fun g => plain g && !g.sv && product g} products and " ++
    s!"{kind fun g => plain g && !g.sv && !product g && g != default} sums that are zero")

def main (args : List String) : IO Unit :=
  match args with
  | [dir] => emit dir
  | _ => throw (IO.userError "usage: ssq-lastproof-emit <dir>")

#assert_std_axioms isCall_sound Hashing.chain_of_ok Hashing.rows_ok transcript_of_hashed trees_of_hashed main

end PanZk.Zkvm.LastProofSteps
