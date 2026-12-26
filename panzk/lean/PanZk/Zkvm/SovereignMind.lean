-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.RvsdgSlab
import PanZk.Zkvm.SovereignAgent

/-!
# Brains: minds that a keeper runs and proves

The words of a prompt (`inWords`) and of a thought (`readThought`) have places that do not depend on what they say, so a brain is a circuit whose public words are the ones and then the others.
`circuit_thinks`: a circuit that `Dsig.Compiler.RvsdgSlab.ofRegion` makes of any structured region is a brain with one thought on a prompt, namely what the region evaluates to. That is `Host.Thinks`, which is what
`episode_output_unique` asks of a brain.

`net` is a brain: a network with one hidden layer that reads the text of a letter. A letter for it is a `1`, the lamports that it asks for, and up to 112 bytes of text. Each pair of neighbouring bytes, five bits of
each, is looked up in a table of four signed bytes; the four sums go through a rectifier each, and two of them count for the letter and two against. The episode's seed gives each letter a noise, so the network's
answer is a sample. To a letter that it likes it pays what the letter asks, however much that is: it does not know the agent's terms, and nothing in it has to be trusted to keep them (`reserve_never_touched`).
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign

open Dsig.Compiler Dsig.Compiler.WRegion Dsig.Compiler.WordRvsdg Dsig.Compiler.SlabCircuit

set_option autoImplicit false

/-! ## Words -/

namespace Brain

/-- Letters of a cut, words of a letter, words of the memory, and acts of a thought, at most. -/
def letters : Nat := 8
def words : Nat := 16
def memory : Nat := 8
def acts : Nat := 8

/-- The words of a key, the low ones first. -/
def ofKey (k : BitVec 400) : List Word64 := (List.range 7).map fun i => BitVec.ofNat 64 (k.toNat / 2 ^ (64 * i))
def toKey (ws : List Word64) : BitVec 400 := .ofNat 400 (ws.foldr (fun w n => w.toNat + 2 ^ 64 * n) 0)
def padded (n : Nat) (l : List Nat) : List Word64 := (List.range n).map fun i => BitVec.ofNat 64 (l.getD i 0)

def ofLetter (l : Letter) : List Word64 := ofKey l.sender ++ [BitVec.ofNat 64 l.fee, BitVec.ofNat 64 l.words.length] ++ padded words l.words

/-- The letters in their places, and no letter in the others. -/
def ofLetters : Nat → List Letter → List Word64
  | 0, _ => []
  | n + 1, [] => ofLetter ⟨0, [], 0⟩ ++ ofLetters n []
  | n + 1, l :: ls => ofLetter l ++ ofLetters n ls

end Brain

open Brain in
/-- What a brain is given, where the prompt fits: the seed, the numbers of the episode, the memory, and the letters. -/
def inWords {M : Type} (p : Prompt M) (seed : Digest) : Option (List Word64) :=
  if p.memory.length ≤ memory ∧ p.cut.letters.length ≤ letters ∧ ∀ l ∈ p.cut.letters, l.words.length ≤ words then
    some (ofKey seed ++ [p.episode, p.cut.slot, p.spent, p.cut.budget, p.cut.places, p.cut.reward, p.cut.woke.toNat, p.memory.length].map (BitVec.ofNat 64) ++
      padded memory p.memory ++ [BitVec.ofNat 64 p.cut.letters.length] ++ ofLetters letters p.cut.letters)
  else none

/-- How many words that are. -/
def inCount : Nat := 24 + 8 * 25

/-- Collect 9 payload words (`1..9`) per consecutive continuation slot (`tag == 8`) starting at `slotIdx`. -/
def collectContWords (actWords : List Word64) : Nat → Nat → List Word64
  | _, 0 => []
  | slotIdx, fuel + 1 =>
    let slot := (actWords.drop (10 * slotIdx)).take 10
    if slot.getD 0 0#64 == 8#64 then
      ((slot.drop 1).take 9) ++ collectContWords actWords (slotIdx + 1) fuel
    else []

/-- Decode act slot `i` from the 80 act words (`8` slots of `10` words). Continuation slots (`tag == 8`)
extend `Act.write` to multi-word payloads, `Act.soon` to full 24-word `SoonPortHeader`s, and `Act.payVec`
to multi-asset `DeltaVec` legs while keeping `GIVES = 89` words fixed. -/
def readActAt (actWords : List Word64) (i : Nat) : Option Act :=
  let slot := (actWords.drop (10 * i)).take 10
  let at_ := fun j => slot.getD j 0#64
  let key := Brain.toKey ((slot.drop 1).take 7)
  let cont := collectContWords actWords (i + 1) (Brain.acts - (i + 1))
  match (at_ 0).toNat with
  | 1 => some (.pay key (at_ 8).toNat)
  | 2 => some (.send key (at_ 8).toNat)
  | 3 =>
    let nextTag := (actWords.drop (10 * (i + 1))).getD 0 0#64
    if i + 1 < Brain.acts && nextTag == 8#64 then
      let n := min (Brain.words * 4) (at_ 9).toNat
      some (.write key ((cont.take n).map (·.toNat)) (at_ 8).toNat)
    else
      some (.write key [(at_ 9).toNat] (at_ 8).toNat)
  | 4 => some (.wake (at_ 9).toNat)
  | 5 => some (.become key)
  | 6 =>
    let s1 := (actWords.drop (10 * (i + 1))).take 10
    let s2 := (actWords.drop (10 * (i + 2))).take 10
    if i + 2 < Brain.acts && s1.getD 0 0#64 == 8#64 && s2.getD 0 0#64 == 8#64 then
      let mode? : Option PanZk.Bushel.Soonvar.PipelineMode :=
        match (at_ 9).toNat with
        | 0 => some .arg
        | 1 => some .calleeTarget
        | _ => none
      mode?.map fun mode => .soon
        { soonId := at_ 8
        , mode := mode
        , constraintBookVk := key
        , openEra := s1.getD 1 0#64
        , expiryEra := s1.getD 2 0#64
        , fullMembraneRoot := (s1.getD 3 0#64, s1.getD 4 0#64, s1.getD 5 0#64, s1.getD 6 0#64)
        , stapledValueDigest := (s1.getD 7 0#64, s1.getD 8 0#64, s1.getD 9 0#64, s2.getD 1 0#64)
        , latticeBoundDigest := (s2.getD 2 0#64, s2.getD 3 0#64, s2.getD 4 0#64, s2.getD 5 0#64) }
    else none
  | 7 => some (.ask key (at_ 8).toNat)
  | 9 =>
    let count := min 4 (at_ 8).toNat
    if 0 < count && 2 * count ≤ cont.length then
      let pairs := (List.range count).map fun k => (cont.getD (2 * k) 0#64, (cont.getD (2 * k + 1) 0#64).toNat)
      some (.payVec key pairs)
    else none
  | _ => none

/-- Single-slot wrapper used when inspecting a standalone 10-word act slice. -/
def readAct (ws : List Word64) : Option Act :=
  readActAt ws 0

/-- What a brain gives: how many words of memory, eight places for them, and eight acts of ten words. -/
def readThought (ws : List Word64) : Thought where
  memory := (((ws.drop 1).take Brain.memory).map (·.toNat)).take (ws.getD 0 0#64).toNat
  acts := (List.range Brain.acts).filterMap fun i => readActAt (ws.drop 9) i

set_option exponentiation.threshold 512 in
theorem Brain.ofLetters_length : ∀ (n : Nat) (ls : List Letter), (Brain.ofLetters n ls).length = n * 25
  | 0, _ => by simp [Brain.ofLetters]
  | n + 1, [] => by simp [Brain.ofLetters, Brain.ofLetter, Brain.ofKey, Brain.padded, Brain.words, Brain.ofLetters_length n []]; omega
  | n + 1, l :: ls => by simp [Brain.ofLetters, Brain.ofLetter, Brain.ofKey, Brain.padded, Brain.words, Brain.ofLetters_length n ls]; omega

theorem inWords_length {M : Type} {p : Prompt M} {seed : Digest} {i : List Word64} (h : inWords p seed = some i) : i.length = inCount := by
  unfold inWords at h
  split at h
  · obtain rfl := Option.some.inj h
    simp [Brain.ofKey, Brain.padded, Brain.memory, Brain.letters, Brain.ofLetters_length, inCount]
  · cases h

/-! ## A compiled region is a brain -/

/-- What the brain of the region `r` over the tables `T` gives. -/
def regionThinks {M : Type} (T : List (List Word64)) (r : RvsdgRegion Word64) (p : Prompt M) (seed : Digest) : Option (List Word64) :=
  (inWords p seed).map fun i => (evalRegion (wordEnv T) r i []).1

theorem pubOf_range {n : Nat} {ins outs : List Word64} (h : ins.length = n) : RvsdgSlab.pubOf (List.range n) ins outs = ins ++ outs := by
  subst h
  unfold RvsdgSlab.pubOf
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [List.getElem?_eq_getElem h₂]

/-- **A proof of a compiled region's circuit is of what the region gives**, and of nothing else that a keeper could wish for. `sound` is what is asked of the proof system: that each proof among `xs` that a receiver takes under the
circuit's key, for the prompt's words and the ones shown, comes with a witness of the circuit for these public words. -/
theorem circuit_thinks {M : Type} {H : Host M} {d : Digest} {T : List (List Word64)} {r : RvsdgRegion Word64} {c : SlabCircuit} (n : r.numInputs = inCount)
    (made : RvsdgSlab.ofRegion T (List.range r.numInputs) r = some c) {p : Prompt M} {seed : Digest} {xs : List (Option Shown)}
    (sound : ∀ x, some x ∈ xs → H.verify d p seed x = true → ∃ i w, inWords p seed = some i ∧ c.Sat (i ++ x.words) w) : H.Thinks d (regionThinks T r) p seed xs := by
  intro x m h
  obtain ⟨i, w, hi, sat⟩ := sound x m h
  obtain ⟨ins, len, e⟩ := (RvsdgSlab.ofRegion_sat_iff made _).1 ⟨w, sat⟩
  rw [pubOf_range len] at e
  obtain ⟨rfl, e⟩ := List.append_inj e ((inWords_length hi).trans (n.symm.trans len.symm))
  simp [regionThinks, hi, e]

/-- And there is always something to prove: whatever the prompt, the circuit has a witness with what the region gives. -/
theorem circuit_has_thought {M : Type} {T : List (List Word64)} {r : RvsdgRegion Word64} {c : SlabCircuit} (n : r.numInputs = inCount)
    (made : RvsdgSlab.ofRegion T (List.range r.numInputs) r = some c) {p : Prompt M} {seed : Digest} {i : List Word64} (h : inWords p seed = some i) :
    ∃ w, c.Sat (i ++ (evalRegion (wordEnv T) r i []).1) w := by
  have len : i.length = r.numInputs := (inWords_length h).trans n.symm
  exact (RvsdgSlab.ofRegion_sat_iff made _).2 ⟨i, len, (pubOf_range len).symm⟩

/-! ## A network that reads letters -/

/-- What was learned: for each pair of bytes four numbers from 0 to 255, 128 for none, sixteen bits apart; where the four rectifiers begin; what the letter has to come over; and how much the noise counts. -/
structure Weights where
  table : List Word64
  cuts : List Nat
  bias : Nat
  heat : Fin 64

namespace Net

abbrev P := PortRef Word64
/-- A region's nodes, each with one value. -/
abbrev B := StateM (Array (RvsdgNode Word64))

def node (n : RvsdgNode Word64) : B P := modifyGet fun a => (.node a.size, a.push n)
def prim (p : WordPrim) (as : List P) : B P := node (.simple (.coprocCall p.code as))
def add (a b : P) : B P := node (.simple (.add a b))
def sub (a b : P) : B P := node (.simple (.sub a b))
def and (a b : P) : B P := prim (.bin .and) [a, b]
def or (a b : P) : B P := prim (.bin .or) [a, b]
def cmp (o : WCmpOp) (a b : P) : B P := prim (.cmp o) [a, b]
def k (n : Nat) : P := .const (BitVec.ofNat 64 n)
/-- `a` where `c`, and else `b`. -/
def pick (c a b : P) : B P := node (.gamma c [a, b] none [.mk 2 none [] [.input 1] none, .mk 2 none [] [.input 0] none])
/-- The bits from `at_` on, `n` of them, `up` places from the right. -/
def bits (a : P) (at_ n up : Nat) : B P := do
  let x ← if up ≤ at_ then prim (.shift .lsr (Fin.ofNat 64 (at_ - up))) [a] else prim (.shift .lsl (Fin.ofNat 64 (up - at_))) [a]
  and x (k ((2 ^ n - 1) * 2 ^ up))

def letterAt (i j : Nat) : P := .input (24 + 25 * i + j)
/-- Byte `j` of a letter's text, five bits of it. -/
def byteAt (i j up : Nat) : B P := bits (letterAt i (11 + j / 8)) (8 * (j % 8)) 5 up
def textBytes : Nat := 112

/-- Whether the network likes the letter at place `i`. -/
def likes (w : Weights) (i : Nat) : B P := do
  let mut sum := k 0
  for j in List.range (textBytes - 1) do
    let e ← node (.simple (.lutQuery 0 (← or (← byteAt i j 0) (← byteAt i (j + 1) 5))))
    sum ← if j = 0 then pure e else add sum e
  let unit := fun (l : Nat) => do
    let a ← bits sum (16 * l) 16 0
    pick (← cmp .uge a (k (w.cuts.getD l 0))) (← sub a (k (w.cuts.getD l 0))) (k 0)
  let up ← add (← unit 0) (← unit 1)
  let down ← add (← unit 2) (← unit 3)
  let noise ← prim (.shift .lsl w.heat) [← bits (.input 0) (8 * i) 8 0]
  cmp .ult (← add down (k w.bias)) (← add up noise)

/-- The brain: it likes a letter or not; the memory counts the letters that it read and those that it liked. -/
@[irreducible] def body (w : Weights) : B (List P) := do
  let mut liked := []
  for i in List.range Brain.letters do
    let there ← cmp .ult (k i) (.input 23)
    let asks ← cmp .eq (letterAt i 9) (k 1)
    liked := liked ++ [← and (← and there asks) (← likes w i)]
  let read ← add (.input 15) (.input 23)
  let mut sum : P := .input 16
  for l in liked do sum ← add sum l
  return [k 2, read, sum] ++ List.replicate 6 (k 0) ++
    (liked.zipIdx.flatMap fun (l, i) => l :: (List.range 7).map (letterAt i) ++ [letterAt i 10, k 0])

def region (w : Weights) : RvsdgRegion Word64 := .mk inCount none ((body w).run #[]).2.toList ((body w).run #[]).1 none

theorem region_inputs (w : Weights) : (region w).numInputs = inCount := rfl

/-- The circuit that a keeper proves. -/
def circuit (w : Weights) : Option SlabCircuit := RvsdgSlab.ofRegion [w.table] (List.range (region w).numInputs) (region w)

end Net

/-- **The network is a brain** in the sense of `episode_output_unique`, whatever was learned. -/
theorem net_thinks {M : Type} {H : Host M} {d : Digest} {w : Weights} {c : SlabCircuit} (made : Net.circuit w = some c) {p : Prompt M} {seed : Digest} {xs : List (Option Shown)}
    (sound : ∀ x, some x ∈ xs → H.verify d p seed x = true → ∃ i v, inWords p seed = some i ∧ c.Sat (i ++ x.words) v) : H.Thinks d (regionThinks [w.table] (Net.region w)) p seed xs :=
  circuit_thinks (Net.region_inputs w) made sound

theorem net_has_one_thought {M : Type} {H : Host M} {d : Digest} {w : Weights} {c : SlabCircuit} (made : Net.circuit w = some c) {p : Prompt M} {seed : Digest} {xs : List (Option Shown)}
    (sound : ∀ x, some x ∈ xs → H.verify d p seed x = true → ∃ i v, inWords p seed = some i ∧ c.Sat (i ++ x.words) v)  (is : p.mind = .vk d) :
    H.OneThought (regionThinks [w.table] (Net.region w)) p seed xs := by
  unfold Host.OneThought; rw [is]; exact net_thinks made sound

#assert_std_axioms inWords_length circuit_thinks circuit_has_thought net_thinks net_has_one_thought

end PanZk.Zkvm.SolanaSquared.Sovereign
