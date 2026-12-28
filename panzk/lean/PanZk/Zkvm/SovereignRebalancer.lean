-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.RvsdgSlab
import PanZk.Zkvm.SovereignReflex

/-!
# Custom `.slbc` threshold-rebalancer brain and the `Mind.vk` hiding-child ABI

Defines the compact 44-word public-I/O + 32-byte `seedD` context ABI for `Mind.vk` brains verified
inside `PanZk.Zkvm.SovereignBrainBook` via `TransparentMachine` (`TransparentHiding`), together
with a concrete pure-word (`0` `mulRows`, `0` `shoutReads`) threshold-rebalancer policy brain
(`Rebalancer.region` / `Rebalancer.circuit`) compiled through `Dsig.Compiler.RvsdgSlab.ofRegion`.

Because `Rebalancer.circuit` is compiled from an `RvsdgRegion Word64`, `rebalancer_thinks` and
`rebalancer_one_thought` establish `Host.Thinks` and `Host.OneThought` directly via
`RvsdgSlab.ofRegion_sat_iff`: if each accepted proof in the supplied list
has a satisfying witness, its output is the result of `Rebalancer.region`. This supplies the
brain premise of `Sovereign.episode_output_unique` for a prompt naming that verifier.
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.BrainAbi

open Dsig.Compiler Dsig.Compiler.WRegion Dsig.Compiler.WordRvsdg Dsig.Compiler.SlabCircuit
open PanZk.Zkvm.SolanaSquared.Book (Word Dg Comp nar wide w64)
open PanZk.Zkvm.SolanaSquared.Sovereign

set_option autoImplicit false

/-! ## Compact hiding-child ABI (26 inputs + 18 outputs = 44 public words, 32-byte `seedD` context) -/

def inCount : Nat := 26
def outCount : Nat := 18
def pubCount : Nat := inCount + outCount
def ctxBytes : Nat := 32
def maxMemory : Nat := 2

/-- First letter's narrow sender and first three words, or all zeros when `letters = []`. -/
def firstObs (ls : List Letter) : Dg × Nat × Nat × Nat :=
  match ls with
  | [] => (Dg.zero, 0, 0, 0)
  | l :: _ => (nar l.sender, l.words[0]?.getD 0, l.words[1]?.getD 0, l.words[2]?.getD 0)

/-- The 26 public input words given to a hiding-child `Mind.vk` brain.
Returns `none` whenever `p.memory.length > maxMemory` (refused rather than silently truncated;
`Move.pass` remains available after `Terms.lapse`). Every letter of `p.cut.letters` and its full
word list are committed in both `observationRoot = H (lettersD H p.cut.letters) draw` and the
32-byte `seedD` context. -/
def inWords (H : Comp) (me : Dg) (p : Prompt Reflex) (draw : Dg) : Option (List Word64) :=
  if p.memory.length ≤ maxMemory then
    let preState := wordsD H p.memory
    let obsRoot := H (lettersD H p.cut.letters) draw
    let (obsSender, ow0, ow1, ow2) := firstObs p.cut.letters
    let m0 := p.memory[0]?.getD 0
    let m1 := p.memory[1]?.getD 0
    some <|
      me.words ++ preState.words ++
      [w64 p.episode, w64 p.cut.slot, w64 p.cut.budget, w64 p.spent] ++
      obsRoot.words ++ [w64 p.cut.letters.length] ++
      obsSender.words ++ [w64 ow0, w64 ow1, w64 ow2, w64 m0, w64 m1]
  else none

theorem inWords_length {H : Comp} {me : Dg} {p : Prompt Reflex} {draw : Dg} {ws : List Word64}
    (h : inWords H me p draw = some ws) : ws.length = inCount := by
  unfold inWords at h
  split at h
  · obtain rfl := Option.some.inj h
    simp [Dg.words, inCount]
  · cases h

/-- Decode the 4-word narrow digest at `out[off..off+4]`. -/
def dgOf (out : List Word64) (off : Nat) : Dg :=
  ⟨out.getD off 0#64, out.getD (off + 1) 0#64, out.getD (off + 2) 0#64, out.getD (off + 3) 0#64⟩

/-- Decode the optional native act from `out[3..9]` (`deedKind`, `deedTarget[4]`, `deedAmount`). -/
def readNativeAct (out : List Word64) : Option Act :=
  let kind := (out.getD 3 0#64).toNat
  let target := wide (dgOf out 4)
  let amount := (out.getD 8 0#64).toNat
  match kind with
  | 1 => some (.pay target amount)
  | 2 => some (.send target amount)
  | 4 => some (.wake amount)
  | 5 => some (.become target)
  | 7 => some (.ask target amount)
  | _ => none

/-- Decode the optional multi-asset `PayVec` act from `out[9..18]`
(`payVecTo[4]`, `payVecCount`, `asset0`, `amt0`, `asset1`, `amt1`). -/
def readPayVecAct (out : List Word64) : Option Act :=
  let to := wide (dgOf out 9)
  let count := (out.getD 13 0#64).toNat
  let a0 := out.getD 14 0#64
  let n0 := (out.getD 15 0#64).toNat
  let a1 := out.getD 16 0#64
  let n1 := (out.getD 17 0#64).toNat
  match count with
  | 1 => some (.payVec to [(a0, n0)])
  | 2 => some (.payVec to [(a0, n0), (a1, n1)])
  | _ => none

/-- Decode the 18 output words of a hiding-child `Mind.vk` brain into a `Sovereign.Thought`. -/
def readThought (out : List Word64) : Thought where
  memory := ([out.getD 1 0#64, out.getD 2 0#64].map (·.toNat)).take (min maxMemory (out.getD 0 0#64).toNat)
  acts := (readNativeAct out).toList ++ (readPayVecAct out).toList

/-- Digest commitment of the native deed proposed by `out`. -/
def deedDigest (H : Comp) (out : List Word64) : Dg :=
  PanZk.Zkvm.SolanaSquared.Book.chain H [⟨out.getD 3 0#64, out.getD 8 0#64, 0#64, 0#64⟩, dgOf out 4]

/-- Digest commitment of the multi-asset `PayVec` proposed by `out`. -/
def payVecCommitment (H : Comp) (out : List Word64) : Dg :=
  PanZk.Zkvm.SolanaSquared.Book.chain H
    [⟨out.getD 13 0#64, out.getD 14 0#64, out.getD 15 0#64, 0#64⟩,
     ⟨out.getD 16 0#64, out.getD 17 0#64, 0#64, 0#64⟩,
     dgOf out 9]

/-- The `Host Reflex` for `Mind.vk` hiding-child brains: uses `BrainAbi.readThought` and the
supplied hiding-child verification oracle `verify` over `seedD`. -/
def brainHost (H : Comp) (T : Terms) (me : Key) (beacon : Nat → Option Digest)
    (verify : Digest → Prompt Reflex → Digest → Shown → Bool)
    (answers : List UInt8 → Option Answer := fun _ => none) : Host Reflex where
  beacon
  verify
  answers
  read := readThought
  seed p b := wide (seedD H (nar me) (T.dg H) p (nar b))
  think := Reflex.think H
  digest := Mind.digest H

/-- What a region `r` over empty tables computes for a prompt when `inWords` succeeds. -/
def regionThinks (H : Comp) (me : Dg) (r : RvsdgRegion Word64) (p : Prompt Reflex) (draw : Dg) :
    Option (List Word64) :=
  (inWords H me p draw).map fun i => (evalRegion (wordEnv []) r i []).1

theorem pubOf_range_brain {n : Nat} {ins outs : List Word64} (h : ins.length = n) :
    RvsdgSlab.pubOf (List.range n) ins outs = ins ++ outs := by
  subst h
  unfold RvsdgSlab.pubOf
  congr 1
  apply List.ext_getElem
  · simp
  · intro i _ h₂
    simp [List.getElem?_eq_getElem h₂]

/-- **A proof of a region-compiled brain circuit determines one unique thought (`Host.Thinks`)**:
for any prompt `p` and draw `draw`, if every accepted proof in `xs` yields a satisfying witness of
the circuit `c = RvsdgSlab.ofRegion [] (List.range inCount) r` on `i ++ x.words`, then `x.words` is
uniquely `evalRegion (wordEnv []) r i []`. -/
theorem circuit_thinks {HC : Comp} {me : Dg} {H : Host Reflex} {d : Digest} {r : RvsdgRegion Word64}
    {c : SlabCircuit} (hn : r.numInputs = inCount)
    (made : RvsdgSlab.ofRegion [] (List.range r.numInputs) r = some c)
    {p : Prompt Reflex} {draw : Dg} {seed : Digest} {xs : List (Option Shown)}
    (sound : ∀ x, some x ∈ xs → H.verify d p seed x = true →
      ∃ i w, inWords HC me p draw = some i ∧ c.Sat (i ++ x.words) w) :
    H.Thinks d (fun p' _ => regionThinks HC me r p' draw) p seed xs := by
  intro x hx hv
  obtain ⟨i, w, hi, sat⟩ := sound x hx hv
  obtain ⟨ins, len, e⟩ := (RvsdgSlab.ofRegion_sat_iff made _).1 ⟨w, sat⟩
  rw [pubOf_range_brain len] at e
  obtain ⟨rfl, e⟩ := List.append_inj e ((inWords_length hi).trans (hn.symm.trans len.symm))
  simp [regionThinks, hi, e]

/-- **Completeness**: whenever `inWords` succeeds, the region's output has a satisfying circuit witness. -/
theorem circuit_has_thought {HC : Comp} {me : Dg} {r : RvsdgRegion Word64} {c : SlabCircuit}
    (hn : r.numInputs = inCount)
    (made : RvsdgSlab.ofRegion [] (List.range r.numInputs) r = some c)
    {p : Prompt Reflex} {draw : Dg} {i : List Word64} (hi : inWords HC me p draw = some i) :
    ∃ w, c.Sat (i ++ (evalRegion (wordEnv []) r i []).1) w := by
  have len : i.length = r.numInputs := (inWords_length hi).trans hn.symm
  exact (RvsdgSlab.ofRegion_sat_iff made _).2 ⟨i, len, (pubOf_range_brain len).symm⟩

/-! ## Concrete custom `.slbc` policy brain: Two-Asset Threshold Rebalancer -/

/-- Configuration of a threshold-rebalancer `.slbc` brain.
When an observation letter (`obsCount > 0 ∧ obsWord0 == 1`) reports `obsWord1 ≥ priceThreshold`,
the brain authorizes:
1. `Act.pay obsSender obsWord2` (native lamports requested by the observation), AND
2. `Act.payVec obsSender [(asset0, amt0), (asset1, amt1)]` (two-asset or single-asset `PayVec` delta),
while incrementing `postMem0` (rebalance counter) and storing `obsWord1` in `postMem1`.
The brain does NOT know or enforce `Terms.reserve`, `Terms.epochCap`, or `Terms.assetCaps`:
`SovereignBrainBook` enforces every cap outside the brain. -/
structure RebalancerConfig where
  priceThreshold : Nat
  asset0 : Nat
  amt0 : Nat
  asset1 : Nat := 0
  amt1 : Nat := 0
  deriving DecidableEq, Repr

namespace Rebalancer

abbrev P := PortRef Word64
abbrev B := StateM (Array (RvsdgNode Word64))

private def node (n : RvsdgNode Word64) : B P := modifyGet fun a => (.node a.size, a.push n)
private def prim (p : WordPrim) (as : List P) : B P := node (.simple (.coprocCall p.code as))
private def add (a b : P) : B P := node (.simple (.add a b))
private def and_ (a b : P) : B P := prim (.bin .and) [a, b]
private def cmp (o : WCmpOp) (a b : P) : B P := prim (.cmp o) [a, b]
private def k (n : Nat) : P := .const (BitVec.ofNat 64 n)
private def pick (c a b : P) : B P :=
  node (.gamma c [a, b] none [.mk 2 none [] [.input 1] none, .mk 2 none [] [.input 0] none])

/-- Pure-word RVSDG body (0 `mul`, 0 `shout`) for any `RebalancerConfig`. -/
def body (cfg : RebalancerConfig) : B (List P) := do
  let obsCount : P := .input 16
  let obsS0 : P := .input 17
  let obsS1 : P := .input 18
  let obsS2 : P := .input 19
  let obsS3 : P := .input 20
  let obsW0 : P := .input 21
  let obsW1 : P := .input 22
  let obsW2 : P := .input 23
  let preM0 : P := .input 24
  let preM1 : P := .input 25
  -- Trigger condition: obsCount > 0 ∧ obsWord0 == 1 ∧ obsWord1 ≥ priceThreshold
  let hasAny ← cmp .ult (k 0) obsCount
  let tagOk ← cmp .eq obsW0 (k 1)
  let hasObs ← and_ hasAny tagOk
  let above ← cmp .uge obsW1 (k cfg.priceThreshold)
  let trig ← and_ hasObs above
  -- Updated memory: [preM0 + trig, hasObs ? obsW1 : preM1]
  let postM0 ← add preM0 trig
  let postM1 ← pick hasObs obsW1 preM1
  -- Native deed: Pay obsSender obsW2 when triggered, else none (kind = 0)
  let deedKind ← pick trig (k 1) (k 0)
  let dt0 ← pick trig obsS0 (k 0)
  let dt1 ← pick trig obsS1 (k 0)
  let dt2 ← pick trig obsS2 (k 0)
  let dt3 ← pick trig obsS3 (k 0)
  let deedAmt ← pick trig obsW2 (k 0)
  -- PayVec: 2-asset if asset1 != 0 && amt1 != 0, 1-asset if asset0 != 0 && amt0 != 0, else 0
  let pvNum := if cfg.asset1 != 0 && cfg.amt1 != 0 then 2 else if cfg.asset0 != 0 && cfg.amt0 != 0 then 1 else 0
  let pvCount ← pick trig (k pvNum) (k 0)
  let pvA0 ← pick trig (k cfg.asset0) (k 0)
  let pvN0 ← pick trig (k cfg.amt0) (k 0)
  let pvA1 ← pick trig (k cfg.asset1) (k 0)
  let pvN1 ← pick trig (k cfg.amt1) (k 0)
  return [
    k 2, postM0, postM1,
    deedKind, dt0, dt1, dt2, dt3, deedAmt,
    dt0, dt1, dt2, dt3, pvCount, pvA0, pvN0, pvA1, pvN1
  ]

def region (cfg : RebalancerConfig) : RvsdgRegion Word64 :=
  let (outs, nodes) := (body cfg).run #[]
  .mk inCount none nodes.toList outs none

theorem region_inputs (cfg : RebalancerConfig) : (region cfg).numInputs = inCount := rfl

/-- Compiled `.slbc` word circuit (`0` `mulRows`, `0` `shoutReads`), compatible with
`dsig_slab::slab_circuit::machine` and `TransparentHiding.childOf`. -/
def circuit (cfg : RebalancerConfig) : Option SlabCircuit :=
  RvsdgSlab.ofRegion [] (List.range (region cfg).numInputs) (region cfg)

/-- Default two-asset threshold rebalancer (`price ≥ 150_000_000` -> pays native `obsWord2` +
`PayVec [(asset 7, 250), (asset 8, 400)]`). -/
def defaultCfg : RebalancerConfig :=
  { priceThreshold := 150_000_000, asset0 := 7, amt0 := 250, asset1 := 8, amt1 := 400 }

/-- Alternate distinct rebalancer (`price ≥ 50_000_000`, different amounts) used for negative
wrong-brain proof rejection tests. -/
def altCfg : RebalancerConfig :=
  { priceThreshold := 50_000_000, asset0 := 7, amt0 := 999, asset1 := 8, amt1 := 777 }

#guard (circuit defaultCfg).map (fun c =>
    (c.pubIoWords.length, c.mulRows.isEmpty, c.shoutReads.isEmpty, c.shoutTables.isEmpty)) ==
  some (pubCount, true, true, true)

#guard (circuit altCfg).map (fun c =>
    (c.pubIoWords.length, c.mulRows.isEmpty, c.shoutReads.isEmpty, c.shoutTables.isEmpty)) ==
  some (pubCount, true, true, true)

end Rebalancer

/-- **Every custom rebalancer brain satisfies `Host.Thinks`** (unique deterministic output). -/
theorem rebalancer_thinks {HC : Comp} {me : Dg} {H : Host Reflex} {d : Digest}
    {cfg : RebalancerConfig} {c : SlabCircuit} (made : Rebalancer.circuit cfg = some c)
    {p : Prompt Reflex} {draw : Dg} {seed : Digest} {xs : List (Option Shown)}
    (sound : ∀ x, some x ∈ xs → H.verify d p seed x = true →
      ∃ i w, inWords HC me p draw = some i ∧ c.Sat (i ++ x.words) w) :
    H.Thinks d (fun p' _ => regionThinks HC me (Rebalancer.region cfg) p' draw) p seed xs :=
  circuit_thinks (Rebalancer.region_inputs cfg) made sound

/-- **And therefore `Host.OneThought`**, unlocking `Sovereign.episode_output_unique`. -/
theorem rebalancer_one_thought {HC : Comp} {me : Dg} {H : Host Reflex} {d : Digest}
    {cfg : RebalancerConfig} {c : SlabCircuit} (made : Rebalancer.circuit cfg = some c)
    {p : Prompt Reflex} {draw : Dg} {seed : Digest} {xs : List (Option Shown)}
    (sound : ∀ x, some x ∈ xs → H.verify d p seed x = true →
      ∃ i w, inWords HC me p draw = some i ∧ c.Sat (i ++ x.words) w)
    (is : p.mind = .vk d) :
    H.OneThought (fun p' _ => regionThinks HC me (Rebalancer.region cfg) p' draw) p seed xs := by
  unfold Host.OneThought; rw [is]; exact rebalancer_thinks made sound

/-! ## Checking output uniqueness for a word circuit

The checker below is a sufficient test in Lean. Its soundness does not depend on the circuit
having been compiled from a region. An AND row `a & b = c` where a single unknown wire `u` appears only at strictly lower bits
`srcBit i < i` in `a` and `b`, and at bit `i` with odd multiplicity (plus strictly lower bits) in
`c`, uniquely determines all 64 bits of `u` from `known` by strong induction on `i < 64`.
This single unified rule covers `commit`, `andF`, `carry`, and `sumRow` emitted by `RvsdgSlab`. -/

section BitCausal

/-- Every other wire is known. Each bit reads only lower bits of `u`, with an odd number
of reads of the bit itself also required when `wantDiag` is true. -/
def linBitCausal (known : Nat → Bool) (u : Nat) (l : SlabLin) (wantDiag : Bool) : Bool :=
  (List.range 64).all fun i =>
    let okWires := l.terms.all fun (w, op) =>
      if w == u then
        match op.src i with
        | none => true
        | some j => decide (j ≤ i) && (wantDiag || decide (j < i))
      else known w
    let diagOdd := l.terms.foldl (fun acc (w, op) =>
      if w == u && op.src i == some i then !acc else acc) false
    okWires && (!wantDiag || diagOdd)

/-- An AND row `r` uniquely determines wire `u` from `known` if `u` reads only strictly lower
bits `< i` in `r.a` and `r.b`, and appears with odd multiplicity at bit `i` (plus `< i`) in `r.c`. -/
def isBitCausalRow (known : Nat → Bool) (u : Nat) (r : SlabAndRow) : Bool :=
  linBitCausal known u r.a false &&
  linBitCausal known u r.b false &&
  linBitCausal known u r.c true

private theorem shiftOp_getLsbD_srcBit (op : SlabShiftOp) (x : BitVec 64) (i : Nat) (hi : i < 64) :
    (op.eval x).getLsbD i = match op.src i with | none => false | some j => x.getLsbD j := by
  rw [SlabShiftOp.getLsbD_eval op x i hi]
  cases op.src i <;> rfl

private theorem eval_getLsbD (l : SlabLin) (w : Nat → BitVec 64) (i : Nat) :
    (l.eval w).getLsbD i =
      l.terms.foldl (fun acc t => acc ^^ (t.2.eval (w t.1)).getLsbD i) (l.constWord.getLsbD i) := by
  unfold SlabLin.eval
  generalize l.constWord = c
  induction l.terms generalizing c with
  | nil => rfl
  | cons t ts ih => simp only [List.foldl_cons]; rw [ih, BitVec.getLsbD_xor]

private theorem lin_bit_agree_strict {known : Nat → Bool} {u : Nat} {l : SlabLin}
    {w₁ w₂ : Nat → BitVec 64} {i : Nat} (hi : i < 64)
    (hc : linBitCausal known u l false = true)
    (hk : ∀ x, known x = true → w₁ x = w₂ x)
    (hlo : ∀ j < i, (w₁ u).getLsbD j = (w₂ u).getLsbD j) :
    (l.eval w₁).getLsbD i = (l.eval w₂).getLsbD i := by
  unfold linBitCausal at hc
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_false, Bool.true_or,
    and_true] at hc
  have hrow := hc i hi
  rw [eval_getLsbD, eval_getLsbD]
  generalize l.constWord.getLsbD i = b
  revert hrow
  induction l.terms generalizing b with
  | nil => intro _; rfl
  | cons t ts ih =>
    intro hts
    have ht := hts t List.mem_cons_self
    have hbit : (t.2.eval (w₁ t.1)).getLsbD i = (t.2.eval (w₂ t.1)).getLsbD i := by
      by_cases hu : t.1 = u
      · subst hu
        rw [shiftOp_getLsbD_srcBit _ _ i hi, shiftOp_getLsbD_srcBit _ _ i hi]
        cases hs : t.2.src i with
        | none => rfl
        | some j =>
          simp only [beq_self_eq_true, ↓reduceIte, hs, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at ht
          exact hlo j ht.2
      · simp only [beq_iff_eq, hu, ↓reduceIte] at ht
        rw [hk t.1 ht]
    simp only [List.foldl_cons, hbit]
    exact ih _ (fun x hx => hts x (List.mem_cons_of_mem _ hx))

private theorem flip_bit : ∀ b₁ b₂ d₁ d₂ p f g D : Bool, (d₁ ^^ d₂) = (f && D) →
    (((b₁ ^^ d₁) ^^ (b₂ ^^ d₂)) ^^ ((g ^^ (if f then !p else p)) && D)) = ((b₁ ^^ b₂) ^^ ((g ^^ p) && D)) := by
  decide

private theorem lin_bit_diag_diff {known : Nat → Bool} {u : Nat} {l : SlabLin}
    {w₁ w₂ : Nat → BitVec 64} {i : Nat} (hi : i < 64)
    (hc : linBitCausal known u l true = true)
    (hk : ∀ x, known x = true → w₁ x = w₂ x)
    (hlo : ∀ j < i, (w₁ u).getLsbD j = (w₂ u).getLsbD j) :
    ((l.eval w₁).getLsbD i ^^ (l.eval w₂).getLsbD i) = ((w₁ u).getLsbD i ^^ (w₂ u).getLsbD i) := by
  unfold linBitCausal at hc
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_true, Bool.false_or] at hc
  obtain ⟨hrow, hdiag⟩ := hc i hi
  rw [eval_getLsbD, eval_getLsbD]
  have all : ∀ (ts : List (Nat × SlabShiftOp)) (b₁ b₂ p : Bool),
      (∀ t ∈ ts, (if t.1 == u then match t.2.src i with
        | none => true | some j => decide (j ≤ i) else known t.1) = true) →
      (ts.foldl (fun acc t => acc ^^ (t.2.eval (w₁ t.1)).getLsbD i) b₁ ^^
       ts.foldl (fun acc t => acc ^^ (t.2.eval (w₂ t.1)).getLsbD i) b₂) =
      ((b₁ ^^ b₂) ^^ ((ts.foldl (fun acc t => if t.1 == u && t.2.src i == some i then !acc else acc) p ^^ p) &&
        ((w₁ u).getLsbD i ^^ (w₂ u).getLsbD i))) := by
    intro ts
    induction ts with
    | nil => intro b₁ b₂ p _; simp
    | cons t ts ih =>
      intro b₁ b₂ p hts
      have ht := hts t List.mem_cons_self
      have key : ((t.2.eval (w₁ t.1)).getLsbD i ^^ (t.2.eval (w₂ t.1)).getLsbD i) =
          ((t.1 == u && t.2.src i == some i) && ((w₁ u).getLsbD i ^^ (w₂ u).getLsbD i)) := by
        by_cases hu : t.1 = u
        · subst hu
          rw [shiftOp_getLsbD_srcBit _ _ i hi, shiftOp_getLsbD_srcBit _ _ i hi]
          cases hs : t.2.src i with
          | none => simp
          | some j =>
            simp only [beq_self_eq_true, ↓reduceIte, hs, decide_eq_true_eq] at ht
            by_cases hje : j = i
            · subst hje; simp
            · simp [hje, hlo j (Nat.lt_of_le_of_ne ht hje)]
        · simp only [beq_iff_eq, hu, ↓reduceIte] at ht
          rw [hk t.1 ht]; simp [hu]
      simp only [List.foldl_cons]
      rw [ih _ _ _ (fun x hx => hts x (List.mem_cons_of_mem _ hx))]
      exact flip_bit _ _ _ _ _ _ _ _ key
  have h := all l.terms (l.constWord.getLsbD i) (l.constWord.getLsbD i) false
    (fun t ht => by have := hrow t ht; simpa using this)
  have hd : l.terms.foldl (fun acc t => if t.1 == u && t.2.src i == some i then !acc else acc) false = true := by
    simpa only [Bool.and_eq_true] using hdiag
  rw [hd] at h
  simpa using h

private theorem sat_bit {r : SlabAndRow} {w : Nat → BitVec 64} (h : r.Sat w) (i : Nat) :
    (r.c.eval w).getLsbD i = ((r.a.eval w).getLsbD i && (r.b.eval w).getLsbD i) := by
  have e : ((r.a.eval w &&& r.b.eval w) ^^^ r.c.eval w).getLsbD i = false := by
    rw [show (r.a.eval w &&& r.b.eval w) ^^^ r.c.eval w = 0#64 from h]; exact BitVec.getLsbD_zero
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_and] at e
  revert e
  generalize (r.a.eval w).getLsbD i = a
  generalize (r.b.eval w).getLsbD i = b
  generalize (r.c.eval w).getLsbD i = c
  revert a b c; decide

/-- **Bit-causal uniqueness theorem**: if `isBitCausalRow known u r = true`, then any two
witnesses `w₁, w₂` satisfying `r` that agree on `known` agree on wire `u`. -/
theorem bitCausalRow_unique {known : Nat → Bool} {u : Nat} {r : SlabAndRow}
    (hc : isBitCausalRow known u r = true) {w₁ w₂ : Nat → BitVec 64}
    (hs₁ : r.Sat w₁) (hs₂ : r.Sat w₂)
    (hk : ∀ x, known x = true → w₁ x = w₂ x) :
    w₁ u = w₂ u := by
  unfold isBitCausalRow at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨hca, hcb⟩, hcc⟩ := hc
  apply BitVec.eq_of_getLsbD_eq
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    have hlo : ∀ j < i, (w₁ u).getLsbD j = (w₂ u).getLsbD j :=
      fun j hj => ih j hj (Nat.lt_trans hj hi)
    have hdiff := lin_bit_diag_diff hi hcc hk hlo
    rw [sat_bit hs₁ i, sat_bit hs₂ i, lin_bit_agree_strict hi hca hk hlo, lin_bit_agree_strict hi hcb hk hlo,
      Bool.xor_self] at hdiff
    revert hdiff
    generalize (w₁ u).getLsbD i = a
    generalize (w₂ u).getLsbD i = b
    revert a b; decide

/-- Extract the single wire `u` not in `known` from a list of `(wire, op)` terms, returning
`none` if all wires are already in `known`, or `some (some u)` if exactly one distinct unknown
wire `u` appears, or `some none` if two distinct unknown wires appear. -/
def scanUnknownTerms (known : Nat → Bool) (ts : List (Nat × SlabShiftOp))
    (cur : Option Nat) : Option (Option Nat) :=
  match ts with
  | [] => some cur
  | (w, _) :: rest =>
    if known w then scanUnknownTerms known rest cur
    else match cur with
      | none => scanUnknownTerms known rest (some w)
      | some prev =>
        if prev == w then scanUnknownTerms known rest cur
        else none

/-- Find the unique unknown wire `u` in an AND row `r` that is fixed by `isBitCausalRow`. -/
def rowDetermines (known : Nat → Bool) (r : SlabAndRow) : Option Nat :=
  match scanUnknownTerms known (r.a.terms ++ r.b.terms ++ r.c.terms) none with
  | some (some u) => if isBitCausalRow known u r then some u else none
  | _ => none

/-- One propagation pass over `rows`: adds every wire uniquely fixed by `rowDetermines`. The known wires are the bits
of a number: as a function `Nat → Bool` every question about one wire would run all passes before it again. -/
def stepKnown (rows : List SlabAndRow) (known : Nat) : Nat :=
  rows.foldl (fun k r => match rowDetermines k.testBit r with
    | none => k
    | some u => k ||| 2 ^ u) known

/-- Repeat `stepKnown` until a pass adds nothing, for `fuel` passes at most. -/
def propagateKnown : Nat → List SlabAndRow → Nat → Nat
  | 0, _, known => known
  | fuel + 1, rows, known =>
    let next := stepKnown rows known
    if next == known then known else propagateKnown fuel rows next

/-- The number whose bits are the wires `ws`. -/
def bitsOf (ws : List Nat) : Nat := ws.foldl (fun k x => k ||| 2 ^ x) 0

private theorem mem_of_testBit_foldl (ws : List Nat) : ∀ (k x : Nat),
    (ws.foldl (fun k x => k ||| 2 ^ x) k).testBit x = true → k.testBit x = true ∨ x ∈ ws := by
  induction ws with
  | nil => intro k x h; exact .inl h
  | cons a ws ih =>
    intro k x h
    rcases ih _ x h with h | h
    · rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · exact .inl h
      · exact .inr (h ▸ List.mem_cons_self)
    · exact .inr (List.mem_cons_of_mem _ h)

theorem mem_of_testBit_bitsOf {ws : List Nat} {x : Nat} (h : (bitsOf ws).testBit x = true) : x ∈ ws :=
  (mem_of_testBit_foldl ws 0 x h).resolve_left (by rw [Nat.zero_testBit]; exact Bool.false_ne_true)

/-- A pure word-row circuit (`mulRows = []`,
`shoutReads = []`) where repeating `stepKnown` from the first `inCount` public input wires fixes
every remaining public output wire. -/
def isCircuitBitCausal (c : SlabCircuit) (inCount : Nat) : Bool :=
  c.mulRows.isEmpty && c.shoutReads.isEmpty && decide (inCount ≤ c.pubIoWords.length) &&
  let finalKnown := propagateKnown c.andRows.length c.andRows (bitsOf (c.pubIoWords.take inCount))
  (c.pubIoWords.drop inCount).all finalKnown.testBit

private theorem rowDetermines_sound {known : Nat → Bool} {r : SlabAndRow} {u : Nat}
    (hd : rowDetermines known r = some u) : isBitCausalRow known u r = true := by
  unfold rowDetermines at hd
  split at hd
  · split at hd
    · injection hd with hu; subst hu; assumption
    · cases hd
  · cases hd

/-- One pass of `stepKnown` preserves witness agreement on all known wires. -/
theorem stepKnown_unique {rows : List SlabAndRow} {known : Nat}
    {w₁ w₂ : Nat → BitVec 64}
    (hs₁ : ∀ r ∈ rows, r.Sat w₁) (hs₂ : ∀ r ∈ rows, r.Sat w₂)
    (hk : ∀ x, known.testBit x = true → w₁ x = w₂ x) :
    ∀ x, (stepKnown rows known).testBit x = true → w₁ x = w₂ x := by
  unfold stepKnown
  suffices ∀ (rs : List SlabAndRow) (k : Nat),
      (∀ r ∈ rs, r.Sat w₁) → (∀ r ∈ rs, r.Sat w₂) →
      (∀ x, k.testBit x = true → w₁ x = w₂ x) →
      ∀ x, (rs.foldl (fun k r => match rowDetermines k.testBit r with
        | none => k
        | some u => k ||| 2 ^ u) k).testBit x = true → w₁ x = w₂ x by
    exact this rows known hs₁ hs₂ hk
  intro rs
  induction rs with
  | nil => intro k _ _ hk' x hx; exact hk' x hx
  | cons r rs ih =>
    intro k h1 h2 hk'
    simp only [List.foldl_cons]
    have hr1 : r.Sat w₁ := h1 r List.mem_cons_self
    have hr2 : r.Sat w₂ := h2 r List.mem_cons_self
    have h1' : ∀ r' ∈ rs, r'.Sat w₁ := fun r' hm => h1 r' (List.mem_cons_of_mem _ hm)
    have h2' : ∀ r' ∈ rs, r'.Sat w₂ := fun r' hm => h2 r' (List.mem_cons_of_mem _ hm)
    cases hd : rowDetermines k.testBit r with
    | none => exact ih k h1' h2' hk'
    | some u =>
      apply ih _ h1' h2'
      intro y hy
      rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hy
      rcases hy with hy | rfl
      · exact hk' y hy
      · exact bitCausalRow_unique (rowDetermines_sound hd) hr1 hr2 hk'

/-- Iterating `propagateKnown` for any `fuel` preserves witness agreement on all derived wires. -/
theorem propagateKnown_unique (fuel : Nat) {rows : List SlabAndRow} {known : Nat}
    {w₁ w₂ : Nat → BitVec 64}
    (hs₁ : ∀ r ∈ rows, r.Sat w₁) (hs₂ : ∀ r ∈ rows, r.Sat w₂)
    (hk : ∀ x, known.testBit x = true → w₁ x = w₂ x) :
    ∀ x, (propagateKnown fuel rows known).testBit x = true → w₁ x = w₂ x := by
  induction fuel generalizing known with
  | zero => exact hk
  | succ f ih =>
    intro x
    simp only [propagateKnown]
    split
    · exact hk x
    · exact ih (stepKnown_unique hs₁ hs₂ hk) x

/-- **Whole-circuit bit-causal functional uniqueness theorem**: if `isCircuitBitCausal c inCount = true`
and two witnesses `w₁, w₂` both satisfy `c` on the same `inCount` public inputs, then they produce
the EXACT same public output words (`out₁ = out₂`)! -/
theorem circuitBitCausal_unique {c : SlabCircuit} {inCount : Nat}
    (hc : isCircuitBitCausal c inCount = true)
    {inp out₁ out₂ : List Word64} (hin : inp.length = inCount)
    {w₁ w₂ : Nat → BitVec 64}
    (hs₁ : c.Sat (inp ++ out₁) w₁) (hs₂ : c.Sat (inp ++ out₂) w₂) :
    out₁ = out₂ := by
  unfold isCircuitBitCausal at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨_, _⟩, _⟩, hall⟩ := hc
  obtain ⟨hlen₁, hpub₁, hand₁, _, _⟩ := hs₁
  obtain ⟨hlen₂, hpub₂, hand₂, _, _⟩ := hs₂
  have hk0 : ∀ x, (bitsOf (c.pubIoWords.take inCount)).testBit x = true → w₁ x = w₂ x := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem (mem_of_testBit_bitsOf hx)
    have hj' : j < inCount ∧ j < c.pubIoWords.length := by
      rw [List.length_take] at hj; omega
    rw [List.getElem_take] at hxj
    have h1 := hpub₁ j (by omega) hj'.2
    have h2 := hpub₂ j (by omega) hj'.2
    rw [List.getElem_append_left (by omega)] at h1 h2
    rw [← hxj, h1, h2]
  have rows : ∀ r ∈ c.andRows, r ∈ c.allAndRows := fun r hr => List.mem_append_right _ hr
  have hkFinal := propagateKnown_unique c.andRows.length (fun r hr => hand₁ r (rows r hr)) (fun r hr => hand₂ r (rows r hr)) hk0
  have houtLen : out₁.length = out₂.length := by
    rw [List.length_append] at hlen₁ hlen₂; omega
  apply List.ext_getElem houtLen
  intro j hj₁ hj₂
  have hl₁ := hlen₁
  have hl₂ := hlen₂
  rw [List.length_append] at hl₁ hl₂
  have hidx : inCount + j < c.pubIoWords.length := by omega
  have hmem : c.pubIoWords[inCount + j] ∈ c.pubIoWords.drop inCount := by
    have hdj : j < (c.pubIoWords.drop inCount).length := by rw [List.length_drop]; omega
    rw [← List.getElem_drop (h := hdj)]
    exact List.getElem_mem hdj
  have hw := hkFinal _ (hall _ hmem)
  rw [hpub₁ (inCount + j) (by omega) hidx, hpub₂ (inCount + j) (by omega) hidx,
    List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hw
  simpa only [hin, Nat.add_sub_cancel_left] using hw

open Classical in
/-- The output relation as a partial function. The choice depends only on the circuit and its
inputs. The checker guarantees agreement with every satisfying witness when one exists. -/
noncomputable def circuitOutput (c : SlabCircuit) (i : List Word64) : Option (List Word64) :=
  if h : ∃ out w, c.Sat (i ++ out) w then some h.choose else none

theorem circuitOutput_of_sat {c : SlabCircuit} {n : Nat} (hc : isCircuitBitCausal c n = true)
    {i out : List Word64} {w : Nat → BitVec 64} (len : i.length = n)
    (sat : c.Sat (i ++ out) w) : circuitOutput c i = some out := by
  have h : ∃ ys w', c.Sat (i ++ ys) w' := ⟨out, w, sat⟩
  unfold circuitOutput
  rw [dite_eq_left h]
  obtain ⟨w', sat'⟩ := h.choose_spec
  exact congrArg some (circuitBitCausal_unique hc len sat' sat)

/-- Each accepted proof in the list gives the circuit's output on this prompt. -/
theorem circuitBitCausal_thinks {HC : Comp} {me : Dg} {H : Host Reflex} {d : Digest}
    {c : SlabCircuit} (hc : isCircuitBitCausal c inCount = true)
    {p : Prompt Reflex} {draw : Dg} {seed : Digest} {xs : List (Option Shown)}
    (sound : ∀ x, some x ∈ xs → H.verify d p seed x = true →
      ∃ i w, inWords HC me p draw = some i ∧ c.Sat (i ++ x.words) w) :
    H.Thinks d (fun p' _ => (inWords HC me p' draw).bind (circuitOutput c)) p seed xs := by
  intro x hx hv
  obtain ⟨i, w, hi, sat⟩ := sound x hx hv
  change (inWords HC me p draw).bind (circuitOutput c) = some x.words
  rw [hi]
  exact circuitOutput_of_sat hc (inWords_length hi) sat

/-- The brain premise used by `episode_output_unique` when the prompt names this verifier. -/
theorem circuitBitCausal_one_thought {HC : Comp} {me : Dg} {H : Host Reflex} {d : Digest}
    {c : SlabCircuit} (hc : isCircuitBitCausal c inCount = true)
    {p : Prompt Reflex} {draw : Dg} {seed : Digest} {xs : List (Option Shown)}
    (sound : ∀ x, some x ∈ xs → H.verify d p seed x = true →
      ∃ i w, inWords HC me p draw = some i ∧ c.Sat (i ++ x.words) w)
    (is : p.mind = .vk d) :
    H.OneThought (fun p' _ => (inWords HC me p' draw).bind (circuitOutput c)) p seed xs := by
  unfold Host.OneThought
  rw [is]
  exact circuitBitCausal_thinks hc sound

/-- Pairwise agreement needs only the common verifier, independently of the prompt's mind. -/
theorem circuitBitCausal_words_eq {HC : Comp} {me : Dg} {H : Host Reflex} {d : Digest}
    {c : SlabCircuit} (hc : isCircuitBitCausal c inCount = true)
    {p : Prompt Reflex} {draw : Dg} {seed : Digest} {xs : List (Option Shown)}
    (sound : ∀ x, some x ∈ xs → H.verify d p seed x = true →
      ∃ i w, inWords HC me p draw = some i ∧ c.Sat (i ++ x.words) w) :
    ∀ x₁ x₂, some x₁ ∈ xs → some x₂ ∈ xs →
      H.verify d p seed x₁ = true → H.verify d p seed x₂ = true →
      x₁.words = x₂.words := by
  intro x₁ x₂ hx₁ hx₂ hv₁ hv₂
  have agrees := circuitBitCausal_thinks hc sound
  exact Option.some.inj ((agrees x₁ hx₁ hv₁).symm.trans (agrees x₂ hx₂ hv₂))

end BitCausal

/-! ## Executable inhabited custom-brain witnesses (`#guard`) -/

namespace Witness

private def sampleMe : Dg := ⟨0xa9e47#64, 1#64, 2#64, 3#64⟩
private def sampleAlice : Key := wide ⟨0xa11ce#64, 4#64, 5#64, 6#64⟩
private def sampleDraw : Dg := ⟨0xdead#64, 0xbeef#64, 1#64, 2#64⟩
private def sampleTerms : Terms :=
  { least := 5_000, reserve := 1_000_000, epochCap := 500_000, epochSlots := 100,
    bounty := 10_000, room := 8, words := 8, lapse := 50, delay := 20,
    assetCaps := [⟨7#64, 100, 500⟩, ⟨8#64, 200, 600⟩], soonVks := [], asks := none,
    depth := 4, roots := [wide ⟨77#64, 0#64, 0#64, 0#64⟩] }

private def samplePrompt (price reqLamports : Nat) : Prompt Reflex :=
  { episode := 0, mind := .vk (wide ⟨99#64, 0#64, 0#64, 0#64⟩), memory := [0, 0], spent := 0,
    cut := { slot := 3, letters := [⟨sampleAlice, [1, price, reqLamports], 5_000⟩], woke := false,
             reward := 5_000, budget := 2_000_000, places := 8,
             assetSpent := [(7#64, 0), (8#64, 0)], assetBudgets := [(7#64, 1_000), (8#64, 1_200)],
             assetPlaces := 8 } }

private def evalOut (price reqLamports : Nat) : Option (List Word64) :=
  regionThinks Kat.H sampleMe (Rebalancer.region Rebalancer.defaultCfg) (samplePrompt price reqLamports) sampleDraw

-- 1. Above threshold ($187.42 >= $150.00) & within budget: emits Pay 100_000 + two-asset PayVec [(7, 250), (8, 400)]!
#guard (evalOut 187_420_000 100_000).map readThought ==
  some { memory := [1, 187_420_000],
         acts := [.pay sampleAlice 100_000, .payVec sampleAlice [(7#64, 250), (8#64, 400)]] }

-- 2. Sovereign.outcome admits BOTH native Pay and two-asset PayVec when within caps/reserves!
#guard (evalOut 187_420_000 100_000).map (fun ws =>
    let o := outcome sampleTerms (samplePrompt 187_420_000 100_000) (readThought ws)
    (o.memory, o.acts)) ==
  some ([1, 187_420_000], [.pay sampleAlice 100_000, .payVec sampleAlice [(7#64, 250), (8#64, 400)]])

-- 3. Below threshold ($120.00 < $150.00): emits NO acts, keeps rebalance counter at 0, records latest price!
#guard (evalOut 120_000_000 100_000).map readThought ==
  some { memory := [0, 120_000_000], acts := [] }

-- 4. Over-budget native request (900_000 > epochCap 500_000): brain outputs Pay 900_000,
--    and Sovereign.outcome REFUSES the native Pay while still admitting the within-cap two-asset PayVec!
#guard (evalOut 187_420_000 900_000).map (fun ws =>
    let o := outcome sampleTerms (samplePrompt 187_420_000 900_000) (readThought ws)
    (o.memory, o.acts)) ==
  some ([1, 187_420_000], [.payVec sampleAlice [(7#64, 250), (8#64, 400)]])

-- 5. Whole-circuit bit-causal functional uniqueness (`isCircuitBitCausal`) accepts BOTH emitted
--    rebalancer circuits (`defaultCfg`, `altCfg`) and REFUSES a planted non-deterministic tautology
--    circuit `(u & ~0) ^ u = 0` on output wire `26`.
#guard (Rebalancer.circuit Rebalancer.defaultCfg).map (fun c => isCircuitBitCausal c inCount) == some true
#guard (Rebalancer.circuit Rebalancer.altCfg).map (fun c => isCircuitBitCausal c inCount) == some true

private def nondetTautologyCircuit : SlabCircuit :=
  let tautRow : SlabAndRow :=
    { a := { constWord := 0#64, terms := [(inCount, .id)] }
      b := { constWord := BitVec.allOnes 64, terms := [] }
      c := { constWord := 0#64, terms := [(inCount, .id)] } }
  let zeroRows : List SlabAndRow := (List.range (outCount - 1)).map fun k =>
    { a := { constWord := 0#64, terms := [] }
      b := { constWord := 0#64, terms := [] }
      c := { constWord := 0#64, terms := [(inCount + 1 + k, .id)] } }
  { numWords := pubCount
    pubIoWords := List.range pubCount
    andRows := tautRow :: zeroRows
    mulRows := []
    shoutTables := []
    shoutReads := [] }

#guard isCircuitBitCausal nondetTautologyCircuit inCount == false

end Witness

#assert_std_axioms inWords_length circuit_thinks circuit_has_thought
  rebalancer_thinks rebalancer_one_thought bitCausalRow_unique
  stepKnown_unique propagateKnown_unique circuitBitCausal_unique circuitOutput_of_sat
  circuitBitCausal_thinks circuitBitCausal_one_thought circuitBitCausal_words_eq

end PanZk.Zkvm.SolanaSquared.Sovereign.BrainAbi
