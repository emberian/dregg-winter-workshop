import Dsig.Compiler.SlabKey
import Dsig.Tactics.StdAxioms
import Std.Data.HashMap

/-!
# `Dsig.Compiler.SlabMerge` — merging repeated computations, checked both ways

A circuit assembled from parts computes some values more than once: two transfers by one sender
each derive the sender's balance slot from the same address words, with the same rows and the
same hash calls on fresh words. `mergeCircuit fn c` finds such repeats and returns the circuit
with each repeated word held once, a `SlabKey.Sim` from the result to `c` and a `Cert` from `c` to
the result.

The pass is a search and is trusted in neither direction. What is checked:

* the simulation, by `SlabKey.simCheck`: `simCheck_sound` says every proof under the merged key
  is a proof of the input key's statement;
* the certificate, by `mergeCheck`: `mergeCheck_complete` says every public words the input key
  proves, the merged key proves too, so the merge makes no true statement unprovable.

`merge_equivalent`: when both check, the two keys prove the same statements.

The certificate lists each merge with its reason, in the order the pass made it, and `mergeCheck`
replays them on a union-find of the input's words, checking each reason against the merges before
it. A reason (`Merge`) is one of

* `copy`: an AND row that says two words are equal (its product side is zero and its `c` side is
  exactly the two words, unshifted);
* `defn`: two AND rows that, on the words merged so far, are equal except for one unshifted term
  of their `c` sides; the two terms' words are equal in every satisfying witness;
* `call`: two call instances of one coprocessor name and parameters on the same input words so
  far, and an output port. Their outputs are equal when the node's relation for that name and
  parameters is a function of the inputs (`Functional`). The pass and the check take `fn`, the
  coprocessors to treat as functions, and `merge_equivalent` asks `Functional` of each called
  coprocessor `fn` admits. A width-32 `arx` program is not one: its relation fixes only the low 32
  bits of each output word.

Then for each word of the merged circuit the certificate names a word of the input that holds it
(`back`), and for each of the merged circuit's rows and call instances the one of the input it is
the image of. The proof: replaying the reasons keeps "every link joins two words of one value"
for a satisfying witness `w` of the input (`Inv`), and `fun k => w (back k)` satisfies the merged
circuit.

Rows are visited in order and the visit repeats until nothing changes (a hash chain needs one visit
per link), at most `rounds` times. A circuit with lookup tables or uniform blocks is returned
unchanged with empty certificates, which `mergeCheck` does not accept. Words left unread by the
merge are still words of the result; `SlabCall.Circuit.compact` drops them.
-/

namespace Dsig.Compiler.SlabMerge

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall Dsig.Compiler.SlabKey

set_option autoImplicit false

/-- A linear form as numbers, appended to `acc`: an injective code for hashing. -/
def linCode (l : SlabLin) (acc : Array Nat) : Array Nat :=
  l.terms.foldl (fun acc t => (acc.push t.1).push (t.2.toPair.1.toNat + 256 * t.2.toPair.2.toNat))
    ((acc.push l.constWord.toNat).push l.terms.length)

def rowCode (r : SlabAndRow) : Array Nat := linCode r.c (linCode r.b (linCode r.a #[]))

def mulCode (r : SlabMul64Row) : Array Nat :=
  linCode r.hi (linCode r.lo (linCode r.rhs (linCode r.lhs #[])))

/-! ## A union-find of words -/

/-- Follow at most `fuel` links from `j`. -/
def findFuel (rep : Array Nat) : Nat → Nat → Nat
  | 0, j => j
  | fuel + 1, j =>
    let p := rep.getD j j
    if p == j then j else findFuel rep fuel p

/-- The representative of word `i`: links go to smaller indices, so the walk ends. -/
def find (rep : Array Nat) (i : Nat) : Nat := findFuel rep rep.size i

/-- Point the larger of two representatives at the smaller. -/
def union (rep : Array Nat) (a b : Nat) : Array Nat :=
  let a := find rep a
  let b := find rep b
  if a == b then rep else if a < b then rep.setIfInBounds b a else rep.setIfInBounds a b

/-! ## Merges and their reasons -/

/-- Why two words hold one value in every satisfying witness of the input. -/
inductive Merge where
  /-- AND row `row` says its two `c` words are equal. -/
  | copy (row : Nat)
  /-- AND rows `row₁` and `row₂`, renamed by the merges before, are equal but for the unshifted
  `c` terms at `pos₁` and `pos₂`; those terms' words are merged. -/
  | defn (row₁ pos₁ row₂ pos₂ : Nat)
  /-- Call instances `inst₁` and `inst₂` (block, family, instance) of one coprocessor name and
  parameters read the same words after the merges before; their output words at `port` are
  merged. -/
  | call (inst₁ inst₂ : Nat × Nat × Nat) (port : Nat)
  deriving Repr, Inhabited

/-- A completeness certificate from a key `K` to a key `K'`. -/
structure Cert where
  /-- The merges, in order, with their reasons. -/
  merges : Array Merge
  /-- For each word of `K'`, a word of `K` that holds it. -/
  back : Array Nat
  /-- For each AND row of `K'`, the row of `K` it is the image of. -/
  row : Array Nat
  /-- The same for multiplication rows. -/
  mul : Array Nat
  /-- For each call instance of `K'` in order, the instance of `K` (block, family, instance) it is
  the image of. -/
  call : Array (Nat × Nat × Nat)

/-- What the pass returns. -/
structure Merged where
  circuit : Circuit
  /-- The simulation from `circuit` to the input. -/
  sim : Sim
  /-- The certificate from the input to `circuit`. -/
  cert : Cert

/-! ## The pass -/

/-- The word a row determines and the rest of its `c` side: the largest word that occurs once,
unshifted, in `c` and nowhere else in the row. -/
def defined (r : SlabAndRow) : Option (Nat × SlabLin) :=
  let inAB (d : Nat) : Bool := r.a.terms.any (·.1 == d) || r.b.terms.any (·.1 == d)
  let cands := r.c.terms.filter fun t =>
    t.2 == SlabShiftOp.id && (r.c.terms.filter (·.1 == t.1)).length == 1 && !inAB t.1
  match cands.foldl (fun best t => match best with
      | none => some t.1
      | some b => some (max b t.1)) (none : Option Nat) with
  | none => none
  | some d => some (d, ⟨r.c.constWord, r.c.terms.filter (·.1 != d)⟩)

/-- The word a row equates its determined word with: the row's product side is zero and the
rest of its `c` side is one unshifted word. -/
def copyOf (r : SlabAndRow) (c' : SlabLin) : Option Nat :=
  let zero (l : SlabLin) : Bool := l.terms.isEmpty && l.constWord == 0
  if (zero r.a || zero r.b) && c'.constWord == 0 then
    match c'.terms with
    | [(y, .id)] => some y
    | _ => none
  else none

/-- One visit of the rows: merge the two words of a row that says they are equal, and the words
of rows that determine them the same way; each merge is appended to `log`. -/
def rowPass (rows : Array SlabAndRow) (rep : Array Nat) (log : Array Merge) :
    Array Nat × Array Merge × Bool := Id.run do
  let mut rep := rep
  let mut log := log
  let mut seen : Std.HashMap (Array Nat) (Nat × Nat × Nat) := {}
  let mut changed := false
  let mut j := 0
  for r in rows do
    let r' := renRow (find rep) r
    match defined r' with
    | none => pure ()
    | some (d, c') =>
      match copyOf r' c' with
      | some y =>
        if find rep y != find rep d then
          rep := union rep y d
          log := log.push (.copy j)
          changed := true
      | none =>
        let k := r'.c.terms.findIdx (·.1 == d)
        let code := linCode c' (linCode r'.b (linCode r'.a #[]))
        match seen[code]? with
        | none => seen := seen.insert code (j, k, d)
        | some (j0, k0, d0) =>
          if find rep d0 != find rep d then
            rep := union rep d0 d
            log := log.push (.defn j0 k0 j k)
            changed := true
    j := j + 1
  return (rep, log, changed)

/-- One visit of the calls: merge the outputs of instances with one name, parameters and inputs,
for the coprocessors `fn` admits. -/
def callPass (fn : String → List UInt8 → Bool) (calls : List CallBlock) (rep : Array Nat)
    (log : Array Merge) : Array Nat × Array Merge × Bool := Id.run do
  let mut rep := rep
  let mut log := log
  let mut seen : Std.HashMap (String × List UInt8 × List Nat) ((Nat × Nat × Nat) × List Nat) := {}
  let mut changed := false
  let mut bi := 0
  for b in calls do
    if fn b.co.tag b.co.params then
      let mut fi := 0
      for f in b.families do
        for r in [0:f.count] do
          let ins := (f.inWords r).map (find rep)
          match seen[(b.co.tag, b.co.params, ins)]? with
          | none => seen := seen.insert (b.co.tag, b.co.params, ins) ((bi, fi, r), f.outWords r)
          | some (t0, outs0) =>
            for ((x, y), p) in (outs0.zip (f.outWords r)).zipIdx do
              if find rep x != find rep y then
                rep := union rep x y
                log := log.push (.call t0 (bi, fi, r) p)
                changed := true
        fi := fi + 1
    bi := bi + 1
  return (rep, log, changed)

/-- How many times the rows and calls are visited at most. -/
def rounds : Nat := 256

/-- The circuit with repeated computations held once, the simulation from it to `c`, and the
certificate from `c` to it. Call outputs are merged only for the coprocessors `fn` admits. -/
def mergeCircuit (fn : String → List UInt8 → Bool) (c : Circuit) : Merged := Id.run do
  if !(c.base.shoutTables.isEmpty && c.base.shoutReads.isEmpty && c.base.blocks.isEmpty) then
    return ⟨c, ⟨#[], #[], #[], #[]⟩, ⟨#[], #[], #[], #[], #[]⟩⟩
  let n := c.base.numWords
  let rows := c.base.andRows.toArray
  let mut rep := Array.range n
  let mut log : Array Merge := #[]
  for _ in [0:rounds] do
    let (rep1, log1, ch1) := rowPass rows rep log
    let (rep2, log2, ch2) := callPass fn c.calls rep1 log1
    rep := (Array.range n).map (find rep2)
    log := log2
    if !(ch1 || ch2) then break
  -- Representatives keep their order.
  let mut rank : Array Nat := Array.replicate n 0
  let mut back : Array Nat := #[]
  for i in [0:n] do
    if rep.getD i i == i then
      rank := rank.setIfInBounds i back.size
      back := back.push i
  let word : Array Nat := (Array.range n).map fun i => rank.getD (rep.getD i i) 0
  let s : Nat → Nat := fun i => word.getD i 0
  -- AND rows, each distinct row once.
  let mut outRows : Array SlabAndRow := #[]
  let mut rowAt : Std.HashMap (Array Nat) Nat := {}
  let mut rowMap : Array Nat := #[]
  let mut rowFrom : Array Nat := #[]
  let mut j := 0
  for r in rows do
    let r' := renRow s r
    let code := rowCode r'
    match rowAt[code]? with
    | some i => rowMap := rowMap.push i
    | none =>
      rowAt := rowAt.insert code outRows.size
      rowMap := rowMap.push outRows.size
      outRows := outRows.push r'
      rowFrom := rowFrom.push j
    j := j + 1
  -- Multiplication rows likewise.
  let mut outMuls : Array SlabMul64Row := #[]
  let mut mulAt : Std.HashMap (Array Nat) Nat := {}
  let mut mulMap : Array Nat := #[]
  let mut mulFrom : Array Nat := #[]
  j := 0
  for r in c.base.mulRows do
    let r' := renMul s r
    let code := mulCode r'
    match mulAt[code]? with
    | some i => mulMap := mulMap.push i
    | none =>
      mulAt := mulAt.insert code outMuls.size
      mulMap := mulMap.push outMuls.size
      outMuls := outMuls.push r'
      mulFrom := mulFrom.push j
    j := j + 1
  -- Calls: per block, each distinct instance once.
  let mut outCalls : Array CallBlock := #[]
  let mut callMap : Array (Nat × Nat × Nat) := #[]
  let mut callFrom : Array (Nat × Nat × Nat) := #[]
  for b in c.calls do
    let bi := outCalls.size
    let mut fams : Array Family := #[]
    let mut famAt : Std.HashMap (List Nat × List Nat) Nat := {}
    let mut fi := 0
    for f in b.families do
      for r in [0:f.count] do
        let ins := (f.inWords r).map s
        let outs := (f.outWords r).map s
        match famAt[(ins, outs)]? with
        | some i => callMap := callMap.push (bi, i, 0)
        | none =>
          famAt := famAt.insert (ins, outs) fams.size
          callMap := callMap.push (bi, fams.size, 0)
          callFrom := callFrom.push (bi, fi, r)
          fams := fams.push (Family.one ins outs)
      fi := fi + 1
    outCalls := outCalls.push ⟨b.co, fams.toList⟩
  let base : SlabCircuit :=
    { numWords := back.size, pubIoWords := c.base.pubIoWords.map s, andRows := outRows.toList,
      mulRows := outMuls.toList }
  return ⟨⟨base, outCalls.toList⟩, ⟨word, rowMap, mulMap, callMap⟩,
    ⟨log, back, rowFrom, mulFrom, callFrom⟩⟩

/-! ## The check of a completeness certificate -/

/-- A linear form that is the constant zero. -/
def zeroLin (l : SlabLin) : Bool := l.terms.isEmpty && l.constWord == 0

/-- The two words a reason merges, if it holds of `K` with the merges so far `rep`. `rows` is
`K.base.andRows.toArray`. -/
def justify (fn : String → List UInt8 → Bool) (K : Key) (rows : Array SlabAndRow)
    (rep : Array Nat) : Merge → Option (Nat × Nat)
  | .copy j =>
    match rows[j]? with
    | some r =>
      match r.c.terms with
      | [(x, ox), (y, oy)] =>
        if (zeroLin r.a || zeroLin r.b) && r.c.constWord == 0 && ox == .id && oy == .id then
          some (x, y)
        else none
      | _ => none
    | none => none
  | .defn j₁ k₁ j₂ k₂ =>
    match rows[j₁]?, rows[j₂]? with
    | some r₁, some r₂ =>
      let r₁ := renRow (find rep) r₁
      let r₂ := renRow (find rep) r₂
      match r₁.c.terms[k₁]?, r₂.c.terms[k₂]? with
      | some (x, ox), some (y, oy) =>
        if ox == .id && oy == .id && r₁.a == r₂.a && r₁.b == r₂.b &&
            r₁.c.constWord == r₂.c.constWord && r₁.c.terms.eraseIdx k₁ == r₂.c.terms.eraseIdx k₂ then
          some (x, y)
        else none
      | _, _ => none
    | _, _ => none
  | .call t₁ t₂ p =>
    match instAt K t₁, instAt K t₂ with
    | some (tag, ps, i₁, o₁), some (tag₂, ps₂, i₂, o₂) =>
      if tag == tag₂ && ps == ps₂ && fn tag ps && i₁.map (find rep) == i₂.map (find rep) then
        match o₁[p]?, o₂[p]? with
        | some x, some y => some (x, y)
        | _, _ => none
      else none
    | _, _ => none

/-- Replay the merges from `rep`, each checked against the ones before it. -/
def replay (fn : String → List UInt8 → Bool) (K : Key) (rows : Array SlabAndRow) :
    List Merge → Array Nat → Option (Array Nat)
  | [], rep => some rep
  | m :: ms, rep =>
    match justify fn K rows rep m with
    | some (x, y) => replay fn K rows ms (union rep x y)
    | none => none

/-- The check of a completeness certificate `m` from `K` to `K'`, where `word` sends each word of
`K` to its word in `K'`: the merges replay; `K'` has no lookup reads and no uniform blocks; its
public words are `K`'s under `word`; each of its rows and call instances is the image under `word`
of the one of `K` the certificate names; and every word of `K` those read is merged with the word
`back` names for its image. -/
def mergeCheck (fn : String → List UInt8 → Bool) (K K' : Key) (word : Array Nat) (m : Cert) :
    Bool :=
  let σ : Nat → Nat := fun i => word.getD i 0
  let rows := K.base.andRows.toArray
  let muls := K.base.mulRows.toArray
  match replay fn K rows m.merges.toList (Array.range K.base.numWords) with
  | none => false
  | some rep =>
    let held (i : Nat) : Bool := find rep (m.back.getD (σ i) 0) == find rep i
    K'.base.shoutReads.isEmpty && K'.base.blocks.isEmpty &&
      K'.base.pubIoWords == K.base.pubIoWords.map σ && K.base.pubIoWords.all held &&
      placed (fun r' j => match rows[j]? with
        | some r => renRow σ r == r' && (rowWords r).all held
        | none => false) K'.base.andRows m.row &&
      placed (fun r' j => match muls[j]? with
        | some r => renMul σ r == r' && (mulWords r).all held
        | none => false) K'.base.mulRows m.mul &&
      placed (fun t' i => match instAt K i with
        | some t => renInst σ t == t' && (t.2.2.1 ++ t.2.2.2).all held
        | none => false) K'.instances m.call

/-- Both checks of a run of the pass on `c`. -/
def Merged.checks (fn : String → List UInt8 → Bool) (c : Circuit) (m : Merged) : Bool :=
  simCheck (Circuit.key m.circuit) (Circuit.key c) m.sim &&
    mergeCheck fn (Circuit.key c) (Circuit.key m.circuit) m.sim.word m.cert

/-! ## Completeness -/

/-- The node's relation for `tag` and `params` determines the outputs from the inputs. -/
def Functional (R : Rels) (tag : String) (params : List UInt8) : Prop :=
  ∀ i o o', R tag params i o → R tag params i o' → o = o'

/-- A coprocessor of `c` whose relation is a function is `Functional` under relations that agree
with `c`'s. -/
theorem functional_of_agrees {R : Rels} {c : Circuit} (hR : Agrees R c) {b : CallBlock}
    (hb : b ∈ c.calls) (hf : ∀ i o o', b.co.Rel i o → b.co.Rel i o' → o = o') :
    Functional R b.co.tag b.co.params :=
  fun i o o' h h' => hf i o o' ((hR b hb i o).1 h) ((hR b hb i o').1 h')

/-- Every link of `rep` joins two words of one value under `w`. -/
def Inv (w : Nat → Word) (rep : Array Nat) : Prop := ∀ i, w (rep.getD i i) = w i

theorem findFuel_val {w : Nat → Word} {rep : Array Nat} (h : Inv w rep) :
    ∀ fuel j, w (findFuel rep fuel j) = w j
  | 0, _ => rfl
  | fuel + 1, j => by
    unfold findFuel
    dsimp only
    split
    · rfl
    · rw [findFuel_val h fuel]; exact h j

theorem find_val {w : Nat → Word} {rep : Array Nat} (h : Inv w rep) (i : Nat) :
    w (find rep i) = w i :=
  findFuel_val h _ i

theorem find_comp {w : Nat → Word} {rep : Array Nat} (h : Inv w rep) :
    (fun i => w (find rep i)) = w :=
  funext (find_val h)

theorem inv_range (w : Nat → Word) (n : Nat) : Inv w (Array.range n) := by
  intro i
  by_cases hi : i < n <;> simp [Array.getD_eq_getD_getElem?, hi]

theorem getD_setIfInBounds (rep : Array Nat) (a b i : Nat) :
    (rep.setIfInBounds b a).getD i i = if b = i ∧ b < rep.size then a else rep.getD i i := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hb : b = i
  · subst hb
    by_cases hs : b < rep.size <;> simp [hs]
  · simp [hb]

theorem inv_union {w : Nat → Word} {rep : Array Nat} (h : Inv w rep) {a b : Nat}
    (hab : w a = w b) : Inv w (union rep a b) := by
  have he : w (find rep a) = w (find rep b) := by rw [find_val h, find_val h, hab]
  unfold union
  dsimp only
  split
  · exact h
  · split
    · intro i
      rw [getD_setIfInBounds]
      split
      · next hi => rw [← hi.1, he]
      · exact h i
    · intro i
      rw [getD_setIfInBounds]
      split
      · next hi => rw [← hi.1, he]
      · exact h i

theorem foldl_xor_out (g : Nat × SlabShiftOp → Word) :
    ∀ (l : List (Nat × SlabShiftOp)) (a b : Word),
      l.foldl (fun acc t => acc ^^^ g t) (a ^^^ b) = l.foldl (fun acc t => acc ^^^ g t) a ^^^ b
  | [], _, _ => rfl
  | t :: l, a, b => by
    simp only [List.foldl_cons]
    rw [show a ^^^ b ^^^ g t = a ^^^ g t ^^^ b by
      rw [BitVec.xor_assoc, BitVec.xor_comm b, ← BitVec.xor_assoc], foldl_xor_out g l]

theorem foldl_xor_erase (g : Nat × SlabShiftOp → Word) :
    ∀ (l : List (Nat × SlabShiftOp)) (k : Nat) (t : Nat × SlabShiftOp) (a : Word), l[k]? = some t →
      l.foldl (fun acc t => acc ^^^ g t) a =
        (l.eraseIdx k).foldl (fun acc t => acc ^^^ g t) a ^^^ g t
  | [], _, _, _, h => by simp at h
  | s :: l, 0, t, a, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.foldl_cons, List.eraseIdx_cons_zero]
    exact foldl_xor_out g l a _
  | s :: l, k + 1, t, a, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.foldl_cons, List.eraseIdx_cons_succ]
    exact foldl_xor_erase g l k t _ h

/-- A form is its unshifted term at `k` plus the rest. -/
theorem eval_erase {l : SlabLin} {k x : Nat} (h : l.terms[k]? = some (x, .id)) (w : Nat → Word) :
    l.eval w = (⟨l.constWord, l.terms.eraseIdx k⟩ : SlabLin).eval w ^^^ w x := by
  unfold SlabLin.eval
  rw [foldl_xor_erase _ l.terms k _ l.constWord h]
  rfl

theorem zeroLin_eval {l : SlabLin} (h : zeroLin l = true) (w : Nat → Word) : l.eval w = 0 := by
  obtain ⟨c, ts⟩ := l
  simp only [zeroLin, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem instAt_block {k : Key} {t : Nat × Nat × Nat} {i : Inst} (h : instAt k t = some i) :
    ∃ b ∈ k.calls, b.tag = i.1 ∧ b.params = i.2.1 := by
  unfold instAt at h
  split at h
  · cases h
  · next b hb =>
    split at h
    · cases h
    · split at h
      · cases h
        exact ⟨b, List.mem_of_getElem? hb, rfl, rfl⟩
      · cases h

theorem row_of_get {K : Key} {pubIo : List Word} {R : Rels} {w : Nat → Word}
    (hw : K.Sat R pubIo w) {j : Nat} {r : SlabAndRow} (hj : K.base.andRows.toArray[j]? = some r) :
    r.Sat w :=
  hw.1.2.2.1 r (List.mem_append_right _ (List.mem_of_getElem? (by simpa using hj)))

/-- **Each checked reason joins two words of one value**, in every satisfying witness `w` of `K`
for which the merges so far join words of one value. -/
theorem justify_val {R : Rels} {fn : String → List UInt8 → Bool} {K : Key}
    (hfn : ∀ b ∈ K.calls, fn b.tag b.params = true → Functional R b.tag b.params)
    {pubIo : List Word} {w : Nat → Word} (hw : K.Sat R pubIo w) {rep : Array Nat}
    (hinv : Inv w rep) {m : Merge} {x y : Nat}
    (h : justify fn K K.base.andRows.toArray rep m = some (x, y)) : w x = w y := by
  cases m with
  | copy j =>
    simp only [justify] at h
    split at h
    · next r hr =>
      split at h
      · next x' ox y' oy hterms =>
        split at h
        · next hc =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨⟨hz, hc0⟩, rfl⟩, rfl⟩ := hc
          have hs := row_of_get hw hr
          have hab : r.a.eval w &&& r.b.eval w = 0 := by
            rcases hz with hz | hz <;> simp [zeroLin_eval hz]
          have hcv : r.c.eval w = w x' ^^^ w y' := by
            unfold SlabLin.eval
            rw [hterms, hc0]
            simp [SlabShiftOp.eval]
          unfold SlabAndRow.Sat at hs
          rw [hab, hcv] at hs
          have hs' : w x' ^^^ w y' = 0 := by simpa using hs
          exact BitVec.xor_eq_zero_iff.mp hs'
        · cases h
      · cases h
    · cases h
  | defn j₁ k₁ j₂ k₂ =>
    simp only [justify] at h
    split at h
    · next r₁ r₂ h₁ h₂ =>
      split at h
      · next x' ox y' oy hx hy =>
        split at h
        · next hc =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, ha⟩, hb⟩, hk⟩, he⟩ := hc
          have s₁ : (renRow (find rep) r₁).Sat w :=
            (renRow_sat _ r₁ w).2 (by rw [find_comp hinv]; exact row_of_get hw h₁)
          have s₂ : (renRow (find rep) r₂).Sat w :=
            (renRow_sat _ r₂ w).2 (by rw [find_comp hinv]; exact row_of_get hw h₂)
          unfold SlabAndRow.Sat at s₁ s₂
          rw [eval_erase hx, hk, he, ha, hb] at s₁
          rw [eval_erase hy] at s₂
          have := s₁.trans s₂.symm
          exact (BitVec.xor_right_inj _).mp ((BitVec.xor_right_inj _).mp this)
        · cases h
      · cases h
    · cases h
  | call t₁ t₂ p =>
    simp only [justify] at h
    split at h
    · next tag ps i₁ o₁ tag₂ ps₂ i₂ o₂ h₁ h₂ =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨⟨rfl, rfl⟩, hf⟩, hi⟩ := hc
        split at h
        · next x' y' hx hy =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨b, hb, hbt, hbp⟩ := instAt_block h₁
          have hfun : Functional R tag ps := by
            have := hfn b hb (by rw [hbt, hbp]; exact hf)
            rw [hbt, hbp] at this
            exact this
          have hR₁ := (calls_sat_iff R K w).1 hw.2 _ (instAt_mem h₁)
          have hR₂ := (calls_sat_iff R K w).1 hw.2 _ (instAt_mem h₂)
          have hin : i₁.map w = i₂.map w := by
            have := congrArg (List.map w) hi
            simp only [List.map_map, Function.comp_def] at this
            rwa [find_comp hinv] at this
          simp only at hR₁ hR₂
          rw [hin] at hR₁
          have hout := hfun _ _ _ hR₁ hR₂
          have := congrArg (·[p]?) hout
          simp only [List.getElem?_map, hx, hy, Option.map_some, Option.some.injEq] at this
          exact this
        · cases h
      · cases h
    · cases h

theorem replay_inv {R : Rels} {fn : String → List UInt8 → Bool} {K : Key}
    (hfn : ∀ b ∈ K.calls, fn b.tag b.params = true → Functional R b.tag b.params)
    {pubIo : List Word} {w : Nat → Word} (hw : K.Sat R pubIo w) :
    ∀ (ms : List Merge) (rep rep' : Array Nat), Inv w rep →
      replay fn K K.base.andRows.toArray ms rep = some rep' → Inv w rep'
  | [], rep, rep', hinv, h => by
    simp only [replay, Option.some.injEq] at h
    exact h ▸ hinv
  | m :: ms, rep, rep', hinv, h => by
    simp only [replay] at h
    split at h
    · next x y hj =>
      exact replay_inv hfn hw ms _ rep' (inv_union hinv (justify_val hfn hw hinv hj)) h
    · cases h

/-- **A checked completeness certificate is a refinement the other way.** Every satisfying
witness `w` of `K` gives the satisfying witness `fun k => w (m.back.getD k 0)` of `K'` for the
same public words. Who discharges `hfn`: the node, for each coprocessor its relations `R` name
and `fn` admits (`functional_of_agrees` from a circuit's own relation). -/
theorem mergeCheck_complete (R : Rels) (fn : String → List UInt8 → Bool) (K K' : Key)
    (word : Array Nat) (m : Cert)
    (hfn : ∀ b ∈ K.calls, fn b.tag b.params = true → Functional R b.tag b.params)
    (h : mergeCheck fn K K' word m = true) : Refines (K.proves R) (K'.proves R) := by
  intro p ⟨w, hw⟩
  unfold mergeCheck at h
  dsimp only at h
  split at h
  · cases h
  · next rep hrep =>
    have hinv := replay_inv hfn hw _ _ rep (inv_range w _) hrep
    simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨hrd0, hblk⟩, hpub⟩, hpubh⟩, hrow⟩, hmul⟩, hcall⟩ := h
    have held : ∀ i, find rep (m.back.getD (word.getD i 0) 0) = find rep i →
        w (m.back.getD (word.getD i 0) 0) = w i := fun i hi => by
      rw [← find_val hinv, hi, find_val hinv]
    obtain ⟨⟨hlen, hpubw, hand, hmulw, _⟩, hcalls⟩ := hw
    refine ⟨fun k => w (m.back.getD k 0), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hlen, hpub, List.length_map]
    · intro k hk hkw
      have hkw' : k < K.base.pubIoWords.length := by simpa [hpub] using hkw
      have e : K'.base.pubIoWords[k] = word.getD (K.base.pubIoWords[k]) 0 := by
        simp only [hpub, List.getElem_map]
      simp only [e]
      rw [held _ (hpubh _ (List.getElem_mem hkw'))]
      exact hpubw k hk hkw'
    · intro r' hr'
      have hr'' : r' ∈ K'.base.andRows := by simpa [SlabCircuit.allAndRows, hblk] using hr'
      obtain ⟨j, hj⟩ := placed_spec hrow r' hr''
      split at hj
      · next r hr =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hj
        obtain ⟨rfl, hh⟩ := hj
        rw [renRow_sat]
        exact (row_sat_congr fun i hi => (held i (hh i hi)).symm).1
          (hand r (List.mem_append_right _ (List.mem_of_getElem? (by simpa using hr))))
      · cases hj
    · intro r' hr'
      obtain ⟨j, hj⟩ := placed_spec hmul r' hr'
      split at hj
      · next r hr =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hj
        obtain ⟨rfl, hh⟩ := hj
        rw [renMul_sat]
        exact (mul_sat_congr fun i hi => (held i (hh i hi)).symm).1
          (hmulw r (List.mem_of_getElem? (by simpa using hr)))
      · cases hj
    · intro rd hrd
      simp [SlabCircuit.allShoutReads, hblk, hrd0] at hrd
    · refine (calls_sat_iff R K' _).2 fun t' ht' => ?_
      obtain ⟨i, hi⟩ := placed_spec hcall t' ht'
      split at hi
      · next t ht =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hi
        obtain ⟨rfl, hh⟩ := hi
        have hR := (calls_sat_iff R K w).1 hcalls t (instAt_mem ht)
        have e₁ : (t.2.2.1.map fun i => word.getD i 0).map (fun k => w (m.back.getD k 0)) =
            t.2.2.1.map w := by
          rw [List.map_map]
          exact List.map_congr_left fun i hi => held i (hh i (List.mem_append_left _ hi))
        have e₂ : (t.2.2.2.map fun i => word.getD i 0).map (fun k => w (m.back.getD k 0)) =
            t.2.2.2.map w := by
          rw [List.map_map]
          exact List.map_congr_left fun i hi => held i (hh i (List.mem_append_right _ hi))
        simp only [renInst, e₁, e₂]
        exact hR
      · cases hi

/-- **The merged key proves exactly the input key's statements** when both of its certificates
check. Who discharges `hfn`: the caller that chose `fn`, for each coprocessor of `c` it admits
(`functional_of_agrees` when `R` agrees with `c`). -/
theorem merge_equivalent (R : Rels) (fn : String → List UInt8 → Bool) (c : Circuit)
    (hfn : ∀ b ∈ c.calls, fn b.co.tag b.co.params = true → Functional R b.co.tag b.co.params)
    (h : (mergeCircuit fn c).checks fn c = true) :
    Equivalent ((Circuit.key (mergeCircuit fn c).circuit).proves R) ((Circuit.key c).proves R) := by
  unfold Merged.checks at h
  obtain ⟨hs, hm⟩ := Bool.and_eq_true_iff.1 h
  have hfn' : ∀ b ∈ (Circuit.key c).calls, fn b.tag b.params = true →
      Functional R b.tag b.params := by
    intro b hb
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
    exact hfn b0 hb0
  exact (equivalent_iff _ _).2
    ⟨simCheck_sound R _ _ _ hs, mergeCheck_complete R fn _ _ _ _ hfn' hm⟩

#assert_std_axioms mergeCheck_complete merge_equivalent functional_of_agrees

/-! ## Small cases

`SlabKey.Small.twice` computes `w0 & w1` into two words; the pass holds it once and both of its
certificates check. -/

/-- No coprocessor is treated as a function. -/
def noFns : String → List UInt8 → Bool := fun _ _ => false

def twiceCircuit : Circuit := ⟨SlabKey.Small.twice.base, []⟩

#guard (mergeCircuit noFns twiceCircuit).checks noFns twiceCircuit
#guard (mergeCircuit noFns twiceCircuit).circuit.base.numWords == 3
#guard (mergeCircuit noFns twiceCircuit).circuit.base.andRows.length == 2

/-- Word 2 is said to equal word 0, then both `w0 & w1` and `w2 & w1` are computed. -/
def copyCircuit : Circuit :=
  ⟨{ numWords := 5, pubIoWords := [0, 1],
     andRows := [SlabAndRow.eqLin (SlabLin.word 2) (SlabLin.word 0), SlabKey.Small.andRow 0 1 3,
       SlabKey.Small.andRow 2 1 4] }, []⟩

#guard (mergeCircuit noFns copyCircuit).checks noFns copyCircuit
#guard (mergeCircuit noFns copyCircuit).circuit.base.numWords == 3

/-- Two instances of a coprocessor named `copy` on word 0, into words 1 and 2. -/
def callCircuit : Circuit :=
  ⟨{ numWords := 3, pubIoWords := [0, 1, 2], andRows := [] },
   [⟨⟨"copy", [], 1, 1, fun i o => o = i⟩, [Family.one [0] [1], Family.one [0] [2]]⟩]⟩

def copyFn : String → List UInt8 → Bool := fun tag _ => tag == "copy"

#guard (mergeCircuit copyFn callCircuit).checks copyFn callCircuit
#guard (mergeCircuit copyFn callCircuit).circuit.base.numWords == 2
#guard (mergeCircuit noFns callCircuit).checks noFns callCircuit
#guard (mergeCircuit noFns callCircuit).circuit.base.numWords == 3

end Dsig.Compiler.SlabMerge
