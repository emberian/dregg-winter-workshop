-- SPDX-License-Identifier: AGPL-3.0-or-later
import Std.Data.HashMap
import Dreggference.Evm.LowerStatement
import PanZk.Keccak.KeccakCall
import Dsig.Compiler.SlabLinElim

/-!
# A path template's circuit as a function of the code and the path's shape

`pathKey feats code sh` is the circuit of one path of the frame that runs `code`: `trace` lifts
the code from its first instruction on the code's own instruction table (`codeTable`) along the
words the shape gives (`Shape.steps`), the path of the lifted tree along the shape's branch
directions is planned (`specOf`) and lowered (`lowerPath`), and the lowered circuit becomes a key
(`keyOf`): each Keccak-f permutation is a call of the `keccak-f1600` coprocessor instead of 600
rows and 625 words (`KeccakCall.liftKeccak`), then linear elimination with compaction
(`SlabLinElim.elimCompact`) removes the words that are linear in others, so a published output
is published from the word its gadget computes instead of through four equality rows. Where the
lift, the walk or the path's ending does not go through, the key is `noKey`, a circuit no witness
satisfies.

`pathKey_sound` holds for every code and every shape. Its proof takes the lift, the walk and the
plan apart as values of the computed `pathPlan`; the kernel evaluates no code and no lifter, so
no per-contract proof term exists: a receiver that knows the code (by its hash) and the shape
recomputes `pathKey` with the compiled function and checks the proof against it.

## The shape

What `trace` reads of an execution (`Steps`) is, per instruction `n` of the frame: the stack
words at the positions where the lifter needs a literal (`litPositions`: the offsets and lengths
of memory instructions, jump targets, a `JUMPI`'s condition, an `EXP`'s exponent, a call's four
memory operands, a creation's init-code range, the two operands of `RETURN` and `REVERT`), and
after a call the length of its return data. A shape is those words as a sparse table, the
lifter's fuel, and the directions of the branches the traced tree still has (a
`RETURNDATACOPY`'s bounds check). Where an operand is a literal of the code, its word is the
code's and is ignored; where it is an expression, the tree carries the guard that the expression
has the word. Only whether a `JUMPI`'s condition is zero and how many bytes an `EXP`'s exponent
has are read of those two words, so `Shape.ofRuns` keeps only that, and two runs along the same
path of the same code have the same shape however their amounts and addresses differ.
-/

namespace Dreggference.Evm.Sym
open Jaune
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256
set_option autoImplicit false

/-! ## The code's instruction table -/

/-- The instruction table of a code: its decoded instructions, instruction starts and bytes. -/
def codeTable (code : ByteArray) : Code := Code.ofBytes (Nat.log2 code.size + 1) code.data.toList

theorem codeTable_len (code : ByteArray) :
    code.data.toList.length ≤ 2 ^ (Nat.log2 code.size + 1) := by
  rw [Array.length_toList]
  exact Nat.le_of_lt Nat.lt_log2_self

/-- **The table reads the code**, for every code. -/
theorem codeTable_reads (code : ByteArray) :
    Reads code (codeTable code).getOp (codeTable code).jumpOk :=
  ⟨fun pc => Code.getOp_eq _ _ (codeTable_len code) pc,
   fun d h => Code.jumpable _ _ (codeTable_len code) d h⟩

theorem codeTable_bytes (code : ByteArray) : (codeTable code).Bytes code :=
  Code.bytes_ofBytes _ _ (codeTable_len code)

/-- What the lifter assumes of a frame that runs `code` at a fork with the extensions `feats`. -/
def keyCfg (feats : List Feature) (code : ByteArray) : Cfg :=
  { features := feats, code := some (codeTable code) }

theorem keyCfg_holds {feats : List Feature} {ctx : CallContext}
    (hf : ∀ f ∈ feats, f.get ctx.block.rules.opcodes = true) :
    (keyCfg feats ctx.code).Holds ctx := by
  refine ⟨hf, ?_, ?_, ?_⟩
  · intro _ h; simp [keyCfg] at h
  · intro _ h; simp [keyCfg] at h
  · intro c h
    simp only [keyCfg, Option.some.injEq] at h
    subst h
    exact codeTable_bytes ctx.code

/-! ## The shape -/

/-- The words `trace` reads of one execution, the fuel, and the directions of the traced tree's
branches. -/
structure Shape where
  fuel : Nat
  /-- `((n, p), v)`: before instruction `n`, the stack word at position `p` is `v`. -/
  words : List ((Nat × Nat) × Nat)
  /-- `(n, l)`: after instruction `n` (a call), the return data has `l` bytes. -/
  rds : List (Nat × Nat)
  dirs : List Bool
  deriving DecidableEq, Repr, Hashable

/-- The shape's words as `trace` reads them; zero where the shape has none. -/
def Shape.steps (sh : Shape) : Steps :=
  let m : Std.HashMap (Nat × Nat) Nat := Std.HashMap.ofList sh.words
  let r : Std.HashMap Nat Nat := Std.HashMap.ofList sh.rds
  { word := fun n p => m.getD (n, p) 0, rdsize := fun n => r.getD n 0 }

/-- The stack positions an instruction needs as literals in `trace` (`conc`, `litOf`, `taken`,
the `EXP` size). -/
def litPositions : Jaune.Op → List Nat
  | .halt h => haltLits h
  | .jump .jump => [0]
  | .jump .jumpi => [0, 1]
  | .jump .jumpdest => []
  | .next (.plain .exp) => [1]
  | .next (.plain op) => plainLits op
  | .next (.message x) =>
    match callArity x with
    | some m => [m - 4, m - 3, m - 2, m - 1]
    | none => match createArity x with
      | some _ => [1, 2]
      | none => []
  | .next _ => []

/-- The word a shape keeps for an operand: of a `JUMPI`'s condition whether it is zero, of an
`EXP`'s exponent its byte length (the least word with that many bytes), of anything else the word. -/
def keptWord (op : Jaune.Op) (p v : Nat) : Nat :=
  match op, p with
  | .jump .jumpi, 1 => if v % W = 0 then 0 else 1
  | .next (.plain .exp), 1 => let n := byteLen (v % W); if n = 0 then 0 else 256 ^ (n - 1)
  | _, _ => v

/-- The shape of the run given by the running frame before each instruction (`frameSteps`):
every operand word `trace` reads, the return data length after every call, fuel for every
instruction, and the branch directions `dirs`. -/
def Shape.ofRuns (rs : Array Frame.Running) (dirs : List Bool) : Shape := Id.run do
  let mut words : Array ((Nat × Nat) × Nat) := #[]
  let mut rds : Array (Nat × Nat) := #[]
  for i in [0:rs.size] do
    let some r := rs[i]? | continue
    let some op := r.getOp | continue
    for p in litPositions op do
      let v := ((r.state.machine.stack[p]?).map (·.toNat)).getD 0
      words := words.push ((i, p), keptWord op p v)
    if let .next (.message _) := op then
      let l := ((rs[i + 1]?).map (·.state.machine.returnData.length)).getD 0
      rds := rds.push (i, l)
  return { fuel := rs.size + 1, words := words.toList, rds := rds.toList, dirs }

/-! ## The plan and the key -/

/-- What the key is built from: the traced tree, the path's conditions, the path, its circuit spec
and its ending. -/
structure PathPlan where
  tree : Tree
  conds : List (Expr × Bool)
  path : Tree
  spec : PathSpec
  ending : Ending
  data : Data
  len : Nat

/-- Lift `code` from its first instruction along the shape, walk the shape's directions and plan
the path; `none` where one of them does not go through. -/
def pathPlan (feats : List Feature) (code : ByteArray) (sh : Shape) : Option PathPlan :=
  match trace (keyCfg feats code) (codeTable code).getOp (codeTable code).jumpOk sh.steps sh.fuel
      .entry with
  | .error _ => none
  | .ok t =>
    match t.walk sh.dirs with
    | none => none
    | some (cs, t') =>
      match t'.ends with
      | none => none
      | some (o, d, n) => some ⟨t, cs, t', specOf cs t', o, d, n⟩

theorem pathPlan_spec {feats : List Feature} {code : ByteArray} {sh : Shape} {p : PathPlan}
    (h : pathPlan feats code sh = some p) :
    trace (keyCfg feats code) (codeTable code).getOp (codeTable code).jumpOk sh.steps sh.fuel .entry =
        .ok p.tree ∧ p.tree.walk sh.dirs = some (p.conds, p.path) ∧
      p.path.ends = some (p.ending, p.data, p.len) ∧ p.spec = specOf p.conds p.path := by
  unfold pathPlan at h
  split at h
  · cases h
  · rename_i t ht
    split at h
    · cases h
    · rename_i cs t' hw
      split at h
      · cases h
      · rename_i o d n he
        cases h
        exact ⟨ht, hw, he, rfl⟩

/-- A circuit no witness satisfies: one row that says `0 = 1`. -/
def noKey : SlabCircuit :=
  SlabM.build (emitRow (SlabAndRow.eqLin (SlabLin.const 0#64) (SlabLin.const 1#64)))

theorem noKey_unsat (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) : ¬ noKey.Sat pubIo w := by
  intro hs
  have hspec : SlabSoundPub w (emitRow (SlabAndRow.eqLin (SlabLin.const 0#64) (SlabLin.const 1#64)))
      (fun _ => []) (fun _ => (SlabAndRow.eqLin (SlabLin.const 0#64) (SlabLin.const 1#64)).Sat w) :=
    ⟨fun s => by simp only [emitRow_pubIoRev, List.append_nil], emitRow_sound w _⟩
  have h := (SlabM.run_sound hspec hs).2
  rw [eqLin_sat_iff, eval_const, eval_const] at h
  exact absurd h (by decide)

/-- **A lowered circuit as a key**: its Keccak-f permutations as calls (`KeccakCall.liftKeccak`),
then linear elimination and compaction (`SlabLinElim.elimCompact`; where elimination refuses, the
lifted circuit as it is); `noKey` where the lift refuses. -/
def keyOf (c : SlabCircuit) : Dsig.Compiler.SlabCall.Circuit :=
  match PanZk.Keccak.KeccakCall.liftKeccak c with
  | none => ⟨noKey, []⟩
  | some c1 => match Dsig.Compiler.SlabLinElim.elimCompact [] c1 with
    | some (c2, _) => c2
    | none => c1

theorem elim_calls {keep : List Nat} {c c' : Dsig.Compiler.SlabCall.Circuit}
    (h : Dsig.Compiler.SlabLinElim.elim keep c = some c') : c'.calls = c.calls := by
  unfold Dsig.Compiler.SlabLinElim.elim Dsig.Compiler.SlabLinElim.elimWith at h
  split at h
  · cases h; rfl
  · cases h

/-- **A theorem about a lowered circuit holds of its key.** Every witness of `keyOf c` gives one
of `c` on the same public words (`liftKeccak_carries`, `elimCompact_sound`), so a statement about
the public words that every witness of `c` establishes, a witness of the key establishes. -/
theorem keyOf_carries (c : SlabCircuit) (pubIo : List (BitVec 64)) (Spec : Prop)
    (hspec : ∀ w, c.Sat pubIo w → Spec) (w : Nat → BitVec 64) (hs : (keyOf c).Sat pubIo w) : Spec := by
  unfold keyOf at hs
  cases h1 : PanZk.Keccak.KeccakCall.liftKeccak c with
  | none =>
    rw [h1] at hs
    exact absurd ((Dsig.Compiler.SlabCall.Circuit.sat_base _ _ _).1 hs) (noKey_unsat pubIo w)
  | some c1 =>
    rw [h1] at hs
    dsimp only at hs
    have hc1 : ∀ w, c1.Sat pubIo w → Spec := fun w h =>
      PanZk.Keccak.KeccakCall.liftKeccak_carries c c1 h1 pubIo Spec hspec w h
    cases h2 : Dsig.Compiler.SlabLinElim.elimCompact [] c1 with
    | none => rw [h2] at hs; exact hc1 w hs
    | some p =>
      obtain ⟨c2, kept⟩ := p
      rw [h2] at hs
      exact hc1 _ (Dsig.Compiler.SlabLinElim.elimCompact_sound h2 pubIo w hs)

/-- Every call of a key is `Keccak-f[1600]`. -/
theorem keyOf_co (c : SlabCircuit) : ∀ b ∈ (keyOf c).calls, b.co = PanZk.Keccak.KeccakCall.keccakFCo := by
  intro b hb
  unfold keyOf at hb
  cases h1 : PanZk.Keccak.KeccakCall.liftKeccak c with
  | none => rw [h1] at hb; cases hb
  | some c1 =>
    rw [h1] at hb
    dsimp only at hb
    have hco := PanZk.Keccak.KeccakCall.liftKeccak_co c c1 h1
    cases h2 : Dsig.Compiler.SlabLinElim.elimCompact [] c1 with
    | none => rw [h2] at hb; exact hco b hb
    | some p =>
      obtain ⟨c2, kept⟩ := p
      rw [h2] at hb
      unfold Dsig.Compiler.SlabLinElim.elimCompact at h2
      cases he : Dsig.Compiler.SlabLinElim.elim [] c1 with
      | none => simp [he] at h2
      | some ce =>
        cases hc : ce.compact with
        | none => simp [he, hc] at h2
        | some c3 =>
          simp only [he, hc, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            Option.some.injEq, Prod.mk.injEq] at h2
          obtain ⟨rfl, -⟩ := h2
          obtain ⟨b0, hb0, hbb⟩ := Dsig.Compiler.SlabCall.compact_calls_co ce c3 hc b hb
          rw [hbb]
          exact hco b0 (elim_calls he ▸ hb0)

/-- `keyOf c` with, for each of its words, the word of `c` it is: a prover's witness of `c` read
through the map is its witness of the key (`liftKeccakWith_complete`, `elimCompact_complete`).
`none` where `keyOf c` is `noKey`. -/
def keyOfWith (c : SlabCircuit) : Option (Dsig.Compiler.SlabCall.Circuit × (Nat → Nat)) :=
  match PanZk.Keccak.KeccakCall.liftKeccakWith c with
  | none => none
  | some (c1, k1) => match Dsig.Compiler.SlabLinElim.elimCompact [] c1 with
    | some (c2, k2) => some (c2, fun k => k1.getD (k2.getD k 0) 0)
    | none => some (c1, fun k => k1.getD k 0)

/-- The circuit `keyOfWith` returns is `keyOf`'s. -/
theorem keyOfWith_fst {c : SlabCircuit} {c' : Dsig.Compiler.SlabCall.Circuit} {f : Nat → Nat}
    (h : keyOfWith c = some (c', f)) : keyOf c = c' := by
  unfold keyOfWith at h
  cases h1 : PanZk.Keccak.KeccakCall.liftKeccakWith c with
  | none => rw [h1] at h; cases h
  | some p =>
    obtain ⟨c1, k1⟩ := p
    rw [h1] at h
    dsimp only at h
    unfold keyOf
    rw [PanZk.Keccak.KeccakCall.liftKeccakWith_fst c c1 k1 h1]
    dsimp only
    cases h2 : Dsig.Compiler.SlabLinElim.elimCompact [] c1 with
    | none => rw [h2] at h; cases h; rfl
    | some q => obtain ⟨c2, k2⟩ := q; rw [h2] at h; cases h; rfl

/-- Every Keccak-f call of `c` holds of the witness `w`, computed with the FIPS 202 permutation on
machine words (`Dsig.Emit.MlDsa.keccakF`, which `Keccak256Slab.keccakFArray_bridge` identifies
with the coprocessor's `keccakF`). -/
def callsOkB (c : Dsig.Compiler.SlabCall.Circuit) (w : Nat → BitVec 64) : Bool :=
  c.calls.all fun b => b.families.all fun f => (List.range f.count).all fun r =>
    ((f.outWords r).map fun i => (w i).toNat.toUInt64) ==
      (Dsig.Emit.MlDsa.keccakF ((f.inWords r).map fun i => (w i).toNat.toUInt64).toArray).toList

/-- **The circuit of a path template**: the key of the plan's path circuit (`keyOf`), or `noKey`. -/
def pathKey (feats : List Feature) (code : ByteArray) (sh : Shape) : Dsig.Compiler.SlabCall.Circuit :=
  match pathPlan feats code sh with
  | some p => keyOf (SlabM.build (lowerPath p.spec))
  | none => ⟨noKey, []⟩

/-- Every call of a path template's key is `Keccak-f[1600]`. -/
theorem pathKey_co {feats : List Feature} {code : ByteArray} {sh : Shape} :
    ∀ b ∈ (pathKey feats code sh).calls, b.co = PanZk.Keccak.KeccakCall.keccakFCo := by
  intro b hb
  unfold pathKey at hb
  split at hb
  · exact keyOf_co _ b hb
  · cases hb

/-! ## The statement -/

/-- What a path template's published words claim about an environment: its atoms are the
published atom words, its storage at entry holds the published words at the published keys, its
call data holds each published call data record word at the record's published base plus offset,
and each observation a guard defines is its definition's value. -/
structure KeyHyp (P : PathSpec) (pubIo : List (BitVec 64)) (env : Env) : Prop where
  defs : DefsHold env P.defs
  atoms : ∀ j e, P.plan.base[j]? = some e → pubNat pubIo j = (e.eval env).toNat
  reads : ∀ j, j < P.nl →
    (env.store (Nat.toU256 (pubNat pubIo (P.nb + j)))).toNat = pubNat pubIo (P.nb + P.nl + j)
  cds : CdsHold P pubIo env
  /-- Each published entry memory word is the snapshot's word at its published address. -/
  mems : MemsHold P pubIo env
  /-- Each published range request answer is Keccak-256 of its memory's range at its published
  offset and length. -/
  reqs : ReqsHold P pubIo env

/-- **A path template's circuit, against Jaune's run, for every code and every shape.** If a
witness satisfies `pathKey feats code sh` with public words `pubIo`, the key was built from a
plan `p` (which the receiver recomputes with `pathPlan`), and for every environment whose call
runs `code` at a fork with the extensions `feats` and whose words are `pubIo` (`KeyHyp`): the
published outputs are the path's storage writes and returned words, in order, read in that
environment; and every frame state at the code's first instruction (empty stack and memory) with
that entry storage runs as the path's branch-free, guard-free tree `p.path` wherever that tree
describes the run (`Res.Agrees`: the tree is `off` only where an observing instruction or a call
did not return the environment's word). `p.path` ends as `p.ending` with `p.data`.

Who discharges the hypotheses: `hsat` is the proof's verification, which also checks each
`keccak-f1600` call against the coprocessor's relation (`SlabCall.Circuit.Sat`); `hcode` and `hf`
that the frame runs the code the receiver keyed and the block's fork has the extensions; `KeyHyp` is what
the receiver checks of the published words against the call (the atoms: call data, context words,
the words observing instructions and calls returned; the call data records, against the frame's
call data) and against the pre-state openings (the reads); its `defs` holds for the environment `Env.withDefs` builds (`defsHold_withDefs`). The
state frame facts `hs`, `hm` and `hst` hold of every frame at entry (`enter_run`). -/
theorem pathKey_sound {feats : List Feature} {code : ByteArray} {sh : Shape}
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : (pathKey feats code sh).Sat pubIo w) :
    ∃ p, pathPlan feats code sh = some p ∧
      ∀ env : Env, env.ctx.code = code → (∀ f ∈ feats, f.get env.ctx.block.rules.opcodes = true) →
        KeyHyp p.spec pubIo env →
        (∀ j e, p.spec.outs[j]? = some e →
          pubNat pubIo (p.spec.nb + 2 * p.spec.nl + j) = (e.eval env).toNat) ∧
        ∀ s : Frame.State, s.machine.stack = [] → s.machine.memory = .empty →
          env.store = storeOf env.ctx s →
          (Res.of (Frame.run ⟨0, env.ctx, s⟩)).Agrees (p.path.run env (strip s)) := by
  unfold pathKey at hsat
  cases hp : pathPlan feats code sh with
  | none =>
    rw [hp] at hsat
    exact absurd ((Dsig.Compiler.SlabCall.Circuit.sat_base _ _ _).1 hsat) (noKey_unsat pubIo w)
  | some p =>
    rw [hp] at hsat
    refine ⟨p, rfl, ?_⟩
    refine keyOf_carries _ pubIo _ (fun w hsat => ?_) w hsat
    intro env hcode hf hyp
    obtain ⟨ht, hw, _, hspec⟩ := pathPlan_spec hp
    have hcs : CondsCover p.spec p.conds := hspec ▸ specOf_cover p.conds p.path
    obtain ⟨hpub, hP⟩ := SlabM.run_sound (lowerPath_sound w p.spec) hsat
    generalize ((lowerPath p.spec).run SlabSt.empty).1 = pub at hpub hP
    have hvals : pubIo = pub.words.map (·.val w) := hpub
    subst hvals
    obtain ⟨hrun, hconc⟩ := path_run_concl hw p.spec hcs pub.words pub.len_eq hP env hyp.defs
      hyp.atoms hyp.reads hyp.cds hyp.mems hyp.reqs
    refine ⟨fun j e hj => ?_, fun s hs hm hst => ?_⟩
    · rw [← linsVal_chunk w pub.words]
      exact hconc.outs e _ (mkIns_of_get hj)
    · have hc : Reads env.ctx.code (codeTable code).getOp (codeTable code).jumpOk :=
        hcode ▸ codeTable_reads env.ctx.code
      have hcfg : (keyCfg feats code).Holds env.ctx := hcode ▸ keyCfg_holds hf
      have hag := trace_cont hcfg hc sh.steps sh.fuel .entry p.tree ht s (match_entry env s hs hm hst)
      rw [hrun] at hag
      exact hag

/-- **A path template's records, for every code and every shape.** If a witness satisfies
`pathKey feats code sh` with public words `pubIo`, the key was built from a plan `p` whose record
keys are `p.spec.plan.loads` (every key the path touches, then any other key it reads at entry,
`recordKeys`) and whose record writes are the path's final store at those keys; and for every
environment whose call runs `code` and whose words are `pubIo` (`KeyHyp`, which also makes word
`nb + nl + j` the entry word at record key `j`), word `nb + j` is record key `j` and word
`nf + j` is the word the path leaves at it.

Who discharges the hypotheses: as for `pathKey_sound`. Where the path ends without calls,
`path_records` states that these are the frame's storage after its run. -/
theorem pathKey_records {feats : List Feature} {code : ByteArray} {sh : Shape}
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : (pathKey feats code sh).Sat pubIo w) :
    ∃ p, pathPlan feats code sh = some p ∧
      p.spec.fins = p.spec.plan.loads.map (fun k => .load p.path.finalStore k) ∧
      ∀ env : Env, env.ctx.code = code → (∀ f ∈ feats, f.get env.ctx.block.rules.opcodes = true) →
        KeyHyp p.spec pubIo env →
        (∀ j k, p.spec.plan.loads[j]? = some k → pubNat pubIo (p.spec.nb + j) = (k.eval env).toNat) ∧
        (∀ j k, p.spec.plan.loads[j]? = some k →
          pubNat pubIo (p.spec.nf + j) = (p.path.finalStore.eval env (k.eval env)).toNat) := by
  unfold pathKey at hsat
  cases hp : pathPlan feats code sh with
  | none =>
    rw [hp] at hsat
    exact absurd ((Dsig.Compiler.SlabCall.Circuit.sat_base _ _ _).1 hsat) (noKey_unsat pubIo w)
  | some p =>
    rw [hp] at hsat
    obtain ⟨_, hw, _, hspec⟩ := pathPlan_spec hp
    have hfins : p.spec.fins = p.spec.plan.loads.map (fun k => .load p.path.finalStore k) := by
      rw [hspec]; rfl
    refine ⟨p, rfl, hfins, ?_⟩
    refine keyOf_carries _ pubIo _ (fun w hsat => ?_) w hsat
    intro env _ _ hyp
    have hcs : CondsCover p.spec p.conds := hspec ▸ specOf_cover p.conds p.path
    obtain ⟨hpub, hP⟩ := SlabM.run_sound (lowerPath_sound w p.spec) hsat
    generalize ((lowerPath p.spec).run SlabSt.empty).1 = pub at hpub hP
    have hvals : pubIo = pub.words.map (·.val w) := hpub
    subst hvals
    obtain ⟨_, hconc⟩ := path_run_concl hw p.spec hcs pub.words pub.len_eq hP env hyp.defs
      hyp.atoms hyp.reads hyp.cds hyp.mems hyp.reqs
    refine ⟨fun j k hj => ?_, fun j k hj => ?_⟩
    · rw [← linsVal_chunk w pub.words]
      exact hconc.keys k _ _ (mkLoads_of_get (vs := p.spec.nb + p.spec.nl) hj)
    · have hf : p.spec.fins[j]? = some (.load p.path.finalStore k) := by
        rw [hfins, List.getElem?_map, hj]; rfl
      have h2 := hconc.fins _ _ (mkIns_of_get (i := p.spec.nf) hf)
      simp only [Expr.eval] at h2
      rw [← linsVal_chunk w pub.words]
      exact h2

/-! ## Definitions in order -/

mutual
/-- The expression reads none of the observations `ns`. -/
def Expr.avoids (ns : List Nat) : Expr → Bool
  | .lit _ | .env _ | .rdsize _ => true
  | .arg b _ => b.avoids ns
  | .obs i => decide (i ∉ ns)
  | .op1 _ a => a.avoids ns
  | .op2 _ a b => a.avoids ns && b.avoids ns
  | .op3 _ a b c => a.avoids ns && b.avoids ns && c.avoids ns
  | .keccak ws => ws.avoids ns
  | .load h k => h.avoids ns && k.avoids ns
  | .word d => d.avoids ns
  | .keccakR h x l => h.avoids ns && x.avoids ns && l.avoids ns
def Data.avoids (ns : List Nat) : Data → Bool
  | .nil => true
  | .cons w ws => w.avoids ns && ws.avoids ns
  | .part e _ _ ws => e.avoids ns && ws.avoids ns
  | .cd b _ _ ws => b.avoids ns && ws.avoids ns
  | .lit _ ws | .rd _ _ _ ws | .zeros _ ws => ws.avoids ns
  | .mem h c _ _ ws => h.avoids ns && c.avoids ns && ws.avoids ns
def Store.avoids (ns : List Nat) : Store → Bool
  | .init => true
  | .write h k v => h.avoids ns && k.avoids ns && v.avoids ns
def Mem.avoids (ns : List Nat) : Mem → Bool
  | .zero | .entry _ => true
  | .write h c _ d => h.avoids ns && c.avoids ns && d.avoids ns
  | .copy h c _ o l => h.avoids ns && c.avoids ns && o.avoids ns && l.avoids ns
end

mutual
/-- An expression that reads none of `ns` has the same value in two environments that differ
only in the observations `ns`. -/
theorem Expr.eval_avoids {F : Env} {ob : Nat → U256} {ns : List Nat}
    (h : ∀ j, j ∉ ns → ob j = F.obs j) :
    ∀ e : Expr, e.avoids ns = true → e.eval { F with obs := ob } = e.eval F
  | .lit _, _ => rfl
  | .arg b _, hb => by
    simp only [Expr.avoids] at hb
    simp only [Expr.eval]
    rw [Expr.eval_avoids h b hb]
  | .env _, _ => rfl
  | .rdsize _, _ => rfl
  | .obs i, hb => by
    simp only [Expr.avoids] at hb
    exact h i (of_decide_eq_true hb)
  | .op1 _ a, hb => by
    simp only [Expr.avoids] at hb
    simp only [Expr.eval]
    rw [Expr.eval_avoids h a hb]
  | .op2 _ a b, hb => by
    simp only [Expr.avoids, Bool.and_eq_true] at hb
    simp only [Expr.eval]
    rw [Expr.eval_avoids h a hb.1, Expr.eval_avoids h b hb.2]
  | .op3 _ a b c, hb => by
    simp only [Expr.avoids, Bool.and_eq_true] at hb
    simp only [Expr.eval]
    rw [Expr.eval_avoids h a hb.1.1, Expr.eval_avoids h b hb.1.2, Expr.eval_avoids h c hb.2]
  | .keccak ws, hb => by
    simp only [Expr.avoids] at hb
    simp only [Expr.eval]
    rw [Data.bytes_avoids h ws hb]
  | .load hs k, hb => by
    simp only [Expr.avoids, Bool.and_eq_true] at hb
    simp only [Expr.eval]
    rw [Store.eval_avoids h hs hb.1, Expr.eval_avoids h k hb.2]
  | .word d, hb => by
    simp only [Expr.avoids] at hb
    simp only [Expr.eval]
    rw [Data.bytes_avoids h d hb]
  | .keccakR hm x l, hb => by
    simp only [Expr.avoids, Bool.and_eq_true] at hb
    simp only [Expr.eval]
    rw [Mem.byte_avoids h hm hb.1.1, Expr.eval_avoids h x hb.1.2, Expr.eval_avoids h l hb.2]
theorem Data.bytes_avoids {F : Env} {ob : Nat → U256} {ns : List Nat}
    (h : ∀ j, j ∉ ns → ob j = F.obs j) :
    ∀ d : Data, d.avoids ns = true → d.bytes { F with obs := ob } = d.bytes F
  | .nil, _ => rfl
  | .cons w ws, hb => by
    simp only [Data.avoids, Bool.and_eq_true] at hb
    simp only [Data.bytes]
    rw [Expr.eval_avoids h w hb.1, Data.bytes_avoids h ws hb.2]
  | .part e _ _ ws, hb => by
    simp only [Data.avoids, Bool.and_eq_true] at hb
    simp only [Data.bytes]
    rw [Expr.eval_avoids h e hb.1, Data.bytes_avoids h ws hb.2]
  | .cd b _ _ ws, hb => by
    simp only [Data.avoids, Bool.and_eq_true] at hb
    simp only [Data.bytes]
    rw [Expr.eval_avoids h b hb.1, Data.bytes_avoids h ws hb.2]
  | .lit _ ws, hb => by
    simp only [Data.avoids] at hb
    simp only [Data.bytes]
    rw [Data.bytes_avoids h ws hb]
  | .rd _ _ _ ws, hb => by
    simp only [Data.avoids] at hb
    simp only [Data.bytes]
    rw [Data.bytes_avoids h ws hb]
  | .zeros _ ws, hb => by
    simp only [Data.avoids] at hb
    simp only [Data.bytes]
    rw [Data.bytes_avoids h ws hb]
  | .mem hm c _ _ ws, hb => by
    simp only [Data.avoids, Bool.and_eq_true] at hb
    simp only [Data.bytes]
    rw [Mem.byte_avoids h hm hb.1.1, Expr.eval_avoids h c hb.1.2, Data.bytes_avoids h ws hb.2]
theorem Store.eval_avoids {F : Env} {ob : Nat → U256} {ns : List Nat}
    (h : ∀ j, j ∉ ns → ob j = F.obs j) :
    ∀ s : Store, s.avoids ns = true → s.eval { F with obs := ob } = s.eval F
  | .init, _ => rfl
  | .write hs k v, hb => by
    simp only [Store.avoids, Bool.and_eq_true] at hb
    funext x
    simp only [Store.eval]
    rw [Expr.eval_avoids h k hb.1.2, Expr.eval_avoids h v hb.2, Store.eval_avoids h hs hb.1.1]
theorem Mem.byte_avoids {F : Env} {ob : Nat → U256} {ns : List Nat} (h : ∀ j, j ∉ ns → ob j = F.obs j) :
    ∀ m : Mem, m.avoids ns = true → m.byte { F with obs := ob } = m.byte F
  | .zero, _ => rfl
  | .entry _, _ => rfl
  | .write hm c _ d, hb => by
    simp only [Mem.avoids, Bool.and_eq_true] at hb
    funext j
    simp only [Mem.byte]
    rw [Mem.byte_avoids h hm hb.1.1, Expr.eval_avoids h c hb.1.2, Data.bytes_avoids h d hb.2]
  | .copy hm c s o l, hb => by
    simp only [Mem.avoids, Bool.and_eq_true] at hb
    funext j
    simp only [Mem.byte]
    rw [Mem.byte_avoids h hm hb.1.1.1, Expr.eval_avoids h c hb.1.1.2, Expr.eval_avoids h o hb.1.2,
      Expr.eval_avoids h l hb.2]
    rfl
end

/-- Each definition's observation is defined once, and its expression reads neither its own
observation nor a later definition's. -/
def defsOrdered : List (Nat × Expr) → Bool
  | [] => true
  | (i, e) :: rest =>
    decide (i ∉ rest.map Prod.fst) && e.avoids (i :: rest.map Prod.fst) && defsOrdered rest

/-- `env` with each definition, in order, setting its observation to its expression's value. -/
def Env.withDefs (env : Env) : List (Nat × Expr) → Env
  | [] => env
  | (i, e) :: rest =>
    Env.withDefs { env with obs := fun j => if j = i then e.eval env else env.obs j } rest

theorem Env.withDefs_eq : ∀ (env : Env) (defs : List (Nat × Expr)),
    env.withDefs defs = { env with obs := (env.withDefs defs).obs }
  | _, [] => rfl
  | env, (i, e) :: rest => by
    simp only [Env.withDefs]
    rw [Env.withDefs_eq _ rest]

theorem Env.withDefs_obs_out : ∀ (env : Env) (defs : List (Nat × Expr)) (j : Nat),
    j ∉ defs.map Prod.fst → (env.withDefs defs).obs j = env.obs j
  | _, [], _, _ => rfl
  | env, (i, e) :: rest, j, hj => by
    simp only [List.map_cons, List.mem_cons, not_or] at hj
    simp only [Env.withDefs]
    rw [Env.withDefs_obs_out _ rest j hj.2]
    show (if j = i then e.eval env else env.obs j) = env.obs j
    rw [if_neg hj.1]

/-- **Ordered definitions hold where `withDefs` sets them.** So the `defs` field of `KeyHyp`
is satisfiable for every environment whose plan's definitions are ordered (`defsOrdered`, which
the receiver evaluates on the plan), with every observation they do not define kept. -/
theorem defsHold_withDefs : ∀ (env : Env) (defs : List (Nat × Expr)), defsOrdered defs = true →
    DefsHold (env.withDefs defs) defs
  | _, [], _ => fun _ _ h => by cases h
  | env, (i, e) :: rest, hord => by
    simp only [defsOrdered, Bool.and_eq_true] at hord
    obtain ⟨⟨hni, hav⟩, hrest⟩ := hord
    have hni : i ∉ rest.map Prod.fst := of_decide_eq_true hni
    let env1 : Env := { env with obs := fun j => if j = i then e.eval env else env.obs j }
    intro i' e' hm
    rcases List.mem_cons.mp hm with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hnot : i' ∉ rest.map Prod.fst := hni
      show (env1.withDefs rest).obs i' = e'.eval (env1.withDefs rest)
      rw [Env.withDefs_obs_out env1 rest i' hnot]
      rw [Env.withDefs_eq env1 rest]
      have h1 : e'.eval { env1 with obs := (env1.withDefs rest).obs } = e'.eval env1 := by
        apply Expr.eval_avoids (ns := i' :: rest.map Prod.fst) _ e' hav
        intro j hj
        simp only [List.mem_cons, not_or] at hj
        exact Env.withDefs_obs_out env1 rest j hj.2
      have h2 : e'.eval env1 = e'.eval env := by
        apply Expr.eval_avoids (F := env) (ns := i' :: rest.map Prod.fst) _ e' hav
        intro j hj
        simp only [List.mem_cons, not_or] at hj
        show (if j = i' then e'.eval env else env.obs j) = env.obs j
        rw [if_neg hj.1]
      rw [h1, h2]
      show (if i' = i' then e'.eval env else env.obs i') = e'.eval env
      rw [if_pos rfl]
    · exact defsHold_withDefs env1 rest hrest i' e' h

#assert_std_axioms codeTable_reads keyCfg_holds noKey_unsat pathKey_sound pathKey_records keyOf_carries keyOf_co
  defsHold_withDefs

end Dreggference.Evm.Sym
