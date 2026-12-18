import PanZk.Zkvm.SemVmQueryPhase
import PanZk.Zkvm.TransparentReplaySound
import Dsig.Tactics.StdAxioms

/-! # A region builder only adds operations

A region's source program is an `SP` computation (`SemVmRegionsEmit.SP`, a
state monad over the operations built so far, last first). `Grows m` says that
`m` keeps every operation already built and puts its own in front of them, so
that a region's operation list is the operations of a prefix of its program
followed by those of the rest; that the counters of word and field values
advance by the values its operations append (`outsSum`, `xoutsSum`), so its
operations' value ids follow on from the prefix's; and that its operations are
word and field operations, reads, traps and calls (`simpleX`), whose equations
`SpTri.run_satX` gives in a status-`0` run. Every such primitive of `SP` grows, and growing is
closed under `pure`, `bind`, `if`, `match`, and the loops `forIn`, `mapM` and
`foldlM`; the tactic `grows` applies these rules. `qpEntryMerged_grows` proves
it for the bound opening's query-phase entry. -/

namespace PanZk.Zkvm.SpGrows

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.TransparentReplay (simple outsSum outsSum_append)

set_option autoImplicit false

/-- The field values an operation appends (`SP.emitE`'s operations). -/
def xouts : SOp → Nat
  | .extLin .. | .extMul .. | .extFromWords .. => 1
  | _ => 0

def xoutsSum : List SOp → Nat
  | [] => 0
  | op :: rest => xouts op + xoutsSum rest

theorem xoutsSum_append (a b : List SOp) : xoutsSum (a ++ b) = xoutsSum a + xoutsSum b := by
  induction a with
  | nil => simp only [List.nil_append, xoutsSum, Nat.zero_add]
  | cons op a ih => simp only [List.cons_append, xoutsSum, ih, Nat.add_assoc]

/-- The operations whose equations a status-`0` run gives (`SpTri.run_satX`): `simple`'s, word
subtraction, and the field operations. -/
def simpleX (op : SOp) : Bool :=
  simple op || match op with
    | .sub .. | .extLin .. | .extMul .. | .extFromWords .. | .extToWords .. => true
    | _ => false

/-- `m` keeps the operations built before it and adds its own `X` in front (last first), the
counters of word and field values advancing by the values they append, all of them `simpleX`. -/
structure Grows {α : Type} (m : SP α) : Prop where
  ops : ∀ s : PB, ∃ X, (m.run s).2.ops = X ++ s.ops ∧ (m.run s).2.nvals = s.nvals + outsSum X.reverse ∧
    (m.run s).2.nexts = s.nexts + xoutsSum X.reverse ∧ X.all simpleX = true

theorem grows_pure {α : Type} (a : α) : Grows (pure a : SP α) := ⟨fun _ => ⟨[], rfl, rfl, rfl, rfl⟩⟩

theorem grows_bind {α β : Type} {m : SP α} {f : α → SP β} (hm : Grows m) (hf : ∀ a, Grows (f a)) :
    Grows (m >>= f) := by
  refine ⟨fun s => ?_⟩
  obtain ⟨X, hX, nX, eX, sX⟩ := hm.ops s
  obtain ⟨Y, hY, nY, eY, sY⟩ := (hf (m.run s).1).ops (m.run s).2
  refine ⟨Y ++ X, by rw [List.append_assoc, ← hX, ← hY]; rfl, ?_, ?_, by rw [List.all_append, sX, sY]; rfl⟩
  · show ((f (m.run s).1).run (m.run s).2).2.nvals = _
    rw [nY, nX, List.reverse_append, outsSum_append, Nat.add_assoc]
  · show ((f (m.run s).1).run (m.run s).2).2.nexts = _
    rw [eY, eX, List.reverse_append, xoutsSum_append, Nat.add_assoc]

theorem grows_emit (op : SOp) (h : simpleX op = true) (hx : xouts op = 0) : Grows (SP.emit op) :=
  ⟨fun s => ⟨[op], rfl, by show s.nvals + op.outs = s.nvals + (op.outs + 0); rfl,
    by show s.nexts = s.nexts + (xouts op + 0); rw [hx]; rfl, by simp [h]⟩⟩

theorem grows_emitE (op : SOp) (h : simpleX op = true) (ho : op.outs = 0) (hx : xouts op = 1) :
    Grows (SP.emitE op) :=
  ⟨fun s => ⟨[op], rfl, by show s.nvals = s.nvals + (op.outs + 0); rw [ho]; rfl,
    by show s.nexts + 1 = s.nexts + (xouts op + 0); rw [hx], by simp [h]⟩⟩

theorem grows_ite {α : Type} (c : Prop) [Decidable c] {a b : SP α} (ha : Grows a) (hb : Grows b) :
    Grows (if c then a else b) := by
  split
  · exact ha
  · exact hb

theorem grows_forIn {α β : Type} (l : List α) (init : β) (f : α → β → SP (ForInStep β))
    (hf : ∀ a b, Grows (f a b)) : Grows (forIn l init f) := by
  induction l generalizing init with
  | nil => exact grows_pure init
  | cons a as ih =>
    rw [List.forIn_cons]
    refine grows_bind (hf a init) fun r => ?_
    cases r with
    | done b => exact grows_pure b
    | yield b => exact ih b

theorem grows_mapM {α β : Type} (f : α → SP β) (hf : ∀ a, Grows (f a)) : ∀ l : List α, Grows (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact grows_pure _
  | a :: as => by
    rw [List.mapM_cons]
    exact grows_bind (hf a) fun b => grows_bind (grows_mapM f hf as) fun bs => grows_pure _

theorem grows_foldlM {α β : Type} (f : β → α → SP β) (hf : ∀ b a, Grows (f b a)) :
    ∀ (l : List α) (init : β), Grows (l.foldlM f init)
  | [], init => grows_pure init
  | a :: as, init => by
    rw [List.foldlM_cons]
    exact grows_bind (hf init a) fun b => grows_foldlM f hf as b

section Prims
variable (a b c m t f p k : Nat) (x : BitVec 64) (ins cs : List Nat) (sh : PanZk.Zkvm.WordCompile.ShiftOp) (u : UInt8)
  (n : Nat)
theorem grows_const : Grows (SP.const x) := grows_emit _ rfl rfl
theorem grows_xor : Grows (SP.xor a b) := grows_emit _ rfl rfl
theorem grows_or : Grows (SP.or a b) := grows_emit _ rfl rfl
theorem grows_and : Grows (SP.and a b) := grows_emit _ rfl rfl
theorem grows_not : Grows (SP.not a) := grows_emit _ rfl rfl
theorem grows_neZero : Grows (SP.neZero a) := grows_emit _ rfl rfl
theorem grows_isZero : Grows (SP.isZero a) := grows_emit _ rfl rfl
theorem grows_ltu : Grows (SP.ltu a b) := grows_emit _ rfl rfl
theorem grows_shift : Grows (SP.shift a sh) := grows_emit _ rfl rfl
theorem grows_shl : Grows (SP.shl a u) := grows_emit _ rfl rfl
theorem grows_shr : Grows (SP.shr a u) := grows_emit _ rfl rfl
theorem grows_add : Grows (SP.add a b) := grows_emit _ rfl rfl
theorem grows_mux : Grows (SP.mux m t f) := grows_emit _ rfl rfl
theorem grows_callC : Grows (SP.callC c k a b cs) := grows_emit _ rfl rfl
theorem grows_addK : Grows (SP.addK a x) := grows_bind (grows_emit _ rfl rfl) fun _ => grows_emit _ rfl rfl
theorem grows_eq : Grows (SP.eq a b) := grows_bind (grows_emit _ rfl rfl) fun _ => grows_emit _ rfl rfl
theorem grows_trapIf : Grows (SP.trapIf c) := grows_bind (grows_emit _ rfl rfl) fun _ => grows_pure _
theorem grows_consRead : Grows (SP.consRead c p) := grows_bind (grows_emit _ rfl rfl) fun _ => grows_pure _
theorem grows_hashAl : Grows (SP.hashAl ins n) := grows_emit _ rfl rfl
theorem grows_perm : Grows (SP.perm ins) := grows_bind (grows_emit _ rfl rfl) fun _ => grows_pure _
theorem grows_sub : Grows (SP.sub a b) := grows_emit _ rfl rfl
theorem grows_subK : Grows (SP.subK a x) := grows_bind (grows_emit _ rfl rfl) fun _ => grows_emit _ rfl rfl
theorem grows_bit0 : Grows (SP.bit0 a) := grows_emit _ rfl rfl
theorem grows_extLinC (c : Dsig.BinField.BinExt320) (ts : List (Nat × Nat × Dsig.BinField.BinExt320)) :
    Grows (SP.extLinC c ts) := grows_emitE _ rfl rfl rfl
theorem grows_extLin (c : Dsig.BinField.BinExt320) (ts : List (Nat × Nat)) : Grows (SP.extLin c ts) :=
  grows_emitE _ rfl rfl rfl
theorem grows_extAdd : Grows (SP.extAdd a b) := grows_emitE _ rfl rfl rfl
theorem grows_extMul : Grows (SP.extMul a b) := grows_emitE _ rfl rfl rfl
theorem grows_extFromWords : Grows (SP.extFromWords ins) := grows_emitE _ rfl rfl rfl
theorem grows_extToWords : Grows (SP.extToWords a) := grows_bind (grows_emit _ rfl rfl) fun _ => grows_pure _
end Prims

/-- Apply the growing rules to an `SP` program built from the primitives. -/
macro "grows" : tactic => `(tactic| repeat' (first
  | with_reducible apply grows_bind
  | with_reducible apply grows_pure
  | with_reducible apply grows_forIn
  | with_reducible apply grows_mapM
  | with_reducible apply grows_foldlM
  | with_reducible apply grows_ite
  | with_reducible apply grows_const
  | with_reducible apply grows_xor
  | with_reducible apply grows_or
  | with_reducible apply grows_and
  | with_reducible apply grows_not
  | with_reducible apply grows_neZero
  | with_reducible apply grows_isZero
  | with_reducible apply grows_ltu
  | with_reducible apply grows_shift
  | with_reducible apply grows_shl
  | with_reducible apply grows_shr
  | with_reducible apply grows_add
  | with_reducible apply grows_mux
  | with_reducible apply grows_callC
  | with_reducible apply grows_addK
  | with_reducible apply grows_eq
  | with_reducible apply grows_trapIf
  | with_reducible apply grows_consRead
  | with_reducible apply grows_hashAl
  | with_reducible apply grows_perm
  | with_reducible apply grows_sub
  | with_reducible apply grows_subK
  | with_reducible apply grows_bit0
  | with_reducible apply grows_extAdd
  | with_reducible apply grows_extLinC
  | with_reducible apply grows_extLin
  | with_reducible apply grows_extMul
  | with_reducible apply grows_extFromWords
  | with_reducible apply grows_extToWords
  | (intro)
  | (dsimp only)
  | (split)))

open PanZk.Zkvm.SemVmQueryPhase

theorem readCells_grows (en c n : Nat) : Grows (readCells en c n) := by
  unfold readCells; grows

theorem neqWords_grows (xs ys : List Nat) : Grows (neqWords xs ys) := by
  unfold neqWords; grows

theorem orAll_grows (xs : List Nat) : Grows (orAll xs) := by
  unfold orAll; grows

theorem arenaWordsAt_grows (en w0 n : Nat) : Grows (arenaWordsAt en w0 n) := by
  unfold arenaWordsAt
  exact grows_bind (grows_const _) fun _ => grows_bind (readCells_grows ..) fun _ => grows_pure _

theorem spongeState_grows (m : List Nat) (dom : UInt8) : Grows (spongeState m dom) := by
  unfold spongeState; grows

theorem stmtWords_grows (pws : List (BitVec 64)) (fd : FdShape) (dw rootPos : Nat) (sp : List Nat) :
    Grows (stmtWords pws fd dw rootPos sp) := by
  unfold stmtWords streamDigest
  grows
  all_goals first | exact arenaWordsAt_grows .. | exact spongeState_grows ..

theorem runFieldHalf_grows (rb : Nat) (fs : FcShape) (fd : FdShape) (pFC qOn : Nat) :
    Grows (runFieldHalf rb fs fd pFC qOn) := by
  unfold runFieldHalf; grows

set_option maxHeartbeats 1000000 in
theorem qpEntryMerged_grows (pws : List (BitVec 64)) (ar : SemVmTranscript.TxArena) (sts : List QpStage)
    (fs : FcShape) (fd : FdShape) (powBits : Nat) (ck : QpChecks) (o : Nat) (sp : List Nat) (kk r : Nat) :
    Grows (qpEntryMerged pws ar sts fs fd powBits ck o sp kk r) := by
  unfold qpEntryMerged
  grows
  all_goals first | exact readCells_grows .. | exact neqWords_grows .. | exact orAll_grows .. |
    exact arenaWordsAt_grows .. | exact stmtWords_grows .. | exact runFieldHalf_grows ..

#assert_std_axioms grows_bind grows_forIn grows_mapM grows_foldlM qpEntryMerged_grows

end PanZk.Zkvm.SpGrows
