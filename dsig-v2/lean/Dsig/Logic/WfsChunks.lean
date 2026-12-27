import Dsig.Logic.WfsDualRank
import Dsig.Tactics.StdAxioms

/-! Accumulate complete rule chunks in reverse order. No step walks
the rows of earlier rules. The final row order is exactly the emitter's. -/
namespace Dsig.Logic.WfsDualRank.Chunks
open Dsig.Compiler.SlabCircuit
set_option autoImplicit false

def before (rs : List SlabAndRow) (s : RuleEmitState) : RuleEmitState :=
  {s with rows := rs ++ s.rows}

private theorem alloc (l : List SlabAndRow) (s : RuleEmitState) :
    (before l s).alloc = (s.alloc.1,before l s.alloc.2) := rfl

private theorem push (l : List SlabAndRow) (s : RuleEmitState) (r : SlabAndRow) :
    (before l s).push r = before l (s.push r) := by
  simp [before,RuleEmitState.push,List.append_assoc]

private theorem ands (l : List SlabAndRow) (xs : List SlabLin) (a : SlabLin) (s : RuleEmitState) :
    emitAndFold xs a (before l s) =
      ((emitAndFold xs a s).1,before l (emitAndFold xs a s).2) := by
  induction xs generalizing a s with
  | nil => rfl
  | cons x xs ih => simp only [emitAndFold,alloc,push,ih]

private theorem pos (l : List SlabAndRow) (h t u : Nat) (xs bs : List Nat) (s : RuleEmitState) :
    xs.foldl (emitPosLit h t u) (bs,before l s) =
      ((xs.foldl (emitPosLit h t u) (bs,s)).1, before l (xs.foldl (emitPosLit h t u) (bs,s)).2) := by
  induction xs generalizing bs s with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons,emitPosLit,alloc,push,ih]

private theorem neg (l : List SlabAndRow) (h t u : Nat) (xs bs : List Nat) (s : RuleEmitState) :
    xs.foldl (emitNegLit h t u) (bs,before l s) =
      ((xs.foldl (emitNegLit h t u) (bs,s)).1, before l (xs.foldl (emitNegLit h t u) (bs,s)).2) := by
  induction xs generalizing bs s with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons,emitNegLit,alloc,push,ih]

theorem one (l : List SlabAndRow) (off i : Nat) (r : GroundRule) (s : RuleEmitState) :
    emitOneRule off i r (before l s) = before l (emitOneRule off i r s) := by
  simp only [emitOneRule,alloc,push,pos,neg,ands]

abbrev rules (off : Nat) (xs : List (GroundRule × Nat)) (s : RuleEmitState) :=
  xs.foldl (fun st p => emitOneRule off p.2 p.1 st) s

theorem many (l : List SlabAndRow) (off : Nat) (xs : List (GroundRule × Nat)) (s : RuleEmitState) :
    rules off xs (before l s) = before l (rules off xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih =>
    unfold rules at *
    rw [List.foldl_cons, List.foldl_cons, one, ih]

private def step (off : Nat) (s : RuleEmitState) (p : GroundRule × Nat) : RuleEmitState :=
  let a := emitOneRule off p.2 p.1 ⟨s.nextWord,[]⟩
  ⟨a.nextWord, a.rows.reverse ++ s.rows⟩

private def rev (s : RuleEmitState) : RuleEmitState := ⟨s.nextWord,s.rows.reverse⟩

private theorem fast (off : Nat) (xs : List (GroundRule × Nat)) (s : RuleEmitState) :
    rules off xs (rev s) = rev (xs.foldl (step off) s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih =>
    have eq : emitOneRule off p.2 p.1 (rev s) = rev (step off s p) := by
      rw [show rev s = before s.rows.reverse ⟨s.nextWord,[]⟩ by simp [rev,before],one]
      simp [rev,before,step,List.reverse_append]
    unfold rules at *
    rw [List.foldl_cons, List.foldl_cons, eq, ih]

private def pad (off m k : Nat) := SlabAndRow.eqLin (SlabLin.word (off+m+k)) SlabLin.zero

private theorem pad_eq (off m len : Nat) (s : RuleEmitState) :
    emitArenaPadRows off m len s = ⟨s.nextWord, s.rows ++ (List.range (len-m)).map (pad off m)⟩ := by
  unfold emitArenaPadRows
  generalize List.range _ = xs
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    simp [RuleEmitState.push, pad, List.append_assoc]

def chunked (P : GroundProgram) : SlabCircuit :=
  let off := ruleArenaOff P
  let s := P.rules.zipIdx.foldl (step off) ⟨off + ruleArenaLen P,[]⟩
  { numWords := s.nextWord
    pubIoWords := wfsPubIoWords P
    andRows := s.rows.reverse ++ (List.range (ruleArenaLen P - P.rules.length)).map (pad off P.rules.length)
    shoutTables := [⟨ruleAddrBits P,1,.witnessSlice off⟩]
    blocks := [atomUniformBlock P] }

@[csimp] theorem chunked_eq : emitWfsDualRankCircuit = chunked := by
  funext P
  have h := fast (ruleArenaOff P) P.rules.zipIdx ⟨ruleArenaOff P + ruleArenaLen P,[]⟩
  simp only [rules,rev,List.reverse_nil] at h
  simp only [emitWfsDualRankCircuit, pad_eq, h, chunked]

#assert_std_axioms chunked_eq
end Dsig.Logic.WfsDualRank.Chunks
