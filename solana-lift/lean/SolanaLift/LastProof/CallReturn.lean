-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.CallChecks
import SolanaLift.LastProof.CallDispatch

/-!
# From a verifier invocation to the bytes that invocation returned

Locate the three parts of the selected branch inside the run from the parser's
entry state. After it returns, if the call byte is still in its stack slot,
all later guards skip their bodies and the returned memory is unchanged.
-/

namespace SolanaLift.LastProof
open Trjitt Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

def skipCall (j : Nat) : Cond := ⟨.ne, r7, .imm (Int32.ofNat (callByte j))⟩

/-- The dispatcher from guard j to the body of guard i, including the final load. -/
inductive BeforeChoice (fs : List Code) (d i : Nat) : Nat → St → St → Prop
  | here {s u n} (load : Exec fs d [ld64 r7 fp (-8)] s n u)
      (guard : (skipCall i).holds u = false) : BeforeChoice fs d i i s u
  | skip {j s u v n} (load : Exec fs d [ld64 r7 fp (-8)] s n u)
      (guard : (skipCall j).holds u = true)
      (next : BeforeChoice fs d i (j+1) u v) : BeforeChoice fs d i j s v

/-- The selected branch starts where this run of the verifier's prefix leaves
off. All earlier branches have tested the call slot and skipped. -/
structure Located (fs : List Code) (name : List UInt64) (parts : List (Code × Nat))
    (i : Nat) (body : Code) (entry s u v t : St) : Prop where
  selected : Selected fs name parts i body s u v t
  called : Called i s
  «prefix» : ∃ used last parse close setup d a b c e x y z w,
    fs[0]? = some (.seq (inCalls name statementBytes used parts last false) [movi r0 0]) ∧
    (parts.map Prod.fst ++ [last])[i]? = some body ∧
    inCalls name statementBytes used parts last false =
      .seq parse (.seq close (.unless ⟨.eq, r7, .imm 2⟩ (.seq setup (.seq callHash (callParts name parts last))))) ∧
    Exec fs d parse entry a x ∧ Exec fs d close x b y ∧
    Cond.holds ⟨.eq, r7, .imm 2⟩ y = false ∧
    Exec fs d setup y c z ∧ Exec fs d callHash z e w ∧ BeforeChoice fs d i 0 w s

namespace CallReturn

private def guarded (name : List UInt64) (parts : List (Code × Nat)) (z : Code × Nat) : Code :=
  .seq [ld64 r7 fp (-8)] <|
    .unless (skipCall z.2) <|
      .all [callFound name parts z.2, .ops [], z.1, callLeft name parts z.2]

private theorem uncons {fs : List Code} {d n : Nat} {s t : St} {c : Code} {cs : List Code}
    (x : Exec fs d (.all (c :: cs)) s n t) :
    ∃ u a b, Exec fs d c s a u ∧ Exec fs d (.all cs) u b t := by
  cases cs with
  | nil => exact ⟨t, n, 0, x, .ops (.nil _)⟩
  | cons head tail =>
    obtain ⟨u, a, b, x₁, x₂, -⟩ := exec_seq x
    exact ⟨u, a, b, x₁, x₂⟩

variable {fs : List Code} {d i j n : Nat} {s t : St}
    {name : List UInt64} {parts : List (Code × Nat)} {body : Code}

private theorem guard_load (x : Exec fs d [ld64 r7 fp (-8)] s n t) (h : Called i s)
    (fit : callByte j < 2^31) :
    Called i t ∧ t.mem = s.mem ∧ (Ctx 65 s → Ctx 65 t) ∧
    (skipCall j).holds t = (adr (callByte i) != adr (callByte j)) := by
  have load : t.reg r7 = adr (callByte i) := by
    obtain ⟨-, rfl⟩ := exec_ops x (fun _ e => by cases e)
    exact h
  have holds : (skipCall j).holds t = (adr (callByte i) != adr (callByte j)) := by
    simp only [skipCall, Cond.holds, Src.val, evalJcc64, load, sext_ofNat fit]
  obtain ⟨-, rfl⟩ := exec_ops x (fun _ e => by cases e)
  exact ⟨h, rfl, fun ctx => ctx, holds⟩

private theorem skip_one (x : Exec fs d (guarded name parts (body, j)) s n t)
    (h : Called i s) (ne : i ≠ j) (fit : callByte i < 2^31) (small : callByte j < 2^31) :
    Called i t ∧ t.mem = s.mem ∧ (Ctx 65 s → Ctx 65 t) ∧
      ∃ k, Exec fs d [ld64 r7 fp (-8)] s k t ∧ (skipCall j).holds t = true := by
  obtain ⟨u, a, b, ld, rest, -⟩ := exec_seq x
  obtain ⟨hc, mem, ctx, eq⟩ := guard_load ld h small
  rcases exec_unless rest with ⟨skip, rfl⟩ | ⟨enter, -⟩
  · exact ⟨hc, mem, ctx, a, ld, skip⟩
  · rw [eq, bne_eq_false_iff_eq] at enter
    have e := congrArg UInt64.toNat enter
    rw [toNat_adr (by omega), toNat_adr (by omega)] at e
    exfalso
    apply ne
    unfold callByte at e
    split at e <;> split at e <;> omega

private theorem skip_after (l : List Code)
    (x : Exec fs d (.all ((l.zipIdx j).map (guarded name parts))) s n t)
    (h : Called i s) (lt : i < j) (limit : j + l.length ≤ 3) : s.mem = t.mem := by
  induction l generalizing j n s with
  | nil =>
    change Exec fs d (.ops []) s n t at x
    obtain ⟨-, rfl⟩ := exec_ops x (fun _ e => by cases e)
    rfl
  | cons q qs ih =>
    rw [List.zipIdx_cons, List.map_cons] at x
    rw [List.length_cons] at limit
    obtain ⟨w, _, _, first, rest⟩ := uncons x
    obtain ⟨called, mem, -⟩ := skip_one first h (by omega)
      (by unfold callByte; split <;> omega) (by unfold callByte; split <;> omega)
    exact mem.symm.trans (ih rest called (by omega) (by omega))

private theorem locate (k : Nat) {l : List Code}
    (x : Exec fs d (.all ((l.zipIdx j).map (guarded name parts))) s n t) (ctx : Ctx 65 s)
    (h : Called i s) (pos : i = j + k) (found : l[k]? = some body) (limit : j + l.length ≤ 3)
    (fit : callByte i < 2^31) :
    ∃ s' u v t', Selected fs name parts i body s' u v t' ∧ Called i s' ∧ BeforeChoice fs d i j s s' ∧
      (Called i t' → t'.mem = t.mem) := by
  induction k generalizing l j n s with
  | zero =>
    rw [Nat.add_zero] at pos
    subst j
    cases l with
    | nil => contradiction
    | cons q qs =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst q
      rw [List.zipIdx_cons, List.map_cons] at x
      rw [List.length_cons] at limit
      obtain ⟨t', _, _, first, rest⟩ := uncons x
      obtain ⟨s', _, _, ld, guard, -⟩ := exec_seq first
      obtain ⟨called, _, ctx', eq⟩ := guard_load ld h fit
      rcases exec_unless guard with ⟨skip, -⟩ | ⟨enter, _, chosen⟩
      · rw [eq] at skip
        simp at skip
      obtain ⟨u, nf, _, found, tail, -⟩ := exec_seq chosen
      obtain ⟨u', _, _, mark, tail, -⟩ := exec_seq tail
      obtain ⟨-, eqMark⟩ := exec_ops mark (fun _ e => by cases e)
      subst u'
      obtain ⟨v, nb, nl, bodyRun, left, -⟩ := exec_seq tail
      exact ⟨s', u, v, t', ⟨ctx' ctx, d, nf, nb, nl, found, bodyRun, left⟩, called,
        .here ld enter, fun hc => skip_after qs rest hc (by omega) (by omega)⟩
  | succ k ih =>
    cases l with
    | nil => contradiction
    | cons q qs =>
      rw [List.zipIdx_cons, List.map_cons] at x
      rw [List.length_cons] at limit
      obtain ⟨w, _, _, first, rest⟩ := uncons x
      obtain ⟨called, _, ctx', _, ld, skip⟩ := skip_one first h (by omega) fit
        (by unfold callByte; split <;> omega)
      obtain ⟨s', u, v, t', sel, c, path, ret⟩ := ih rest (ctx' ctx) called (by omega) found (by omega)
      exact ⟨s', u, v, t', sel, c, .skip ld skip path, ret⟩

private theorem locate_call {used : Nat} {last : Code}
    (head : fs[0]? = some (.seq (inCalls name statementBytes used parts last false) [movi r0 0]))
    (x : Exec fs d (inCalls name statementBytes used parts last false) s n t)
    (frame : ParserFrame fs name used parts last i s)
    (found : (parts.map Prod.fst ++ [last])[i]? = some body)
    (fit : callByte i < 2^31) (limit : parts.length ≤ 2) :
    ∃ s' u v t', Located fs name parts i body s s' u v t' ∧ (Called i t' → t'.mem = t.mem) := by
  obtain ⟨parse, close, setup, hc⟩ := inCalls_dispatch name used parts last
  rw [hc] at x
  obtain ⟨w, a, _, px, rest, -⟩ := exec_seq x
  obtain ⟨y, b, _, cx, rest, -⟩ := exec_seq rest
  obtain ⟨ne, h⟩ := frame parse close setup hc d _ _ w y px cx
  rcases exec_unless rest with ⟨skip, -⟩ | ⟨-, _, rest⟩
  · rw [ne] at skip
    contradiction
  obtain ⟨z, c, _, sx, rest, -⟩ := exec_seq rest
  obtain ⟨r, e, _, hx, partsX, -⟩ := exec_seq rest
  obtain ⟨ctx, called⟩ := h _ _ z r sx hx
  have run : Exec fs d (.all (((parts.map Prod.fst ++ [last]).zipIdx 0).map (guarded name parts))) r _ t := partsX
  obtain ⟨s', u, v, t', sel, ci, path, ret⟩ := locate i run ctx called (by omega) found
    (by simp only [List.length_append, List.length_map, List.length_singleton]; omega) fit
  exact ⟨s', u, v, t', ⟨sel, ci, used, last, parse, close, setup, d, a, b, c, e, w, y, z, r, head, found, hc,
    px, cx, ne, sx, hx, path⟩, ret⟩

theorem parts_limit (p : Plan) (cap : ByteArray) (hp : MultiPlan p) : (pieceCodes p cap).length ≤ 2 := by
  rw [pieceCodes, List.length_map, pieces_length p cap hp]
  obtain ⟨q, hq, eq⟩ := hp
  rw [eq]
  change q.cuts.length ≤ 2
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide

end CallReturn

set_option linter.constructorNameAsVariable false in
/-- A successful assembled call runs the selected part, between its own
`callFound` and `callLeft`, with all the subroutine indices of the emitted verifier. -/
theorem verifier_selected_mem (p : Plan) (cap : ByteArray) (hp : MultiPlan p)
    (hsize : ((verifier p cap).functions[0]!).len ≤ 32767) {out : Assembled}
    (ha : assemble (verifier p cap).functions (verifier p cap).data = .ok out)
    {vm v : VmState} {s : St} (R : VRel vm s) (hpc : vm.pc = 0) (hfr : vm.frames = #[])
    {k : Nat} (h : runFuel out.prog (Refine.asmHandler (.ofProgram out.prog)) k vm = .halt .ok v)
    {i : Nat} {body : Code}
    (frame : ParserFrame (verifier p cap).functions (circuitName p cap) (savedSize p cap) (pieceCodes p cap)
      (.all ((lastPiece p cap).map Step.code)) i s)
    (found : ((pieceCodes p cap).map Prod.fst ++ [.all ((lastPiece p cap).map Step.code)])[i]? = some body)
    (fit : callByte i < 2^31) :
    ∃ s' u v' t', Located (verifier p cap).functions (circuitName p cap) (pieceCodes p cap) i body s s' u v' t' ∧
      (Called i t' → t'.mem = memOf v.mem) := by
  obtain ⟨C, straight⟩ := calls_checked p cap hp hsize
  have ok : (verifier p cap).functions.all Code.ok = true :=
    List.all_eq_true.mpr fun c hc => by
      have := List.all_eq_true.mp C c hc; simp only [codeChecked, Bool.and_eq_true] at this; exact this.1.1
  have short : (verifier p cap).functions.all Code.short = true :=
    List.all_eq_true.mpr fun c hc => by
      have := List.all_eq_true.mp C c hc; simp only [codeChecked, Bool.and_eq_true] at this; exact this.1.2
  have hd : (verifier p cap).functions.all Code.described = true :=
    List.all_eq_true.mpr fun c hc => by
      have := List.all_eq_true.mp C c hc; simp only [codeChecked, Bool.and_eq_true] at this; exact this.2
  have prog := (assemble_is ha ok short).1
  obtain ⟨_, _, _, x, _, after, _⟩ := prog.accepts_exec hd (verifier_first p cap hp)
    (by simp only [Code.straight, straight, Bool.and_self]) R hpc hfr h
  obtain ⟨_, _, _, x, clear, _⟩ := exec_seq x
  obtain ⟨s', u, v', t', sel, end_⟩ := CallReturn.locate_call (verifier_first p cap hp) x frame found fit (CallReturn.parts_limit p cap hp)
  refine ⟨s', u, v', t', sel, fun hi => ?_⟩
  obtain ⟨-, eq⟩ := exec_ops clear (fun _ e => by cases e)
  rw [end_ hi, after.mem, eq]
  rfl

#assert_std_axioms SolanaLift.LastProof.verifier_selected_mem

end SolanaLift.LastProof
