-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import SolanaLift.LastProof.Transcript
import SolanaLift.LastProof.CallParts
import SolanaLift.LastProof.StepsLoops

/-!
# Which branch a successful verifier call ran

A run of the generated dispatcher contains a run of the requested body.
The runtime supplies the layout of the instruction and the resulting call number
in the parser's frame. The branch taken by the generated dispatcher is derived
from that frame, including the skip over byte two.
-/

namespace SolanaLift.LastProof
open Trjitt Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

private theorem keep_ctx {fs : List Code} {d n : Nat} {s t : St} {c : Code}
    (x : Exec fs d c s n t) (fp : c.keepsFp = true) (ctx : Ctx 65 s) : Ctx 65 t := by
  have rd := runs_rd x
  have ep := exec_fp x fp
  simp only [Out.st] at rd ep
  exact ⟨fun h => ctx.1 (fun i hi => by rw [← rd]; exact h i hi),
    by rw [ep]; exact ctx.2.1, by rw [ep]; exact ctx.2.2⟩

private theorem all_fp : ∀ cs : List Code, (∀ c ∈ cs, c.keepsFp = true) → (Code.all cs).keepsFp = true
  | [], _ => rfl
  | [c], h => h c (by simp)
  | c :: d :: cs, h => by
    show (c.keepsFp && (Code.all (d :: cs)).keepsFp) = true
    rw [h c (by simp), all_fp (d :: cs) fun x hx => h x (by simp [hx])]
    rfl

private theorem found_fp (name : List UInt64) (parts : List (Code × Nat)) (i : Nat) :
    (callFound name parts i).keepsFp = true := by
  cases i with
  | zero => rfl
  | succ j =>
    unfold callFound
    apply all_fp
    intro c hc
    simp only [headerChecks, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, or_assoc] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | apply all_fp; intro c hc; obtain ⟨⟨v, k⟩, _, rfl⟩ := List.mem_map.mp hc; rfl

theorem Selected.bodyCtx {fs : List Code} {name : List UInt64} {parts : List (Code × Nat)}
    {i : Nat} {body : Code} {s u v t : St} (h : Selected fs name parts i body s u v t) :
    Ctx 65 u := by
  obtain ⟨_, _, _, _, x, -⟩ := h.exec
  exact keep_ctx x (found_fp _ _ _) h.ctx

private def branch (name : List UInt64) (parts : List (Code × Nat)) (z : Code × Nat) : Code :=
  .seq [ld64 r7 fp (-8)] <|
    .unless ⟨.ne, r7, .imm (Int32.ofNat (callByte z.2))⟩ <|
      .all [callFound name parts z.2, .ops [], z.1, callLeft name parts z.2]

private theorem uncons {fs : List Code} {d n : Nat} {s t : St} {c : Code} {cs : List Code}
    (x : Exec fs d (.all (c :: cs)) s n t) :
    ∃ u a b, Exec fs d c s a u ∧ Exec fs d (.all cs) u b t := by
  cases cs with
  | nil => exact ⟨t, n, 0, x, .ops (.nil _)⟩
  | cons head tail =>
    obtain ⟨u, a, b, x₁, x₂, -⟩ := exec_seq x
    exact ⟨u, a, b, x₁, x₂⟩

/-- The saved call byte at the start of the list of guarded bodies. -/
def Called (i : Nat) (s : St) : Prop :=
  get64 s.mem.byte (s.reg fp + off (-8)) = adr (callByte i)

private theorem branch_exec {fs : List Code} {d n i j : Nat} {s t : St} {c : Code}
    {name : List UInt64} {parts : List (Code × Nat)}
    (x : Exec fs d (branch name parts (c, j)) s n t) (ctx : Ctx 65 s) (h : Called i s)
    (le : j ≤ i) (fit : callByte i < 2^31) :
    (j ≠ i ∧ Ctx 65 t ∧ Called i t) ∨ (j = i ∧ ∃ s' u v, Selected fs name parts i c s' u v t) := by
  obtain ⟨s', a, b, ld, rest, -⟩ := exec_seq x
  have ctx' := keep_ctx ld rfl ctx
  have load : s'.reg r7 = adr (callByte i) := by
    obtain ⟨-, rfl⟩ := exec_ops ld (fun _ e => by cases e)
    exact h
  have small : callByte j < 2^31 := by
    unfold callByte at fit ⊢
    split at fit <;> split <;> omega
  have cond : Cond.holds ⟨.ne, r7, .imm (Int32.ofNat (callByte j))⟩ s' =
      (adr (callByte i) != adr (callByte j)) := by
    simp only [Cond.holds, Src.val, evalJcc64, load, sext_ofNat small]
  rcases exec_unless rest with ⟨skip, rfl⟩ | ⟨enter, m, body⟩
  · left
    refine ⟨?_, ctx', ?_⟩
    · intro he
      subst j
      rw [cond] at skip
      simp at skip
    · obtain ⟨-, rfl⟩ := exec_ops ld (fun _ e => by cases e)
      exact h
  · right
    rw [cond, bne_eq_false_iff_eq] at enter
    have e := congrArg UInt64.toNat enter
    rw [toNat_adr (by omega), toNat_adr (by omega)] at e
    have eq : j = i := by
      unfold callByte at e
      split at e <;> split at e <;> omega
    subst j
    obtain ⟨u, nf, _, found, rest, -⟩ := exec_seq body
    obtain ⟨u', _, _, mark, rest, -⟩ := exec_seq rest
    obtain ⟨-, eqMark⟩ := exec_ops mark (fun _ e => by cases e)
    subst u'
    obtain ⟨v, nb, nl, body, left, -⟩ := exec_seq rest
    exact ⟨rfl, s', u, v, ctx', d, nf, nb, nl, found, body, left⟩

private theorem select_from {fs : List Code} {d : Nat} {name : List UInt64} {parts : List (Code × Nat)}
    {body : Code} (k : Nat) {l : List Code} {i n : Nat} {s t : St}
    (x : Exec fs d (.all ((l.zipIdx i).map (branch name parts))) s n t) (ctx : Ctx 65 s)
    (h : Called (i+k) s) (found : l[k]? = some body) (fit : callByte (i+k) < 2^31) :
    ∃ s' u v t', Selected fs name parts (i+k) body s' u v t' ∧ (l.length = k + 1 → t' = t) := by
  induction k generalizing l i n s with
  | zero =>
    cases l with
    | nil => contradiction
    | cons q qs =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst q
      rw [List.zipIdx_cons, List.map_cons] at x
      obtain ⟨t', _, _, x₁, x₂⟩ := uncons x
      rcases branch_exec x₁ ctx h (by omega) fit with ⟨ne, -⟩ | ⟨_, s', u, v, sel⟩
      · exact absurd rfl ne
      · refine ⟨s', u, v, t', sel, ?_⟩
        intro end_
        have nil : qs = [] := by simpa using end_
        subst qs
        change Exec fs d (.ops []) t' _ t at x₂
        obtain ⟨-, eq⟩ := exec_ops x₂ (fun _ e => by cases e)
        exact eq.symm
  | succ k ih =>
    cases l with
    | nil => contradiction
    | cons q qs =>
      rw [List.zipIdx_cons, List.map_cons] at x
      obtain ⟨t', _, _, x₁, x₂⟩ := uncons x
      rcases branch_exec x₁ ctx h (by omega) fit with ⟨-, ctx', h'⟩ | ⟨e, -⟩
      · rw [show i + k.succ = i + 1 + k by omega] at fit h' ⊢
        obtain ⟨s₀, u, v, t₀, sel, end_⟩ := ih x₂ ctx' h' found fit
        exact ⟨s₀, u, v, t₀, sel, fun hl => end_ (by simpa using hl)⟩
      · omega

theorem callParts_selected {fs : List Code} {d n : Nat} {name : List UInt64}
    {parts : List (Code × Nat)} {last body : Code} {i : Nat} {s t : St}
    (x : Exec fs d (callParts name parts last) s n t) (ctx : Ctx 65 s) (h : Called i s)
    (found : (parts.map Prod.fst ++ [last])[i]? = some body) (fit : callByte i < 2^31) :
    ∃ s' u v t', Selected fs name parts i body s' u v t' ∧ (i = parts.length → t' = t) := by
  have y : Exec fs d (.all (((parts.map Prod.fst ++ [last]).zipIdx 0).map (branch name parts))) s n t := x
  obtain ⟨s', u, v, t', sel, end_⟩ := select_from i y ctx (by simpa using h) found (by simpa using fit)
  rw [Nat.zero_add] at sel
  exact ⟨s', u, v, t', sel, fun e => end_ (by simp [e])⟩

/-- A non-closing invocation. This is the interface of the input parser: the
closing branch is disabled and the requested byte survives the hash setup. -/
def ParserFrame (fs : List Code) (name : List UInt64) (used : Nat) (parts : List (Code × Nat))
    (last : Code) (i : Nat) (s : St) : Prop :=
  ∀ parse close setup, inCalls name statementBytes used parts last false =
      .seq parse (.seq close (.unless ⟨.eq, r7, .imm 2⟩ (.seq setup (.seq callHash (callParts name parts last))))) →
    ∀ d a b x y, Exec fs d parse s a x → Exec fs d close x b y →
      Cond.holds ⟨.eq, r7, .imm 2⟩ y = false ∧
      ∀ c e z w, Exec fs d setup y c z → Exec fs d callHash z e w → Ctx 65 w ∧ Called i w

private def dropSeq : Nat → Code → Code
  | n + 1, .seq _ rest => dropSeq n rest
  | _, c => c

private theorem exec_dropSeq {fs : List Code} {d n : Nat} {c : Code} {s t : St}
    (x : Exec fs d c s n t) (k : Nat) : ∃ u m, Exec fs d (dropSeq k c) u m t := by
  induction k generalizing s n c with
  | zero => exact ⟨s, n, x⟩
  | succ k ih =>
    cases c
    case seq a b =>
      obtain ⟨_, _, _, _, tail, _⟩ := exec_seq x
      exact ih tail
    all_goals exact ⟨s, n, x⟩

private def hashSetup : Code := .ops [
  const r0 (.ofNat statementAt), st64 fp (-64) r0, const r1 (.ofNat accountData),
  ld64 r0 r1 (-8), addi r0 (-64), st64 fp (-56) r0, mov r1 fp, addi r1 (-64),
  movi r2 1, mov r3 fp, addi r3 (-48)]

private theorem parser_shape {name : List UInt64} {used : Nat} {parts : List (Code × Nat)}
    {last parse close setup : Code} (shape : inCalls name statementBytes used parts last false =
      .seq parse (.seq close (.unless ⟨.eq, r7, .imm 2⟩ (.seq setup (.seq callHash (callParts name parts last))))) ) :
    parse.keepsFp = true ∧ dropSeq 16 parse = .ops [st64 fp (-8) r7, st64 fp (-16) r9] ∧
    (∃ body stageBody, close = .seq (.unless ⟨.ne, r7, .imm 2⟩ body)
      (.unless ⟨.lt, r7, .imm (Int32.ofNat opStageOpen)⟩ stageBody)) ∧ setup = hashSetup := by
  unfold inCalls stageDispatch at shape
  cases shape
  exact ⟨rfl, rfl, ⟨_, _, rfl⟩, rfl⟩

/-- The parser saves r7 before saving the state pointer in the preceding slot. -/
theorem called_after_store {fs : List Code} {d n i : Nat} {s t : St}
    (x : Exec fs d (.ops [st64 fp (-8) r7, st64 fp (-16) r9]) s n t)
    (number : t.reg r7 = adr (callByte i)) : Called i t := by
  obtain ⟨_, rfl⟩ := exec_ops x (fun _ e => by cases e)
  change get64 (put64 (put64 s.mem.byte (s.reg fp + off (-8)) (s.reg r7))
    (s.reg fp + off (-16)) (s.reg r9)) (s.reg fp + off (-8)) = _
  rw [get64_put64_slot _ _ _ _ _ (by decide), get64_put64]
  exact number

private theorem store_proof {i : Nat} {s : St} (h : Called i s) :
    Called i (run [const r0 (.ofNat statementAt), st64 fp (-64) r0] s) := by
  change get64 (put64 s.mem.byte (s.reg fp + off (-64)) (adr statementAt)) (s.reg fp + off (-8)) = _
  rw [get64_put64_slot _ _ _ _ _ (by decide)]
  exact h

private theorem store_length {i : Nat} {s : St} (h : Called i s) :
    Called i (run [const r1 (.ofNat accountData), ld64 r0 r1 (-8), addi r0 (-64), st64 fp (-56) r0] s) := by
  change get64 (put64 s.mem.byte (s.reg fp + off (-56)) (get64 s.mem.byte (adr accountData + off (-8)) + off (-64)))
    (s.reg fp + off (-8)) = _
  rw [get64_put64_slot _ _ _ _ _ (by decide)]
  exact h

private theorem point_to_digest {i : Nat} {s : St} (h : Called i s) :
    let t := run [mov r1 fp, addi r1 (-64), movi r2 1, mov r3 fp, addi r3 (-48)] s
    Called i t ∧ t.reg r3 = t.reg fp + off (-48) := by
  refine ⟨h, ?_⟩
  asm [off]
  rfl

private theorem called_hash_setup {fs : List Code} {d n i : Nat} {s t : St}
    (x : Exec fs d hashSetup s n t) (h : Called i s) : Called i t ∧ t.reg r3 = t.reg fp + off (-48) := by
  obtain ⟨_, rfl⟩ := exec_ops x (fun _ e => by cases e)
  exact point_to_digest (store_length (store_proof h))

private theorem called_hash {fs : List Code} {d n i : Nat} {s t : St}
    (x : Exec fs d callHash s n t) (h : Called i s) (ptr : s.reg r3 = s.reg fp + off (-48)) :
    Called i t := by
  obtain ⟨_, sys⟩ := exec_sys x
  have out := sys_sha sys
  subst t
  refine Eq.trans (get64_congr ?_) h
  intro j hj
  apply putBytes_out
  rw [SolanaLift.Refine.sha256_length, ptr]
  change ¬ (s.reg fp + 18446744073709551608 + j - (s.reg fp + 18446744073709551568)).toNat < 32
  rw [show s.reg fp + 18446744073709551608 + j - (s.reg fp + 18446744073709551568) = 40 + j by grind]
  have low := UInt64.lt_iff_toNat_lt.mp hj
  rw [UInt64.toNat_add]
  simp only [UInt64.reduceToNat] at low ⊢
  omega

/-- Once the runtime input has selected a non-closing, non-staging instruction number in r7,
the emitted parser itself saves it. The two setup stores and the 32-byte digest
write cannot cover that slot. -/
theorem parserFrame_of_number {fs : List Code} {name : List UInt64} {used : Nat}
    {parts : List (Code × Nat)} {last : Code} {i : Nat} {s : St} (ctx : Ctx 65 s)
    (fit : callByte i < opStageOpen)
    (number : ∀ parse rest, inCalls name statementBytes used parts last false = .seq parse rest →
      ∀ d a x, Exec fs d parse s a x → x.reg r7 = adr (callByte i)) :
    ParserFrame fs name used parts last i s := by
  intro parse close setup shape d a b x y px cx
  have reg := number _ _ shape d a x px
  obtain ⟨fp_, stores, ⟨closeBody, stageBody, rfl⟩, rfl⟩ := parser_shape shape
  have saved := exec_dropSeq px 16
  rw [stores] at saved
  obtain ⟨_, _, write⟩ := saved
  have called := called_after_store write reg
  have fit31 : callByte i < 2^31 := by unfold opStageOpen at fit; omega
  have other : x.reg r7 ≠ 2 := by
    intro eq
    rw [reg] at eq
    have bad := congrArg UInt64.toNat eq
    rw [toNat_adr (by omega)] at bad
    change callByte i = 2 at bad
    unfold callByte at bad
    split at bad <;> omega
  obtain ⟨x₁, _, _, cx1, cx2, -⟩ := exec_seq cx
  have skip1 : Cond.holds ⟨.ne, r7, .imm 2⟩ x = true := by
    change (x.reg r7 != 2) = true
    simp [other]
  have same1 := ((exec_unless cx1).resolve_right (fun enter => by rw [skip1] at enter; simp at enter)).2
  subst x₁
  have skip2 : Cond.holds ⟨.lt, r7, .imm (Int32.ofNat opStageOpen)⟩ x = true := by
    simp only [Cond.holds, Src.val, evalJcc64, reg, sext_ofNat (by decide : opStageOpen < 2^31)]
    change decide (adr (callByte i) < adr opStageOpen) = true
    rw [decide_eq_true_iff, UInt64.lt_iff_toNat_lt, toNat_adr (by omega), toNat_adr (by decide)]
    exact fit
  have same2 := ((exec_unless cx2).resolve_right (fun enter => by rw [skip2] at enter; simp at enter)).2
  subst y
  constructor
  · change (x.reg r7 == 2) = false
    simp [other]
  intro c e z w start hash
  have pass := called_hash_setup start called
  exact ⟨keep_ctx hash rfl (keep_ctx start rfl (keep_ctx px fp_ ctx)), called_hash hash pass.1 pass.2⟩

/-- The reservation of byte two and truncation to the immediate width cannot
allow two different supported branches at the same dispatch point. -/
#tooth changed_call_slot : ∀ (i j : Nat) (s : St), callByte i < 2^31 → callByte j < 2^31 →
    i ≠ j → Called i s → ¬ Called j s := by
  intro i j s hi hj different h k
  have e := congrArg UInt64.toNat (Eq.trans (Eq.symm h) k)
  rw [toNat_adr (by omega), toNat_adr (by omega)] at e
  unfold callByte at e
  split at e <;> split at e <;> omega

theorem inCalls_selected {fs : List Code} {d n : Nat} {name : List UInt64} {used : Nat}
    {parts : List (Code × Nat)} {last body : Code} {i : Nat} {s t : St}
    (x : Exec fs d (inCalls name statementBytes used parts last false) s n t)
    (frame : ParserFrame fs name used parts last i s)
    (found : (parts.map Prod.fst ++ [last])[i]? = some body) (fit : callByte i < 2^31) :
    ∃ s' u v t', Selected fs name parts i body s' u v t' ∧ (i = parts.length → t' = t) := by
  obtain ⟨parse, close, setup, hc⟩ := inCalls_dispatch name used parts last
  rw [hc] at x
  obtain ⟨w, _, _, px, rest, -⟩ := exec_seq x
  obtain ⟨y, _, _, cx, rest, -⟩ := exec_seq rest
  obtain ⟨ne, h⟩ := frame parse close setup hc d _ _ w y px cx
  rcases exec_unless rest with ⟨skip, -⟩ | ⟨-, _, rest⟩
  · rw [ne] at skip
    contradiction
  obtain ⟨z, _, _, sx, rest, -⟩ := exec_seq rest
  obtain ⟨s', _, _, hx, partsX, -⟩ := exec_seq rest
  obtain ⟨ctx, called⟩ := h _ _ z s' sx hx
  exact callParts_selected partsX ctx called found fit

#assert_std_axioms SolanaLift.LastProof.inCalls_selected SolanaLift.LastProof.Selected.bodyCtx

#assert_std_axioms called_after_store parserFrame_of_number changed_call_slot

end SolanaLift.LastProof
