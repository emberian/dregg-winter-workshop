-- SPDX-License-Identifier: AGPL-3.0-or-later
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

end SolanaLift.LastProof
