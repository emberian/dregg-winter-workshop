-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.CallReads
import SolanaLift.LastProof.CallDispatch
import SolanaLift.LastProof.CutFrame

/-!
# The calls that yield a completed receipt

Use the bodies selected by `verifier_selected`. The runtime carries the bytes of
the state account from one transaction to the next. The code establishes the
successor index and the restored heap, and writes CHECKED and the statement on
the final call. A later call's index is allowed to be any nonzero index until
its status check determines which one.
-/

namespace SolanaLift.LastProof
open Trjitt Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

/-- A selected body of `inCalls`, in the context required by `steps_exec`. -/
structure SliceRun (E : Env) (fs : List Code) (I : Bytes) (σ : VSt)
    (l : List Step) (M N : Bytes) : Prop where
  exec : ∃ (s t : St) (d n : Nat), s.mem.byte = M ∧ t.mem.byte = N ∧
    Ctx 65 s ∧ Exec fs d (.all (l.map Step.code)) s n t
  reads : SliceReads E I M σ l

/-- The last instruction of the last branch. `base` is the state data pointer
saved in the frame. The statement being copied belongs to the original proof. -/
structure Finish (fs : List Code) (I M state : Bytes) (base : UInt64) : Prop where
  layout : input ≤ base.toNat ∧ base.toNat + savedAt statementBytes ≤ 2^64 ∧
    statementAt + statementBytes ≤ base.toNat
  copy : ∃ (s t : St) (d n : Nat), s.mem.byte = M ∧ t.mem.byte = state ∧
    get64 s.mem.byte (s.reg fp + off (-16)) = base ∧ Exec fs d checkedCopy s n t
  statement : ∀ j, j < statementWords →
    get64 M (adr (statementAt + 8*j)) = get64 I (adr (statementAt + 8*j))

/-- All the called bodies, in order. Each cut carries the byte count from the
emitter and transfers the corresponding prefix via the state account. -/
inductive CallChain (E : Env) (fs : List Code) (I state : Bytes) (base : UInt64)
    (last : List Step) : List (List Step × Nat) → VSt → Bytes → Prop
  | finish {σ M N} (x : SliceRun E fs I σ last M N) (end_ : Finish fs I N state base) :
    CallChain E fs I state base last [] σ M
  | next {l count rest σ M N M'}
    (x : SliceRun E fs I σ l M N)
    (heap : HeapLink fs count N M')
    (known : ∀ a v, (runV E I l σ).elts a = some v → input ≤ a →
      ∀ j : Nat, j < 24 → M' (adr (a+j)) = N (adr (a+j)))
    (tail : CallChain E fs I state base last rest (runV E I l σ) M') :
    CallChain E fs I state base last ((l, count) :: rest) σ M

/-- The heap saved by each cut covers the values known up to that cut. -/
def CutCoverage (E : Env) (I : Bytes) (σ : VSt) (xs : List (List Step × Nat)) : Prop :=
  ∀ done l count rest, xs = done ++ (l, count) :: rest →
    SavedBound count (runV E I ((done.map Prod.fst).flatten ++ l) σ)

section
variable {E : Env} {fs : List Code} {I state : Bytes} {base : UInt64} {last : List Step}
  {xs : List (List Step × Nat)} {σ : VSt} {M : Bytes}

theorem CallChain.checked (h : CallChain E fs I state base last xs σ M) :
    get64 state base = 2 ∧ ∀ j, j < statementWords →
      get64 state (base + adr (saidAt + 8*j)) = get64 I (adr (statementAt + 8*j)) := by
  induction h with
  | next _ _ _ _ ih => exact ih
  | finish _ end_ =>
    obtain ⟨⟨hi, hfit, hs⟩, ⟨s, t, d, n, rfl, rfl, hb, ex⟩, stmt⟩ := end_
    obtain ⟨a, b⟩ := checkedCopy_exec ex base hb hi hfit hs
    exact ⟨a, fun j hj => (b j hj).trans (stmt j hj)⟩

def InPlace (E : Env) (fs : List Code) (l : List Step) : Prop :=
  ∀ st ∈ l, st.Placed E fs ∧
    ∀ f body, st = .part f body → ∀ b ∈ body, b.isPart = false ∧ b.Placed E fs

private theorem slice_sim {l : List Step} {N : Bytes}
    (K : ∀ st, st.isPart = false → StepOk E fs st) (hp : InPlace E fs l)
    (x : SliceRun E fs I σ l M N) (R : Rep M M σ) (F : σ.facts)
    (ok : (runV E I l σ).ok) : Rep M N (runV E I l σ) ∧ (runV E I l σ).facts := by
  rw [x.reads.eq] at ok ⊢
  obtain ⟨s, t, d, n, rfl, rfl, ctx, ex⟩ := x.exec
  exact sim E s.mem.byte l _ _ σ (steps_exec K l hp s n t ex ctx) R F ok

private theorem continuation {l : List Step} {count : Nat}
    (B : CutCoverage E I σ ((l, count) :: xs)) :
    CutCoverage E I (runV E I l σ) xs := by
  intro done steps n rest e
  have b := B ((l, count) :: done) steps n rest (by simp only [List.cons_append, e])
  simpa only [List.map_cons, List.flatten_cons, List.append_assoc, runV, List.foldl_append] using b

theorem CallChain.simulates
    (h : CallChain E fs I state base last xs σ M)
    (K : ∀ st, st.isPart = false → StepOk E fs st)
    (hp : InPlace E fs ((xs.map Prod.fst).flatten ++ last))
    (B : CutCoverage E I σ xs)
    (R : Rep M M σ) (F : σ.facts)
    (ok : (runV E I ((xs.map Prod.fst).flatten ++ last) σ).ok) :
    (runV E I ((xs.map Prod.fst).flatten ++ last) σ).facts := by
  induction h with
  | finish x _ => exact (slice_sim K hp x R F ok).2
  | @next l count rest σ M N M' x link stable _ ih =>
    simp only [List.map_cons, List.flatten_cons, List.append_assoc] at hp
    have left : InPlace E fs l := fun st hs => hp st (List.mem_append_left _ hs)
    have right : InPlace E fs ((rest.map Prod.fst).flatten ++ last) :=
      fun st hs => hp st (List.mem_append_right _ hs)
    have b : SavedBound count (runV E I l σ) := B [] l count rest rfl
    simp only [List.map_cons, List.flatten_cons, List.append_assoc] at ok ⊢
    rw [runV, List.foldl_append] at ok ⊢
    have o := runV_ok E I ((rest.map Prod.fst).flatten ++ last) (runV E I l σ) ok
    obtain ⟨R', F'⟩ := slice_sim K left x R F o
    exact ih right (continuation B) (link.resume R' b stable) F' ok

end

/-- The parser and the runtime agree on the two accounts and retain the
frame's state pointer across the body. The proof account is the first one.
The state account and its owner are identified by their addresses in the
observed output, even if the runtime maps them at a different byte offset. -/
structure CallLayout (I state : Bytes) (base : UInt64) (i : Nat) (s v : St) : Prop where
  called : Called i s
  ptr : statePtr v = s.reg r9
  proof : get64 s.mem.byte (s.reg fp + off (-88)) = adr (input + 8)
  proofAddress : bytesAt s.mem.byte (adr (input + 16)) 32 = bytesAt I (adr (input + 16)) 32
  stateAddress : bytesAt s.mem.byte (s.reg r9 - 80) 32 = bytesAt state (base - 80) 32
  owner : bytesAt s.mem.byte (s.reg r9 - 48) 32 = bytesAt state (base - 48) 32
  digest : bytesAt s.mem.byte (s.reg fp + off (-48)) 32 =
    sha (bytesAt I (adr statementAt) ((get64 I (adr accountData - 8)).toNat - 64))

/-- The boundary data and selected executions of a sequence of invocations.
`s` and `u` are the first invocation's states just before and after `callFound`. -/
inductive EmittedCalls (E : Env) (fs : List Code) (name : List UInt64) (parts : List (Code × Nat))
    (I state : Bytes) (base : UInt64) (last : List Step) :
    List (List Step × Nat) → VSt → Nat → St → St → Prop
  | finish {σ i s u v t}
    (x : Selected fs name parts i (.all (last.map Step.code)) s u v t)
    (accounts : CallLayout I state base i s v)
    (reads : SliceReads E I u.mem.byte σ last)
    (layout : input ≤ base.toNat ∧ base.toNat + savedAt statementBytes ≤ 2^64 ∧
      statementAt + statementBytes ≤ base.toNat)
    (ptr : statePtr v = base) (out : t.mem.byte = state)
    (statement : ∀ j, j < statementWords →
      get64 v.mem.byte (adr (statementAt + 8*j)) = get64 I (adr (statementAt + 8*j))) :
    EmittedCalls E fs name parts I state base last [] σ i s u
  | next {σ : VSt} {i j : Nat} {s u v t s' u' : St} {l : List Step} {count : Nat} {rest : List (List Step × Nat)}
    (x : Selected fs name parts i (.all (l.map Step.code)) s u v t)
    (accounts : CallLayout I state base i s v)
    (reads : SliceReads E I u.mem.byte σ l)
    (writeFits : callByte (i+1) < 2^31) (readFits : callByte (j+1) < 2^31)
    (frame : CutFrame count v t s')
    (known : ∀ a z, (runV E I l σ).elts a = some z → input ≤ a →
      ∀ k : Nat, k < 24 → u'.mem.byte (adr (a+k)) = v.mem.byte (adr (a+k)))
    (tail : EmittedCalls E fs name parts I state base last rest (runV E I l σ) (j+1) s' u') :
    EmittedCalls E fs name parts I state base last ((l, count) :: rest) σ i s u

section
variable {E : Env} {fs : List Code} {name : List UInt64} {parts : List (Code × Nat)}
  {I state : Bytes} {base : UInt64} {last : List Step} {xs : List (List Step × Nat)}
  {σ : VSt} {i : Nat} {s u v t : St}

private theorem run_body {l : List Step} (h : Selected fs name parts i (.all (l.map Step.code)) s u v t)
    (r : SliceReads E I u.mem.byte σ l) : SliceRun E fs I σ l u.mem.byte v.mem.byte := by
  obtain ⟨d, _, nb, _, _, body, _⟩ := h.exec
  exact ⟨⟨u, v, d, nb, rfl, rfl, h.bodyCtx, body⟩, r⟩

private theorem head_body (h : EmittedCalls E fs name parts I state base last xs σ i s u) :
    ∃ body v t, Selected fs name parts i body s u v t := by
  cases h with
  | finish x _ _ _ _ _ _ => exact ⟨_, _, _, x⟩
  | next x _ _ _ _ _ _ _ => exact ⟨_, _, _, x⟩

/-- The checks and copies of the selected branches entail the continuation
relation, for the byte count at each cut in the generated list. -/
theorem EmittedCalls.chain (h : EmittedCalls E fs name parts I state base last xs σ i s u)
    (hn : name.length = 4)
    (shape : ∃ done : List (Code × Nat), done.length = i ∧ parts =
      done ++ xs.map (fun z => (Code.all (z.1.map Step.code), z.2))) :
    CallChain E fs I state base last xs σ u.mem.byte := by
  induction h with
  | @finish σ i s u v t x _ reads layout ptr out statement =>
    obtain ⟨done, rfl, hp⟩ := shape
    have lastIndex : parts[done.length]? = none := by simp [hp]
    obtain ⟨d, _, _, nl, _, _, left⟩ := x.exec
    simp only [callLeft, lastIndex] at left
    exact .finish (run_body x reads) ⟨layout, ⟨v, t, d, nl, rfl, out, ptr, left⟩, statement⟩
  | @next σ i j s u v t s' u' l count rest x _ reads hi hj frame known tail ih =>
    obtain ⟨done, rfl, hp⟩ := shape
    have cut : parts[done.length]? = some (Code.all (l.map Step.code), count) := by
      rw [hp, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    obtain ⟨_, _, _, k⟩ := head_body tail
    obtain ⟨eq, link, _⟩ := x.link k cut hi hj hn frame
    subst j
    refine .next (run_body x reads) link known (ih ⟨done ++ [(Code.all (l.map Step.code), count)], ?_, ?_⟩)
    · simp
    · simp only [hp, List.map_cons, List.append_assoc, List.singleton_append]

end

#assert_std_axioms SolanaLift.LastProof.EmittedCalls.chain SolanaLift.LastProof.CallChain.simulates
  SolanaLift.LastProof.CallChain.checked

end SolanaLift.LastProof
