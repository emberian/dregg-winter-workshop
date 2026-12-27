-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TxSegs

/-!
# Segment replay with finite snapshots

This is the direct replay route for recorded frames. The stage inputs
and every hand-off are checked at their own atom bases. To compare a
snapshot to the cut memory as functions, check a finite prefix and prove
both tails are zero. The table route in SegTableCheck is independent.
-/

namespace Dreggference.Evm.TxSegs
open Jaune Recording Sym Census TxKeys Seg
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabDsl
set_option autoImplicit false

theorem handWordsB_sound {w : Nat → U256} {next : Nat} {hand : Handoff}
    (ok : handWordsB w next hand = true) : hand.Words w next := by
  cases hand with
  | fall => trivial
  | jump => simpa [handWordsB, Handoff.Words] using ok
  | jumpi taken => cases taken <;> simpa [handWordsB, Handoff.Words] using ok

/-- A prefix comparison is enough only when no write can change its tail.
A zero-length copy may have an arbitrary destination. -/
def fitsSnapshot (env : Env) (size : Nat) : Mem → Bool
  | .zero => true
  | .entry b => decide (env.msize b ≤ size)
  | .write h c o d =>
    let n := (d.bytes env).length
    decide (n = 0 ∨ (c.eval env).toNat + o + n ≤ size) && fitsSnapshot env size h
  | .copy h c src _ l =>
    let n := src.count env (l.eval env).toNat
    decide (n = 0 ∨ (c.eval env).toNat + n ≤ size) && fitsSnapshot env size h

theorem snapshot_tail (w : Words) (ctx : CallContext) (base j : Nat)
    (hj : (w.env ctx).msize base ≤ j) : (w.env ctx).mem base j = 0 := by
  simp only [Words.env] at hj ⊢
  cases h : w.mem[base]? with
  | none => rfl
  | some m =>
    rw [h] at hj
    exact mb_of_size_le m hj

theorem fitsSnapshot_tail {env : Env} (zero : ∀ b j, env.msize b ≤ j → env.mem b j = 0)
    {size j : Nat} (hj : size ≤ j) : ∀ m, fitsSnapshot env size m = true → Mem.byte env m j = 0
  | .zero, _ => rfl
  | .entry b, ok => by
    simp only [fitsSnapshot, decide_eq_true_eq] at ok
    exact zero b j (Nat.le_trans ok hj)
  | .write h c o d, ok => by
    simp only [fitsSnapshot, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [Mem.byte, ite_eq_right (by omega)]
    exact fitsSnapshot_tail zero hj h ok.2
  | .copy h c src o l, ok => by
    simp only [fitsSnapshot, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [Mem.byte, ite_eq_right (by omega)]
    exact fitsSnapshot_tail zero hj h ok.2

/-- Read the same finite bytes as the replay and certify the zero extension. -/
def snapshotB (env : Env) (b b' : Nat) (st : Stuck) : Bool :=
  let localEnv := env.comap (b + ·)
  let sz := env.msize b'
  let cm := concMem localEnv sz st.state.mem
  sz == st.state.msize.eval localEnv && fitsSnapshot localEnv sz st.state.mem &&
    (List.range sz).all fun k => env.mem b' k == cm.getD k 0

theorem snapshotB_sound {env : Env} (zero : ∀ b j, env.msize b ≤ j → env.mem b j = 0)
    {b b' : Nat} {st : Stuck} (ok : snapshotB env b b' st = true) :
    env.mem b' = st.state.mem.byte (env.comap (b + ·)) ∧
    env.msize b' = st.state.msize.eval (env.comap (b + ·)) := by
  simp only [snapshotB, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at ok
  refine ⟨?_, ok.1.1⟩
  funext j
  by_cases hj : j < env.msize b'
  · simpa only [concMem, memBytes, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some, Nat.zero_add]
      using ok.2 j hj
  · have h := Nat.le_of_not_lt hj
    rw [zero b' j h]
    exact (fitsSnapshot_tail (env := env.comap (b + ·)) (fun i => zero (b + i)) h _ ok.1.2).symm

/-- Check all routes through the cut. Cache the routing table once. -/
def cutB (code : ByteArray) (env : Env) (s s' : Stage) (p : SegPlan) (st : Stuck) : Bool :=
  let routes := cutRoutes p.depth st.state
  let w := fun j => (routes j).eval env s.base (cutPub p s.pubIo)
  s.hand.codeOk (codeTable code).getOp (codeTable code).jumpOk st.state.pc s'.start &&
    st.state.stack.length + (s.depth - p.depth) == s.hand.drop + s'.depth &&
    handWordsB w s'.start s.hand &&
    ((List.range s'.depth).all fun j => env.obs (s'.base + j) == w (s.hand.drop + j)) &&
    (match st.state.rd with
     | some j => env.rd s'.base == env.rd (s.base + j)
     | none => false) && snapshotB env s.base s'.base st

theorem cutB_sound {code : ByteArray} {env : Env} (zero : ∀ b j, env.msize b ≤ j → env.mem b j = 0)
    {s s' : Stage} {p : SegPlan} {st : Stuck} (ok : cutB code env s s' p st = true) :
    Link code env s s' p st := by
  simp only [cutB, cutRoutes_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at ok
  obtain ⟨⟨⟨⟨⟨hc, hl⟩, hh⟩, hw⟩, hr⟩, hm⟩ := ok
  obtain ⟨mem, sz⟩ := snapshotB_sound zero hm
  refine ⟨hc, hl, handWordsB_sound hh, hw, mem, sz, ?_⟩
  cases he : st.state.rd with
  | none => rw [he] at hr; cases hr
  | some j => exact ⟨j, rfl, by simpa [he] using hr⟩

/-- Full replay against finite snapshots. Unlike the table route, this
checks individual memory words and range requests directly. -/
def checkChain (feats : List Feature) (code : ByteArray) (env : Env) : Stage → List Stage → Bool
  | s, rest =>
    match segPlan feats code s.start s.ext s.shape with
    | none => false
    | some p =>
      keyHypB p.spec s.pubIo (env.comap (s.base + ·)) &&
        decide (p.depth ≤ s.depth) && decide (s.depth + s.ext.span.size ≤ 1024) &&
        match rest, p.cut with
        | [], none => true
        | s' :: ss, some st => cutB code env s s' p st && checkChain feats code env s' ss
        | _, _ => false

theorem checkChain_sound {feats : List Feature} {code : ByteArray} {env : Env}
    (zero : ∀ b j, env.msize b ≤ j → env.mem b j = 0) (s : Stage) (rest : List Stage)
    (ok : checkChain feats code env s rest = true) :
    SegChain feats code env (s :: rest) ∧ MemsOk feats code env (s :: rest) := by
  induction rest generalizing s with
  | nil =>
    unfold checkChain at ok
    split at ok
    · cases ok
    · rename_i p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨⟨hk, hd⟩, hr⟩, tail⟩ := ok
      have key := keyHypB_sound hk
      have hc : p.cut = none := by
        cases h : p.cut with
        | none => rfl
        | some st => rw [h] at tail; cases tail
      refine ⟨⟨p, hp, ⟨⟨key.defs, key.atoms, key.reads, key.cds⟩, hd, hr⟩, hc⟩, ?_⟩
      intro x hx q hq
      obtain rfl := List.mem_singleton.mp hx
      rw [hp, Option.some.injEq] at hq
      subst hq
      exact ⟨key.mems, key.reqs⟩
  | cons s' ss ih =>
    unfold checkChain at ok
    split at ok
    · cases ok
    · rename_i p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨⟨hk, hd⟩, hr⟩, tail⟩ := ok
      have key := keyHypB_sound hk
      cases hc : p.cut with
      | none => rw [hc] at tail; cases tail
      | some st =>
        simp only [hc, Bool.and_eq_true] at tail
        obtain ⟨chain, mems⟩ := ih s' tail.2
        refine ⟨⟨p, hp, ⟨⟨key.defs, key.atoms, key.reads, key.cds⟩, hd, hr⟩,
          st, hc, cutB_sound zero tail.1, chain⟩, ?_⟩
        intro x hx q hq
        rcases List.mem_cons.mp hx with rfl | later
        · rw [hp, Option.some.injEq] at hq
          subst hq
          exact ⟨key.mems, key.reqs⟩
        · exact mems x later q hq

/-- The entry continuation from checked snapshots and a checked lane map.
No separate assumption about any hand-off or memory record is required. -/
theorem checked_cont {members : Nat → Option StackMember} {feats : List Feature}
    {code : ByteArray} {s : Stage} {rest : List Stage} {rows : List (Option (Nat × Nat))}
    (proved : ∀ id m, members id = some m →
      ∃ w, (SegStack.stack (SegStack.trimTemplate m.template) m.count).Sat m.pubIo w)
    (lanes : checkStageMap members feats code (s :: rest) rows = true)
    (w : Words) (ctx : CallContext) (hc : ctx.code = code)
    (hf : ∀ f ∈ feats, f.get ctx.block.rules.opcodes = true)
    (ok : checkChain feats code (w.env ctx) s rest = true)
    {t : Tree} (ht : chainTree feats code (s :: rest) = some t) :
    Cont (w.env ctx) (segEntryAt s.base s.start s.depth) t := by
  obtain ⟨chain, mems⟩ := checkChain_sound (snapshot_tail w ctx) s rest ok
  exact chain_cont hc hf rest s t (mapped_accepted proved lanes) chain mems ht

#assert_std_axioms checked_cont

end Dreggference.Evm.TxSegs
