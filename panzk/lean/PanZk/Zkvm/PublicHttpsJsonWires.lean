-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonEdge

/-! # Reading the actual scanner instruction stream

A successful call with a child has executed the final call instruction.
The valuation before that instruction witnesses every contiguous slice
of the source. Slice boundaries and instruction lists are checked by
definitional equality against the installed reader, for either cell.
-/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

abbrev Val := Nat → Word

structure Slice (m : Heap) (sp : SpongeRel) (V : Val) (n : Nat) (ops : List SOp) : Prop where
  nf : ∀ o ∈ ops, o.noField = true
  runs : ∃ es : ESt, es.vals.length = n ∧ Agree V (evalSOps ops es) ∧
    (evalSOps ops es).status = 0#64 ∧
    ∀ q ∈ (evalSOps ops es).log, ReplyOk m sp q

variable {m : Heap} {sp : SpongeRel} {V : Val} {n : Nat} {ops : List SOp}

def advanceBy (n : Nat) : List SOp → Nat
  | [] => n
  | op :: rest => advanceBy (n + op.outs) rest

theorem Slice.drop (h : Slice m sp V n ops) (i : Nat) :
    Slice m sp V (advanceBy n (ops.take i)) (ops.drop i) := by
  induction i generalizing ops n with
  | zero => simpa [advanceBy]
  | succ i ih =>
    cases ops with
    | nil => exact h
    | cons op rest =>
      obtain ⟨es, size, a, z, l⟩ := h.runs
      have k : (estep es op).vals.length = n + op.outs := by
        rw [(estep_vals_len_and_extends es op (h.nf op List.mem_cons_self)).1, size]
      exact ih (ops := rest) (n := n + op.outs)
        ⟨fun u hu => h.nf u (List.mem_cons_of_mem _ hu), estep es op, k, a, z, l⟩

theorem Slice.take (h : Slice m sp V n ops) (i : Nat) : Slice m sp V n (ops.take i) := by
  have nf := h.nf
  obtain ⟨es, size, a, z, l⟩ := h.runs
  refine ⟨fun u hu => nf u (List.mem_of_mem_take hu), es, size, ?_⟩
  have rest : ∀ u ∈ ops.drop i, u.noField = true := fun u hu => nf u (List.mem_of_mem_drop hu)
  have cut : evalSOps ops es = evalSOps (ops.drop i) (evalSOps (ops.take i) es) := by
    rw [← evalSOps_append, List.take_append_drop]
  rw [cut] at a z l
  obtain ⟨other, eq⟩ := evalSOps_log_extends _ (evalSOps (ops.take i) es) rest
  rw [eq] at l
  exact ⟨Agree.of_extends (evalSOps_extends _ _ rest) a, evalSOps_status_zero _ _ z,
    fun q hq => l q (List.mem_append_left _ hq)⟩

theorem Slice.read {α : Type} {f : SemM α} {g : W .mask} {P : α → Nat → Prop}
    (h : Slice m sp V n (runSem f g n).2.2) (hg : g.id < n)
    (wp : ∀ es, SemBWP m sp (fun _ => True) V g ((V g.id).getLsbD 0) n es f
      (fun x n' _ => P x n')) : P (runSem f g n).1 (runSem f g n).2.1 := by
  obtain ⟨es, size, a, z, l⟩ := h.runs
  exact (wp es).hold size hg rfl a z (fun qr hq => ⟨l qr hq, fun _ _ => trivial⟩)

def toCall (cell : Nat) := (scanner cell).ops.take 729

def nextWires := [2, 719, 722, 725, 731, 7, 8, 734, 735, 742, 699, 700, 656, 695, 697,
  17, 18, 691, 692, 693, 694, 744]

theorem call_layout (cell : Nat) :
    (scanner cell).ops = toCall cell ++ [.call 746 745 702 1 nextWires true] := by rfl

theorem noEarlier (cell : Nat) : (toCall cell).countP hasRecord = 0 := by rfl

structure Wiring (cell : Nat) (m : Heap) (sp : SpongeRel) (x y : SRec) (V : Val) : Prop where
  ops : Slice m sp V 24 (toCall cell)
  pos : V 0 = x.arg0
  lim : V 1 = x.arg1
  carry : ∀ i < 22, V (2+i) = x.carry.getD i 0#64
  active : (V 746).getLsbD 0 = true
  next : y.arg0 = V 702
  last : y.arg1 = V 1
  out : y.carry = nextWires.map V

private theorem readLast {src : SemSrc} {before : List SOp} {x y : SRec}
    (shape : src.ops = before ++ [.call 746 745 702 1 nextWires true])
    (nocall : before.countP hasRecord = 0)
    (nf : ∀ o ∈ src.ops, o.noField = true)
    (size : x.carry.length = 22) (rs : List Reply)
    (ok : (evalSrc src x.arg0 x.arg1 x.fuelIn x.carry rs).status = 0#64)
    (out : (evalSrc src x.arg0 x.arg1 x.fuelIn x.carry rs).log.filterMap callRec = [y])
    (env : ∀ q ∈ (evalSrc src x.arg0 x.arg1 x.fuelIn x.carry rs).log, ReplyOk m sp q) :
    ∃ V : Val, Slice m sp V 24 before ∧ V 0 = x.arg0 ∧ V 1 = x.arg1 ∧
      (∀ i < 22, V (2+i) = x.carry.getD i 0#64) ∧ (V 746).getLsbD 0 = true ∧
      y.arg0 = V 702 ∧ y.arg1 = V 1 ∧ y.carry = nextWires.map V := by
  let init := einit src x.arg0 x.arg1 x.fuelIn x.carry rs
  let es := evalSOps before init
  have nw : ∀ o ∈ before, o.noField = true := by
    intro o ho
    apply nf
    rw [shape]
    exact List.mem_append_left _ ho
  have prefixLog : es.log.filterMap callRec = [] := by
    have bound := logBound before (init, [])
    rw [foldl_estepX_eq_evalSOps _ nw, nocall] at bound
    change (es.log.filterMap callRec).length ≤ 0 at bound
    simpa using bound
  have last : (src.ops.foldl estepX (init, [])).1 =
      estep es (.call 746 745 702 1 nextWires true) := by
    rw [foldl_estepX_eq_evalSOps _ nf, shape, evalSOps_append]
    rfl
  change (src.ops.foldl estepX (init, [])).1.status = _ at ok
  change (src.ops.foldl estepX (init, [])).1.log.filterMap callRec = _ at out
  change ∀ q ∈ (src.ops.foldl estepX (init, [])).1.log, ReplyOk m sp q at env
  rw [last] at ok out env
  have good := estep_status_zero _ _ ok
  simp only [estep, callOp, ESt.runs, good, decide_true, Bool.true_and] at out
  split at out
  next live =>
    simp only [ESt.push, ESt.pushAll, ESt.ask, List.filterMap_append, prefixLog,
      List.filterMap_cons, callRec, List.filterMap_nil, List.nil_append, List.cons.injEq] at out
    have after := estep_log_extends es (.call 746 745 702 1 nextWires true) rfl
    obtain ⟨extra, eq⟩ := after
    rw [eq] at env
    have len : init.vals.length = 24 := by simp [init, einit, size]
    have agree : Agree es.v init := Agree.of_extends (evalSOps_extends before init nw)
      (show Agree es.v es from fun _ _ => rfl)
    refine ⟨es.v, ⟨nw, init, len, fun _ _ => rfl, good,
      fun q hq => env q (List.mem_append_left _ hq)⟩, agree 0 (by omega),
      agree 1 (by omega), ?_, live, ?_⟩
    · intro i hi
      rw [agree _ (by omega), ESt.v]
      change (x.arg0 :: x.arg1 :: x.carry).getD (2+i) 0#64 = _
      rw [Nat.add_comm]
      rfl
    · rw [← out.1]
      exact ⟨rfl, rfl, rfl⟩
  next =>
    change es.log.filterMap callRec = [y] at out
    rw [prefixLog] at out
    contradiction

theorem Edge.wiring {big : SemBook} {cell : Nat} {x y : SRec}
    (hb : HasPublicHttps big cell) (e : Edge big m sp x y) :
    ∃ V, Wiring cell m sp x y V := by
  obtain ⟨src, hm, hi, len, rs, _, _, st, calls, env⟩ := e.run
  have sel : src = scanner cell := hb.onlyJsonExtract src hm (by
    rw [← BitVec.toNat_ofNat (w := 64), hi, e.reg]; rfl)
  subst src
  have nf : ∀ o ∈ (scanner cell).ops, o.noField = true := by
    have q := semRegionC_no_slots ridJsonExtract "agent_fulfil_json_extract" 1 22 (jsonExtractProg cell)
    unfold scanner
    rw [q.1]; exact q.2.1
  obtain ⟨V, a,b,c,d,f,g,h,i⟩ := readLast (x := x) (call_layout cell) (noEarlier cell)
    nf len rs (st.trans e.ok) calls env
  exact ⟨V, a,b,c,d,f,g,h,i⟩

#assert_std_axioms Edge.wiring call_layout Slice.read
#print axioms Edge.wiring
end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
