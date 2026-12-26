import PanZk.Zkvm.SemSpGrows
import PanZk.Zkvm.SemVmTranscriptSound

/-! # What the values of a region builder's operations satisfy

A status-`0` run of a region's operations satisfies every operation's equation
(`run_satX`: `OpsSatX` against the final log, word values and field values,
extending `TransparentReplay.run_sat` to word subtraction and the field
operations). The operations are built by an `SP` program, so the equations are
best read off the program: `Tri E P m Q` says that `m`, started with its
counters of word and field values at `n` and `e`, adds `simpleX` operations
`X` (numbered from there), and that when their equations hold of the valuation
`E` and `P n e` holds, `Q` holds of `m`'s result and the counters after it. The
valuation is fixed (the run's final values), so a fact proved about a value
stays true; the counters only grow (`tri_frame`), so a bound `x < n` stays
true.

The rules: one per primitive (`tri_emit`, `tri_emitE`, and their instances
`tri_const`, `tri_xor`, `tri_or`, `tri_neZero`, `tri_add`, `tri_consRead`,
`tri_trapIf`, `tri_callC`), the composition rules `tri_pure`, `tri_bind`,
`tri_ite`, `tri_forIn`, consequence (`tri_conseq`) and framing (`tri_frame`,
and `tri_grows` for a program that only `Grows`, about whose values nothing is
needed). From them, the meaning of the reading and comparing builders of the
query phase: `readCells`, `arenaWordsAt` and `arenaWordsDyn` read the heap's
words, `neqWords` with a clear bit means the words agree, `orAll` with a clear
bit means every disjunct's bit is clear, and `runFieldHalf` makes the field
half's calls (`FieldCalls`). `src_sat` and `region_tri` give the valuation of a
status-`0` record of a region, under which every triple of its program holds. -/

namespace PanZk.Zkvm.SpTri

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.TransparentReplay (simple OpSat OpsSat outsSum outsSum_append opsSat_append cellWord maskOf_bit
  step_sat)
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.SpGrows (Grows simpleX xouts xoutsSum xoutsSum_append)
open PanZk.Zkvm.SemVmTranscript (cellWord_ofNat)
open PanZk.Zkvm.SemVmQueryPhase (readCells neqWords orAll arenaWordsAt arenaWordsDyn)
open PanZk.Zkvm.BinExtRecursion (frob)
open Dsig.BinField (BinExt320)

set_option autoImplicit false

/-- A valuation of a run: the heap, the sponge relation, the log, the word values and the field
values. -/
structure Env where
  heap : BitVec 64 → BitVec 64 × BitVec 64
  sponge : List (BitVec 64) → Prop
  log : List (Query × Reply)
  w : Nat → BitVec 64
  x : Nat → BinExt320

/-- The field value of `extLin c ts` under the field values `x`. -/
def linVal (x : Nat → BinExt320) (c : BinExt320) (ts : List (Nat × Nat × BinExt320)) : BinExt320 :=
  ts.foldl (fun acc t => acc + t.2.2 * frob t.2.1 (x t.1)) c

/-- The field value of five words. -/
def ofW (ws : List (BitVec 64)) : BinExt320 :=
  BinExt320.ofWords (ws.getD 0 0#64).toNat (ws.getD 1 0#64).toNat (ws.getD 2 0#64).toNat (ws.getD 3 0#64).toNat
    (ws.getD 4 0#64).toNat

/-- The equation an operation at word id `nw` and field id `ne` puts on `E`: `OpSat`'s, for a
read switched off also its two zero words, and for word subtraction and the field operations their
outputs from their operands. -/
def OpSatX (E : Env) (nw ne : Nat) : SOp → Prop
  | .consRead c p => OpSat E.heap E.sponge E.log E.w nw (.consRead c p) ∧
      (c < nw → (E.w c).getLsbD 0 = false → E.w nw = 0#64 ∧ E.w (nw + 1) = 0#64)
  | .sub a b => a < nw → b < nw → E.w nw = E.w a - E.w b
  | .extLin c ts => (∀ t ∈ ts, t.1 < ne) → E.x ne = linVal E.x c ts
  | .extMul a b => a < ne → b < ne → E.x ne = E.x a * E.x b
  | .extFromWords ws => (∀ i ∈ ws, i < nw) → E.x ne = ofW (ws.map E.w)
  | .extToWords a => a < ne → ∀ k < 5, E.w (nw + k) = (limbs (E.x a)).getD k 0#64
  | op => OpSat E.heap E.sponge E.log E.w nw op

/-- Every operation's equation, the first at word id `nw` and field id `ne`. -/
def OpsSatX (E : Env) : Nat → Nat → List SOp → Prop
  | _, _, [] => True
  | nw, ne, op :: rest => OpSatX E nw ne op ∧ OpsSatX E (nw + op.outs) (ne + xouts op) rest

theorem opsSatX_append (E : Env) (a b : List SOp) : ∀ nw ne, OpsSatX E nw ne (a ++ b) ↔
    OpsSatX E nw ne a ∧ OpsSatX E (nw + outsSum a) (ne + xoutsSum a) b := by
  induction a with
  | nil => intro nw ne; simp only [List.nil_append, OpsSatX, outsSum, xoutsSum, Nat.add_zero, true_and]
  | cons op a ih =>
    intro nw ne
    simp only [List.cons_append, OpsSatX, outsSum, xoutsSum, ih, Nat.add_assoc, and_assoc]

/-! ## A run of word and field operations -/

theorem getD_append_lt {α : Type} (l l' : List α) (d : α) (i : Nat) (h : i < l.length) :
    (l ++ l').getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_ge {α : Type} (l l' : List α) (d : α) (i : Nat) (h : l.length ≤ i) :
    (l ++ l').getD i d = l'.getD (i - l.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem getD_prefix {α : Type} {l l' : List α} (h : l <+: l') (i : Nat) (hi : i < l.length) (d : α) :
    l'.getD i d = l.getD i d := by
  obtain ⟨t, rfl⟩ := h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem xv_prefix {xs x : List BinExt320} (h : xs <+: x) (i : Nat) (hi : i < xs.length) : xv x i = xv xs i :=
  getD_prefix h i hi 0

theorem xv_new {xs x : List BinExt320} {v : BinExt320} (h : xs ++ [v] <+: x) : xv x xs.length = v := by
  unfold xv
  rw [getD_prefix h _ (by simp), getD_append_ge _ _ _ _ (Nat.le_refl _), Nat.sub_self]
  rfl

theorem linVal_congr (x1 x2 : Nat → BinExt320) : ∀ (ts : List (Nat × Nat × BinExt320)) (c : BinExt320),
    (∀ t ∈ ts, x1 t.1 = x2 t.1) → linVal x1 c ts = linVal x2 c ts
  | [], _, _ => rfl
  | t :: ts, c, h => by
    unfold linVal
    rw [List.foldl_cons, List.foldl_cons, h t List.mem_cons_self]
    exact linVal_congr x1 x2 ts _ fun t' ht' => h t' (List.mem_cons_of_mem _ ht')

theorem simple_xouts (op : SOp) (h : simple op = true) : simpleX op = true ∧ xouts op = 0 := by
  cases op <;> simp_all [simple, simpleX, xouts]

theorem all_simple_X : ∀ ops : List SOp, ops.all simple = true → ops.all simpleX = true ∧ xoutsSum ops = 0
  | [], _ => ⟨rfl, rfl⟩
  | op :: ops, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := simple_xouts op h.1
    obtain ⟨h3, h4⟩ := all_simple_X ops h.2
    exact ⟨by rw [List.all_cons, h1, h3]; rfl, by simp only [xoutsSum, h2, h4]⟩

theorem simple_of_simpleX (op : SOp) (h : simpleX op = true) (hn : simple op = false) :
    (∃ a b, op = .sub a b) ∨ (∃ c ts, op = .extLin c ts) ∨ (∃ a b, op = .extMul a b) ∨
      (∃ ws, op = .extFromWords ws) ∨ ∃ a, op = .extToWords a := by
  cases op <;> simp_all [simpleX, simple]

/-- **A run of word and field operations.** The run keeps the word values, field values and log it
starts from, adds `outsSum` word values and `xoutsSum` field values; and if the status after it is
`0` and the log is allowed, the same held before it and every operation's equation holds of the
final values against the final log, the first at the starting counters. -/
theorem run_satX (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop) :
    ∀ (ops : List SOp), ops.all simpleX = true → ∀ (es : ESt) (xs : List BinExt320),
      xs <+: (ops.foldl estepX (es, xs)).2 ∧
      (ops.foldl estepX (es, xs)).2.length = xs.length + xoutsSum ops ∧
      (ops.foldl estepX (es, xs)).1.vals.length = es.vals.length + outsSum ops ∧
      (∀ i < es.vals.length, (ops.foldl estepX (es, xs)).1.v i = es.v i) ∧
      es.log <+: (ops.foldl estepX (es, xs)).1.log ∧
      ((ops.foldl estepX (es, xs)).1.status = 0#64 →
        (∀ q ∈ (ops.foldl estepX (es, xs)).1.log, ReplyOk heap sponge q) →
        es.status = 0#64 ∧ (∀ q ∈ es.log, ReplyOk heap sponge q) ∧
        OpsSatX ⟨heap, sponge, (ops.foldl estepX (es, xs)).1.log, (ops.foldl estepX (es, xs)).1.v,
          xv (ops.foldl estepX (es, xs)).2⟩ es.vals.length xs.length ops)
  | [], _, es, xs => ⟨List.prefix_refl _, rfl, rfl, fun _ _ => rfl, List.prefix_refl _,
      fun hst hlog => ⟨hst, hlog, trivial⟩⟩
  | op :: rest, hall, es, xs => by
    rw [List.all_cons, Bool.and_eq_true] at hall
    -- one step: its effect on the values, the log, the status, and its equation
    have step : ∃ e1 x1, estepX (es, xs) op = (e1, x1) ∧ xs <+: x1 ∧ x1.length = xs.length + xouts op ∧
        e1.vals.length = es.vals.length + op.outs ∧ (∀ i < es.vals.length, e1.v i = es.v i) ∧ es.log <+: e1.log ∧
        (e1.status = 0#64 → (∀ q ∈ e1.log, ReplyOk heap sponge q) →
          es.status = 0#64 ∧ (∀ q ∈ es.log, ReplyOk heap sponge q) ∧
          ∀ (L : List (Query × Reply)) (w : Nat → BitVec 64) (x : List BinExt320), e1.log <+: L →
            (∀ i < e1.vals.length, w i = e1.v i) → x1 <+: x →
            OpSatX ⟨heap, sponge, L, w, xv x⟩ es.vals.length xs.length op) := by
      by_cases hs : simple op = true
      · obtain ⟨h2, hlen, hold, hpre, hcond⟩ := step_sat heap sponge op hs es xs
        refine ⟨(estepX (es, xs) op).1, (estepX (es, xs) op).2, rfl, by rw [h2]; exact List.prefix_refl _, ?_, hlen, hold, hpre,
          fun hst hlog => ?_⟩
        · rw [h2]
          cases op <;> simp_all [simple, xouts]
        · obtain ⟨h1, h3, h4⟩ := hcond hst hlog
          refine ⟨h1, h3, fun L w x hL hw _ => ?_⟩
          have := h4 L hL w hw
          by_cases hcr : ∃ c p, op = .consRead c p
          · obtain ⟨c, p, rfl⟩ := hcr
            refine ⟨this, fun hc hbit => ?_⟩
            have hwc : w c = es.v c := by rw [hw c (by rw [hlen]; omega), hold c hc]
            have hrun : es.runs (es.v c) = false := by
              simp only [ESt.runs, ← hwc, hbit, Bool.and_false]
            have he1 : (estepX (es, xs) (.consRead c p)).1 = es.pushAll [0#64, 0#64] := by
              show readOp (es.runs (es.v c)) (es.v p) es = _
              rw [hrun]; rfl
            have hl2 : (estepX (es, xs) (.consRead c p)).1.vals.length = es.vals.length + 2 := hlen
            refine ⟨?_, ?_⟩
            · show w es.vals.length = 0#64
              rw [hw _ (by omega), he1]
              have := PanZk.Zkvm.TransparentRun.v_pushAll_new es [0#64, 0#64] 0
              simpa using this
            · show w (es.vals.length + 1) = 0#64
              rw [hw _ (by omega), he1]
              have := PanZk.Zkvm.TransparentRun.v_pushAll_new es [0#64, 0#64] 1
              simpa using this
          · cases op <;> simp_all [simple, OpSatX]
      · rcases simple_of_simpleX op hall.1 (by simpa using hs) with ⟨a, b, rfl⟩ | ⟨c, ts, rfl⟩ | ⟨a, b, rfl⟩ |
          ⟨ws, rfl⟩ | ⟨a, rfl⟩
        · refine ⟨es.push (es.v a - es.v b), xs, rfl, List.prefix_refl _, rfl, ?_, fun i hi => ?_,
            List.prefix_refl _, fun hst hlog => ⟨hst, hlog, fun L w x _ hw _ ha hb => ?_⟩⟩
          · simp [ESt.push, ESt.pushAll]; rfl
          · exact PanZk.Zkvm.TransparentRun.v_pushAll_old _ _ _ hi
          · show w es.vals.length = w a - w b
            have hl : (es.push (es.v a - es.v b)).vals.length = es.vals.length + 1 := by simp [ESt.push, ESt.pushAll]
            rw [hw _ (by omega), hw a (by omega), hw b (by omega)]
            simp only [ESt.push]
            rw [PanZk.Zkvm.TransparentRun.v_pushAll_old _ _ _ ha, PanZk.Zkvm.TransparentRun.v_pushAll_old _ _ _ hb]
            have := PanZk.Zkvm.TransparentRun.v_pushAll_new es [es.v a - es.v b] 0
            simpa using this
        · refine ⟨es, xs ++ [linVal (xv xs) c ts], rfl, List.prefix_append _ _, by simp [xouts], by simp [SOp.outs],
            fun _ _ => rfl, List.prefix_refl _, fun hst hlog => ⟨hst, hlog, fun L w x _ _ hx hts => ?_⟩⟩
          show xv x xs.length = linVal (xv x) c ts
          rw [xv_new hx]
          exact linVal_congr _ _ ts c fun t ht => (xv_prefix ((List.prefix_append _ _).trans hx) _ (hts t ht)).symm
        · refine ⟨es, xs ++ [xv xs a * xv xs b], rfl, List.prefix_append _ _, by simp [xouts], by simp [SOp.outs],
            fun _ _ => rfl, List.prefix_refl _, fun hst hlog => ⟨hst, hlog, fun L w x _ _ hx ha hb => ?_⟩⟩
          show xv x xs.length = xv x a * xv x b
          have hp := (List.prefix_append _ _).trans hx
          rw [xv_new hx, xv_prefix hp a ha, xv_prefix hp b hb]
        · refine ⟨es, xs ++ [ofW (ws.map es.v)], rfl, List.prefix_append _ _, by simp [xouts], by simp [SOp.outs],
            fun _ _ => rfl, List.prefix_refl _, fun hst hlog => ⟨hst, hlog, fun L w x _ hw hx hws => ?_⟩⟩
          show xv x xs.length = ofW (ws.map w)
          rw [xv_new hx, List.map_congr_left fun i hi => hw i (hws i hi)]
        · refine ⟨es.pushAll (limbs (xv xs a)), xs, rfl, List.prefix_refl _, by simp [xouts],
            by simp [ESt.pushAll, limbs]; rfl, fun i hi => PanZk.Zkvm.TransparentRun.v_pushAll_old _ _ _ hi,
            List.prefix_refl _, fun hst hlog => ⟨hst, hlog, fun L w x _ hw hx ha k hk => ?_⟩⟩
          show w (es.vals.length + k) = (limbs (xv x a)).getD k 0#64
          rw [hw _ (by simp [ESt.pushAll, limbs]; omega), PanZk.Zkvm.TransparentRun.v_pushAll_new,
            xv_prefix hx a ha]
    obtain ⟨e1, x1, he1, hxp, hxl, hlen, hold, hpre, hcond⟩ := step
    obtain ⟨ixp, ixl, ilen, iold, ipre, icond⟩ := run_satX heap sponge rest hall.2 e1 x1
    rw [List.foldl_cons, he1]
    refine ⟨hxp.trans ixp, by rw [ixl, hxl]; simp only [xoutsSum]; omega, by rw [ilen, hlen]; simp only [outsSum]; omega,
      fun i hi => by rw [iold i (by omega)]; exact hold i hi, hpre.trans ipre, fun hst hlog => ?_⟩
    obtain ⟨s1, l1, sat1⟩ := icond hst hlog
    obtain ⟨s0, l0, sat0⟩ := hcond s1 l1
    refine ⟨s0, l0, sat0 _ _ _ ipre iold ixp, ?_⟩
    rw [hlen, hxl] at sat1
    exact sat1

/-! ## Triples over a region builder -/

/-- The equations of `ops`, the first at word id `n` and field id `e`, under `E`. -/
abbrev Env.Sat (E : Env) (n e : Nat) (ops : List SOp) : Prop := OpsSatX E n e ops

/-- **`m` from counters where `P` holds ends where `Q` holds of its result**: `m` adds the `simpleX`
operations `X` (last first) in front of those built, the counters of word and field values advancing
by their values, and if their equations hold under `E` (numbered from the counters) and `P` holds of
the counters, `Q` holds of the result and the counters after `m`. -/
def Tri {α : Type} (E : Env) (P : Nat → Nat → Prop) (m : SP α) (Q : α → Nat → Nat → Prop) : Prop :=
  ∀ s : PB, ∃ X, (m.run s).2.ops = X ++ s.ops ∧ (m.run s).2.nvals = s.nvals + outsSum X.reverse ∧
    (m.run s).2.nexts = s.nexts + xoutsSum X.reverse ∧ X.all simpleX = true ∧
    (E.Sat s.nvals s.nexts X.reverse → P s.nvals s.nexts → Q (m.run s).1 (m.run s).2.nvals (m.run s).2.nexts)

/-- A fact that survives larger counters. -/
def Mono (R : Nat → Nat → Prop) : Prop := ∀ n e n' e', n ≤ n' → e ≤ e' → R n e → R n' e'

section Rules

variable (E : Env)

theorem tri_pure {α : Type} (Q : α → Nat → Nat → Prop) (a : α) : Tri E (Q a) (pure a) Q :=
  fun _ => ⟨[], rfl, rfl, rfl, rfl, fun _ h => h⟩

theorem tri_ret {α : Type} {P : Nat → Nat → Prop} {Q : α → Nat → Nat → Prop} (a : α)
    (h : ∀ n e, P n e → Q a n e) : Tri E P (pure a) Q :=
  fun _ => ⟨[], rfl, rfl, rfl, rfl, fun _ hp => h _ _ hp⟩

theorem tri_bind {α β : Type} {P : Nat → Nat → Prop} {m : SP α} {R : α → Nat → Nat → Prop} {f : α → SP β}
    {Q : β → Nat → Nat → Prop} (hm : Tri E P m R) (hf : ∀ a, Tri E (R a) (f a) Q) : Tri E P (m >>= f) Q := by
  intro s
  obtain ⟨X, hX, nX, eX, sX, qX⟩ := hm s
  obtain ⟨Y, hY, nY, eY, sY, qY⟩ := hf (m.run s).1 (m.run s).2
  refine ⟨Y ++ X, ?_, ?_, ?_, ?_, fun hsat hP => ?_⟩
  · show ((f (m.run s).1).run (m.run s).2).2.ops = _
    rw [hY, hX, List.append_assoc]
  · show ((f (m.run s).1).run (m.run s).2).2.nvals = _
    rw [nY, nX, List.reverse_append, outsSum_append, Nat.add_assoc]
  · show ((f (m.run s).1).run (m.run s).2).2.nexts = _
    rw [eY, eX, List.reverse_append, xoutsSum_append, Nat.add_assoc]
  · rw [List.all_append, sX, sY]; rfl
  · rw [List.reverse_append, Env.Sat, opsSatX_append] at hsat
    have h1 := qX hsat.1 hP
    rw [← nX, ← eX] at hsat
    exact qY hsat.2 h1

theorem tri_conseq {α : Type} {P P' : Nat → Nat → Prop} {m : SP α} {Q Q' : α → Nat → Nat → Prop}
    (h : Tri E P m Q) (hP : ∀ n e, P' n e → P n e) (hQ : ∀ a n e, Q a n e → Q' a n e) : Tri E P' m Q' := by
  intro s
  obtain ⟨X, hX, nX, eX, sX, qX⟩ := h s
  exact ⟨X, hX, nX, eX, sX, fun hsat hp => hQ _ _ _ (qX hsat (hP _ _ hp))⟩

/-- **Framing.** A fact that survives larger counters survives `m`. -/
theorem tri_frame {α : Type} {P : Nat → Nat → Prop} {m : SP α} {Q : α → Nat → Nat → Prop} (h : Tri E P m Q)
    (R : Nat → Nat → Prop) (hR : Mono R) :
    Tri E (fun n e => P n e ∧ R n e) m (fun a n e => Q a n e ∧ R n e) := by
  intro s
  obtain ⟨X, hX, nX, eX, sX, qX⟩ := h s
  exact ⟨X, hX, nX, eX, sX, fun hsat hp => ⟨qX hsat hp.1, hR _ _ _ _ (by rw [nX]; omega) (by rw [eX]; omega) hp.2⟩⟩

/-- A program that only grows keeps every fact that survives larger counters. -/
theorem tri_grows {α : Type} {m : SP α} (hm : Grows m) (R : Nat → Nat → Prop) (hR : Mono R) :
    Tri E R m (fun _ => R) := by
  intro s
  obtain ⟨X, hX, nX, eX, sX⟩ := hm.ops s
  exact ⟨X, hX, nX, eX, sX, fun _ hp => hR _ _ _ _ (by rw [nX]; omega) (by rw [eX]; omega) hp⟩

/-- **A fact assumed.** For a program that grows, a fact `F` on which its triple depends may be
taken as part of the precondition (the operations it adds do not depend on `F`). -/
theorem tri_assume {α : Type} {P : Nat → Nat → Prop} {m : SP α} {Q : α → Nat → Nat → Prop} (F : Prop)
    (hm : Grows m) (h : F → Tri E P m Q) : Tri E (fun n e => F ∧ P n e) m Q := by
  intro s
  obtain ⟨X, hX, nX, eX, sX⟩ := hm.ops s
  refine ⟨X, hX, nX, eX, sX, fun hsat ⟨hF, hp⟩ => ?_⟩
  obtain ⟨X', hX', -, -, -, qX⟩ := h hF s
  rw [hX] at hX'
  rw [List.append_cancel_right hX'] at hsat
  exact qX hsat hp

/-- A program that only grows, followed by `f`, under a fact that survives larger counters. -/
theorem tri_seq {α β : Type} {m : SP α} {f : α → SP β} {R : Nat → Nat → Prop} {Q : β → Nat → Nat → Prop}
    (hm : Grows m) (hR : Mono R) (hf : ∀ a, Tri E R (f a) Q) : Tri E R (m >>= f) Q :=
  tri_bind E (tri_grows E hm R hR) hf

theorem tri_ite {α : Type} (c : Prop) [Decidable c] {P : Nat → Nat → Prop} {a b : SP α}
    {Q : α → Nat → Nat → Prop} (ha : c → Tri E P a Q) (hb : ¬c → Tri E P b Q) :
    Tri E P (if c then a else b) Q := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem tri_emit (op : SOp) (h : simpleX op = true) (hx : xouts op = 0) (P : Nat → Nat → Prop) :
    Tri E P (SP.emit op) (fun a n e => P a e ∧ n = a + op.outs ∧ OpSatX E a e op) :=
  fun s => ⟨[op], rfl, by show s.nvals + op.outs = s.nvals + (op.outs + 0); rfl,
    by show s.nexts = s.nexts + (xouts op + 0); rw [hx]; rfl, by simp [h], fun hsat hp => ⟨hp, rfl, hsat.1⟩⟩

theorem tri_emitE (op : SOp) (h : simpleX op = true) (ho : op.outs = 0) (hx : xouts op = 1)
    (P : Nat → Nat → Prop) :
    Tri E P (SP.emitE op) (fun a n e => P n a ∧ e = a + 1 ∧ OpSatX E n a op) :=
  fun s => ⟨[op], rfl, by show s.nvals = s.nvals + (op.outs + 0); rw [ho]; rfl,
    by show s.nexts + 1 = s.nexts + (xouts op + 0); rw [hx], by simp [h], fun hsat hp => ⟨hp, rfl, hsat.1⟩⟩

/-- **A loop** over `l` whose body keeps the invariant `I i` (after `i` passes) and goes on. -/
theorem tri_forIn {α β : Type} (l : List α) (f : α → β → SP (ForInStep β)) (I : Nat → β → Nat → Nat → Prop)
    (hf : ∀ i (hi : i < l.length) b,
      Tri E (I i b) (f l[i] b) (fun r n e => ∃ b', r = .yield b' ∧ I (i + 1) b' n e))
    (init : β) : Tri E (I 0 init) (forIn l init f) (fun b n e => I l.length b n e) := by
  induction l generalizing I init with
  | nil => exact tri_pure E _ init
  | cons a as ih =>
    rw [List.forIn_cons]
    refine tri_bind E (hf 0 (by simp) init) fun r => ?_
    intro s
    cases r with
    | yield b' =>
      obtain ⟨X, hX, nX, eX, sX, qX⟩ := ih (fun i => I (i + 1)) (fun i hi b => hf (i + 1) (by simp; omega) b) b' s
      exact ⟨X, hX, nX, eX, sX, fun hsat ⟨b'', hb, hI⟩ => by
        cases hb
        exact qX hsat hI⟩
    | done b' => exact ⟨[], rfl, rfl, rfl, rfl, fun _ ⟨_, hb, _⟩ => by cases hb⟩

end Rules

/-! ## The primitives -/

section Prims

variable (E : Env) (P : Nat → Nat → Prop)

theorem tri_const (c : BitVec 64) : Tri E P (SP.const c) (fun a n e => P a e ∧ n = a + 1 ∧ E.w a = c) :=
  tri_emit E (.const c) rfl rfl P

theorem tri_xor (x y : Nat) :
    Tri E P (SP.xor x y) (fun a n e => P a e ∧ n = a + 1 ∧ (x < a → y < a → E.w a = E.w x ^^^ E.w y)) :=
  tri_emit E (.xor x y) rfl rfl P

theorem tri_or (x y : Nat) :
    Tri E P (SP.or x y) (fun a n e => P a e ∧ n = a + 1 ∧ (x < a → y < a → E.w a = E.w x ||| E.w y)) :=
  tri_emit E (.or x y) rfl rfl P

theorem tri_add (x y : Nat) :
    Tri E P (SP.add x y) (fun a n e => P a e ∧ n = a + 1 ∧ (x < a → y < a → E.w a = E.w x + E.w y)) :=
  tri_emit E (.add x y) rfl rfl P

theorem tri_sub (x y : Nat) :
    Tri E P (SP.sub x y) (fun a n e => P a e ∧ n = a + 1 ∧ (x < a → y < a → E.w a = E.w x - E.w y)) :=
  tri_emit E (.sub x y) rfl rfl P

theorem tri_shift (x : Nat) (op : PanZk.Zkvm.WordCompile.ShiftOp) :
    Tri E P (SP.shift x op) (fun a n e => P a e ∧ n = a + 1 ∧ (x < a → E.w a = op.eval (E.w x))) :=
  tri_emit E (.shift x op) rfl rfl P

theorem tri_mux (m t f : Nat) :
    Tri E P (SP.mux m t f)
      (fun a n e => P a e ∧ n = a + 1 ∧ (m < a → t < a → f < a → E.w a = if (E.w m).getLsbD 0 then E.w t else E.w f)) :=
  tri_emit E (.mux m t f) rfl rfl P

theorem tri_neZero (x : Nat) :
    Tri E P (SP.neZero x) (fun a n e => P a e ∧ n = a + 1 ∧ (x < a → E.w a = maskOf (decide (E.w x ≠ 0#64)))) :=
  tri_emit E (.neZero x) rfl rfl P

theorem tri_callC (c k a0 a1 : Nat) (cs : List Nat) :
    Tri E P (SP.callC c k a0 a1 cs)
      (fun a n e => P a e ∧ n = a + 1 ∧ OpSat E.heap E.sponge E.log E.w a (.call c k a0 a1 cs false)) :=
  tri_emit E (.call c k a0 a1 cs false) rfl rfl P

theorem tri_consRead (c p : Nat) :
    Tri E P (SP.consRead c p) (fun r n e => P r.1 e ∧ r.2 = r.1 + 1 ∧ n = r.1 + 2 ∧
      (c < r.1 → p < r.1 → (E.w c).getLsbD 0 = true → E.w r.1 = (E.heap (E.w p)).1 ∧ E.w r.2 = (E.heap (E.w p)).2)) :=
  tri_bind E (tri_emit E (.consRead c p) rfl rfl P) fun a =>
    tri_ret E (a, a + 1) fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, rfl, h2, h3.1⟩

/-- **A read switched off** gives two zero words. -/
theorem tri_consReadOff (c p : Nat) :
    Tri E P (SP.consRead c p) (fun r n e => P r.1 e ∧ r.2 = r.1 + 1 ∧ n = r.1 + 2 ∧
      (c < r.1 → (E.w c).getLsbD 0 = false → E.w r.1 = 0#64 ∧ E.w r.2 = 0#64)) :=
  tri_bind E (tri_emit E (.consRead c p) rfl rfl P) fun a =>
    tri_ret E (a, a + 1) fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, rfl, h2, h3.2⟩

theorem tri_trapIf (c : Nat) :
    Tri E P (SP.trapIf c) (fun _ n e => P n e ∧ (c < n → (E.w c).getLsbD 0 = false)) :=
  tri_bind E (tri_emit E (.trap c) rfl rfl P) fun a =>
    tri_ret E () fun _ _ ⟨h1, h2, h3⟩ => by subst h2; exact ⟨h1, h3⟩

theorem tri_addK (x : Nat) (k : BitVec 64) :
    Tri E P (SP.addK x k) (fun a n e => (∃ b, P b e ∧ a = b + 1) ∧ n = a + 1 ∧ (x < a → E.w a = E.w x + k)) :=
  tri_bind E (tri_const E P k) fun b =>
    tri_conseq E (tri_add E _ x b) (fun _ _ h => h) fun a n e ⟨⟨hP, hb, hw⟩, h2, h3⟩ =>
      ⟨⟨b, hP, hb⟩, h2, fun hx => by rw [h3 hx (by omega), hw]⟩

theorem tri_extLinC (c : BinExt320) (ts : List (Nat × Nat × BinExt320)) :
    Tri E P (SP.extLinC c ts) (fun a n e => P n a ∧ e = a + 1 ∧ ((∀ t ∈ ts, t.1 < a) → E.x a = linVal E.x c ts)) :=
  tri_emitE E (.extLin c ts) rfl rfl rfl P

theorem tri_extMul (x y : Nat) :
    Tri E P (SP.extMul x y) (fun a n e => P n a ∧ e = a + 1 ∧ (x < a → y < a → E.x a = E.x x * E.x y)) :=
  tri_emitE E (.extMul x y) rfl rfl rfl P

theorem tri_extFromWords (ws : List Nat) :
    Tri E P (SP.extFromWords ws) (fun a n e => P n a ∧ e = a + 1 ∧ ((∀ i ∈ ws, i < n) → E.x a = ofW (ws.map E.w))) :=
  tri_emitE E (.extFromWords ws) rfl rfl rfl P

theorem tri_extToWords (y : Nat) :
    Tri E P (SP.extToWords y) (fun ws n e => (∃ a, P a e ∧ ws = [a, a + 1, a + 2, a + 3, a + 4] ∧ n = a + 5 ∧
      (y < e → ∀ k < 5, E.w (a + k) = (limbs (E.x y)).getD k 0#64))) :=
  tri_bind E (tri_emit E (.extToWords y) rfl rfl P) fun a =>
    tri_ret E _ fun _ _ ⟨h1, h2, h3⟩ => ⟨a, h1, rfl, h2, h3⟩

end Prims

/-! ## Reading and comparing -/

section Read

variable (E : Env)

/-- What `readCells en c _` has established after `i` cells, its words so far `ws`, at counter `n`. -/
def CellsInv (en c i : Nat) (ws : List Nat) (n _e : Nat) : Prop :=
  en < n ∧ c < n ∧ ws.length = 2 * i ∧ (∀ x ∈ ws, x < n) ∧ ∀ m < 2 * i, E.w (ws.getD m 0) = cellWord E.heap (E.w c) m

/-- Before the first cell no word is read. -/
theorem cellsInv_start {en c n e : Nat} (hen : en < n) (hc : c < n) : CellsInv E en c 0 [] n e :=
  ⟨hen, hc, rfl, fun _ h => absurd h List.not_mem_nil, fun m hm => absurd hm (by omega)⟩

theorem cellsInv_step (en c i : Nat) (ws : List Nat) (hen : (E.w en).getLsbD 0 = true) (m : SP Nat)
    (hm : Tri E (CellsInv E en c i ws) m
      (fun ad n e => CellsInv E en c i ws n e ∧ ad < n ∧ E.w ad = E.w c + BitVec.ofNat 64 i)) :
    Tri E (CellsInv E en c i ws) (m >>= fun ad => SP.consRead en ad >>= fun x => pure (ForInStep.yield (ws ++ [x.1, x.2])))
      (fun r n e => ∃ b', r = .yield b' ∧ CellsInv E en c (i + 1) b' n e) := by
  refine tri_bind E hm fun ad => ?_
  refine tri_bind E (tri_consRead E _ en ad) fun xy => ?_
  obtain ⟨x, y⟩ := xy
  refine tri_ret E _ fun n e ⟨⟨⟨h1, h2, h3, h4, h5⟩, hlt, hw⟩, hy, hn, hrd⟩ => ?_
  dsimp only at hy hn hrd
  subst hy hn
  obtain ⟨hx0, hx1⟩ := hrd h1 hlt hen
  refine ⟨_, rfl, by omega, by omega, by simp [h3]; omega, fun z hz => ?_, fun m hm => ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with hz | rfl | rfl
    · have := h4 z hz; omega
    · omega
    · omega
  · by_cases hm' : m < 2 * i
    · rw [getD_append_lt _ _ _ _ (by omega)]
      exact h5 m hm'
    · rw [getD_append_ge _ _ _ _ (by omega), h3]
      unfold cellWord
      rcases (show m = 2 * i ∨ m = 2 * i + 1 by omega) with rfl | rfl
      · simp only [Nat.sub_self, List.getD_cons_zero, Nat.mul_mod_right, ite_true,
          show 2 * i / 2 = i by omega, hx0, hw]
      · simp only [show 2 * i + 1 - 2 * i = 1 by omega, List.getD_cons_succ, List.getD_cons_zero,
          show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega, hx1, hw]
        rfl

/-- **`readCells`.** Under an enabled reader, word `m` of the cells read is word `m` of the cells
from the address. -/
theorem tri_readCells (en c k : Nat) (hen : (E.w en).getLsbD 0 = true) :
    Tri E (fun n _ => en < n ∧ c < n) (readCells en c k) (fun ws n e => CellsInv E en c k ws n e) := by
  unfold readCells
  simp only [bind_pure]
  refine tri_conseq E (tri_forIn E (List.range k) _ (CellsInv E en c) ?_ [])
    (fun n _ h => cellsInv_start E h.1 h.2) fun ws n e h => by
      rwa [List.length_range] at h
  intro i hi ws
  simp only [List.getElem_range]
  refine tri_ite E _ (fun h0 => cellsInv_step E en c i ws hen _ ?_) fun h0 => cellsInv_step E en c i ws hen _ ?_
  · subst h0
    exact tri_ret E c fun n e h => ⟨h, h.2.1, (BitVec.add_zero _).symm⟩
  · refine tri_conseq E (tri_addK E _ c _) (fun _ _ h => h) fun a n e ⟨⟨b, hP, hb⟩, hn, hw⟩ => ?_
    subst hb hn
    obtain ⟨h1, h2, h3, h4, h5⟩ := hP
    exact ⟨⟨by omega, by omega, h3, fun x hx => by have := h4 x hx; omega, h5⟩, by omega, hw (by omega)⟩

/-- **`arenaWordsAt`.** Under an enabled reader, word `j` read is word `w0 + j` of the heap's words
from cell `0`. -/
theorem tri_arenaWordsAt (en w0 k : Nat) (hen : (E.w en).getLsbD 0 = true) :
    Tri E (fun n _ => en < n) (arenaWordsAt en w0 k) (fun ws n _ => en < n ∧ ws.length = k ∧ (∀ x ∈ ws, x < n) ∧
      ∀ j < k, E.w (ws.getD j 0) = heapStream E.heap 0#64 (w0 + j)) := by
  unfold arenaWordsAt
  refine tri_bind E (tri_const E _ _) fun cb => ?_
  refine tri_bind E (tri_conseq E (tri_frame E (tri_readCells E en cb ((w0 % 2 + k + 1) / 2) hen)
    (fun _ _ => E.w cb = BitVec.ofNat 64 (w0 / 2)) fun _ _ _ _ _ _ h => h)
    (fun n _ ⟨h1, h2, h3⟩ => ⟨⟨by omega, by omega⟩, h3⟩) fun _ _ _ h => h) fun ws => ?_
  refine tri_ret E _ fun n e ⟨⟨h1, _, h3, h4, h5⟩, hcb⟩ => ?_
  have hlen : ((ws.drop (w0 % 2)).take k).length = k := by
    simp only [List.length_take, List.length_drop, h3]; omega
  refine ⟨h1, hlen, fun x hx => h4 x (List.mem_of_mem_drop (List.mem_of_mem_take hx)), fun j hj => ?_⟩
  have hg : ((ws.drop (w0 % 2)).take k).getD j 0 = ws.getD (w0 % 2 + j) 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, ite_true, List.getElem?_drop]
  rw [hg, h5 _ (by omega), hcb, cellWord_ofNat]
  congr 1
  omega

theorem tri_xorMap : ∀ (ps : List (Nat × Nat)),
    Tri E (fun n _ => ∀ p ∈ ps, p.1 < n ∧ p.2 < n) (ps.mapM fun p => SP.xor p.1 p.2)
      (fun ds n _ => (∀ d ∈ ds, d < n) ∧ ((∀ d ∈ ds, E.w d = 0#64) → ∀ p ∈ ps, E.w p.1 = E.w p.2))
  | [] => tri_ret E [] fun _ _ _ => ⟨fun _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
  | p :: ps => by
    rw [List.mapM_cons]
    refine tri_bind E (tri_xor E _ p.1 p.2) fun d => ?_
    refine tri_bind E (tri_conseq E (tri_frame E (tri_xorMap ps)
      (fun n _ => d < n ∧ E.w d = E.w p.1 ^^^ E.w p.2) fun _ _ _ _ h _ ⟨h1, h2⟩ => ⟨by omega, h2⟩)
      (fun n _ ⟨hb, hn, hw⟩ => ?_) fun _ _ _ h => h) fun ds => ?_
    · have h0 := hb p List.mem_cons_self
      subst hn
      exact ⟨fun q hq => by have := hb q (List.mem_cons_of_mem _ hq); omega, by omega, hw h0.1 h0.2⟩
    · refine tri_ret E _ fun n _ ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨fun x hx => ?_, fun hz q hq => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact h3
        · exact h1 x hx
      · rcases List.mem_cons.mp hq with rfl | hq
        · have := hz d List.mem_cons_self
          rw [h4] at this
          exact BitVec.xor_eq_zero_iff.mp this
        · exact h2 (fun x hx => hz x (List.mem_cons_of_mem _ hx)) q hq

/-- A fold of `or`s from `acc` gives a value id below the counter. -/
theorem tri_orFold_lt : ∀ (ds : List Nat) (acc : Nat),
    Tri E (fun n _ => acc < n) (ds.foldlM (fun a d => SP.or a d) acc) (fun r n _ => r < n)
  | [], acc => tri_ret E acc fun _ _ h => h
  | d :: ds, acc => by
    rw [List.foldlM_cons]
    exact tri_bind E (tri_or E _ acc d) fun a =>
      tri_conseq E (tri_orFold_lt ds a) (fun n _ ⟨_, hn, _⟩ => by omega) fun _ _ _ h => h

/-- **A fold of `or`s.** A property of words that an `or` passes to both sides, held by the
result, is held by the start and every disjunct. -/
theorem tri_orFold (Z : BitVec 64 → Prop) (hZ : ∀ a b, Z (a ||| b) → Z a ∧ Z b) :
    ∀ (ds : List Nat) (acc : Nat),
      Tri E (fun n _ => acc < n ∧ ∀ d ∈ ds, d < n) (ds.foldlM (fun a d => SP.or a d) acc)
        (fun r n _ => r < n ∧ (Z (E.w r) → Z (E.w acc) ∧ ∀ d ∈ ds, Z (E.w d)))
  | [], acc => tri_ret E acc fun _ _ h => ⟨h.1, fun hz => ⟨hz, fun _ h => (nomatch h)⟩⟩
  | d :: ds, acc => by
    rw [List.foldlM_cons]
    refine tri_bind E (tri_or E _ acc d) fun a => ?_
    refine tri_conseq E (tri_frame E (tri_orFold Z hZ ds a) (fun n _ => acc < n ∧ d < n ∧ a < n ∧
      E.w a = E.w acc ||| E.w d) fun _ _ _ _ h _ ⟨h1, h2, h3, h4⟩ => ⟨by omega, by omega, by omega, h4⟩)
      (fun n _ ⟨⟨h1, h2⟩, hn, hw⟩ => ?_) fun r n _ ⟨⟨hr, hz⟩, _, _, _, hwa⟩ => ⟨hr, fun hzr => ?_⟩
    · have hd := h2 d List.mem_cons_self
      subst hn
      exact ⟨⟨by omega, fun x hx => by have := h2 x (List.mem_cons_of_mem _ hx); omega⟩, by omega, by omega,
        by omega, hw h1 hd⟩
    · obtain ⟨ha, hds⟩ := hz hzr
      rw [hwa] at ha
      obtain ⟨h1, h2⟩ := hZ _ _ ha
      exact ⟨h1, fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h2
        · exact hds x hx⟩

/-- `neqWords` gives a value id below the counter. -/
theorem tri_neqWords_lt (xs ys : List Nat) : Tri E (fun _ _ => True) (neqWords xs ys) (fun b n _ => b < n) := by
  unfold neqWords
  refine tri_seq E (SpGrows.grows_const _) (fun _ _ _ _ _ _ h => h) fun _ => ?_
  refine tri_seq E (SpGrows.grows_mapM _ (fun _ => SpGrows.grows_xor ..) _) (fun _ _ _ _ _ _ h => h) fun _ => ?_
  refine tri_seq E (SpGrows.grows_foldlM _ (fun _ _ => SpGrows.grows_or ..) _ _) (fun _ _ _ _ _ _ h => h)
    fun acc => ?_
  exact tri_conseq E (tri_neZero E _ acc) (fun _ _ h => h) fun b n _ ⟨_, hn, _⟩ => by omega

/-- **`neqWords`.** A clear result means each word of `xs` equals its partner in `ys`. -/
theorem tri_neqWords (xs ys : List Nat) :
    Tri E (fun n _ => ∀ x ∈ xs ++ ys, x < n) (neqWords xs ys)
      (fun b n _ => b < n ∧ ((E.w b).getLsbD 0 = false → ∀ p ∈ xs.zip ys, E.w p.1 = E.w p.2)) := by
  unfold neqWords
  have hf : (fun (p : Nat × Nat) => match p with | (x, y) => SP.xor x y) = fun p => SP.xor p.1 p.2 := by
    funext p; rfl
  rw [hf]
  refine tri_bind E (tri_const E _ 0#64) fun z => ?_
  refine tri_bind E (tri_conseq E (tri_frame E (tri_xorMap E (xs.zip ys)) (fun n _ => z < n ∧ E.w z = 0#64)
    fun _ _ _ _ h _ ⟨h1, h2⟩ => ⟨by omega, h2⟩) (fun n _ ⟨hb, hn, hw⟩ => ⟨fun p hp => ?_, by omega, hw⟩)
    fun _ _ _ h => h) fun ds => ?_
  · subst hn
    have := List.of_mem_zip hp
    exact ⟨by have := hb _ (List.mem_append_left _ this.1); omega,
      by have := hb _ (List.mem_append_right _ this.2); omega⟩
  refine tri_bind E (tri_conseq E (tri_frame E (tri_orFold E (· = 0#64) (fun a b h => BitVec.or_eq_zero_iff.mp h) ds z)
    (fun _ _ => (∀ d ∈ ds, E.w d = 0#64) → ∀ p ∈ xs.zip ys, E.w p.1 = E.w p.2) fun _ _ _ _ _ _ h => h)
    (fun n _ ⟨⟨h1, h2⟩, h3, _⟩ => ⟨⟨h3, h1⟩, h2⟩) fun _ _ _ h => h) fun acc => ?_
  refine tri_conseq E (tri_neZero E _ acc) (fun _ _ h => h)
    fun b n _ ⟨⟨⟨hacc, hz⟩, hds⟩, hn, hw⟩ => ⟨by omega, fun hb => ?_⟩
  rw [hw hacc, maskOf_bit, decide_eq_false_iff_not, Classical.not_not] at hb
  exact hds (hz hb).2

/-- **`orAll`.** A clear result means every disjunct of the suffix `B` is clear (only `B`'s value
ids need to be known below the counter). -/
theorem tri_orAll (A B : List Nat) :
    Tri E (fun n _ => ∀ x ∈ B, x < n) (orAll (A ++ B))
      (fun r n _ => r < n ∧ ((E.w r).getLsbD 0 = false → ∀ x ∈ B, (E.w x).getLsbD 0 = false)) := by
  unfold orAll
  refine tri_bind E (tri_const E _ 0#64) fun z => ?_
  rw [List.foldlM_append]
  refine tri_bind E (tri_conseq E (tri_frame E (tri_orFold_lt E A z) (fun n _ => ∀ x ∈ B, x < n)
    fun _ _ _ _ h _ hB x hx => by have := hB x hx; omega)
    (fun n _ ⟨hB, hn, _⟩ => ⟨by omega, fun x hx => by have := hB x hx; omega⟩) fun _ _ _ h => h)
    fun acc => ?_
  refine tri_conseq E (tri_orFold E (fun x => x.getLsbD 0 = false) (fun a b h => ?_) B acc) (fun _ _ h => h)
    fun r n _ ⟨hr, hz⟩ => ⟨hr, fun h => (hz h).2⟩
  rw [BitVec.getLsbD_or, Bool.or_eq_false_iff] at h
  exact h

end Read

/-! ## Dynamic reads -/

section Dyn

variable (E : Env)

/-- A `mux` per element of `l`, on the selector `m`. -/
theorem tri_muxMap (m : Nat) (a b : Nat → Nat) : ∀ l : List Nat,
    Tri E (fun n _ => m < n ∧ ∀ i ∈ l, a i < n ∧ b i < n) (l.mapM fun i => SP.mux m (a i) (b i))
      (fun rs n _ => rs.length = l.length ∧ (∀ x ∈ rs, x < n) ∧ ∀ j (hj : j < l.length),
        E.w (rs.getD j 0) = if (E.w m).getLsbD 0 then E.w (a l[j]) else E.w (b l[j]))
  | [] => tri_ret E [] fun _ _ _ => ⟨rfl, fun _ h => (nomatch h), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | i :: l => by
    rw [List.mapM_cons]
    refine tri_bind E (tri_mux E _ m (a i) (b i)) fun x => ?_
    refine tri_bind E (tri_conseq E (tri_frame E (tri_muxMap m a b l) (fun n _ => x < n ∧
      E.w x = if (E.w m).getLsbD 0 then E.w (a i) else E.w (b i)) fun _ _ _ _ h _ ⟨h1, h2⟩ => ⟨by omega, h2⟩)
      (fun n _ ⟨⟨hm, hl⟩, hn, hw⟩ => ⟨⟨by omega, fun j hj => by
        have := hl j (List.mem_cons_of_mem _ hj); omega⟩, by omega,
        hw hm (hl i List.mem_cons_self).1 (hl i List.mem_cons_self).2⟩) fun _ _ _ h => h) fun rs => ?_
    refine tri_ret E _ fun n _ ⟨⟨hl, hrs, hw⟩, hx, hxw⟩ => ⟨by simp [hl], fun y hy => ?_, fun j hj => ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hrs y hy
    · cases j with
      | zero => exact hxw
      | succ j => exact hw j (by simp at hj; omega)

theorem srl1_ofNat (t : Nat) (ht : t < 2 ^ 64) :
    (PanZk.Zkvm.WordCompile.ShiftOp.srl 1).eval (BitVec.ofNat 64 t) = BitVec.ofNat 64 (t / 2) := by
  rw [PanZk.Zkvm.TransparentReplay.eval_srl1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, PanZk.Zkvm.TransparentReplay.toNat_small t ht,
    PanZk.Zkvm.TransparentReplay.toNat_small _ (by omega), Nat.shiftRight_eq_div_pow]

/-- **`arenaWordsDyn`.** Under an enabled reader, from an address word holding `t`, word `j` read is
word `t + j` of the heap's words from cell `0`, whether the parity is resolved when the program is
built (`par = some (t % 2)`) or when it runs (`par = none`). -/
theorem tri_arenaWordsDyn (en wa k t : Nat) (par : Option Nat) (hen : (E.w en).getLsbD 0 = true)
    (ht : E.w wa = BitVec.ofNat 64 t) (htl : t < 2 ^ 64) (hpar : par = none ∨ par = some (t % 2)) :
    Tri E (fun n _ => en < n ∧ wa < n) (arenaWordsDyn en wa k par) (fun ws n _ => ws.length = k ∧
      (∀ x ∈ ws, x < n) ∧ ∀ j < k, E.w (ws.getD j 0) = heapStream E.heap 0#64 (t + j)) := by
  unfold arenaWordsDyn
  refine tri_bind E (tri_const E _ 0#64) fun z => ?_
  refine tri_bind E (tri_conseq E (tri_shift E _ wa _) (fun _ _ h => h) fun ca n e ⟨⟨⟨h1, h2⟩, hz, _⟩, hn, hw⟩ =>
    (show (en < n ∧ ca < n) ∧ (z < n ∧ wa < n ∧ E.w ca = BitVec.ofNat 64 (t / 2)) from
      ⟨⟨by omega, by omega⟩, by omega, by omega, by rw [hw (by omega), ht, srl1_ofNat t htl]⟩)) fun ca => ?_
  have hcell : ∀ m, cellWord E.heap (BitVec.ofNat 64 (t / 2)) m = heapStream E.heap 0#64 (2 * (t / 2) + m) :=
    fun m => cellWord_ofNat E.heap (t / 2) m
  have hmono : ∀ (c : Nat) (ws : List Nat) (i : Nat) (F : Prop),
      Mono fun n e => CellsInv E en c i ws n e ∧ F := fun c ws i F _ _ _ _ h _ ⟨⟨h1, h2, h3, h4, h5⟩, hF⟩ =>
    ⟨⟨by omega, by omega, h3, fun x hx => by have := h4 x hx; omega, h5⟩, hF⟩
  have hgetD : ∀ (l : List Nat) (i d d' : Nat), i < l.length → l.getD i d = l.getD i d' := fun l i d d' h => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  rcases hpar with rfl | rfl
  · dsimp only
    refine tri_bind E (tri_frame E (tri_readCells E en ca ((k + 2) / 2) hen) _
      fun _ _ _ _ h _ ⟨h1, h2, h3⟩ => ⟨by omega, by omega, h3⟩) fun ws => ?_
    refine tri_conseq E (tri_frame E (tri_muxMap E wa (fun i => ws.getD (i + 1) z) (fun i => ws.getD i z) (List.range k))
      _ (hmono ca ws ((k + 2) / 2) (E.w ca = BitVec.ofNat 64 (t / 2))))
      (fun n e ⟨hc, hz, hwa, hca⟩ => ⟨⟨hwa, fun i _ => ⟨?_, ?_⟩⟩, hc, hca⟩)
      fun rs n _ ⟨⟨hl, hrs, hw⟩, ⟨_, _, hl', _, h5⟩, hca⟩ => ⟨by simp [hl], hrs, fun j hj => ?_⟩
    · simp only [List.getD_eq_getElem?_getD]
      cases h : ws[i + 1]? with
      | none => exact hz
      | some v => exact hc.2.2.2.1 v (List.mem_of_getElem? h)
    · simp only [List.getD_eq_getElem?_getD]
      cases h : ws[i]? with
      | none => exact hz
      | some v => exact hc.2.2.2.1 v (List.mem_of_getElem? h)
    · rw [hw j (by simpa using hj), ht, BitVec.getLsbD_ofNat, Nat.testBit_zero]
      simp only [List.getElem_range]
      rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
      · simp only [h0, show ¬(0 = 1) by omega, decide_false, Bool.and_false, Bool.false_eq_true, ite_false]
        rw [hgetD ws j z 0 (by omega), h5 j (by omega), hca, hcell]
        congr 1; omega
      · simp only [h1, decide_true, Bool.and_true, show 0 < 64 by omega, ite_true]
        rw [hgetD ws (j + 1) z 0 (by omega), h5 (j + 1) (by omega), hca, hcell]
        congr 1; omega
  · rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
    · rw [h0]
      dsimp only
      refine tri_bind E (tri_frame E (tri_readCells E en ca ((k + 1) / 2) hen) _
        fun _ _ _ _ h _ ⟨h1, h2, h3⟩ => ⟨by omega, by omega, h3⟩) fun ws => ?_
      refine tri_ret E _ fun n e ⟨⟨_, _, hl, hws, h5⟩, _, _, hca⟩ => ⟨?_, fun x hx => ?_, fun j hj => ?_⟩
      · simp only [List.drop_zero, List.length_take, hl]; omega
      · exact hws x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
      · have hg : ((ws.drop 0).take k).getD j 0 = ws.getD j 0 := by
          simp only [List.drop_zero, List.getD_eq_getElem?_getD, List.getElem?_take, hj, ite_true]
        rw [hg, h5 j (by omega), hca, hcell]
        congr 1; omega
    · rw [h1]
      dsimp only
      refine tri_bind E (tri_frame E (tri_readCells E en ca ((k + 2) / 2) hen) _
        fun _ _ _ _ h _ ⟨h1, h2, h3⟩ => ⟨by omega, by omega, h3⟩) fun ws => ?_
      refine tri_ret E _ fun n e ⟨⟨_, _, hl, hws, h5⟩, _, _, hca⟩ => ⟨?_, fun x hx => ?_, fun j hj => ?_⟩
      · simp only [List.length_take, List.length_drop, hl]; omega
      · exact hws x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
      · have hg : ((ws.drop 1).take k).getD j 0 = ws.getD (1 + j) 0 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, ite_true, List.getElem?_drop]
        rw [hg, h5 (1 + j) (by omega), hca, hcell]
        congr 1; omega

end Dyn

/-! ## Constants and calls -/

section Calls

variable (E : Env)

/-- The constants `f a` for `a ∈ l`, in order. -/
theorem tri_constMap {α : Type} (f : α → BitVec 64) : ∀ l : List α,
    Tri E (fun _ _ => True) (l.mapM fun a => SP.const (f a))
      (fun ids n _ => ids.length = l.length ∧ ∀ j (hj : j < l.length), ids.getD j 0 < n ∧ E.w (ids.getD j 0) = f l[j])
  | [] => tri_ret E [] fun _ _ _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | a :: as => by
    rw [List.mapM_cons]
    refine tri_bind E (tri_const E _ (f a)) fun x => ?_
    refine tri_bind E (tri_conseq E (tri_frame E (tri_constMap f as) (fun n _ => x < n ∧ E.w x = f a)
      fun _ _ _ _ h _ ⟨h1, h2⟩ => ⟨by omega, h2⟩) (fun n _ ⟨_, hn, hw⟩ => ⟨trivial, by omega, hw⟩)
      fun _ _ _ h => h) fun xs => ?_
    refine tri_ret E _ fun n _ ⟨⟨hl, hxs⟩, hx, hw⟩ => ⟨by simp [hl], fun j hj => ?_⟩
    cases j with
    | zero => exact ⟨hx, hw⟩
    | succ j => exact hxs j (by simp at hj; omega)

/-- A logged call of `k` on `a0, a1` and the carried words `cs` whose reply has status `0`. -/
def Called (k a0 a1 : BitVec 64) (cs : List (BitVec 64)) : Prop :=
  ∃ f rep, (Query.call k a0 a1 f cs, rep) ∈ E.log ∧ rep.getD 2 0#64 = 0#64

/-- **An enabled call** of operands below the counter is a logged call with status `0`. -/
theorem tri_called (R : Nat → Nat → Prop) (hR : Mono R) (c k a0 a1 : Nat) (cs : List Nat) :
    Tri E (fun n e => R n e ∧ c < n ∧ k < n ∧ a0 < n ∧ a1 < n ∧ (∀ i ∈ cs, i < n) ∧ (E.w c).getLsbD 0 = true)
      (SP.callC c k a0 a1 cs) (fun _ n e => R n e ∧ Called E (E.w k) (E.w a0) (E.w a1) (cs.map E.w)) :=
  tri_conseq E (tri_callC E _ c k a0 a1 cs) (fun _ _ h => h) fun a n e ⟨⟨hR', hc, hk, h0, h1, hcs, hb⟩, hn, hsat⟩ => by
    obtain ⟨f, rep, hmem, hst, -⟩ := hsat hc hk h0 h1 hcs hb
    exact ⟨hR _ _ _ _ (by omega) (Nat.le_refl _) hR', f, rep, hmem, hst⟩

/-- Value ids below the counter `n` with known values. -/
def Known (L : List (Nat × BitVec 64)) (n : Nat) : Prop := ∀ p ∈ L, p.1 < n ∧ E.w p.1 = p.2

/-- What a program is given it knows: ids below the counter, each with the value that it has. -/
theorem known_given {ids : List Nat} {n : Nat} (below : ∀ i ∈ ids, i < n) : Known E (ids.map fun i => (i, E.w i)) n := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
  exact ⟨below i hi, rfl⟩

theorem known_mono (L : List (Nat × BitVec 64)) (F : Prop) : Mono fun n _ => Known E L n ∧ F :=
  fun _ _ _ _ h _ ⟨hk, hF⟩ => ⟨fun p hp => ⟨by have := (hk p hp).1; omega, (hk p hp).2⟩, hF⟩

theorem tri_growsK {α : Type} {m : SP α} (hm : Grows m) (L : List (Nat × BitVec 64)) (F : Prop) :
    Tri E (fun n _ => Known E L n ∧ F) m (fun _ n _ => Known E L n ∧ F) :=
  tri_grows E hm _ (known_mono E L F)

theorem tri_constK (L : List (Nat × BitVec 64)) (F : Prop) (c : BitVec 64) :
    Tri E (fun n _ => Known E L n ∧ F) (SP.const c) (fun a n _ => Known E ((a, c) :: L) n ∧ F) :=
  tri_conseq E (tri_const E _ c) (fun _ _ h => h) fun a n e ⟨⟨hk, hF⟩, hn, hw⟩ => ⟨fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨by omega, hw⟩
    · exact ⟨by have := (hk p hp).1; omega, (hk p hp).2⟩, hF⟩

/-- Each id of `is` has the value at its place in `vs` (`Known` from `L`). -/
def AllIn (L : List (Nat × BitVec 64)) : List Nat → List (BitVec 64) → Prop
  | [], [] => True
  | i :: is, v :: vs => (i, v) ∈ L ∧ AllIn L is vs
  | _, _ => False

theorem allIn_lt (L : List (Nat × BitVec 64)) (n : Nat) (hK : Known E L n) :
    ∀ (is : List Nat) (vs : List (BitVec 64)), AllIn L is vs → ∀ i ∈ is, i < n
  | [], _, _, _, h => absurd h List.not_mem_nil
  | i :: is, v :: vs, ⟨hi, hr⟩, j, hj => by
    rcases List.mem_cons.mp hj with rfl | hj
    · exact (hK _ hi).1
    · exact allIn_lt L n hK is vs hr j hj
  | _ :: _, [], h, _, _ => absurd h id

theorem allIn_map (L : List (Nat × BitVec 64)) (n : Nat) (hK : Known E L n) :
    ∀ (is : List Nat) (vs : List (BitVec 64)), AllIn L is vs → is.map E.w = vs
  | [], [], _ => rfl
  | i :: is, v :: vs, ⟨hi, hr⟩ => by rw [List.map_cons, (hK _ hi).2, allIn_map L n hK is vs hr]
  | [], _ :: _, h => absurd h id
  | _ :: _, [], h => absurd h id

theorem tri_calledK (L : List (Nat × BitVec 64)) (F : Prop) (c k a0 a1 : Nat) (cs : List Nat)
    (cv kv a0v a1v : BitVec 64) (csv : List (BitVec 64)) (hc : (c, cv) ∈ L) (hcv : cv.getLsbD 0 = true)
    (hk : (k, kv) ∈ L) (h0 : (a0, a0v) ∈ L) (h1 : (a1, a1v) ∈ L) (hcs : AllIn L cs csv) :
    Tri E (fun n _ => Known E L n ∧ F) (SP.callC c k a0 a1 cs)
      (fun _ n _ => Known E L n ∧ (F ∧ Called E kv a0v a1v csv)) := by
  refine tri_conseq E (tri_called E _ (known_mono E L F) c k a0 a1 cs) (fun n _ h => ⟨h, ?_⟩)
    fun _ n _ ⟨⟨hk', hF⟩, hcall⟩ => ⟨hk', hF, ?_⟩
  · obtain ⟨hK, _⟩ := h
    exact ⟨(hK _ hc).1, (hK _ hk).1, (hK _ h0).1, (hK _ h1).1, allIn_lt E L n hK cs csv hcs,
      by rw [(hK _ hc).2]; exact hcv⟩
  · rw [(hk' _ hk).2, (hk' _ h0).2, (hk' _ h1).2, allIn_map E L n hk' cs csv hcs] at hcall
    exact hcall

end Calls

/-! ## The field half's calls -/

open PanZk.Zkvm.SemVmQueryPhase (runFieldHalf FcShape FdShape)

/-- The calls of the field half from base region `rb` (`runFieldHalf`), with `p` the codeword
table's cell, each meeting `C` (region, `arg0`, `arg1`, carried words): the two final-codeword
chains, the claims (lane `0`, the first claim's point and lane words, the weight `1`), the Frobenius
tables, `sigma` (from limb `4`), the final evaluation and the sum-check's end. -/
def FieldCallsP (C : BitVec 64 → BitVec 64 → BitVec 64 → List (BitVec 64) → Prop) (rb : Nat) (fs : FcShape)
    (fd : FdShape) (p : BitVec 64) : Prop :=
  C (BitVec.ofNat 64 rb) 0#64 (BitVec.ofNat 64 (2 ^ (fs.cb + fs.lb))) [p] ∧
  C (BitVec.ofNat 64 (rb + 1)) 0#64 (BitVec.ofNat 64 (2 ^ (fs.cb + fs.la))) [p] ∧
  C (BitVec.ofNat 64 (rb + 2)) 0#64 (BitVec.ofNat 64 fd.K)
    [BitVec.ofNat 64 (fd.points.headD 0), BitVec.ofNat 64 (fd.lanes.headD 0), 1#64, 0#64, 0#64, 0#64, 0#64, p] ∧
  C (BitVec.ofNat 64 (rb + 4)) p 0#64 [] ∧
  C (BitVec.ofNat 64 (rb + 5)) 4#64 0#64 [0#64, 0#64, 0#64, 0#64, 0#64, p] ∧
  C (BitVec.ofNat 64 (rb + 6)) 0#64 (BitVec.ofNat 64 (2 ^ (fd.fv - fd.fm))) [0#64, 0#64, 0#64, 0#64, 0#64, p] ∧
  C (BitVec.ofNat 64 (rb + 7)) p 0#64 []

theorem FieldCallsP.mono {C C' : BitVec 64 → BitVec 64 → BitVec 64 → List (BitVec 64) → Prop}
    (h : ∀ k a0 a1 cs, C k a0 a1 cs → C' k a0 a1 cs) {rb : Nat} {fs : FcShape} {fd : FdShape} {p : BitVec 64}
    (hc : FieldCallsP C rb fs fd p) : FieldCallsP C' rb fs fd p :=
  let ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hc
  ⟨h _ _ _ _ c1, h _ _ _ _ c2, h _ _ _ _ c3, h _ _ _ _ c4, h _ _ _ _ c5, h _ _ _ _ c6, h _ _ _ _ c7⟩

/-- The field half's calls, logged with status `0` under `E`. -/
abbrev FieldCalls (E : Env) : Nat → FcShape → FdShape → BitVec 64 → Prop := FieldCallsP (Called E)

theorem known_ids (E : Env) (ids : List Nat) (rb : Nat) (L : List (Nat × BitVec 64)) (n : Nat)
    (hids : ∀ j (hj : j < (List.range 8).length), ids.getD j 0 < n ∧
      E.w (ids.getD j 0) = BitVec.ofNat 64 (rb + (List.range 8)[j])) (hK : Known E L n) :
    Known E ((List.range 8).map (fun j => (ids.getD j 0, BitVec.ofNat 64 (rb + j))) ++ L) n := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hj' := List.mem_range.mp hj
    have := hids j (by simpa using hj')
    simp only [List.getElem_range] at this
    exact this
  · exact hK p hp

theorem mem_ids (ids : List Nat) (rb : Nat) (L : List (Nat × BitVec 64)) (j : Nat) (hj : j < 8) :
    (ids.getD j 0, BitVec.ofNat 64 (rb + j)) ∈ (List.range 8).map (fun j => (ids.getD j 0, BitVec.ofNat 64 (rb + j))) ++ L :=
  List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)

/-- **The field half calls its regions**: with the query phase on (`qOn` is `1`), a run of
`runFieldHalf` whose operations hold makes the calls `FieldCalls`. -/
theorem tri_runFieldHalf (E : Env) (rb : Nat) (fs : FcShape) (fd : FdShape) (pFC qOn : Nat) :
    Tri E (fun n _ => pFC < n ∧ qOn < n ∧ E.w qOn = 1#64) (runFieldHalf rb fs fd pFC qOn)
      (fun _ _ _ => FieldCalls E rb fs fd (E.w pFC)) := by
  unfold runFieldHalf
  refine tri_conseq E (P := fun n _ => Known E [(pFC, E.w pFC), (qOn, 1#64)] n ∧ True) ?_
    (fun n _ ⟨h1, h2, h3⟩ => ⟨h3 ▸ known_given E (ids := [pFC, qOn]) (by simp [h1, h2]), trivial⟩) fun _ _ _ h => h
  refine tri_bind E (tri_constK E _ _ 1#64) fun one => ?_
  refine tri_bind E (tri_constK E _ _ 0#64) fun z => ?_
  refine tri_bind E (tri_conseq E (tri_frame E (tri_constMap E (fun k => BitVec.ofNat 64 (rb + k)) (List.range 8)) _
    (known_mono E _ _)) (fun _ _ h => ⟨trivial, h⟩) fun ids n e ⟨⟨_, hids⟩, hK, hF⟩ =>
      (⟨known_ids E ids rb _ n hids hK, hF⟩ : Known E ([(ids.getD 0 0, BitVec.ofNat 64 (rb + 0)),
        (ids.getD 1 0, BitVec.ofNat 64 (rb + 1)), (ids.getD 2 0, BitVec.ofNat 64 (rb + 2)),
        (ids.getD 3 0, BitVec.ofNat 64 (rb + 3)), (ids.getD 4 0, BitVec.ofNat 64 (rb + 4)),
        (ids.getD 5 0, BitVec.ofNat 64 (rb + 5)), (ids.getD 6 0, BitVec.ofNat 64 (rb + 6)),
        (ids.getD 7 0, BitVec.ofNat 64 (rb + 7))] ++ [(z, 0#64), (one, 1#64), (pFC, E.w pFC), (qOn, 1#64)]) n ∧ True))
    fun ids => ?_
  refine tri_bind E (tri_constK E _ _ _) fun nA => ?_
  refine tri_bind E (tri_constK E _ _ _) fun nB => ?_
  refine tri_bind E (tri_calledK E _ _ qOn (ids.getD 0 0) z nA [pFC] 1#64 (BitVec.ofNat 64 (rb + 0)) 0#64
    (BitVec.ofNat 64 (2 ^ (fs.cb + fs.lb))) [E.w pFC] (by simp) rfl (by simp) (by simp) (by simp)
    (by simp [AllIn])) fun _ => ?_
  refine tri_bind E (tri_calledK E _ _ qOn (ids.getD 1 0) z nB [pFC] 1#64 (BitVec.ofNat 64 (rb + 1)) 0#64
    (BitVec.ofNat 64 (2 ^ (fs.cb + fs.la))) [E.w pFC] (by simp) rfl (by simp) (by simp) (by simp)
    (by simp [AllIn])) fun _ => ?_
  refine tri_bind E (tri_constK E _ _ _) fun kc => ?_
  refine tri_bind E (tri_constK E _ _ _) fun pP0 => ?_
  refine tri_bind E (tri_constK E _ _ _) fun pL0 => ?_
  refine tri_bind E (tri_calledK E _ _ one (ids.getD 2 0) z kc [pP0, pL0, one, z, z, z, z, pFC] 1#64
    (BitVec.ofNat 64 (rb + 2)) 0#64 (BitVec.ofNat 64 fd.K) [BitVec.ofNat 64 (fd.points.headD 0),
      BitVec.ofNat 64 (fd.lanes.headD 0), 1#64, 0#64, 0#64, 0#64, 0#64, E.w pFC] (by simp) rfl (by simp) (by simp)
    (by simp) (by simp [AllIn])) fun _ => ?_
  refine tri_bind E (tri_calledK E _ _ one (ids.getD 4 0) pFC z [] 1#64 (BitVec.ofNat 64 (rb + 4)) (E.w pFC) 0#64 []
    (by simp) rfl (by simp) (by simp) (by simp) (by simp [AllIn])) fun _ => ?_
  refine tri_bind E (tri_constK E _ _ _) fun four => ?_
  refine tri_bind E (tri_calledK E _ _ one (ids.getD 5 0) four z [z, z, z, z, z, pFC] 1#64 (BitVec.ofNat 64 (rb + 5))
    4#64 0#64 [0#64, 0#64, 0#64, 0#64, 0#64, E.w pFC] (by simp) rfl (by simp) (by simp) (by simp)
    (by simp [AllIn])) fun _ => ?_
  refine tri_bind E (tri_constK E _ _ _) fun nfe => ?_
  refine tri_bind E (tri_calledK E _ _ one (ids.getD 6 0) z nfe [z, z, z, z, z, pFC] 1#64 (BitVec.ofNat 64 (rb + 6))
    0#64 (BitVec.ofNat 64 (2 ^ (fd.fv - fd.fm))) [0#64, 0#64, 0#64, 0#64, 0#64, E.w pFC] (by simp) rfl (by simp)
    (by simp) (by simp) (by simp [AllIn])) fun _ => ?_
  refine tri_bind E (tri_calledK E _ _ one (ids.getD 7 0) pFC z [] 1#64 (BitVec.ofNat 64 (rb + 7)) (E.w pFC) 0#64 []
    (by simp) rfl (by simp) (by simp) (by simp) (by simp [AllIn])) fun _ => ?_
  refine tri_ret E () fun _ _ ⟨_, ⟨⟨⟨⟨⟨⟨⟨_, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩⟩ => ?_
  rw [Nat.add_zero] at c1
  exact ⟨c1, c2, c3, c4, c5, c6, c7⟩


/-! ## A status-`0` run of a region -/

/-- **The valuation of a status-`0` run.** A record that derives with status `0` ran a source of
the book; the final state of that run is a valuation with the book's heap and sponge whose logged
replies are allowed, whose logged calls' records derive, whose first values are the record's
whose value at the source's return id is the record's return, and when the source's operations are
`simpleX`, whose first values are the record's arguments and carried words and of which their
equations hold from the counters `2 + ncarry` and `0`. -/
theorem runs_sat (b : SemBook) (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (r : SRec) (rc : List SRec) (hruns : Runs b heap sponge r rc) (hstatus : r.status = 0#64) :
    ∃ src ∈ b.srcs, BitVec.ofNat 64 src.regionId = r.region ∧ r.carry.length = src.ncarry ∧
      ∃ E : Env, E.heap = heap ∧ E.sponge = sponge ∧ (∀ q ∈ E.log, ReplyOk heap sponge q) ∧
        (∀ (k a0 a1 f : BitVec 64) (cs : List (BitVec 64)) (rep : Reply), (Query.call k a0 a1 f cs, rep) ∈ E.log →
          (⟨k, a0, a1, f, rep.getD 0 0#64, rep.getD 1 0#64, rep.getD 2 0#64, cs⟩ : SRec) ∈ rc) ∧
        E.w src.ret = r.ret ∧ (src.ops.all simpleX = true →
          (∀ i < 2 + src.ncarry, E.w i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64) ∧
          OpsSatX E (2 + src.ncarry) 0 src.ops) := by
  obtain ⟨src, hmem, hid, hcl, rs, hret, -, hst0, hcalls, hlog⟩ := hruns
  unfold evalSrc at hret hst0 hcalls hlog
  dsimp only at hret hst0 hcalls hlog
  rw [hst0, hstatus, ite_eq_left rfl] at hret
  refine ⟨src, hmem, hid, hcl, ⟨heap, sponge, _, (src.ops.foldl estepX (einit src r.arg0 r.arg1 r.fuelIn r.carry rs, [])).1.v,
    xv (src.ops.foldl estepX (einit src r.arg0 r.arg1 r.fuelIn r.carry rs, [])).2⟩, rfl, rfl, hlog,
    fun k a0 a1 f cs rep hq => ?_, hret, fun hsx => ?_⟩
  · rw [← hcalls]
    exact List.mem_filterMap.mpr ⟨_, hq, rfl⟩
  · obtain ⟨-, -, -, hold, -, hcond⟩ := run_satX heap sponge src.ops hsx (einit src r.arg0 r.arg1 r.fuelIn r.carry rs) []
    obtain ⟨-, -, hsat⟩ := hcond (hst0.trans hstatus) hlog
    have hl : (einit src r.arg0 r.arg1 r.fuelIn r.carry rs).vals.length = 2 + src.ncarry := by
      show ([r.arg0, r.arg1] ++ r.carry).length = _
      rw [List.length_append, hcl]; simp
    rw [hl] at hsat hold
    exact ⟨fun i hi => hold i hi, hsat⟩

theorem src_sat (b : SemBook) (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (r : SRec) (hder : BookSem b heap sponge r) (hstatus : r.status = 0#64) :
    ∃ src ∈ b.srcs, BitVec.ofNat 64 src.regionId = r.region ∧ r.carry.length = src.ncarry ∧
      ∃ E : Env, E.heap = heap ∧ E.sponge = sponge ∧ (∀ q ∈ E.log, ReplyOk heap sponge q) ∧
        (∀ (k a0 a1 f : BitVec 64) (cs : List (BitVec 64)) (rep : Reply), (Query.call k a0 a1 f cs, rep) ∈ E.log →
          BookSem b heap sponge ⟨k, a0, a1, f, rep.getD 0 0#64, rep.getD 1 0#64, rep.getD 2 0#64, cs⟩) ∧
        E.w src.ret = r.ret ∧ (src.ops.all simpleX = true →
          (∀ i < 2 + src.ncarry, E.w i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64) ∧
          OpsSatX E (2 + src.ncarry) 0 src.ops) := by
  cases hder with
  | mk _ rc hruns hall =>
    obtain ⟨src, hmem, hid, hcl, E, h1, h2, hlog, hcalls, hret, hsat⟩ := runs_sat b heap sponge r rc hruns hstatus
    exact ⟨src, hmem, hid, hcl, E, h1, h2, hlog, fun k a0 a1 f cs rep hq => hall _ (hcalls k a0 a1 f cs rep hq), hret,
      hsat⟩

/-- **A status-`0` run of a region built by `SP.regionC`.** In a book whose sources with the id
`rid` are the region, a record of it that derives with status `0` carries `ncarry` words and has a
valuation with the book's heap and sponge, whose logged replies are allowed and whose logged calls'
records derive, under which every triple of the region's program from the counters `2 + ncarry` and
`0` holds, its result the record's return value. -/
theorem region_tri (b : SemBook) (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (rid : Nat) (name : String) (cost ncarry : Nat) (prog : SP Nat)
    (hsrc : ∀ src ∈ b.srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 rid →
      src = SP.regionC rid name cost ncarry prog)
    (r : SRec) (hder : BookSem b heap sponge r) (hreg : r.region = BitVec.ofNat 64 rid) (hstatus : r.status = 0#64) :
    r.carry.length = ncarry ∧ ∃ E : Env, E.heap = heap ∧ E.sponge = sponge ∧ (∀ q ∈ E.log, ReplyOk heap sponge q) ∧
      (∀ (k a0 a1 f : BitVec 64) (cs : List (BitVec 64)) (rep : Reply), (Query.call k a0 a1 f cs, rep) ∈ E.log →
        BookSem b heap sponge ⟨k, a0, a1, f, rep.getD 0 0#64, rep.getD 1 0#64, rep.getD 2 0#64, cs⟩) ∧
      ∀ (P : Nat → Nat → Prop) (Q : Nat → Nat → Nat → Prop), Tri E P prog Q →
        ((∀ i < 2 + ncarry, E.w i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64) → P (2 + ncarry) 0) →
        ∃ a n e, Q a n e ∧ E.w a = r.ret := by
  obtain ⟨src, hmem, hid, hcl, E, hE1, hE2, hlog, hcalls, hret, hsat⟩ := src_sat b heap sponge r hder hstatus
  have hs := hsrc src hmem (hid.trans hreg)
  subst hs
  rw [PanZk.Zkvm.TransparentRun.regionC_ncarry] at hcl hsat
  refine ⟨hcl, E, hE1, hE2, hlog, hcalls, fun P Q hT hP => ?_⟩
  obtain ⟨X, hX, -, -, hsX, qX⟩ := hT ⟨2 + ncarry, 0, []⟩
  have hops : (SP.regionC rid name cost ncarry prog).ops = X.reverse := by
    rw [PanZk.Zkvm.TransparentRun.regionC_ops, hX, List.append_nil]
  rw [hops, List.all_reverse] at hsat
  obtain ⟨hin, hs⟩ := hsat hsX
  rw [PanZk.Zkvm.TransparentReplay.regionC_ret] at hret
  exact ⟨_, _, _, qX hs (hP hin), hret⟩

/-- **Induction along a region's calls of itself.** A property `G` of the status-`0` records of
a region built by `SP.regionC` holds of every such record that derives, when it holds of a record
given what `region_tri` gives of its run and `G` of each status-`0` call of the region its run
logs: the calls a chain of lanes makes with `SP.callNext` to the next lane. The derivation is
finite (`Derives`), so the induction is on it. -/
theorem region_ind (b : SemBook) (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (rid : Nat) (name : String) (cost ncarry : Nat) (prog : SP Nat)
    (hsrc : ∀ src ∈ b.srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 rid →
      src = SP.regionC rid name cost ncarry prog)
    (G : SRec → Prop)
    (hstep : ∀ r : SRec, r.region = BitVec.ofNat 64 rid → r.status = 0#64 → r.carry.length = ncarry →
      ∀ E : Env, E.heap = heap → E.sponge = sponge → (∀ q ∈ E.log, ReplyOk heap sponge q) →
      (∀ (k a0 a1 f : BitVec 64) (cs : List (BitVec 64)) (rep : Reply), (Query.call k a0 a1 f cs, rep) ∈ E.log →
        BookSem b heap sponge ⟨k, a0, a1, f, rep.getD 0 0#64, rep.getD 1 0#64, rep.getD 2 0#64, cs⟩) →
      (∀ (k a0 a1 f : BitVec 64) (cs : List (BitVec 64)) (rep : Reply), (Query.call k a0 a1 f cs, rep) ∈ E.log →
        k = BitVec.ofNat 64 rid → rep.getD 2 0#64 = 0#64 →
        G ⟨k, a0, a1, f, rep.getD 0 0#64, rep.getD 1 0#64, rep.getD 2 0#64, cs⟩) →
      (∀ (P : Nat → Nat → Prop) (Q : Nat → Nat → Nat → Prop), Tri E P prog Q →
        ((∀ i < 2 + ncarry, E.w i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64) → P (2 + ncarry) 0) →
        ∃ a n e, Q a n e ∧ E.w a = r.ret) → G r) :
    ∀ r : SRec, BookSem b heap sponge r → r.region = BitVec.ofNat 64 rid → r.status = 0#64 → G r := by
  intro r hder
  unfold BookSem at hder
  induction hder with
  | mk r rc hruns hall ih =>
    intro hreg hstatus
    obtain ⟨src, hmem, hid, hcl, E, hE1, hE2, hlog, hcalls, hret, hsat⟩ := runs_sat b heap sponge r rc hruns hstatus
    have hs := hsrc src hmem (hid.trans hreg)
    subst hs
    rw [PanZk.Zkvm.TransparentRun.regionC_ncarry] at hcl hsat
    refine hstep r hreg hstatus hcl E hE1 hE2 hlog (fun k a0 a1 f cs rep hq => hall _ (hcalls k a0 a1 f cs rep hq))
      (fun k a0 a1 f cs rep hq hk h2 => ih _ (hcalls k a0 a1 f cs rep hq) hk h2) fun P Q hT hP => ?_
    obtain ⟨X, hX, -, -, hsX, qX⟩ := hT ⟨2 + ncarry, 0, []⟩
    have hops : (SP.regionC rid name cost ncarry prog).ops = X.reverse := by
      rw [PanZk.Zkvm.TransparentRun.regionC_ops, hX, List.append_nil]
    rw [hops, List.all_reverse] at hsat
    obtain ⟨hin, hs⟩ := hsat hsX
    rw [PanZk.Zkvm.TransparentReplay.regionC_ret] at hret
    exact ⟨_, _, _, qX hs (hP hin), hret⟩

/-- **A call to the next lane** (`SP.callNext`), enabled, of operands below the counter, is a logged
call with status `0`. -/
theorem tri_calledNext (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) (c k a0 a1 : Nat) (cs : List Nat) :
    Tri E (fun n e => R n e ∧ c < n ∧ k < n ∧ a0 < n ∧ a1 < n ∧ (∀ i ∈ cs, i < n))
      (SP.callNext c k a0 a1 cs) (fun _ n e => R n e ∧ ((E.w c).getLsbD 0 = true →
        Called E (E.w k) (E.w a0) (E.w a1) (cs.map E.w))) :=
  tri_conseq E (tri_emit E (.call c k a0 a1 cs true) rfl rfl _) (fun _ _ h => h)
    fun a n e ⟨⟨hR', hc, hk, h0, h1, hcs⟩, hn, hsat⟩ => ⟨hR _ _ _ _ (by omega) (Nat.le_refl _) hR', fun hb => by
      obtain ⟨f, rep, hmem, hst, -⟩ := hsat hc hk h0 h1 hcs hb
      exact ⟨f, rep, hmem, hst⟩⟩

#assert_std_axioms runs_sat region_ind tri_calledNext run_satX tri_pure tri_ret tri_bind tri_conseq tri_frame tri_grows tri_assume tri_seq tri_ite
  tri_emit tri_emitE tri_forIn tri_consRead tri_consReadOff tri_trapIf tri_addK tri_extLinC tri_extMul tri_extFromWords
  tri_extToWords tri_readCells tri_arenaWordsAt tri_xorMap tri_orFold_lt tri_orFold tri_neqWords_lt tri_neqWords
  tri_orAll tri_constMap tri_called tri_calledK known_ids tri_runFieldHalf FieldCallsP.mono src_sat region_tri
  tri_muxMap srl1_ofNat tri_arenaWordsDyn

end PanZk.Zkvm.SpTri
