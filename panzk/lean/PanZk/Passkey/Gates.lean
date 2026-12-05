import PanZk.Passkey.Chain
import PanZk.Zkvm.BinaryCompile

/-! # The passkey chain from the glue's gate table

`passkey_sound` (`Chain.lean`) takes the externalized glue statement's run as a hypothesis. This
file discharges it from the gate table the prover checks: `panzk-passkey-emit gates` prints
`rows (regionGatesBit (fragRegion (sh.layout 0) (externalize sh.program)))`, and
`passkey_sound_gates` says that wires satisfying those rows, with the input rows decoding to a
state carrying the statement and the output rows holding `result = 0` and `ok = 1`, give
`Relation st`, given the handlers.

* `binary_mexec`: the shape of `binary_compile_sound`, stopping at `mexec` instead of going on
  to crepLang: the output rows decode to `mexec` of the statement from the decoded input state.
* `externalize_wf`: the externalized passkey statement is well formed (every variable below
  `nvars`, every shift below 64) for every shape, by a Boolean check (`wfS`) proved sound once.
* The table is emitted at base 0; the statement's base enters only through memory, and the
  externalized statement reads none, so `mexec_memFree` moves the run to the statement's layout. -/

namespace PanZk.Passkey

open PanZk.Pancake PanZk.Compile PanZk.Zkvm PanZk.Zkvm.BinaryCircuit
open Dsig.Compiler.RegionDescriptor

set_option autoImplicit false

/-! ## The binary path, to `mexec` -/

/-- The output rows of a satisfied binary table decode to the variables of `mexec` of the
statement from the state on its input rows, and `ok = 1` on them means that run ended normally.
(The full output encoding is `encode` of that run; the chain needs only the variables and `ok`.) -/
theorem binary_mexec (L : Layout) (p : FStmt) (hwf : p.WF L) (hb : p.BoundsWord) (o x y : Nat → Bool)
    (hsat : RowSat (rows (regionGatesBit (fragRegion L p))) o o x y)
    (hokIn : decodeWords o 0 (nPorts L) (okPort L) = 1) :
    (decodeState L (outputWords o (regionGatesBit (fragRegion L p)).length (nPorts L))).vars =
        (mexec L p true (decodeState L (decodeWords o 0 (nPorts L)))).vars ∧
      (outputWords o (regionGatesBit (fragRegion L p)).length (nPorts L) (okPort L) = 1 →
        (mexec L p true (decodeState L (decodeWords o 0 (nPorts L)))).ok = true) := by
  let ins := decodeWords o 0 (nPorts L)
  let sIn := decodeState L ins
  have hshaped := decodeState_shaped L ins
  obtain ⟨hlt, -, hOut⟩ := binary_region_eval (fragRegion L p) (fragRegion_isWord L p hwf hb) o x y hsat
  have henc : encode L sIn = ins := encode_decodeState L ins hlt (Or.inr hokIn)
  have heval := fragRegion_eval L p sIn hshaped hwf hb
  rw [henc] at heval
  have hwords : outputWords o (regionGatesBit (fragRegion L p)).length (nPorts L) = encode L (mexec L p true sIn) := by
    rw [← heval]
    exact decodeWords_eq_of_bits (fun j => by rw [heval]; exact encode_lt L _ j) (fun d hd => hOut d hd)
  refine ⟨?_, fun hokOut => ?_⟩
  · rw [hwords]
    exact (decodeState_encode L _ (mexec_shaped L p true sIn hshaped)).1
  · have h := hokOut
    rw [hwords] at h
    simp only [encode, okPort] at h
    have h1 : ¬ (L.nvars + L.ncells + 1 < L.nvars) := by omega
    have h2 : ¬ (L.nvars + L.ncells + 1 < L.nvars + L.ncells) := by omega
    have h3 : ¬ (L.nvars + L.ncells + 1 = L.nvars + L.ncells) := by omega
    simp only [h1, h2, h3, ↓reduceIte] at h
    cases hk : (mexec L p true sIn).ok
    · simp [hk] at h
    · rfl

/-! ## The externalized statement is well formed -/

/-- Every variable is below `n` and every shift below 64. -/
def wfB (n : Nat) : FExp → Bool
  | .const _ => true
  | .var i => decide (i < n)
  | .load a => wfB n a
  | .op _ a b | .mul a b | .cmp _ a b => wfB n a && wfB n b
  | .shift _ a k => decide (k < 64) && wfB n a

/-- Assignments to variables below `n` of `wfB` expressions, in sequence. -/
def wfS (n : Nat) : FStmt → Bool
  | .skip => true
  | .assign i e => decide (i < n) && wfB n e
  | .seq a b => wfS n a && wfS n b
  | _ => false

theorem wf_of_wfB (L : Layout) : ∀ e : FExp, wfB L.nvars e = true → e.WF L
  | .const _, _ => trivial
  | .var _, h => by show _ < _; simpa [wfB] using h
  | .load a, h => wf_of_wfB L a h
  | .op _ a b, h | .mul a b, h | .cmp _ a b, h => by
    simp only [wfB, Bool.and_eq_true] at h
    exact ⟨wf_of_wfB L a h.1, wf_of_wfB L b h.2⟩
  | .shift _ a _, h => by
    simp only [wfB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, wf_of_wfB L a h.2⟩

theorem wf_of_wfS (L : Layout) : ∀ s : FStmt, wfS L.nvars s = true → s.WF L ∧ s.BoundsWord
  | .skip, _ => ⟨trivial, trivial⟩
  | .assign _ e, h => by
    simp only [wfS, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨⟨h.1, wf_of_wfB L e h.2⟩, trivial⟩
  | .seq a b, h => by
    simp only [wfS, Bool.and_eq_true] at h
    obtain ⟨ha, hb⟩ := wf_of_wfS L a h.1
    obtain ⟨ha', hb'⟩ := wf_of_wfS L b h.2
    exact ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩
  | .store _ _, h | .ite _ _ _, h | .while _ _ _, h => by simp [wfS] at h

theorem wfS_seqAll (n : Nat) : ∀ l : List FStmt, (∀ s ∈ l, wfS n s = true) → wfS n (seqAll l) = true
  | [], _ => rfl
  | s :: l, h => by
    show (wfS n s && wfS n (seqAll l)) = true
    rw [h s List.mem_cons_self, wfS_seqAll n l fun t ht => h t (List.mem_cons_of_mem s ht)]
    rfl

theorem wfB_cellAddr (n c : Nat) (hn : 0 < n) : wfB n (cellAddr c) = true := by
  unfold cellAddr; split <;> simp [wfB, hn]

theorem wfS_assignCells (n : Nat) (hn : 0 < n) : ∀ (q : Nat) (cs : List Nat), q + cs.length ≤ n →
    ∀ s ∈ assignCells q cs, wfS n s = true
  | _, [], _, _, h => by simp [assignCells] at h
  | q, c :: cs, hq, s, h => by
    simp only [assignCells, List.mem_cons] at h
    rcases h with rfl | h
    · simp only [wfS, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by simp at hq; omega, wfB_cellAddr n c hn⟩
    · exact wfS_assignCells n hn (q + 1) cs (by simp at hq; omega) s h

/-- What the externalized steps need of a plan's events. -/
def Ev.WFv (n : Nat) : Ev → Prop
  | .load x _ => x < n
  | .store qv _ v => qv < n ∧ wfB n v = true
  | .call .. => True

theorem lower_ext_wf (n : Nat) (hn : 0 < n) : ∀ (evs : List Ev) (q r : Nat), (∀ ev ∈ evs, ev.WFv n) →
    q + (evs.map Ev.requests).sum ≤ r → r + (evs.map Ev.responses).sum ≤ n →
    ∀ st ∈ lower evs q r, wfS n st.ext = true
  | [], _, _, _, _, _, st, h => by simp [lower] at h
  | .load x c :: rest, q, r, hok, hq, hr, st, h => by
    simp only [lower, List.mem_cons] at h
    simp only [List.map_cons, List.sum_cons, Ev.requests, Ev.responses] at hq hr
    rcases h with rfl | h
    · have hx : x < n := hok _ List.mem_cons_self
      simp only [Zkvm.Step.ext, wfS, wfB, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, wfB_cellAddr n c hn⟩, hx, by omega⟩
    · exact lower_ext_wf n hn rest (q + 1) (r + 1) (fun ev hev => hok ev (List.mem_cons_of_mem _ hev))
        (by omega) (by omega) st h
  | .store qv c v :: rest, q, r, hok, hq, hr, st, h => by
    simp only [lower, List.mem_cons] at h
    simp only [List.map_cons, List.sum_cons, Ev.requests, Ev.responses] at hq hr
    rcases h with rfl | h
    · obtain ⟨hqv, hv⟩ := hok _ List.mem_cons_self
      simp only [Zkvm.Step.ext, wfS, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, wfB_cellAddr n c hn⟩, hqv, hv⟩
    · exact lower_ext_wf n hn rest (q + 1) r (fun ev hev => hok ev (List.mem_cons_of_mem _ hev))
        (by omega) (by omega) st h
  | .call f ins outs :: rest, q, r, hok, hq, hr, st, h => by
    simp only [lower, List.mem_cons] at h
    simp only [List.map_cons, List.sum_cons, Ev.requests, Ev.responses] at hq hr
    rcases h with rfl | h
    · exact wfS_seqAll n _ (wfS_assignCells n hn q (ins ++ outs) (by simp; omega))
    · exact lower_ext_wf n hn rest (q + ins.length + outs.length) r
        (fun ev hev => hok ev (List.mem_cons_of_mem _ hev)) (by omega) (by omega) st h

theorem wfB_ors (n : Nat) : ∀ es : List FExp, (∀ e ∈ es, wfB n e = true) → wfB n (Shape.ors es) = true
  | [], _ => rfl
  | [e], h => h e List.mem_cons_self
  | e :: e' :: es, h => by
    show (wfB n e && wfB n (Shape.ors (e' :: es))) = true
    rw [h e List.mem_cons_self, wfB_ors n (e' :: es) fun x hx => h x (List.mem_cons_of_mem _ hx)]
    rfl

theorem firstReq_le_nvars (sh : Shape) : sh.firstReq ≤ sh.nvars := by
  simp only [Shape.nvars, Shape.firstResp]; omega

theorem wfB_mismatch (sh : Shape) : wfB sh.nvars sh.mismatch = true := by
  have hn := firstReq_le_nvars sh
  have hfr : sh.firstReq = 33 + 2 * sh.pw := rfl
  have h8 := Nat.mod_lt sh.prefixLen (by decide : 0 < 8)
  have h8' := Nat.mod_lt (sh.cdjLen - 1) (by decide : 0 < 8)
  have hpw : sh.pw = sh.prefixLen / 8 + 1 := rfl
  rw [GlueSound.mismatch_eq]
  apply wfB_ors
  intro e he
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.mem_nil_iff,
    or_false] at he
  rcases he with ((((((⟨i, hi, rfl⟩ | he) | ⟨i, hi, rfl⟩) | he) | ⟨i, hi, rfl⟩) | he) | he) <;>
    (try rcases he with rfl | rfl | rfl | rfl | rfl | rfl) <;>
    (try rcases he with rfl | rfl) <;>
    simp only [wfB, GlueSound.bitE, GlueSound.nextByteE, GlueSound.lastByteE, GlueSound.flagsE_eq,
      GlueSound.countE_eq, GlueSound.cbE, Bool.and_eq_true, decide_eq_true_eq, Bool.and_true,
      Shape.vA, Shape.vR, Shape.vUV, Shape.vStored, Shape.vCp, Shape.vP, Shape.vKH, Shape.vKC,
      Shape.vOkP, Shape.vOkJ, Shape.vLast] <;>
    (repeat' apply And.intro) <;> (try apply decide_eq_true) <;> omega

theorem msgWord_cases (sh : Shape) (i : Nat) (hi : i < 5) :
    sh.msgWord (4 + i) = .op .Or (.op .And (.var (sh.vA 4)) (.const (BitVec.ofNat 64 0xFFFFFFFFFF)))
        (.shift .Lsl (.var (sh.vH 0)) 40) ∨
      sh.msgWord (4 + i) = .shift .Lsr (.var (sh.vH 3)) 24 ∨
      ∃ j < 3, sh.msgWord (4 + i) =
        .op .Or (.shift .Lsr (.var (sh.vH j)) 24) (.shift .Lsl (.var (sh.vH (j + 1))) 40) := by
  obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨0, by decide, rfl⟩)
  · exact Or.inr (Or.inr ⟨1, by decide, rfl⟩)
  · exact Or.inr (Or.inr ⟨2, by decide, rfl⟩)
  · exact Or.inr (Or.inl rfl)

theorem plan_wfv (sh : Shape) : ∀ ev ∈ sh.plan, ev.WFv sh.nvars := by
  have hn := firstReq_le_nvars sh
  have hfr : sh.firstReq = 33 + 2 * sh.pw := rfl
  intro ev hev
  have hok := plan_ok sh ev hev
  rw [GlueSound.plan_eq] at hev
  simp only [GlueSound.loadsPlan, GlueSound.storesPlan, List.mem_append, List.mem_map,
    List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with ⟨i, _, rfl⟩ | rfl | ⟨i, _, rfl⟩ | ⟨i, hi, rfl⟩ | rfl | rfl | rfl | rfl |
    ⟨i, _, rfl⟩ | rfl | rfl | ⟨i, _, rfl⟩ | rfl
  all_goals simp only [Ev.Ok, Ev.WFv] at hok ⊢
  all_goals first
    | omega
    | (refine ⟨by simp only [Shape.vM]; omega, ?_⟩
       rcases msgWord_cases sh i hi with h | h | ⟨j, hj, h⟩ <;> rw [h] <;>
         simp only [wfB, Bool.and_eq_true, decide_eq_true_eq, Shape.vA, Shape.vH] <;>
         (repeat' apply And.intro) <;> (try apply decide_eq_true) <;> first | omega | exact True.intro)

/-- The externalized passkey statement is well formed (`WF`, and `BoundsWord`, which holds because
it is only assignments in sequence), at any layout with the program's variables. -/
theorem externalize_wf (sh : Shape) (L : Layout) (hL : L.nvars = sh.nvars) :
    (externalize sh.program).WF L ∧ (externalize sh.program).BoundsWord := by
  apply wf_of_wfS L
  rw [hL]
  have hn : 0 < sh.nvars := Nat.lt_of_lt_of_le (show 0 < sh.firstReq by simp only [Shape.firstReq]; omega) (firstReq_le_nvars sh)
  apply wfS_seqAll
  intro s hs
  simp only [List.mem_map] at hs
  obtain ⟨st, hst, rfl⟩ := hs
  simp only [Shape.program, List.mem_append, List.mem_singleton] at hst
  rcases hst with h | rfl
  · exact lower_ext_wf sh.nvars hn sh.plan sh.firstReq sh.firstResp (plan_wfv sh)
      (by simp [Shape.firstResp, Shape.nReq]) (by simp [Shape.nvars, Shape.nResp]) st h
  · simp only [Zkvm.Step.ext, wfS, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Nat.lt_of_lt_of_le (show Shape.vResult < sh.firstReq by simp only [Shape.vResult, Shape.firstReq]; omega) (firstReq_le_nvars sh),
      wfB_mismatch sh⟩

/-! ## The chain from the gate table -/

theorem setMem_self (s : MSt) : setMem s s.mem = s := by cases s; rfl

/-- **The passkey chain from the gate table.** Wires satisfying the rows `panzk-passkey-emit
gates` prints for the shape, whose input rows decode to a state carrying the statement (any
responses) with `ok = 1` and whose output rows hold `ok = 1` and `result = 0`, together with the
handlers accepting the run from the decoded input state, give some assertion that verifies for the
statement. The wiring is what puts the statement on the input rows and `0`, `1` on the output
rows; the handlers are Twist and the coprocessors (`docs/PASSKEY.md`, P6). -/
theorem passkey_sound_gates (sh : Shape) (st : Statement) (base : Word) (mem : List Word)
    (resp : List Word) (k : Nat) (o x y : Nat → Bool)
    (hpre : sh.prefixLen = (limitedExpected st.challenge st.originCps).length)
    (hlt : sh.prefixLen < sh.cdjLen) (hlens : st.rpId.length < 2 ^ 61 ∧ sh.cdjLen < 2 ^ 61)
    (hmem : mem.length = sh.cellsUsed)
    (hbase : base.toNat % (8 * 2 ^ k) = 0) (hk : sh.cellsUsed ≤ 2 ^ k)
    (hfit : base.toNat + 8 * 2 ^ k ≤ 2 ^ 64)
    (hresp : resp.length = sh.nResp)
    (hsat : RowSat (rows (regionGatesBit (fragRegion (sh.layout 0) (externalize sh.program)))) o o x y)
    (hokIn : decodeWords o 0 (nPorts (sh.layout 0)) (okPort (sh.layout 0)) = 1)
    (hin : (decodeState (sh.layout 0) (decodeWords o 0 (nPorts (sh.layout 0)))).vars =
      inputVars sh st base resp)
    (hokOut : outputWords o (regionGatesBit (fragRegion (sh.layout 0) (externalize sh.program))).length
      (nPorts (sh.layout 0)) (okPort (sh.layout 0)) = 1)
    (hres : (decodeState (sh.layout 0) (outputWords o
      (regionGatesBit (fragRegion (sh.layout 0) (externalize sh.program))).length
      (nPorts (sh.layout 0)))).vars.getD Shape.vResult 1 = 0)
    (hhandlers : (run (passkeyCalls sh) { nvars := sh.nvars, ncells := sh.cellsUsed, base := base }
      sh.program (decodeState (sh.layout 0) (decodeWords o 0 (nPorts (sh.layout 0)))) (mem, true)).2.2 = true) :
    Relation st := by
  let L0 := sh.layout 0
  let sIn := decodeState L0 (decodeWords o 0 (nPorts L0))
  obtain ⟨hwf, hb⟩ := externalize_wf sh L0 rfl
  obtain ⟨hvars, hok⟩ := binary_mexec L0 (externalize sh.program) hwf hb o x y hsat hokIn
  have hfree : MemFree (externalize sh.program) := seqAll_ext_memFree sh.program (program_wf sh)
  have hmove := mexec_memFree L0 (extLayout { nvars := sh.nvars, ncells := sh.cellsUsed, base := base })
    (externalize sh.program) hfree true sIn sIn.mem
  rw [setMem_self] at hmove
  refine passkey_sound sh st base mem sIn resp k hpre hlt hlens hmem hbase hk hfit hin hresp hhandlers ?_ ?_
  · rw [hmove, setMem_ok]; exact hok hokOut
  · rw [hmove, setMem_vars, ← hvars]; exact hres

end PanZk.Passkey
