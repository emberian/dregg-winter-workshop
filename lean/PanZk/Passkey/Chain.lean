import PanZk.Passkey.GlueSound
import PanZk.Passkey.ClientDataDfa

/-! # The passkey chain: handlers and the externalized run to the WebAuthn relation

The proof system proves three things about its committed table (`crates/panzk-passkey`,
`docs/SEMANTIC_ZKVM.md` §9 for the generic links): that the externalized glue statement runs from
the program's input state to its output state (the gate rows, `binary_compile_sound`), that the
handlers accept every event of that run (Twist for loads and stores, each coprocessor for its
call), and that the output state has `result = 0` and `ok = 1` (the wiring's constants).
`passkey_sound` takes those three as hypotheses, with the calls answered by:

* SHA-256 (`calls` 0, 1, 2);
* `p256Spec`: whether some signature verifies under the COSE_Key's key, which is what
  `p256Ecdsa_sound` and the template pins (`es256Key_iff`) give for the written `1`;
* `dfaAnswer`: the automaton `cdjDfa` on the clientDataJSON padded with zeros to `cdjMaxLen` symbols,
  which is what `cdjDescriptor_sound`'s descriptor decides;

and concludes `Relation st`. It composes `run_sound` / `run_ext` (handlers to the source program),
`glue_sound` (source program to the relation) and `cdjDfa_sound` (the automaton's answer to
`clientDataOk`, its origin hypothesis by `Statement.originCps_scalar`). -/

namespace PanZk.Passkey

open PanZk.Pancake PanZk.Compile PanZk.Zkvm
open Dsig.Emit.P256 (ecdsaP256Verify)

set_option autoImplicit false

/-! ## Every step of the program is well formed -/

theorem memFreeE_cellAddr (c : Nat) : MemFreeE (cellAddr c) := by
  unfold cellAddr; split <;> simp [MemFreeE]

theorem memFree_assignCells : ∀ (q : Nat) (cs : List Nat), ∀ s ∈ assignCells q cs, MemFree s
  | _, [], _, h => by simp [assignCells] at h
  | q, c :: cs, s, h => by
    simp only [assignCells, List.mem_cons] at h
    rcases h with rfl | h
    · exact memFreeE_cellAddr c
    · exact memFree_assignCells (q + 1) cs s h

/-- What `lower` needs of a plan: every load's variable is below the first request, every stored
expression reads no memory. -/
def Ev.Ok (q0 : Nat) : Ev → Prop
  | .load x _ => x < q0
  | .store _ _ v => MemFreeE v
  | .call .. => True

theorem lower_wf (q0 : Nat) : ∀ (evs : List Ev) (q r : Nat), (∀ ev ∈ evs, ev.Ok q0) → q0 ≤ q →
    q + (evs.map Ev.requests).sum ≤ r → ∀ st ∈ lower evs q r, st.WF
  | [], _, _, _, _, _, st, h => by simp [lower] at h
  | .load x c :: rest, q, r, hok, hq, hr, st, h => by
    simp only [lower, List.mem_cons] at h
    have hx : x < q0 := hok _ List.mem_cons_self
    rcases h with rfl | h
    · simp only [List.map_cons, List.sum_cons, Ev.requests] at hr
      exact ⟨memFreeE_cellAddr c, by omega, by omega⟩
    · refine lower_wf q0 rest (q + 1) (r + 1) (fun ev hev => hok ev (List.mem_cons_of_mem _ hev)) (by omega) ?_ st h
      simp only [List.map_cons, List.sum_cons, Ev.requests] at hr; omega
  | .store qv c v :: rest, q, r, hok, hq, hr, st, h => by
    simp only [lower, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨memFreeE_cellAddr c, hok _ List.mem_cons_self⟩
    · refine lower_wf q0 rest (q + 1) r (fun ev hev => hok ev (List.mem_cons_of_mem _ hev)) (by omega) ?_ st h
      simp only [List.map_cons, List.sum_cons, Ev.requests] at hr; omega
  | .call f ins outs :: rest, q, r, hok, hq, hr, st, h => by
    simp only [lower, List.mem_cons] at h
    rcases h with rfl | h
    · exact memFree_seqAll _ (memFree_assignCells q (ins ++ outs))
    · refine lower_wf q0 rest (q + ins.length + outs.length) r
        (fun ev hev => hok ev (List.mem_cons_of_mem _ hev)) (by omega) ?_ st h
      simp only [List.map_cons, List.sum_cons, Ev.requests] at hr; omega

/-- No subexpression reads memory. -/
def noLoad : FExp → Bool
  | .const _ | .var _ => true
  | .load _ => false
  | .op _ a b | .mul a b | .cmp _ a b => noLoad a && noLoad b
  | .shift _ a _ => noLoad a

theorem memFreeE_of_noLoad : ∀ e : FExp, noLoad e = true → MemFreeE e
  | .const _, _ | .var _, _ => trivial
  | .load _, h => by simp [noLoad] at h
  | .op _ a b, h | .mul a b, h | .cmp _ a b, h => by
    simp only [noLoad, Bool.and_eq_true] at h
    exact ⟨memFreeE_of_noLoad a h.1, memFreeE_of_noLoad b h.2⟩
  | .shift _ a _, h => memFreeE_of_noLoad a h

theorem noLoad_ors : ∀ es : List FExp, (∀ e ∈ es, noLoad e = true) → noLoad (Shape.ors es) = true
  | [], _ => rfl
  | [e], h => h e List.mem_cons_self
  | e :: e' :: es, h => by
    show (noLoad e && noLoad (Shape.ors (e' :: es))) = true
    rw [h e List.mem_cons_self, noLoad_ors (e' :: es) fun x hx => h x (List.mem_cons_of_mem _ hx)]
    rfl

theorem memFreeE_mismatch (sh : Shape) : MemFreeE sh.mismatch := by
  apply memFreeE_of_noLoad
  rw [GlueSound.mismatch_eq]
  apply noLoad_ors
  intro e he
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.mem_nil_iff,
    or_false] at he
  rcases he with ((((((⟨i, _, rfl⟩ | he) | ⟨i, _, rfl⟩) | he) | ⟨i, _, rfl⟩) | he) | he) <;>
    (try rcases he with rfl | rfl | rfl | rfl | rfl | rfl) <;>
    (try rcases he with rfl | rfl) <;>
    simp [noLoad, GlueSound.bitE, GlueSound.nextByteE, GlueSound.lastByteE, GlueSound.flagsE_eq,
      GlueSound.countE_eq, GlueSound.cbE]

theorem memFreeE_msgWord (sh : Shape) (i : Nat) (hi : i < 5) : MemFreeE (sh.msgWord (4 + i)) := by
  apply memFreeE_of_noLoad
  obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  all_goals rfl

theorem plan_ok (sh : Shape) : ∀ ev ∈ sh.plan, ev.Ok sh.firstReq := by
  intro ev hev
  rw [GlueSound.plan_eq] at hev
  simp only [GlueSound.loadsPlan, GlueSound.storesPlan, List.mem_append, List.mem_map,
    List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with ⟨i, _, rfl⟩ | rfl | ⟨i, _, rfl⟩ | ⟨i, hi, rfl⟩ | rfl | rfl | rfl | rfl |
    ⟨i, _, rfl⟩ | rfl | rfl | ⟨i, _, rfl⟩ | rfl
  all_goals first
    | trivial
    | exact memFreeE_msgWord sh i hi
    | (simp only [Ev.Ok, Shape.vA, Shape.vH, Shape.vKH, Shape.vCp, Shape.vLast, Shape.vOkP,
        Shape.vOkJ, Shape.firstReq]; omega)

/-- Every step of the passkey program is well formed, the hypothesis of `run_sound`. -/
theorem program_wf (sh : Shape) : ∀ st ∈ sh.program, st.WF := by
  intro st hst
  simp only [Shape.program, List.mem_append, List.mem_singleton] at hst
  rcases hst with h | rfl
  · exact lower_wf sh.firstReq sh.plan sh.firstReq sh.firstResp (plan_ok sh) (Nat.le_refl _)
      (by simp [Shape.firstResp, Shape.nReq]) st h
  · exact memFreeE_mismatch sh

/-! ## The coprocessors' answers -/

open Classical in
/-- The P-256 call's answer: some signature on `e` verifies under the COSE_Key's key. The
signature is secret and is never in memory, so "some signature" is the exact statement: it is what
`p256Ecdsa_sound` gives for a satisfying assignment (whose `(r, s)` it reads off the witness), and
`Relation` asks for nothing more. -/
noncomputable def p256Spec (cose e : List UInt8) : Bool :=
  decide (∃ q r sg, es256Key cose = some q ∧ ecdsaP256Verify q (beNat e) r sg = true)

/-- The automaton call's answer: `cdjDfa` on the clientDataJSON padded with zeros to the `cdjMaxLen`
symbols of `cdj_dfa.dsig.cbor`'s trace. -/
def dfaAnswer (cdj : List UInt8) : Bool :=
  Dsig.Automata.finDfaAccepts ClientDataDfa.cdjDfa (cdj.map UInt8.toNat ++ List.replicate (ClientDataDfa.cdjMaxLen - cdj.length) 0)

noncomputable def passkeyCalls (sh : Shape) : Nat → List Word → List Word := calls sh p256Spec dfaAnswer

/-! ## The chain -/

/-- **The passkey chain.** If the handlers, answering the calls by SHA-256, `p256Spec` and
`dfaAnswer`, accept the externalized run of the glue from an input state carrying the statement,
and the externalized statement ends normally with `result = 0`, then some assertion verifies for
the statement. The hypotheses on the shape and `base` are the ones the prover's statement check
enforces (`System::check_statement`), and the three run hypotheses are what the proof system's
gate rows, memory argument with coprocessors, and wiring constants establish. -/
theorem passkey_sound (sh : Shape) (st : Statement) (base : Word) (mem : List Word) (e : MSt)
    (resp : List Word) (k : Nat)
    (hpre : sh.prefixLen = (limitedExpected st.challenge st.originCps).length)
    (hlt : sh.prefixLen < sh.cdjLen) (hlens : st.rpId.length < 2 ^ 61 ∧ sh.cdjLen < 2 ^ 61)
    (hmem : mem.length = sh.cellsUsed)
    (hbase : base.toNat % (8 * 2 ^ k) = 0) (hk : sh.cellsUsed ≤ 2 ^ k)
    (hfit : base.toNat + 8 * 2 ^ k ≤ 2 ^ 64)
    (hvars : e.vars = inputVars sh st base resp) (hresp : resp.length = sh.nResp)
    (hhandlers : (run (passkeyCalls sh) { nvars := sh.nvars, ncells := sh.cellsUsed, base := base }
      sh.program e (mem, true)).2.2 = true)
    (hok : (mexec (extLayout { nvars := sh.nvars, ncells := sh.cellsUsed, base := base })
      (externalize sh.program) true e).ok = true)
    (hres : (mexec (extLayout { nvars := sh.nvars, ncells := sh.cellsUsed, base := base })
      (externalize sh.program) true e).vars.getD Shape.vResult 1 = 0) :
    Relation st := by
  let L : Layout := { nvars := sh.nvars, ncells := sh.cellsUsed, base := base }
  have hrun := run_sound (passkeyCalls sh) L sh.program (program_wf sh) e mem hhandlers
  rw [run_ext] at hrun
  refine GlueSound.glue_relation sh st base mem (setMem e mem) resp k p256Spec dfaAnswer hpre hlt hlens hmem hbase hk
    hfit (by simp [hvars]) hresp rfl ?_ ?_ ?_
  · intro cose ee h
    exact @of_decide_eq_true _ (Classical.propDecidable _) h
  · intro cdj hacc hlast hlim
    exact ClientDataDfa.cdjDfa_sound cdj st.challenge st.originCps (ClientDataDfa.cdjMaxLen - cdj.length) hacc hlast
      (Statement.originCps_scalar st) hlim
  · simp only [passkeyCalls] at hrun
    rw [hrun, setMem_ok, setMem_vars]
    exact ⟨hok, hres⟩

end PanZk.Passkey
