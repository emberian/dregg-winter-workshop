-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonWires

/-! # Local equations of a checked scanner slice

The incoming valuation is truncated at each instruction's first result
index. Boolean operations are observed at the bit consumed by branches.
Read and allocation equations are used only when the operation runs.
-/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def bit (V : Val) (i : Nat) := (V i).getLsbD 0

def instruction (m : Heap) (U V : Val) (n : Nat) : SOp → Prop
  | .const k => V n = k
  | .xor i j => V n = U i ^^^ U j
  | .and i j => bit V n = (bit U i && bit U j)
  | .or i j => bit V n = (bit U i || bit U j)
  | .not i => bit V n = !bit U i
  | .shift i op => V n = op.eval (U i)
  | .ltu i j => bit V n = decide ((U i).toNat < (U j).toNat)
  | .add i j => V n = U i + U j
  | .sub i j => V n = U i - U j
  | .isZero i => bit V n = decide (U i = 0#64)
  | .neZero i => bit V n = decide (U i ≠ 0#64)
  | .bit0 i => bit V n = bit U i
  | .mux c i j => V n = if bit U c then U i else U j
  | .trap c => bit U c = false
  | .consRead c p => bit U c = true → (V n, V (n+1)) = m (U p)
  | .consAlloc c i j => bit U c = true → m (V n) = (U i, U j)
  | _ => True

def earlier (V : Val) (n i : Nat) : Word := if i < n then V i else 0#64

def equations (m : Heap) (V : Val) (n : Nat) : List SOp → Prop
  | [] => True
  | o :: ops => instruction m (earlier V n) V n o ∧ equations m V (n + o.outs) ops

variable {m : Heap} {sp : SpongeRel} {V : Val} {n : Nat} {ops : List SOp}

private theorem push {es : ESt} {v : Word} (a : Agree V (es.push v)) :
    V es.vals.length = v := by
  rw [a _ (by simp [ESt.push, ESt.pushAll])]
  simp [ESt.v, ESt.push, ESt.pushAll]

private theorem step {es : ESt} (op : SOp) (a : Agree V (estep es op))
    (ok : (estep es op).status = 0#64)
    (log : ∀ q ∈ (estep es op).log, ReplyOk m sp q) :
    instruction m es.v V es.vals.length op := by
  have good := estep_status_zero es op ok
  cases op <;> first | exact True.intro | skip
  all_goals simp only [instruction, bit, estep] at *
  all_goals try exact push a
  all_goals try (rw [push a]; simp)
  · simp only [trapOp, ESt.runs, good, decide_true, Bool.true_and] at ok
    split at ok
    · change (2#64 : Word) = 0#64 at ok; contradiction
    · simp_all
  · rename_i c p
    intro live
    simp only [readOp, ESt.runs, good, decide_true, Bool.true_and, live, ite_true] at a log
    have reply : es.reply = [(m (es.v p)).1, (m (es.v p)).2] :=
      log (.read (es.v p), es.reply) (List.mem_append_right _ List.mem_cons_self)
    rw [a _ (by simp [ESt.pushAll, ESt.ask]), a _ (by simp [ESt.pushAll, ESt.ask])]
    simp [ESt.v, ESt.ask, ESt.pushAll, reply, List.getD_eq_getElem?_getD]
  · rename_i c i j
    intro live
    simp only [allocOp, ESt.runs, good, decide_true, Bool.true_and, live, ite_true] at a log
    have h := log (.alloc [(es.v i, es.v j)], es.reply) (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨p, rp, mem⟩ := h
    have val := push a
    change V es.vals.length = es.reply.getD 0 0#64 at val
    rw [val, rp]
    change m p = _
    simpa using mem 0 (es.v i, es.v j) rfl

theorem Slice.equations (h : Slice m sp V n ops) :
    Json.equations m V n ops := by
  induction ops generalizing n with
  | nil => trivial
  | cons op rest ih =>
    refine ⟨?_, ih (h.drop 1)⟩
    obtain ⟨es, len, a, z, l⟩ := (h.take 1).runs
    have rule := step (es := es) op (sp := sp) (m := m) (V := V) a z l
    have agree := Agree.of_extends
      (estep_vals_len_and_extends es op (h.nf op List.mem_cons_self)).2 (show Agree V (estep es op) from a)
    have old : earlier V n = es.v := by
      subst n
      funext i
      unfold earlier
      split
      · exact agree i (by assumption)
      · simp [ESt.v, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : es.vals.length ≤ i)]
    rw [old, ← len]
    exact rule

#assert_std_axioms Slice.equations
#print axioms Slice.equations
end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
