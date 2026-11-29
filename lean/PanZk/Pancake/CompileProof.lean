import PanZk.Pancake.CompileProof.Simple
import PanZk.Pancake.CompileProof.Dec
import PanZk.Pancake.CompileProof.Assign
import PanZk.Pancake.CompileProof.Store
import PanZk.Pancake.CompileProof.Return
import PanZk.Pancake.CompileProof.ExtCall
import PanZk.Pancake.CompileProof.Call
import PanZk.Pancake.CompileProof.DecCall
import PanZk.Pancake.CompileProof.Program

/-! Correctness of the panLang to crepLang translation, a port of upstream
`pan_to_crepProof`.

`pc_compile_correct` is upstream's theorem of that name, for every panLang statement.
`compile_prog_correct` is the evaluation that upstream's top-level theorems
(`state_rel_imp_semantics_to_crep`) are built on, for a whole program and its translation
`compileToCrep`. Where the statements differ from upstream, and why:

* Finite maps are association lists read with `lookup`. `locals_rel` therefore also says the
  panLang locals have distinct keys (`KeysDistinct`), which `erase` needs to remove a binding.
  `code_rel` names the compiled function by `compileFunction`, the Lean form of upstream's
  `ctxt_fc` context.
* The evaluators return `Except String`; the hypothesis is `Pan.evaluate p s = .ok (res, s1)`.
  The only error is shared-memory execution, which the Lean evaluators do not model, so the
  `ShMemLoad` and `ShMemStore` cases hold with a false hypothesis.
* The FFI is a deterministic oracle and `io_events` is its own state field, so `state_rel`
  has one more conjunct than upstream. No evaluation here ends in `FinalFFI`.
* `OPT_MMAP f l = SOME vs` is written `l.map f = vs.map some`, and `HD (flatten v)` as
  `(flatten v).head?`.
* `res_rel` carries one conjunct upstream does not have, `locals_frame`: a crepLang variable
  at most `ctxt.vmax` that belongs to no panLang variable keeps a value it has. Upstream gets
  this from a separate lemma about the variables a compiled program assigns.
* `compile_exp_val_rel` does not need `code_rel`.
* Shapes are compared by `Pan.shapeEq`, since the derived `BEq` on shapes is opaque.
* Upstream's top-level theorems equate the observable `semantics` of the two programs, which
  quantifies over all clocks and takes the limit of the I/O traces of diverging runs. The
  Lean port defines no `semantics`; `compile_prog_correct` is the statement at each clock,
  with `state_rel` on the final states, which includes the FFI state and the I/O events.
  It does not need the function names to be distinct, because `lookup` takes the first
  binding in both programs. -/

namespace PanZk.Pancake.Compile

theorem correct_aux : ∀ (c n : Nat) (p : Pan.Prog) (s : PanState),
    s.clock < c → sizeOf p < n → CorrectAt p s := by
  intro c
  induction c with
  | zero => intro n p s h; omega
  | succ c ihc =>
    intro n
    induction n with
    | zero => intro p s _ h; omega
    | succ n ihn =>
      intro p s hc hn
      have ihclock : ∀ p' s', s'.clock < s.clock → CorrectAt p' s' :=
        fun p' s' h => ihc (sizeOf p' + 1) p' s' (by omega) (by omega)
      have ihsize : ∀ p' s', s'.clock ≤ s.clock → sizeOf p' < sizeOf p → CorrectAt p' s' :=
        fun p' s' h1 h2 => ihn p' s' (by omega) (by omega)
      cases p with
      | Skip => exact correct_skip s
      | Dec v sh e body =>
        exact correct_dec v sh e body s (fun s' h => ihsize body s' h (by simp +arith))
      | Assign k v e => exact correct_assign k v e s
      | Store d e => exact correct_store d e s
      | Store32 d e => exact correct_store32 d e s
      | StoreByte d e => exact correct_storeByte d e s
      | Seq a b =>
        exact correct_seq a b s (ihsize a s (Nat.le_refl _) (by simp +arith))
          (fun s' h => ihsize b s' h (by simp +arith))
      | If e a b =>
        exact correct_if e a b s (ihsize a s (Nat.le_refl _) (by simp +arith))
          (ihsize b s (Nat.le_refl _) (by simp +arith))
      | While e b =>
        exact correct_while e b s (fun s' h => ihclock b s' h)
          (fun s' h => ihclock (.While e b) s' h)
      | Break => exact correct_break s
      | Continue => exact correct_continue s
      | Call rt f args => exact correct_call rt f args s ihclock ihsize
      | DecCall v sh f args b =>
        exact correct_decCall v sh f args b s ihclock
          (fun s' h => ihsize b s' h (by simp +arith))
      | ExtCall f p1 l1 p2 l2 => exact correct_extCall f p1 l1 p2 l2 s
      | Raise eid e => exact correct_raise eid e s
      | Return e => exact correct_return e s
      | ShMemLoad sz k v a => exact correct_shMemLoad sz k v a s
      | ShMemStore sz a v => exact correct_shMemStore sz a v s
      | Tick => exact correct_tick s
      | Annot a b => exact correct_annot a b s

/-- Upstream `pc_compile_correct`. The Lean evaluator returns an error for `ShMemLoad` and
`ShMemStore`, so for a program using them the hypothesis `hev` never holds and nothing is claimed
about shared memory. -/
theorem pc_compile_correct (p : Pan.Prog) (s : PanState) (t : CrepState) (ctxt : Context)
    (res : Option PanResult) (s1 : PanState)
    (hev : Pan.evaluate p s = .ok (res, s1)) (hres : res ≠ some .Error)
    (hs : state_rel s t) (hc : code_rel ctxt s.code t.code)
    (he : excp_rel ctxt.eids s.eshapes) (hl : locals_rel ctxt s.locals t.locals)
    (hloc : localisedProg p = true) :
    ∃ res1 t1, Crep.evaluate (compile ctxt p) t = .ok (res1, t1) ∧
      state_rel s1 t1 ∧ code_rel ctxt s1.code t1.code ∧ excp_rel ctxt.eids s1.eshapes ∧
      res_rel ctxt t s1 t1 res res1 :=
  correct_aux (s.clock + 1) (sizeOf p + 1) p s (by omega) (by omega) ctxt t res s1 hev hres
    hs hc he hl hloc

/-- A whole program and its translation, entered at `start` with no arguments and no locals:
if the panLang run does not fail, the crepLang run of the translated code gives the
corresponding result and a related final state. -/
theorem compile_prog_correct (code : List (Name × Pan.Function)) (start : Name)
    (s : PanState) (t : CrepState) (res : Option PanResult) (s1 : PanState)
    (hs : state_rel s t) (hsc : s.code = code) (htc : t.code = compileToCrep code)
    (hsl : s.locals = [])
    (hloc : ∀ item ∈ code, localisedProg item.2.body = true)
    (hsize : (progEvents code).length < 2 ^ 64)
    (hdom : ∀ e, (lookup e s.eshapes).isSome ↔ (lookup e (progEids code)).isSome)
    (hev : Pan.evaluate (.Call none start []) s = .ok (res, s1)) (hres : res ≠ some .Error) :
    ∃ res1 t1, Crep.evaluate (.Call none start []) t = .ok (res1, t1) ∧
      state_rel s1 t1 ∧ res_rel (progCtxt code) t s1 t1 res res1 := by
  have hcomp : compile (progCtxt code) (.Call none start []) = .Call none start [] := by
    rw [compile]; rfl
  obtain ⟨res1, t1, h1, h2, _, _, h5⟩ := pc_compile_correct (.Call none start []) s t
    (progCtxt code) res s1 hev hres hs
    (by rw [hsc, htc]; exact code_rel_progCtxt code hloc)
    (excp_rel_progEids code s.eshapes hsize hdom)
    (by rw [hsl]; exact locals_rel_progCtxt code t.locals)
    (by simp [localisedProg, localisedExps])
  rw [hcomp] at h1
  exact ⟨res1, t1, h1, h2, h5⟩

end PanZk.Pancake.Compile
