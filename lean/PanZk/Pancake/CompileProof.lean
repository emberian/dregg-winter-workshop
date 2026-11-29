import PanZk.Pancake.CompileProof.Simple
import PanZk.Pancake.CompileProof.Dec
import PanZk.Pancake.CompileProof.Assign
import PanZk.Pancake.CompileProof.Store
import PanZk.Pancake.CompileProof.Return
import PanZk.Pancake.CompileProof.ExtCall
import PanZk.Pancake.CompileProof.CallSetup

/-! Correctness of the panLang to crepLang translation, a port of upstream
`pan_to_crepProof`.

`pc_compile_correct` is upstream's theorem of that name. Where the statement differs from
upstream, and why:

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
* `compile_exp_val_rel` does not need `code_rel`. -/

namespace PanZk.Pancake.Compile

/-- The statements whose case is proved. `Call` and `DecCall` are excluded. -/
def Covered : Pan.Prog → Bool
  | .Call _ _ _ | .DecCall _ _ _ _ _ => false
  | .Dec _ _ _ p | .While _ p => Covered p
  | .Seq p q | .If _ p q => Covered p && Covered q
  | _ => true

theorem correct_aux : ∀ (c n : Nat) (p : Pan.Prog) (s : PanState),
    s.clock < c → sizeOf p < n → Covered p = true → CorrectAt p s := by
  intro c
  induction c with
  | zero => intro n p s h; omega
  | succ c ihc =>
    intro n
    induction n with
    | zero => intro p s _ h; omega
    | succ n ihn =>
      intro p s hc hn hcov
      have ihclock : ∀ p' s', s'.clock < s.clock → Covered p' = true → CorrectAt p' s' :=
        fun p' s' h => ihc (sizeOf p' + 1) p' s' (by omega) (by omega)
      have ihsize : ∀ p' s', s'.clock ≤ s.clock → sizeOf p' < sizeOf p → Covered p' = true →
          CorrectAt p' s' :=
        fun p' s' h1 h2 => ihn p' s' (by omega) (by omega)
      cases p with
      | Skip => exact correct_skip s
      | Dec v sh e body =>
        simp only [Covered] at hcov
        exact correct_dec v sh e body s (fun s' h => ihsize body s' h (by simp +arith) hcov)
      | Assign k v e => exact correct_assign k v e s
      | Store d e => exact correct_store d e s
      | Store32 d e => exact correct_store32 d e s
      | StoreByte d e => exact correct_storeByte d e s
      | Seq a b =>
        simp only [Covered, Bool.and_eq_true] at hcov
        exact correct_seq a b s (ihsize a s (Nat.le_refl _) (by simp +arith) hcov.1)
          (fun s' h => ihsize b s' h (by simp +arith) hcov.2)
      | If e a b =>
        simp only [Covered, Bool.and_eq_true] at hcov
        exact correct_if e a b s (ihsize a s (Nat.le_refl _) (by simp +arith) hcov.1)
          (ihsize b s (Nat.le_refl _) (by simp +arith) hcov.2)
      | While e b =>
        have hcov' := hcov
        simp only [Covered] at hcov'
        exact correct_while e b s (fun s' h => ihclock b s' h hcov')
          (fun s' h => ihclock (.While e b) s' h hcov)
      | Break => exact correct_break s
      | Continue => exact correct_continue s
      | Call rt f args => simp [Covered] at hcov
      | DecCall v sh f args b => simp [Covered] at hcov
      | ExtCall f p1 l1 p2 l2 => exact correct_extCall f p1 l1 p2 l2 s
      | Raise eid e => exact correct_raise eid e s
      | Return e => exact correct_return e s
      | ShMemLoad sz k v a => exact correct_shMemLoad sz k v a s
      | ShMemStore sz a v => exact correct_shMemStore sz a v s
      | Tick => exact correct_tick s
      | Annot a b => exact correct_annot a b s

/-- Upstream `pc_compile_correct`, for covered programs. -/
theorem pc_compile_correct (p : Pan.Prog) (s : PanState) (t : CrepState) (ctxt : Context)
    (res : Option PanResult) (s1 : PanState)
    (hcov : Covered p = true)
    (hev : Pan.evaluate p s = .ok (res, s1)) (hres : res ≠ some .Error)
    (hs : state_rel s t) (hc : code_rel ctxt s.code t.code)
    (he : excp_rel ctxt.eids s.eshapes) (hl : locals_rel ctxt s.locals t.locals)
    (hloc : localisedProg p = true) :
    ∃ res1 t1, Crep.evaluate (compile ctxt p) t = .ok (res1, t1) ∧
      state_rel s1 t1 ∧ code_rel ctxt s1.code t1.code ∧ excp_rel ctxt.eids s1.eshapes ∧
      res_rel ctxt t s1 t1 res res1 :=
  correct_aux (s.clock + 1) (sizeOf p + 1) p s (by omega) (by omega) hcov ctxt t res s1 hev hres
    hs hc he hl hloc

end PanZk.Pancake.Compile
