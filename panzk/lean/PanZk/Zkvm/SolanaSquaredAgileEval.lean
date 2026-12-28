-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileEvalCode
import PanZk.Zkvm.SolanaSquaredAgileEvalTm

/-!
# From an accepted interpreter call to execution on the actual tapes

`evalCode_exec` gives both success and the contents of the final registers.
`evalCode_go` specializes it to the fresh register stack used by Step.
The caller must identify the program in this same heap. Relating the tape
headers to the public statement and transcript is a separate obligation.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.ZkLean.AgileVerifier

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {H : Comp} {Q : Asked}
  {p tb rp out : Word}

/-- Every value returned by a term call agrees with the machine on these registers. -/
theorem evalTm_eval (hs : IsComp H Q sponge) {t : Tm} {v : Dg}
    (shape : TmAt mem p t) (call : TermChild mem sponge p tb rp v) :
    v.nat = t.eval (bookInterp H Q) (evalTape mem tb) (evalRegs mem rp) := by
  induction t generalizing p v with
  | lit b =>
    obtain ⟨tag, value⟩ := shape
    exact ((evalTm_step hs call).lit tag).trans value
  | reg i =>
    obtain ⟨tag, index, bound⟩ := shape
    obtain ⟨vp, run, value⟩ := (evalTm_step hs call).reg tag
    obtain ⟨mode, count⟩ := eval_pack (mem p).2 1#64 (by rwa [index]) (by decide)
    rw [Tm.eval, value, aux_lookup hs run mode, count, index]
  | rd a d iha ihd =>
    obtain ⟨tag, left, right⟩ := shape
    obtain ⟨x, y, first, second, value⟩ := (evalTm_step hs call).bin (by simp [BinTag, tag])
    rw [Tm.eval, ← iha left first, ← ihd right second]
    exact value.rd tag
  | hash a d iha ihd =>
    obtain ⟨tag, left, right⟩ := shape
    obtain ⟨x, y, first, second, value⟩ := (evalTm_step hs call).bin (by simp [BinTag, tag])
    rw [Tm.eval, ← iha left first, ← ihd right second]
    exact value.hash tag
  | add a d iha ihd =>
    obtain ⟨tag, left, right⟩ := shape
    obtain ⟨x, y, first, second, value⟩ := (evalTm_step hs call).bin (by simp [BinTag, tag])
    rw [Tm.eval, ← iha left first, ← ihd right second]
    exact value.add tag
  | mul a d iha ihd =>
    obtain ⟨tag, left, right⟩ := shape
    obtain ⟨x, y, first, second, value⟩ := (evalTm_step hs call).bin (by simp [BinTag, tag])
    rw [Tm.eval, ← iha left first, ← ihd right second]
    exact value.mul tag
  | op o a d iha ihd =>
    obtain ⟨tag, opc, left, right⟩ := shape
    obtain ⟨x, y, first, second, value⟩ := (evalTm_step hs call).bin (by simp [BinTag, tag])
    rw [Tm.eval, ← iha left first, ← ihd right second, ← opc]
    exact value.op tag
  | sig k m r s ihk ihm ihr ihs =>
    obtain ⟨tag, ck, cm, cr, cs⟩ := shape
    obtain ⟨_, _, _, _, key, msg, nonce, sig, result⟩ := (evalTm_step hs call).sig tag
    rw [Tm.eval, ← ihk ck key, ← ihm cm msg, ← ihr cr nonce, ← ihs cs sig]
    exact result
  | ext k =>
    obtain ⟨tag, _⟩ := shape
    exact (evalTm_step hs call).ext tag

/-- Only a true result implies the formula. A false disjunct could have been
selected while a different branch would have passed. -/
theorem evalFm_check (hs : IsComp H Q sponge) {f : Fm} (shape : FmAt mem p f)
    (call : ChildEval mem sponge 15#64 p tb rp out) (yes : out ≠ 0#64) :
    f.check (bookInterp H Q) (evalTape mem tb) (evalRegs mem rp) = true := by
  induction f generalizing p out with
  | tt => rfl
  | eq a d =>
    obtain ⟨tag, left, right⟩ := shape
    obtain ⟨x, y, hx, hy, same⟩ := (evalCode_step call).eq tag yes
    rw [Fm.check, beq_iff_eq]
    exact (evalTm_eval hs left (hx.term rfl)).symm.trans
      ((congrArg Dg.nat same).trans (evalTm_eval hs right (hy.term rfl)))
  | and a d iha ihd =>
    obtain ⟨tag, left, right⟩ := shape
    obtain ⟨_, _, hx, hy, vx, vy⟩ := (evalCode_step call).both tag yes
    rw [Fm.check, iha left hx vx, ihd right hy vy]; rfl
  | or a d iha ihd =>
    obtain ⟨tag, left, right⟩ := shape
    rw [Fm.check, Bool.or_eq_true]
    rcases (evalCode_step call).either tag with h | h
    · exact .inl (iha left h yes)
    · exact .inr (ihd right h yes)

/-- The loop index is the actual unpacked count. The induction hypothesis for
the body is used at each new stack, including iterations after the first. -/
private theorem loop_exec (hs : IsComp H Q sponge) {body : Code}
    (body_exec : ∀ {i o : Word}, ChildEval mem sponge 15#64 p tb i o →
      body.go (bookInterp H Q) (evalTape mem tb) (evalRegs mem i) = (true, evalRegs mem o))
    {x sp ret : Word} (call : EvalCall mem sponge 16#64 x sp ret)
    (mode : x &&& 3#64 = 0#64) (tape : (recAt mem sp).a = tb) (regs : (recAt mem sp).b = rp)
    (code : (recAt mem sp).d = p) :
    loopGo (body.go (bookInterp H Q) (evalTape mem tb)) (x >>> 2).toNat (evalRegs mem rp) =
      (true, evalRegs mem (mem ret).1) := by
  generalize count : (x >>> 2).toNat = k
  induction k generalizing x sp rp with
  | zero =>
    have h := aux_loop_step hs call mode
    rw [LoopStep, ite_eq_left (BitVec.eq_of_toNat_eq count), regs] at h
    rw [h]; rfl
  | succ k ih =>
    have h := aux_loop_step hs call mode
    have nz : x >>> 2 ≠ 0#64 := fun z => by rw [z] at count; simp at count
    rw [LoopStep, ite_eq_right nz, tape, regs, code] at h
    obtain ⟨mid, sp', first, t, r, c, next⟩ := h
    obtain ⟨cnt, bound⟩ := eval_dec_count count
    have pack := eval_pack _ 0#64 bound (by decide)
    rw [BitVec.or_zero] at pack
    have rest := ih next pack.1 t r c (by rw [pack.2, cnt])
    rw [loopGo, body_exec first]
    dsimp only
    rw [rest]; rfl

theorem evalCode_exec (hs : IsComp H Q sponge) {c : Code} (shape : CodeAt mem p c)
    (call : ChildEval mem sponge 15#64 p tb rp out) :
    c.go (bookInterp H Q) (evalTape mem tb) (evalRegs mem rp) = (true, evalRegs mem out) := by
  induction c generalizing p rp out with
  | set t =>
    obtain ⟨tag, ct⟩ := shape
    obtain ⟨vp, term, pushed, value, link⟩ := (evalCode_step call).set tag
    rw [Code.go, evalRegs_set pushed value link, evalTm_eval hs ct (term.term rfl)]
  | assert f =>
    obtain ⟨tag, cf⟩ := shape
    obtain ⟨formula, same⟩ := (evalCode_step call).check tag
    rw [Code.go, evalFm_check hs cf formula (by decide), same]
  | seq c d ihc ihd =>
    obtain ⟨tag, cc, cd⟩ := shape
    obtain ⟨_, first, second⟩ := (evalCode_step call).seq tag
    rw [Code.go, ihc cc first]
    dsimp only
    rw [ihd cd second]; rfl
  | loop n c ih =>
    obtain ⟨tag, index, bound, cc⟩ := shape
    obtain ⟨sp, ret, run, tape, regs, body, result⟩ := (evalCode_step call).loop tag
    have pack := eval_pack (mem p).2 0#64 (by rw [index]; omega) (by decide)
    rw [BitVec.or_zero] at pack
    have h := loop_exec hs (body := c) (fun sub => ih cc sub) run pack.1 tape regs body
    rw [pack.2, index, result] at h
    exact h

/-- Entry starts the interpreter with an empty register stack. Neither a call
to region 15 alone nor a successful formula call suffices for this result. -/
theorem evalCode_go (hs : IsComp H Q sponge) {r : SRec} {hint : Word} {c : Code}
    (hsem : BookSem agileBook mem sponge r) (hok : r.status = 0#64) (hid : r.region = 15#64)
    (hp : r.arg0 = p) (hsp : recAt mem r.arg1 = ⟨tb, 0#64, hint, 0#64⟩) (hc : CodeAt mem p c) :
    (c.go (bookInterp H Q) (evalTape mem tb) zerosC).1 = true := by
  have call := (EvalCall.of_run hsem hok).child hsp rfl
  rw [hid, hp] at call
  rw [← evalRegs_zero mem, evalCode_exec hs hc call]

#assert_std_axioms evalTm_eval evalFm_check evalCode_exec evalCode_go

end PanZk.Zkvm.SolanaSquared.Agile
