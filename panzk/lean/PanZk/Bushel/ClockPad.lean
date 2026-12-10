import PanZk.Bushel.Compiler
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Bushel.ClockPad` — synthesised clock padding for `BushelProg`

The clock an operation consumes is a public output of its circuit. A `BushelProg` takes one tick
for the entry call and one per loop iteration, so two runs that take different branches can end
with different clocks, and the clock then says which branch was taken.

* `BBody.maxTicks`, `BushelProg.maxTicks`, `synthMaxTicks`: the largest tick count over all
  paths, computed from the syntax (`ite` is the maximum of its arms, `forRange k` is `k` times
  one tick plus the body).
* `BBody.pad` adds ticks to the cheaper arm of every `ite`; `BushelProg.padTo r` pads every body
  and adds, before each `reject` and `accept`, the ticks still missing to `r`.
* `BBody.pad_run`, `BushelProg.padTo_run`: the padded program computes what the program computes
  and takes exactly `maxTicks`, respectively `r`, ticks on every input.
* `padToBucket`: the panLang source of the program padded to an `EnvelopeBucket`, when the
  program fits the bucket.
* `padToBucket_exact_fuel_all_paths`: every run of the padded entry function, accepted or
  rejected and whatever branches it takes, ends at `clock - bucket.fuel`.
* `progOpCert`: the padded program of a bushel operation has an `OpCert`, so every theorem of
  `PanZk.Bushel.Translate` holds for it. What is left to prove per operation is that
  `BushelProg.run` computes the bushel's `step` on the encodings of the call and the state. -/

namespace PanZk.Bushel

open PanZk.OpenTheory PanZk.HolMeta PanZk.HolMeta.PanSemArticleBridge PanZk.HolMeta.CompilerBridge
open PanZk.Pancake PanZk.Pancake.Compile
open PanZk.Compile PanZk.Compile.Proc
open PanZk.Zkvm.WordCompile
open Dsig.Ir Dsig.Piop Dsig.Compiler.PanCatenaWeld Dsig.Compiler.RegionDescriptor

set_option autoImplicit false

/-! ## Bodies -/

/-- `n` ticks. -/
def ticksB : Nat → BBody
  | 0 => .skip
  | n + 1 => .seq .tick (ticksB n)

theorem ticksB_run : ∀ (n : Nat) (env : List Word), (ticksB n).run env = (env, n)
  | 0, _ => rfl
  | n + 1, env => by
    simp only [ticksB, BBody.run, ticksB_run n]
    rw [Nat.add_comm]

theorem ticksB_wf : ∀ (n d : Nat) (fz : List Nat), (ticksB n).wf d fz = true
  | 0, _, _ => rfl
  | n + 1, d, fz => by simp [ticksB, BBody.wf, ticksB_wf n d fz]

theorem ticksB_need : ∀ n : Nat, (ticksB n).need = 0
  | 0 => rfl
  | n + 1 => by simp [ticksB, BBody.need, ticksB_need n]

theorem ticksB_maxLoop : ∀ n : Nat, (ticksB n).maxLoop = 0
  | 0 => rfl
  | n + 1 => by simp [ticksB, BBody.maxLoop, ticksB_maxLoop n]

namespace BBody

/-- The largest number of ticks the body can take. -/
def maxTicks : BBody → Nat
  | .skip => 0
  | .seq a b => a.maxTicks + b.maxTicks
  | .set _ _ => 0
  | .letE _ b => b.maxTicks
  | .ite _ t e => max t.maxTicks e.maxTicks
  | .forRange k b => k * (1 + b.maxTicks)
  | .tick => 1

/-- Balance every `ite`: the cheaper arm gets the missing ticks. -/
def pad : BBody → BBody
  | .skip => .skip
  | .seq a b => .seq a.pad b.pad
  | .set v e => .set v e
  | .letE e b => .letE e b.pad
  | .ite c t e =>
    .ite c (.seq t.pad (ticksB (max t.maxTicks e.maxTicks - t.maxTicks)))
      (.seq e.pad (ticksB (max t.maxTicks e.maxTicks - e.maxTicks)))
  | .forRange k b => .forRange k b.pad
  | .tick => .tick

end BBody

theorem forIter_const (f g : List Word → List Word × Nat) (d c : Nat)
    (h : ∀ e, f e = ((g e).1, c)) :
    ∀ (m i : Nat) (env : List Word), forIter f d m i env = ((forIter g d m i env).1, m * (1 + c))
  | 0, _, _ => by simp [forIter]
  | m + 1, i, env => by
    simp only [forIter, h, forIter_const f g d c h m]
    rw [Nat.succ_mul]
    exact congrArg (Prod.mk _) (Nat.add_comm _ _)

theorem forIter_le (f : List Word → List Word × Nat) (d c : Nat) (h : ∀ e, (f e).2 ≤ c) :
    ∀ (m i : Nat) (env : List Word), (forIter f d m i env).2 ≤ m * (1 + c)
  | 0, _, _ => by simp [forIter]
  | m + 1, i, env => by
    simp only [forIter]
    have h1 := h (env ++ [BitVec.ofNat 64 i])
    have h2 := forIter_le f d c h m (i + 1) ((f (env ++ [BitVec.ofNat 64 i])).1.take d)
    rw [Nat.succ_mul]
    omega

/-- **A padded body computes the same environment and takes exactly `maxTicks` ticks.** -/
theorem BBody.pad_run : ∀ (b : BBody) (env : List Word),
    b.pad.run env = ((b.run env).1, b.maxTicks)
  | .skip, _ => rfl
  | .tick, _ => rfl
  | .set _ _, _ => rfl
  | .seq a b, env => by
    simp only [BBody.pad, BBody.run, BBody.maxTicks, BBody.pad_run a, BBody.pad_run b]
  | .letE e b, env => by
    simp only [BBody.pad, BBody.run, BBody.maxTicks, BBody.pad_run b]
  | .ite c t e, env => by
    simp only [BBody.pad, BBody.run, BBody.maxTicks]
    by_cases h : c.eval env = 0
    · simp only [h, ↓reduceIte, BBody.pad_run e, ticksB_run]
      have : e.maxTicks + (max t.maxTicks e.maxTicks - e.maxTicks) = max t.maxTicks e.maxTicks := by
        omega
      rw [this]
    · simp only [h, ↓reduceIte, BBody.pad_run t, ticksB_run]
      have : t.maxTicks + (max t.maxTicks e.maxTicks - t.maxTicks) = max t.maxTicks e.maxTicks := by
        omega
      rw [this]
  | .forRange k b, env => by
    simp only [BBody.pad, BBody.run, BBody.maxTicks]
    exact forIter_const _ _ _ _ (BBody.pad_run b) k 0 env

/-- `maxTicks` bounds the ticks of every run of the body as written. -/
theorem BBody.run_ticks_le : ∀ (b : BBody) (env : List Word), (b.run env).2 ≤ b.maxTicks
  | .skip, _ => Nat.le_refl _
  | .tick, _ => Nat.le_refl _
  | .set _ _, _ => Nat.le_refl _
  | .seq a b, env => by
    simp only [BBody.run, BBody.maxTicks]
    have h1 := BBody.run_ticks_le a env
    have h2 := BBody.run_ticks_le b (a.run env).1
    omega
  | .letE e b, env => by
    simp only [BBody.run, BBody.maxTicks]
    exact BBody.run_ticks_le b _
  | .ite c t e, env => by
    simp only [BBody.run, BBody.maxTicks]
    have h1 := BBody.run_ticks_le t env
    have h2 := BBody.run_ticks_le e env
    split <;> omega
  | .forRange k b, env => by
    simp only [BBody.run, BBody.maxTicks]
    exact forIter_le _ _ _ (BBody.run_ticks_le b) k 0 env

theorem BBody.pad_wf : ∀ (b : BBody) (d : Nat) (fz : List Nat), b.pad.wf d fz = b.wf d fz
  | .skip, _, _ => rfl
  | .tick, _, _ => rfl
  | .set _ _, _, _ => rfl
  | .seq a b, d, fz => by simp only [BBody.pad, BBody.wf, BBody.pad_wf a, BBody.pad_wf b]
  | .letE e b, d, fz => by simp only [BBody.pad, BBody.wf, BBody.pad_wf b]
  | .ite c t e, d, fz => by
    simp only [BBody.pad, BBody.wf, BBody.pad_wf t, BBody.pad_wf e, ticksB_wf, Bool.and_true]
  | .forRange k b, d, fz => by simp only [BBody.pad, BBody.wf, BBody.pad_wf b]

theorem BBody.pad_need : ∀ b : BBody, b.pad.need = b.need
  | .skip => rfl
  | .tick => rfl
  | .set _ _ => rfl
  | .seq a b => by simp only [BBody.pad, BBody.need, BBody.pad_need a, BBody.pad_need b]
  | .letE e b => by simp only [BBody.pad, BBody.need, BBody.pad_need b]
  | .ite c t e => by
    simp only [BBody.pad, BBody.need, BBody.pad_need t, BBody.pad_need e, ticksB_need]
    omega
  | .forRange k b => by simp only [BBody.pad, BBody.need, BBody.pad_need b]

theorem BBody.pad_maxLoop : ∀ b : BBody, b.pad.maxLoop = b.maxLoop
  | .skip => rfl
  | .tick => rfl
  | .set _ _ => rfl
  | .seq a b => by simp only [BBody.pad, BBody.maxLoop, BBody.pad_maxLoop a, BBody.pad_maxLoop b]
  | .letE e b => by simp only [BBody.pad, BBody.maxLoop, BBody.pad_maxLoop b]
  | .ite c t e => by
    simp only [BBody.pad, BBody.maxLoop, BBody.pad_maxLoop t, BBody.pad_maxLoop e, ticksB_maxLoop]
    omega
  | .forRange k b => by simp only [BBody.pad, BBody.maxLoop, BBody.pad_maxLoop b]

/-! ## Programs -/

namespace BushelProg

/-- The largest number of ticks the tree can take, not counting the entry call. -/
def maxTicks : BushelProg → Nat
  | .letE _ k => k.maxTicks
  | .block b k => b.maxTicks + k.maxTicks
  | .ite _ t e => max t.maxTicks e.maxTicks
  | .reject => 0
  | .accept => 0

/-- Pad every path of the tree to exactly `r` ticks. -/
def padTo : BushelProg → Nat → BushelProg
  | .letE e k, r => .letE e (k.padTo r)
  | .block b k, r => .block b.pad (k.padTo (r - b.maxTicks))
  | .ite c t e, r => .ite c (t.padTo r) (e.padTo r)
  | .reject, r => .block (ticksB r) .reject
  | .accept, r => .block (ticksB r) .accept

/-- **A padded program computes the same result and takes exactly `r` ticks on every path.** -/
theorem padTo_run (sg : ProgSig) : ∀ (p : BushelProg) (r : Nat) (env : List Word),
    p.maxTicks ≤ r → (p.padTo r).run sg env = ((p.run sg env).1, (p.run sg env).2.1, r)
  | .letE e k, r, env, h => by
    simp only [maxTicks] at h
    simp only [padTo, run, padTo_run sg k r _ h]
  | .block b k, r, env, h => by
    simp only [maxTicks] at h
    simp only [padTo, run, BBody.pad_run, padTo_run sg k (r - b.maxTicks) _ (by omega)]
    have : b.maxTicks + (r - b.maxTicks) = r := by omega
    rw [this]
  | .ite c t e, r, env, h => by
    simp only [maxTicks] at h
    simp only [padTo, run]
    by_cases hc : c.eval env = 0
    · simp only [hc, ↓reduceIte]
      exact padTo_run sg e r env (by omega)
    · simp only [hc, ↓reduceIte]
      exact padTo_run sg t r env (by omega)
  | .reject, r, env, _ => by simp only [padTo, run, ticksB_run, Nat.add_zero]
  | .accept, r, env, _ => by simp only [padTo, run, ticksB_run, Nat.add_zero]

/-- `maxTicks` bounds the ticks of every run of the program as written. -/
theorem run_ticks_le (sg : ProgSig) : ∀ (p : BushelProg) (env : List Word),
    (p.run sg env).2.2 ≤ p.maxTicks
  | .letE e k, env => by
    simp only [run, maxTicks]
    exact run_ticks_le sg k _
  | .block b k, env => by
    simp only [run, maxTicks]
    have h1 := BBody.run_ticks_le b env
    have h2 := run_ticks_le sg k (b.run env).1
    omega
  | .ite c t e, env => by
    simp only [run, maxTicks]
    have h1 := run_ticks_le sg t env
    have h2 := run_ticks_le sg e env
    split <;> omega
  | .reject, _ => Nat.le_refl _
  | .accept, _ => Nat.le_refl _

theorem padTo_wf (sg : ProgSig) : ∀ (p : BushelProg) (r d : Nat), (p.padTo r).wf sg d = p.wf sg d
  | .letE e k, r, d => by simp only [padTo, wf, padTo_wf sg k]
  | .block b k, r, d => by simp only [padTo, wf, BBody.pad_wf, padTo_wf sg k]
  | .ite c t e, r, d => by simp only [padTo, wf, padTo_wf sg t, padTo_wf sg e]
  | .reject, r, d => by simp only [padTo, wf, ticksB_wf, Bool.and_true]
  | .accept, r, d => by simp only [padTo, wf, ticksB_wf, Bool.and_true]

theorem padTo_need : ∀ (p : BushelProg) (r : Nat), (p.padTo r).need = p.need
  | .letE e k, r => by simp only [padTo, need, padTo_need k]
  | .block b k, r => by simp only [padTo, need, BBody.pad_need, padTo_need k]
  | .ite c t e, r => by simp only [padTo, need, padTo_need t, padTo_need e]
  | .reject, r => by simp only [padTo, need, ticksB_need]; omega
  | .accept, r => by simp only [padTo, need, ticksB_need]; omega

theorem padTo_maxLoop : ∀ (p : BushelProg) (r : Nat), (p.padTo r).maxLoop = p.maxLoop
  | .letE e k, r => by simp only [padTo, maxLoop, padTo_maxLoop k]
  | .block b k, r => by simp only [padTo, maxLoop, BBody.pad_maxLoop, padTo_maxLoop k]
  | .ite c t e, r => by simp only [padTo, maxLoop, padTo_maxLoop t, padTo_maxLoop e]
  | .reject, r => by simp only [padTo, maxLoop, ticksB_maxLoop]; omega
  | .accept, r => by simp only [padTo, maxLoop, ticksB_maxLoop]; omega

theorem padTo_ok (sg : ProgSig) (p : BushelProg) (r : Nat) : (p.padTo r).ok sg = p.ok sg := by
  simp only [ok, padTo_wf, padTo_maxLoop]

end BushelProg

/-! ## Padding to a bucket -/

/-- **The clock a program can consume**: one tick for the entry call, then the costliest path. -/
def synthMaxTicks (p : BushelProg) : Nat := 1 + p.maxTicks

/-- The program padded to the fuel of a bucket. -/
def padProg (b : EnvelopeBucket) (p : BushelProg) : BushelProg := p.padTo (b.fuel - 1)

/-- **The panLang source of `p` padded to bucket `b`**, when `p` passes the compiler's checks and
its costliest path fits the bucket. -/
def padToBucket (sg : ProgSig) (b : EnvelopeBucket) (p : BushelProg) : Option Pan.Prog :=
  if p.ok sg && decide (synthMaxTicks p ≤ b.fuel) then some (entryPan sg (padProg b p)) else none

theorem padToBucket_some {sg : ProgSig} {b : EnvelopeBucket} {p : BushelProg} {prog : Pan.Prog}
    (h : padToBucket sg b p = some prog) :
    p.ok sg = true ∧ synthMaxTicks p ≤ b.fuel ∧ prog = entryPan sg (padProg b p) := by
  unfold padToBucket at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [Option.some.injEq] at h
    exact ⟨hc.1, hc.2, h.symm⟩
  · cases h

theorem padProg_ok (sg : ProgSig) (b : EnvelopeBucket) (p : BushelProg) (h : p.ok sg = true) :
    (padProg b p).ok sg = true := by
  rw [padProg, BushelProg.padTo_ok]
  exact h

/-- **The padded entry function computes the program in exactly the bucket's fuel.** -/
theorem padded_exec (sg : ProgSig) (b : EnvelopeBucket) (p : BushelProg) (hok : p.ok sg = true)
    (hfuel : synthMaxTicks p ≤ b.fuel) (args cells tmp : List Word) (clock : Word)
    (hargs : args.length = sg.nargs) (hcells : cells.length = sg.ncells)
    (htmp : tmp.length = progTmp sg (padProg b p)) (hcl : b.fuel ≤ clock.toNat) :
    execEntry (progLayout sg (padProg b p)) (progBody sg (padProg b p))
        (progIn args cells tmp clock) =
      doneSt (args ++ tmp) (outMem cells (p.run sg (opEnv args cells)).1) (subN clock b.fuel)
        (accWord (p.run sg (opEnv args cells)).1) := by
  have hfit : p.maxTicks ≤ b.fuel - 1 := by unfold synthMaxTicks at hfuel; omega
  have hrun := BushelProg.padTo_run sg p (b.fuel - 1) (opEnv args cells) hfit
  have hone : 1 + (b.fuel - 1) = b.fuel := by unfold synthMaxTicks at hfuel; omega
  have hpad : ((padProg b p).run sg (opEnv args cells)) =
      ((p.run sg (opEnv args cells)).1, (p.run sg (opEnv args cells)).2.1, b.fuel - 1) := hrun
  rw [progBody_exec sg (padProg b p) (padProg_ok sg b p hok) args cells tmp clock hargs hcells htmp
    (by rw [hpad]; show 1 + (b.fuel - 1) ≤ clock.toNat; omega)]
  unfold progOut
  rw [hpad, hone]

/-- **Every path takes exactly the bucket's fuel.** If `padToBucket` emits `prog`, then `prog` is
the body of `main` in a program whose verified translation is `progBody`, and any two runs of
that body from the same clock, on any arguments and any cells, accepted or rejected and through
whichever branches, end with the clock at `clock - b.fuel`. -/
theorem padToBucket_exact_fuel_all_paths (sg : ProgSig) (b : EnvelopeBucket) (p : BushelProg)
    (prog : Pan.Prog) (h : padToBucket sg b p = some prog) :
    progCode sg (padProg b p) = [(mainName, ⟨paramsFrom 0 sg.nargs, prog⟩)] ∧
    panEntryParams (progCode sg (padProg b p)) mainName (padProg b p).maxLoop =
      some (List.range sg.nargs, progBody sg (padProg b p)) ∧
    ∀ (args₁ cells₁ tmp₁ args₂ cells₂ tmp₂ : List Word) (clock : Word),
      args₁.length = sg.nargs → cells₁.length = sg.ncells →
      tmp₁.length = progTmp sg (padProg b p) →
      args₂.length = sg.nargs → cells₂.length = sg.ncells →
      tmp₂.length = progTmp sg (padProg b p) →
      b.fuel ≤ clock.toNat →
      (execEntry (progLayout sg (padProg b p)) (progBody sg (padProg b p))
          (progIn args₁ cells₁ tmp₁ clock)).m.clock = clock - BitVec.ofNat 64 b.fuel ∧
      (execEntry (progLayout sg (padProg b p)) (progBody sg (padProg b p))
          (progIn args₂ cells₂ tmp₂ clock)).m.clock = clock - BitVec.ofNat 64 b.fuel ∧
      (clock - BitVec.ofNat 64 b.fuel).toNat = clock.toNat - b.fuel := by
  obtain ⟨hok, hfuel, rfl⟩ := padToBucket_some h
  refine ⟨rfl, progCode_entry sg _ (padProg_ok sg b p hok), ?_⟩
  intro args₁ cells₁ tmp₁ args₂ cells₂ tmp₂ clock ha₁ hc₁ ht₁ ha₂ hc₂ ht₂ hcl
  rw [padded_exec sg b p hok hfuel args₁ cells₁ tmp₁ clock ha₁ hc₁ ht₁ hcl,
    padded_exec sg b p hok hfuel args₂ cells₂ tmp₂ clock ha₂ hc₂ ht₂ hcl]
  exact ⟨rfl, rfl, clock_sub_fuel b clock hcl⟩

/-- `synthMaxTicks` is an upper bound: the program as written never takes more. -/
theorem synthMaxTicks_bounds (sg : ProgSig) (p : BushelProg) (env : List Word) :
    1 + (p.run sg env).2.2 ≤ synthMaxTicks p := by
  have := BushelProg.run_ticks_le sg p env
  unfold synthMaxTicks
  omega

/-! ## The certificate of a padded operation -/

/-- The word-level source of a bushel operation given as a `BushelProg`: the padded program, its
layout, and the codecs of the bushel. -/
def progSrc (B : BushelSpec) (sg : ProgSig) (bucket : EnvelopeBucket) (p : BushelProg)
    (encMem : B.State → List Word) (encOut : B.State × DeltaVec → List Word)
    (encArgs : AuthCtx → B.Params → B.Op → List Word) : OpSource B where
  code := progCode sg (padProg bucket p)
  start := mainName
  bound := (padProg bucket p).maxLoop
  L := progLayout sg (padProg bucket p)
  bucket := bucket
  nargs := sg.nargs
  ntmp := progTmp sg (padProg bucket p)
  encMem := encMem
  encOut := encOut
  encArgs := encArgs

/-- **The certificate of a compiled `BushelProg`.** For a program that passes the compiler's
checks and fits its bucket, the padded program has an `OpCert` as soon as `BushelProg.run`
computes the bushel's `step` on encodings: no execution of the compiled body is needed. -/
theorem progOpCert (B : BushelSpec) (sg : ProgSig) (bucket : EnvelopeBucket) (p : BushelProg)
    (encMem : B.State → List Word) (encOut : B.State × DeltaVec → List Word)
    (encArgs : AuthCtx → B.Params → B.Op → List Word)
    (hok : p.ok sg = true) (hfuel : synthMaxTicks p ≤ bucket.fuel)
    (hcost : regionCost (entryRegion (progLayout sg (padProg bucket p))
      (progBody sg (padProg bucket p))) ≤ 2 ^ 24)
    (hmem : ∀ s, (encMem s).length = sg.ncells) (hout : ∀ r, (encOut r).length = sg.ncells)
    (hargs : ∀ c q o, (encArgs c q o).length = sg.nargs)
    (hstep : ∀ c q s o,
      (p.run sg (opEnv (encArgs c q o) (encMem s))).1 = (B.step? c q s o).map encOut) :
    OpCert (progSrc B sg bucket p encMem encOut encArgs) (progBody sg (padProg bucket p)) where
  entry := progCode_entry sg _ (padProg_ok sg bucket p hok)
  bound := (BushelProg.ok_parts (padProg_ok sg bucket p hok)).2.2.1
  wf := progBody_wf sg _ (padProg_ok sg bucket p hok)
  cost := hcost
  nvars := by simp only [progSrc, progLayout, progTmp]; omega
  memLen := hmem
  outLen := hout
  argsLen := hargs
  refines := by
    intro c q s o tmp clock htmp hcl
    have h := padded_exec sg bucket p hok hfuel (encArgs c q o) (encMem s) tmp clock (hargs c q o)
      (hmem s) htmp hcl
    refine Eq.trans h ?_
    rw [hstep]
    unfold OpSource.outSt OpSource.image
    cases B.step? c q s o <;> rfl

#assert_std_axioms padToBucket_exact_fuel_all_paths
#assert_std_axioms progOpCert

end PanZk.Bushel
