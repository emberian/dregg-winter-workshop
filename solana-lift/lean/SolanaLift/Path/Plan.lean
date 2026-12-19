import SolanaLift.Path.Bridge
import Trjitt.Decompile.SymPlan
import Std.Data.HashSet.Lemmas

/-!
# A run cut into segment instances, to `Svm.bpfExecute`

trjitt's `Sym.plan_sound` says a chain of segment instances (`Sym.Inst`: a symbolic run of one
segment from its own entry state under its own environment), each run with its conditions holding
and each linked to the next (`Sym.Linked`: the next instance's entry holds the values this one
stopped with, which the receiver checks by the instances' link words), is a halting run of
trjitt's machine from any state related to the first instance's entry. This file starts that
chain where the runtime starts a program:

* `run_plan_rel`: a plan whose first instance enters at `runSt` on the space's environment runs
  from the runtime's entry machine `spaceVm` (`run_entry_rel`) to a halt, related to the last
  instance's final state under the last instance's environment.
* `plan_exit_used`: the last instance's units are within the budget.
* `bpfExecute_of_liftPlan`: for the executor's context of lifted paths (`liftCtx`) and the
  handler they run under (`liftHandler`), `Svm.bpfExecute` of the instruction returns what the
  last instance's final state says: its register 0, its region bytes under its environment
  (`finalBytes`), and the units the plan charged. It is `bpfExecute_of_liftPath` with the single
  run replaced by the plan.
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf Trjitt.MainnetBench SolanaLift.Refine Trjitt.Decompile.Sym

set_option autoImplicit false

/-- The last instance of a plan `I :: rest`. -/
abbrev planLast (I : Inst) (rest : List Inst) : Inst := (I :: rest).getLast (List.cons_ne_nil _ _)

/-! ## Instances as the receiver builds them

A run's plan and the segment census (`SegCensus`) build every instance with `Inst.ofRun` and
every entry after the first with `nextSt` / `nextEnv`, so each is an `Inst` of which `Inst.Ok`
holds (`Inst.ofRun_ok`) and each entry holds what the instance before it stopped with
(`same_next`). -/

/-- `E.eval` with the variables read from an array: what compiled code evaluates (`eval_csimp`),
since `Env.vars` is a list and a plan's variables start after thousands of sysvar words. -/
def evalArr (a : Array UInt64) (ρ : Env) : E → UInt64
  | .k v => v
  | .var i => a.getD i 0
  | .byte j => (ρ.input.get! j).toUInt64
  | .bsel i v => (evalArr a ρ v >>> (8 * i).toUInt64) &&& 255
  | .cat w b0 b1 b2 b3 b4 b5 b6 b7 =>
    Decompile.readInput (window (evalArr a ρ b0).toUInt8 (evalArr a ρ b1).toUInt8 (evalArr a ρ b2).toUInt8
      (evalArr a ρ b3).toUInt8 (evalArr a ρ b4).toUInt8 (evalArr a ρ b5).toUInt8
      (evalArr a ρ b6).toUInt8 (evalArr a ρ b7).toUInt8) w 0
  | .alu w32 imm op x y => (evalAlu ρ.ver w32 imm op (evalArr a ρ x) (evalArr a ρ y)).getD 0
  | .endian kind x => evalEndian kind (evalArr a ρ x)
  | .rd w o => Decompile.readInput ρ.input w o

theorem evalArr_eq (ρ : Env) : ∀ e : E, evalArr ρ.vars.toArray ρ e = e.eval ρ
  | .k _ => rfl
  | .var i => by simp [evalArr, E.eval, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]
  | .byte _ => rfl
  | .bsel i v => by simp only [evalArr, E.eval, evalArr_eq ρ v]
  | .cat w b0 b1 b2 b3 b4 b5 b6 b7 => by
    simp only [evalArr, E.eval, evalArr_eq ρ b0, evalArr_eq ρ b1, evalArr_eq ρ b2, evalArr_eq ρ b3,
      evalArr_eq ρ b4, evalArr_eq ρ b5, evalArr_eq ρ b6, evalArr_eq ρ b7]
  | .alu w32 imm op x y => by simp only [evalArr, E.eval, evalArr_eq ρ x, evalArr_eq ρ y]
  | .endian kind x => by simp only [evalArr, E.eval, evalArr_eq ρ x]
  | .rd _ _ => by simp only [evalArr, E.eval]

def evalFast (ρ : Env) (e : E) : UInt64 := evalArr ρ.vars.toArray ρ e

@[csimp] theorem eval_csimp : @E.eval = @evalFast := by
  funext ρ e; exact (evalArr_eq ρ e).symm

/-! ### Compaction with a set of covered bytes

`compactLog` asks of each entry whether every byte has a newer store by scanning the newer
entries, quadratic in the log; a plan's census compacts every instance's logs. `compactSet`
keeps the covered bytes in a hash set instead, and `compactSet_eq` shows it keeps the same
entries. -/

/-- `s` with the bytes `o, ..., o + n - 1`. -/
def insertRange {α : Type} [BEq α] [Hashable α] (s : Std.HashSet α) (f : Nat → α) (o n : Nat) :
    Std.HashSet α :=
  (List.range n).foldl (fun s i => s.insert (f (o + i))) s

theorem insertRange_contains {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (f : Nat → α) (o : Nat) (a : α) : ∀ (n : Nat) (s : Std.HashSet α),
    (insertRange s f o n).contains a = ((List.range n).any (fun i => f (o + i) == a) || s.contains a)
  | 0, s => by simp [insertRange]
  | n + 1, s => by
    have ih := insertRange_contains f o a n s
    simp only [insertRange, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Std.HashSet.contains_insert, List.any_append, List.any_cons, List.any_nil] at ih ⊢
    rw [ih]
    cases f (o + n) == a <;> simp

def compactSetGo (s : Std.HashSet Nat) : Log → Log
  | [] => []
  | (o, w, v) :: l =>
    if (List.range w.bytes.toNat).all (fun i => s.contains (o + i)) then compactSetGo s l
    else (o, w, v) :: compactSetGo (insertRange s id o w.bytes.toNat) l

theorem byteAt_cons_isSome (o j : Nat) (w : MemWidth) (v : E) (l : Log) :
    (Log.byteAt ((o, w, v) :: l) j).isSome = (decide (o ≤ j ∧ j < o + w.bytes.toNat) || (Log.byteAt l j).isSome) := by
  by_cases h : o ≤ j ∧ j < o + w.bytes.toNat <;> simp [Log.byteAt, h]

theorem any_range_eq (o j n : Nat) {α : Type} [BEq α] [LawfulBEq α] (f : Nat → α) (hf : ∀ a b, f a = f b → a = b) :
    ((List.range n).any fun i => f (o + i) == f j) = decide (o ≤ j ∧ j < o + n) := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, he⟩; have := hf _ _ he; omega
  · intro ⟨h1, h2⟩; exact ⟨j - o, by omega, by rw [show o + (j - o) = j by omega]⟩

theorem compactSetGo_eq : ∀ (l newer : Log) (s : Std.HashSet Nat),
    (∀ j, s.contains j = (Log.byteAt newer j).isSome) → compactSetGo s l = compactGo newer l
  | [], _, _, _ => rfl
  | (o, w, v) :: l, newer, s, hs => by
    have hcov : ((List.range w.bytes.toNat).all fun i => s.contains (o + i)) = covered newer o w := by
      simp only [covered, hs]
    unfold compactSetGo compactGo
    rw [hcov]
    split
    · exact compactSetGo_eq l newer s hs
    · congr 1
      refine compactSetGo_eq l _ _ fun j => ?_
      rw [insertRange_contains, byteAt_cons_isSome, hs j]
      congr 1
      exact any_range_eq o j _ id (fun _ _ h => h)

def compactSet (l : Log) : Log := compactSetGo {} l

theorem compactSet_eq (l : Log) : compactSet l = compactLog l :=
  compactSetGo_eq l [] {} fun j => by simp [Log.byteAt]

def compactExtSetGo (s : Std.HashSet (Nat × Nat)) :
    List (Nat × Nat × MemWidth × E) → List (Nat × Nat × MemWidth × E)
  | [] => []
  | (r, o, w, v) :: l =>
    if (List.range w.bytes.toNat).all (fun i => s.contains (r, o + i)) then compactExtSetGo s l
    else (r, o, w, v) :: compactExtSetGo (insertRange s (fun j => (r, j)) o w.bytes.toNat) l

theorem extByteAt_cons_isSome (r o i j : Nat) (w : MemWidth) (v : E) (l : List (Nat × Nat × MemWidth × E)) :
    (extByteAt ((r, o, w, v) :: l) i j).isSome =
      (decide (r = i ∧ o ≤ j ∧ j < o + w.bytes.toNat) || (extByteAt l i j).isSome) := by
  by_cases h : r = i ∧ o ≤ j ∧ j < o + w.bytes.toNat <;> simp [extByteAt, h]

theorem compactExtSetGo_eq : ∀ (l newer : List (Nat × Nat × MemWidth × E)) (s : Std.HashSet (Nat × Nat)),
    (∀ i j, s.contains (i, j) = (extByteAt newer i j).isSome) → compactExtSetGo s l = compactExtGo newer l
  | [], _, _, _ => rfl
  | (r, o, w, v) :: l, newer, s, hs => by
    have hcov : ((List.range w.bytes.toNat).all fun i => s.contains (r, o + i)) = coveredExt newer r o w := by
      simp only [coveredExt, hs]
    unfold compactExtSetGo compactExtGo
    rw [hcov]
    split
    · exact compactExtSetGo_eq l newer s hs
    · congr 1
      refine compactExtSetGo_eq l _ _ fun i j => ?_
      rw [insertRange_contains, extByteAt_cons_isSome, hs i j]
      congr 1
      by_cases hr : r = i
      · subst hr
        rw [any_range_eq o j _ (fun j => (r, j)) (fun _ _ h => (Prod.mk.inj h).2)]
        simp
      · rw [Bool.eq_iff_iff]
        simp only [List.any_eq_true, List.mem_range, beq_iff_eq, Prod.mk.injEq, decide_eq_true_eq]
        constructor
        · rintro ⟨k, _, h1, _⟩; exact absurd h1 hr
        · rintro ⟨h1, _⟩; exact absurd h1 hr

def compactExtSet (l : List (Nat × Nat × MemWidth × E)) : List (Nat × Nat × MemWidth × E) :=
  compactExtSetGo {} l

theorem compactExtSet_eq (l : List (Nat × Nat × MemWidth × E)) : compactExtSet l = compactExt l :=
  compactExtSetGo_eq l [] {} fun i j => by simp [extByteAt]

/-- `St.compact` with the covered bytes in hash sets. -/
def compactSt (σ : St) : St :=
  { σ with stack := compactSet σ.stack, heap := compactSet σ.heap, input := compactSet σ.input,
           ext := compactExtSet σ.ext }

theorem compactSt_eq (σ : St) : compactSt σ = σ.compact := by
  simp only [compactSt, St.compact, compactSet_eq, compactExtSet_eq]

def absStCSet (b : Nat) (σ : St) : St := absSt b (compactSt σ)

@[csimp] theorem absStC_csimp : @absStC = @absStCSet := by
  funext b σ; simp only [absStC, absStCSet, compactSt_eq]

/-- `linkValsC` reading the variables from one array. -/
def linkValsCFast (ρ : Env) (σ : St) : List UInt64 :=
  let a := ρ.vars.toArray
  let σ := compactSt σ
  (List.range 11).map (fun i => evalArr a ρ (σ.regs[i]!)) ++
  σ.frames.toList.flatMap (fun f => [evalArr a ρ f.r6, evalArr a ρ f.r7, evalArr a ρ f.r8,
    evalArr a ρ f.r9, evalArr a ρ f.r10]) ++
  σ.stack.map (fun x => evalArr a ρ x.2.2) ++ σ.heap.map (fun x => evalArr a ρ x.2.2) ++
  σ.input.map (fun x => evalArr a ρ x.2.2) ++ σ.ext.map (fun x => evalArr a ρ x.2.2.2)

@[csimp] theorem linkValsC_csimp : @linkValsC = @linkValsCFast := by
  funext ρ σ
  simp only [linkValsC, linkValsCFast, linkVals, logVals, extVals, evalArr_eq, compactSt_eq]

instance Cond.holdsDec (ρ : Env) : (c : Cond) → Decidable (c.holds ρ)
  | .jcc w32 jc a b t => inferInstanceAs (Decidable (evalJcc w32 jc (a.eval ρ) (b.eval ρ) = t))
  | .call c => inferInstanceAs (Decidable (ρ.crypto.sha256 (c.msgBytes ρ) = c.digest ρ ∧
      c.curve.eval ρ = (if ρ.crypto.onCurve (c.digest ρ) then 1 else 0)))

/-- A condition, decided under `ρ`. -/
def condHolds (ρ : Env) (c : Cond) : Bool := decide (c.holds ρ)

theorem condHolds_holds {ρ : Env} {c : Cond} (h : condHolds ρ c = true) : c.holds ρ :=
  of_decide_eq_true h

/-- The instance of a segment's run from `σ` with the branch directions `hints`: `segRun`'s
outcome and conditions, under `ρ0` with the words of the run's call records (`withCalls`), when
every condition holds there. -/
def Inst.ofRun (cx : Ctx) (budget : Nat) (σ : St) (ρ0 : Env) (stop : Nat → Bool) (n : Nat)
    (hints : List Bool) : Except String Inst :=
  match segRun cx stop budget n σ hints with
  | .error e => .error e
  | .ok (out, _, conds) =>
    if conds.all (condHolds (withCalls cx.crypto ρ0 conds)) then
      .ok { σ, ρ := withCalls cx.crypto ρ0 conds, stop, n, hints, out, conds }
    else .error "a condition of the segment does not hold"

/-- **An instance `Inst.ofRun` gives ran, with its conditions holding.** -/
theorem Inst.ofRun_ok {cx : Ctx} {budget : Nat} {σ : St} {ρ0 : Env} {stop : Nat → Bool} {n : Nat}
    {hints : List Bool} {I : Inst} (h : Inst.ofRun cx budget σ ρ0 stop n hints = .ok I) :
    I.Ok cx budget := by
  unfold Inst.ofRun at h
  cases hr : segRun cx stop budget n σ hints with
  | error e => rw [hr] at h; cases h
  | ok r =>
    obtain ⟨out, h', conds⟩ := r
    rw [hr] at h
    dsimp only at h
    split at h
    · rename_i hc
      cases h
      exact ⟨⟨h', hr⟩, fun x hx => condHolds_holds (List.all_eq_true.1 hc x hx)⟩
    · cases h

/-- The entry of the instance after one that stopped in `t`: `absStC` of `t`, its link words
numbered after the `b` sysvar words, taking the address values `gs`. It does not depend on any
value: the receiver computes it from the template. -/
def nextSt (b : Nat) (t : St) (gs : List UInt64) : St :=
  { absStC b t with guesses := gs }

/-- The environment of that entry: the sysvar words `pre`, then the link words, each the value
`t` holds under `ρ` (`linkValsC`). -/
def nextEnv (pre : List UInt64) (ρ : Env) (t : St) : Env :=
  { ρ with vars := pre ++ linkValsC ρ t }

theorem _root_.Trjitt.Decompile.Sym.Same.withGuesses {cx : Ctx} {ρ ρ' : Env} {σ σ' : St} (h : Same cx ρ ρ' σ σ')
    (gs : List UInt64) : Same cx ρ ρ' σ { σ' with guesses := gs } :=
  ⟨h.pc, h.nsym, h.regs, h.nframes, h.frames, h.used, fun r hr j => by
    have := h.cells r hr j
    cases r <;> exact this⟩

/-- **The link between consecutive instances**: the entry `nextSt` under `nextEnv` holds what
`t` holds under `ρ`, so `Linked` holds of an instance that stopped in `t` and the next. -/
theorem same_next (cx : Ctx) (ρ : Env) (t : St) (pre gs : List UInt64) (hsz : t.regs.size = 11) :
    Same cx ρ (nextEnv pre ρ t) t (nextSt pre.length t gs) :=
  (absStC_same cx ρ t pre hsz).withGuesses gs

/-- `same_next` with the next instance's call-record words `x` after its link words. -/
theorem same_next_ext (cx : Ctx) (ρ : Env) (t : St) (pre x gs : List UInt64) (hsz : t.regs.size = 11) :
    Same cx ρ { ρ with vars := pre ++ linkValsC ρ t ++ x } t (nextSt pre.length t gs) :=
  (absStC_same_ext cx ρ t pre x hsz).withGuesses gs

/-- A segment instance that reaches the outermost exit charged at most its budget. -/
theorem segRun_exit_used {cx : Ctx} {stop : Nat → Bool} {budget n : Nat} {σ : St}
    {hints h' : List Bool} {t : St} {cs : List Cond}
    (h : segRun cx stop budget n σ hints = .ok (.exit t, h', cs)) : t.used ≤ budget := by
  unfold segRun at h
  split at h
  · cases h
  · rename_i t0 _ _ _
    split at h
    · cases h; assumption
    · cases h
  · split at h
    · exact run_exit_used _ _ _ _ _ _ _ _ _ _ _ h
    · cases h

/-- **The last instance's units are within the budget**: it ends at the outermost exit
    (`Linked`) by a run within the budget (`Inst.Ok`). -/
theorem plan_exit_used {cx : Ctx} {budget : Nat} :
    ∀ (rest : List Inst) (I : Inst), Linked cx (I :: rest) → (∀ J ∈ I :: rest, J.Ok cx budget) →
      (planLast I rest).out.st.used ≤ budget
  | [], I, hl, hj => by
    obtain ⟨t, ht⟩ := hl
    obtain ⟨⟨h', hr⟩, _⟩ := hj I (List.mem_singleton_self _)
    rw [ht] at hr
    show I.out.st.used ≤ budget
    rw [ht]
    exact segRun_exit_used hr
  | J :: rest, I, hl, hj => by
    have := plan_exit_used rest J hl.2 (fun K hK => hj K (List.mem_cons_of_mem _ hK))
    simpa [planLast, List.getLast_cons] using this

/-- **A plan from the runtime's entry is a run.** The first instance enters at `runSt` on the
    environment of the space (`hI`, `hρ`); the instances ran with their conditions holding, are
    linked, and the last reaches the outermost exit (`hl`, `hj`). Then on every space of the
    shape (`hok`) holding the known bytes (`hknown`), with units covering the budget (`hbud`),
    trjitt's machine halts successfully from `spaceVm`, related to the last instance's final
    state under the last instance's environment.

    Who discharges the hypotheses: `slots`, the program certificate; `hsys`, the handler (for
    `liftHandler`, `sysOk_lift`); `hl`, `hj`'s runs, computations (the receiver expands the
    plan); `hj`'s conditions and the link words `hl` equates, the instances' circuits and the
    plan's wiring; `hj`'s sysvar relation, the receiver's (each instance's sysvar words are the
    bank's, `svRel_slot`); `hok`, `hknown`, `hbud`, as for `run_path_rel`. -/
theorem run_plan_rel {image : LoadedElf} {prog : VerifiedProgram} {sys : SyscallHandler}
    (slots : prog.insns.size = prog.numSlots) {sv : Trjitt.SvmSyscalls.SysvarTable}
    {ks : List UInt32} (hsys : SysOkOn ks prog.cfg sv 1 svmCrypto sys) {sh : RunShape}
    {known : List (Nat × UInt8)} {svs : List SvShape} {gs : List UInt64} {budget : Nat}
    {I : Inst} {rest : List Inst} (hI : I.σ = runSt prog sh gs)
    {space : ByteArray} {vars : List UInt64} (hρ : I.ρ = spaceEnv prog space vars)
    (hl : Linked (runCtx image prog sh known svs ks) (I :: rest))
    (hj : ∀ J ∈ I :: rest, J.Ok (runCtx image prog sh known svs ks) budget ∧
      J.ρ.ver = prog.version ∧ SvRel (runCtx image prog sh known svs ks) J.ρ sv ∧ J.ρ.crypto = svmCrypto)
    (cu : Int64) (hok : sh.ok space.size = true)
    (hknown : ∀ j v, lookup known j = some v → space.get! j = v) (hbud : (budget : Int) ≤ cu.toInt) :
    ∃ out k, (∀ F, runFuel prog sys (k + F) (spaceVm image prog sh space cu) = .halt .ok out) ∧
      Rel (runCtx image prog sh known svs ks) (planLast I rest).ρ cu.toInt (planLast I rest).out.st
        out := by
  have hR : Rel (runCtx image prog sh known svs ks) I.ρ cu.toInt I.σ (spaceVm image prog sh space cu) := by
    rw [hI, hρ]
    exact run_entry_rel image prog gs cu hok (ok_nonempty hok) hknown
  obtain ⟨out, rel, k, hk⟩ := plan_sound (runCtx_agrees image prog sh known slots svs ks) hsys hbud
    rest I _ hl hj hR
  exact ⟨out, k, hk, rel⟩

/-- `run_plan_rel` for `liftCtx` under `liftHandler` of a bank's feature set `f` and sysvar
    cache `sv`. -/
theorem lift_plan_rel {image : LoadedElf} {prog : VerifiedProgram}
    (slots : prog.insns.size = prog.numSlots) (f : Svm.FeatureSet) (sv : Svm.SysvarCache)
    {sh : RunShape} {known : List (Nat × UInt8)} {gs : List UInt64} {budget : Nat}
    {I : Inst} {rest : List Inst} (hI : I.σ = runSt prog sh gs)
    {space : ByteArray} {vars : List UInt64} (hρ : I.ρ = spaceEnv prog space vars)
    (hl : Linked (liftCtx image prog sh known) (I :: rest))
    (hj : ∀ J ∈ I :: rest, J.Ok (liftCtx image prog sh known) budget ∧ J.ρ.ver = prog.version ∧
      SvRel (liftCtx image prog sh known) J.ρ (tableOf sv) ∧ J.ρ.crypto = svmCrypto)
    (cu : Int64) (hok : sh.ok space.size = true)
    (hknown : ∀ j v, lookup known j = some v → space.get! j = v) (hbud : (budget : Int) ≤ cu.toInt) :
    ∃ out k, (∀ F, runFuel prog (liftHandler (svmCfg prog f sv)) (k + F)
        (spaceVm image prog sh space cu) = .halt .ok out) ∧
      Rel (liftCtx image prog sh known) (planLast I rest).ρ cu.toInt (planLast I rest).out.st out :=
  run_plan_rel slots (sysOk_lift (svmCfg prog f sv) rfl) hI hρ hl hj cu hok hknown hbud

set_option maxHeartbeats 1000000 in
/-- **A plan of segment instances is `Svm.bpfExecute` of the instruction.** For a certified
    program and a plan of the executor's runs under `liftCtx` (`hI`, `hρ`, `hl`, `hj` as in
    `run_plan_rel`) on the runtime's serialized regions of the instruction: `Svm.bpfExecute`
    returns what the last instance's final state gives, its register 0 and its region bytes
    evaluated under the last instance's environment, with the heap cost and the plan's units
    charged.

    Who discharges the hypotheses: `rc`, `certifyRuntime`; `slots`, the program certificate;
    `hl`, `hj`, as in `run_plan_rel`; `ok`, `lay`, `hsh`, `hspace`, `hok`, `hregs`, `hstack`,
    `hheap`, computations on the instruction and its serialized regions; `hknown`, the shape's
    known bytes against the space; `hco`, `Svm.SlotBank.sysvars_coherent`; `hgs`, the bank's
    feature set; `htop`, the transaction's executor (a top-level instruction runs at stack height
    1); `hcu`, `heapMax`, `hbud`, the invocation. -/
theorem bpfExecute_of_liftPlan (invoke : Svm.Invoker) (env : Svm.ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) (slots : rc.prog.insns.size = rc.prog.numSlots)
    {sh : RunShape} {known : List (Nat × UInt8)} {gs : List UInt64} {budget : Nat}
    {I : Inst} {rest : List Inst} (hI : I.σ = runSt rc.prog sh gs)
    {space : ByteArray} {vars : List UInt64} (hρ : I.ρ = spaceEnv rc.prog space vars)
    (hl : Linked (liftCtx rc.image rc.prog sh known) (I :: rest))
    (hj : ∀ J ∈ I :: rest, J.Ok (liftCtx rc.image rc.prog sh known) budget ∧
      J.ρ.ver = rc.prog.version ∧ SvRel (liftCtx rc.image rc.prog sh known) J.ρ (tableOf env.sysvars) ∧
      J.ρ.crypto = svmCrypto)
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {sr : Svm.Serialized}
    (ok : Svm.serializeParameters (Svm.SerializeCfg.ofFeatures env.features) t instr false = .ok sr)
    (lay : Laid (sr.inputRegions t instr))
    (hsh : sh.regions = (sr.inputRegions t instr).map regionShape)
    (hspace : SpaceHolds space (sr.inputRegions t instr)) (hok : sh.ok space.size = true)
    (hregs : sh.regs = entryRegs (UInt64.ofNat
      (if env.features.active .provide_instruction_data_offset_in_vm_r2 then sr.instrDataAddr else 0)))
    (hstack : sh.stack ≤ Svm.stackMax) (hheap : sh.heap ≤ env.heapSize)
    (hknown : ∀ j v, Decompile.Sym.lookup known j = some v → space.get! j = v)
    (hco : env.sysvars.Coherent) (hgs : env.features.active .get_sysvar_syscall_enabled = true)
    (htop : t.stackHeight = 1)
    (cu : Nat) (hcu : cu < 2 ^ 63) (heapMax : env.heapSize ≤ Svm.heapMax)
    (hbud : Svm.heapCost env.heapSize + budget ≤ cu) :
    Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
      spaceReturn (.ofFeatures env.features) sr t instr (sr.inputRegions t instr)
        (fun i => finalBytes (liftCtx rc.image rc.prog sh known) (planLast I rest).out.st
          (planLast I rest).ρ (sh.regions[i]!).size i)
        (((planLast I rest).out.st.regs[0]!).eval (planLast I rest).ρ)
        (cu - Svm.heapCost env.heapSize - (planLast I rest).out.st.used) := by
  have hused := plan_exit_used rest I hl (fun J hJ => (hj J hJ).1)
  have hc0 : (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)).toInt =
      ((cu - Svm.heapCost env.heapSize : Nat) : Int) := by
    rw [Int64.toInt_ofInt, Int.bmod_eq_of_le (by simp [Int64.size]) (by simp [Int64.size]; omega)]
  obtain ⟨out, k, hk, rel⟩ := lift_plan_rel slots env.features env.sysvars hI hρ hl hj
    (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)) hok hknown (by rw [hc0]; omega)
  have hsz : sh.regions.size = (sr.inputRegions t instr).size := by rw [hsh, Array.size_map]
  refine bpfExecute_of_space invoke env rc (keyRel_lift rc.progRel.cfgRel rfl rfl env.features hgs invoke)
    (fun c hf hs hd ht => handlerCtx_svm rc.prog hco hf hs hd (by rw [ht]; exact htop)) ok lay hsh hspace hregs hstack
    hheap cu (planLast I rest).out.st.used hcu heapMax (by omega) _ _
    ⟨out, k + 0, hk 0, rel.regs 0 (by omega), cu_sub (by omega) (by omega) (by rw [rel.cu, hc0]), ?_,
      fun i hi => ?_⟩
  · rw [rel.next, ← hsz]
    have := ok_nonempty hok
    simp [liftCtx, runCtx, RunShape.rest]; omega
  · obtain ⟨hd, hw⟩ := inputAt_final rel hok (hsz ▸ hi)
    refine ⟨by rw [hd, getElem!_pos _ _ (hsz ▸ hi)], ?_⟩
    rw [hw]
    simp only [hsh, Array.getElem_map, regionShape]


/-! ## A plan from its template

The receiver of a plan holds, per instance, where its segment stops, its fuel, its branch
directions and its address values (`Desc`). From these alone `chain` computes every instance's
entry, outcome and conditions: `runSt` for the first, `nextSt` of where the one before stopped
for each later one, `segRun` for each (none of this depends on the input or the sysvar words).
`planOf` puts each in its environment: the space and the sysvar words for the first, `nextEnv`
for each later one. `bpfExecute_of_chain`: when the chain computes and every instance's
conditions hold in its environment, `Svm.bpfExecute` of the instruction returns what the last
instance gives. -/

/-- What the receiver holds of one instance: the pcs where its segment stops, its fuel, its
branch directions and its address values. -/
structure Desc where
  stops : List Nat
  n : Nat
  hints : List Bool
  gs : List UInt64
  deriving Repr, Inhabited

/-- One instance of a chain: its entry, outcome and conditions, and its description. -/
structure Seg where
  σ : St
  out : Out
  conds : List Cond
  d : Desc

def Desc.stop (d : Desc) (pc : Nat) : Bool := d.stops.contains pc

/-- The chain of instances from the entry `σ` (its address values taken from each description):
each `segRun`, every one but the last stopping with
eleven registers and the next entering at `nextSt` of where it stopped (`b` sysvar words), the
last reaching the exit. -/
def chain (cx : Ctx) (budget b : Nat) (σ : St) : List Desc → Except String (List Seg)
  | [] => .error "a plan has at least one instance"
  | d :: ds =>
    match segRun cx d.stop budget d.n { σ with guesses := d.gs } d.hints with
    | .error e => .error e
    | .ok (out, _, conds) =>
      match out, ds with
      | .exit _, [] => .ok [⟨{ σ with guesses := d.gs }, out, conds, d⟩]
      | .next t, d' :: ds' =>
        if t.regs.size = 11 then
          match chain cx budget b (absStC b t) (d' :: ds') with
          | .ok rest => .ok (⟨{ σ with guesses := d.gs }, out, conds, d⟩ :: rest)
          | .error e => .error e
        else .error "an instance stops without eleven registers"
      | _, _ => .error "the plan's last instance, and only it, reaches the exit"

/-- `ρ` with the words `x` after its own: an instance's call records take their result words
there (`St.nvar`). -/
def withWords (ρ : Env) (x : List UInt64) : Env := { ρ with vars := ρ.vars ++ x }

/-- The instances of a chain in their environments: `ρ` for the first, `nextEnv` of the sysvar
words `pre` and where the one before stopped for each later one, each with its call records'
words `xs` after (none for an instance without call records). -/
def planOf (pre : List UInt64) : Env → List Seg → List (List UInt64) → List Inst
  | _, [], _ => []
  | ρ, s :: rest, xs =>
    ⟨s.σ, withWords ρ (xs.headD []), s.d.stop, s.d.n, s.d.hints, s.out, s.conds⟩ ::
      planOf pre (nextEnv pre (withWords ρ (xs.headD [])) s.out.st) rest xs.tail

theorem chain_ne_nil {cx : Ctx} {budget b : Nat} {σ : St} {ds : List Desc} {segs : List Seg}
    (h : chain cx budget b σ ds = .ok segs) : segs ≠ [] := by
  cases ds with
  | nil => cases h
  | cons d ds =>
    unfold chain at h
    split at h
    · cases h
    · split at h
      · cases h; simp
      · split at h
        · split at h
          · cases h; simp
          · cases h
        · cases h
      · cases h

theorem chain_head {cx : Ctx} {budget b : Nat} {σ : St} {s : Seg} {rest : List Seg} :
    ∀ {ds : List Desc}, chain cx budget b σ ds = .ok (s :: rest) → s.σ = { σ with guesses := s.d.gs }
  | [], h => by cases h
  | d :: ds, h => by
    unfold chain at h
    cases hr : segRun cx d.stop budget d.n { σ with guesses := d.gs } d.hints with
    | error e => rw [hr] at h; cases h
    | ok r =>
      obtain ⟨out, _, conds⟩ := r
      rw [hr] at h
      dsimp only at h
      split at h
      · cases h; rfl
      · split at h
        · split at h
          · cases h; rfl
          · cases h
        · cases h
      · cases h

/-- **A chain that computes is a plan of linked instances that ran.** For the chain from `σ`
with the sysvar words `pre` (`b = pre.length`), in the environments `planOf` gives from `ρ`:
consecutive instances are linked, and each ran (`segRun` returns its outcome and conditions). -/
theorem chain_plan {cx : Ctx} {budget : Nat} {pre : List UInt64} :
    ∀ (ds : List Desc) (σ : St) (ρ : Env) (segs : List Seg) (xs : List (List UInt64)),
      chain cx budget pre.length σ ds = .ok segs →
      Linked cx (planOf pre ρ segs xs) ∧
        ∀ J ∈ planOf pre ρ segs xs, ∃ h', segRun cx J.stop budget J.n J.σ J.hints = .ok (J.out, h', J.conds)
  | [], _, _, _, _, h => by cases h
  | d :: ds, σ, ρ, segs, xs, h => by
    unfold chain at h
    cases hr : segRun cx d.stop budget d.n { σ with guesses := d.gs } d.hints with
    | error e => rw [hr] at h; cases h
    | ok r =>
      obtain ⟨out, h', conds⟩ := r
      rw [hr] at h
      dsimp only at h
      split at h
      · cases h
        refine ⟨⟨_, rfl⟩, fun J hJ => ?_⟩
        simp only [planOf, List.mem_cons, List.not_mem_nil, or_false] at hJ
        subst hJ
        exact ⟨h', hr⟩
      · rename_i t d' ds'
        split at h
        · rename_i hsz
          split at h
          · rename_i rest hrest
            cases h
            obtain ⟨hl, hj⟩ := chain_plan (d' :: ds') (absStC pre.length t)
              (nextEnv pre (withWords ρ (xs.headD [])) t) rest xs.tail hrest
            have hne := chain_ne_nil hrest
            obtain ⟨s1, rest', rfl⟩ : ∃ s1 rest', rest = s1 :: rest' := by
              cases rest with
              | nil => exact absurd rfl hne
              | cons s1 rest' => exact ⟨s1, rest', rfl⟩
            have hσ1 : s1.σ = nextSt pre.length t s1.d.gs := chain_head hrest
            refine ⟨⟨⟨t, rfl, ?_⟩, hl⟩, fun J hJ => ?_⟩
            · show Same cx (withWords ρ (xs.headD []))
                (withWords (nextEnv pre (withWords ρ (xs.headD [])) t) (xs.tail.headD [])) t s1.σ
              rw [hσ1]
              exact same_next_ext cx _ t pre (xs.tail.headD []) s1.d.gs hsz
            · rw [planOf, List.mem_cons] at hJ
              rcases hJ with rfl | hJ
              · exact ⟨h', hr⟩
              · exact hj J hJ
          · cases h
        · cases h
      · cases h

theorem laid_lt (f : SvShape → List UInt64) (hf : ∀ sh, (f sh).length = (sh.size + 7) / 8) :
    ∀ (L : List SvShape) (b : Nat), SvLaid L b → ∀ sh ∈ L, ∀ w, w < (sh.size + 7) / 8 →
      sh.base + w < b + (L.flatMap f).length
  | [], _, _, _, h, _, _ => by cases h
  | sh' :: L, b, ⟨hb, hl⟩, sh, hm, w, hw => by
    rw [List.flatMap_cons, List.length_append, hf]
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · have := laid_lt f hf L (b + (sh'.size + 7) / 8) hl sh hm w hw
      omega

/-- `svRel_slot` for an environment whose words begin with the sysvar words: the link words after
them are not read. -/
theorem svRel_slot_pre {sv : SvmSyscalls.SysvarTable}
    (hsz : ∀ sh ∈ slotSysvars, ∃ d, sv.find sh.id = some d ∧ d.size = sh.size)
    {cx : Ctx} (hcx : cx.sysvars = slotSysvars) {ρ : Env} {rest : List UInt64}
    (hv : ρ.vars = slotWords sv ++ rest) : SvRel cx ρ sv := by
  intro sh hm
  obtain ⟨d, hd, hs, hb⟩ := svRel_slot hsz hcx (ρ := { ρ with vars := slotWords sv }) rfl sh hm
  refine ⟨d, hd, hs, fun j hj => ?_⟩
  rw [hb j hj]
  rw [hcx] at hm
  have hlt := laid_lt (fun sh => svWords sh ((sv.find sh.id).getD ByteArray.empty))
    (fun sh => by simp [svWords]) slotSysvars 0 slotSysvars_laid sh hm (j / 8) (by omega)
  simp only [SvShape.byte, E.eval, hv]
  have hlt' : sh.base + j / 8 < (slotWords sv).length := by simpa [slotWords] using hlt
  rw [List.getD_eq_getElem?_getD (l := slotWords sv ++ rest), List.getElem?_append_left hlt',
    ← List.getD_eq_getElem?_getD]

theorem planOf_env {pre : List UInt64} {P : Env → Prop} (hP : ∀ ρ t, P ρ → P (nextEnv pre ρ t))
    (hW : ∀ ρ x, P ρ → P (withWords ρ x)) :
    ∀ (segs : List Seg) (ρ : Env) (xs : List (List UInt64)), P ρ → ∀ J ∈ planOf pre ρ segs xs, P J.ρ
  | [], _, _, _, _, h => by cases h
  | s :: rest, ρ, xs, h, J, hJ => by
    rw [planOf, List.mem_cons] at hJ
    rcases hJ with rfl | hJ
    · exact hW ρ _ h
    · exact planOf_env hP hW rest _ _ (hP _ s.out.st (hW ρ _ h)) J hJ

set_option maxHeartbeats 1000000 in
/-- **A plan's template and its instances' conditions give `Svm.bpfExecute`.** For a certified
    program and descriptions `ds` whose chain from `runSt` under `liftCtx` computes (`hchain`),
    with the instances in the environments `planOf` gives from the space and the slot's sysvar
    words: when every instance's conditions hold in its environment (`hconds`), `Svm.bpfExecute`
    of the instruction returns what the last instance gives, as `bpfExecute_of_liftPlan`.

    Who discharges the hypotheses: `hchain`, the receiver, by computing the chain from the
    descriptions (once per template: it reads no value); `hconds`, the instances' circuits
    (`pathCircuit_sound` of each instance's spec, its atoms the space's bytes, the sysvar words and
    its link words, which the plan's wiring makes the previous instance's values); `hcache`, the
    receiver, of the bank's sysvar cache; the rest as in `bpfExecute_of_liftPlan`. -/
theorem bpfExecute_of_chain (invoke : Svm.Invoker) (env : Svm.ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) (slots : rc.prog.insns.size = rc.prog.numSlots)
    {sh : RunShape} {known : List (Nat × UInt8)} {budget : Nat} {ds : List Desc} {segs : List Seg}
    (hchain : chain (liftCtx rc.image rc.prog sh known) budget (slotWords (tableOf env.sysvars)).length
      (runSt rc.prog sh []) ds = .ok segs)
    {space : ByteArray} {xs : List (List UInt64)}
    (hconds : ∀ J ∈ planOf (slotWords (tableOf env.sysvars))
      (spaceEnv rc.prog space (slotWords (tableOf env.sysvars))) segs xs, ∀ c ∈ J.conds, c.holds J.ρ)
    (hcache : ∀ sh ∈ slotSysvars, ∃ d, env.sysvars.byId sh.id = some d ∧ d.size = sh.size)
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {sr : Svm.Serialized}
    (ok : Svm.serializeParameters (Svm.SerializeCfg.ofFeatures env.features) t instr false = .ok sr)
    (lay : Laid (sr.inputRegions t instr))
    (hsh : sh.regions = (sr.inputRegions t instr).map regionShape)
    (hspace : SpaceHolds space (sr.inputRegions t instr)) (hok : sh.ok space.size = true)
    (hregs : sh.regs = entryRegs (UInt64.ofNat
      (if env.features.active .provide_instruction_data_offset_in_vm_r2 then sr.instrDataAddr else 0)))
    (hstack : sh.stack ≤ Svm.stackMax) (hheap : sh.heap ≤ env.heapSize)
    (hknown : ∀ j v, Decompile.Sym.lookup known j = some v → space.get! j = v)
    (hco : env.sysvars.Coherent) (hgs : env.features.active .get_sysvar_syscall_enabled = true)
    (htop : t.stackHeight = 1)
    (cu : Nat) (hcu : cu < 2 ^ 63) (heapMax : env.heapSize ≤ Svm.heapMax)
    (hbud : Svm.heapCost env.heapSize + budget ≤ cu) :
    ∃ I rest, planOf (slotWords (tableOf env.sysvars))
        (spaceEnv rc.prog space (slotWords (tableOf env.sysvars))) segs xs = I :: rest ∧
      Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
        spaceReturn (.ofFeatures env.features) sr t instr (sr.inputRegions t instr)
          (fun i => finalBytes (liftCtx rc.image rc.prog sh known) (planLast I rest).out.st
            (planLast I rest).ρ (sh.regions[i]!).size i)
          (((planLast I rest).out.st.regs[0]!).eval (planLast I rest).ρ)
          (cu - Svm.heapCost env.heapSize - (planLast I rest).out.st.used) := by
  let pre := slotWords (tableOf env.sysvars)
  obtain ⟨hl, hj⟩ := chain_plan (pre := pre) ds _ (spaceEnv rc.prog space pre) segs xs hchain
  have hne := chain_ne_nil hchain
  obtain ⟨s1, srest, rfl⟩ : ∃ s1 srest, segs = s1 :: srest := by
    cases segs with
    | nil => exact absurd rfl hne
    | cons s1 srest => exact ⟨s1, srest, rfl⟩
  have hσ1 : s1.σ = runSt rc.prog sh s1.d.gs := chain_head hchain
  have henv := planOf_env (pre := pre)
    (P := fun ρ => ρ.ver = rc.prog.version ∧ ρ.crypto = svmCrypto ∧ ∃ rest, ρ.vars = pre ++ rest)
    (fun ρ t ⟨h1, h2, _⟩ => ⟨h1, h2, _, rfl⟩)
    (fun ρ x ⟨h1, h2, r, hr⟩ => ⟨h1, h2, r ++ x, by simp [withWords, hr]⟩) (s1 :: srest)
    (spaceEnv rc.prog space pre) xs ⟨rfl, rfl, [], by simp [spaceEnv, pre]⟩
  refine ⟨_, _, rfl, bpfExecute_of_liftPlan invoke env rc slots (gs := s1.d.gs) hσ1
    (vars := pre ++ xs.headD []) rfl hl (fun J hJ => ?_) ok lay hsh hspace hok hregs hstack hheap hknown hco hgs htop cu
    hcu heapMax hbud⟩
  obtain ⟨hv, hcr, rest, hvars⟩ := henv J hJ
  exact ⟨⟨hj J hJ, hconds J hJ⟩, hv, svRel_slot_pre (fun sh hm => by
      obtain ⟨d, hd, hs⟩ := hcache sh hm
      exact ⟨d, by rw [find_tableOf]; exact hd, hs⟩) rfl hvars, hcr⟩

end SolanaLift.Path
