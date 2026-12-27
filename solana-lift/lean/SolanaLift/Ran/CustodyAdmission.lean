-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.CleanCareful
import SolanaLift.Ran.Today
import SolanaLift.Ran.TokenReplay

/-!
# Admitting a custody transaction to the SVM history

An input check suffices for stability when CPI questions are distinct and
the run asks for return data at most once. The check compares no answers.
The separate token replay checks the deployed program against fixed-width
writes. These are sufficient conditions. The general history also admits
repeated questions with stable answers and other token implementations
that preserve the required account headers.
-/

namespace SolanaLift.Ran
open SolanaLift.Asm SolanaLift.Vault SolanaLift.Vault.CleanClosedWorld
open SolanaLift.Layout (Meets Layouts SkipsAny)
open PanZk.Zkvm.SolanaSquared.Book (Dg Asked)

set_option autoImplicit false

namespace Custody

inductive Query where
  | invoke (q : Inputs.Question)
  | returned
  deriving DecidableEq

private def query (k : UInt32) (s : Svm.VmState) : Option Query :=
  if k = sysInvoke then some (.invoke (Inputs.question s))
  else if k = returnDataKey then some .returned else none

private abbrev Site := Query × Svm.VmState × Svm.InvokeCtx

/-- Follow the same instruction budget, branches and nested calls as Meets. -/
private def sites (p : Svm.Program) (h : Svm.SyscallHandler Svm.InvokeCtx) :
    Nat → Svm.VmState → Svm.InvokeCtx → List Site
  | 0, _, _ => []
  | n+1, s, e =>
    match Svm.step p s with
    | .next t => sites p h n t e
    | .syscall k t =>
      let rest := match h k t e with
        | ⟨.ok (), u, f⟩ => sites p h n {u with cu := min u.cu t.cu} f
        | _ => []
      match query k t with
      | some q => (q, t, e) :: rest
      | none => rest
    | _ => []

private theorem reached {p : Svm.Program} {h : Svm.SyscallHandler Svm.InvokeCtx}
    {k : UInt32} {s : Svm.VmState} {e : Svm.InvokeCtx} {q : Query}
    (hq : query k s = some q) {n : Nat} {t : Svm.VmState} {x : Svm.InvokeCtx}
    (m : Meets p h (fun a b d => a = k ∧ b = s ∧ d = e) n t x) :
    (q, s, e) ∈ sites p h n t x := by
  induction n generalizing t x with
  | zero => exact m.elim
  | succ n ih =>
    unfold sites
    unfold Meets at m
    cases a : Svm.step p t with
    | next v => rw [a] at m; exact ih m
    | exit | fault => rw [a] at m; exact m.elim
    | syscall j v =>
      rw [a] at m
      rcases m with ⟨rfl, rfl, rfl⟩ | m
      · simp only [hq, List.mem_cons, true_or]
      have tail : (q, s, e) ∈ (match h j v x with
          | ⟨.ok (), w, y⟩ => sites p h n {w with cu := min w.cu v.cu} y
          | _ => []) := by
        cases b : h j v x with
        | mk status w y =>
          rw [b] at m
          cases status with
          | error _ => exact m.elim
          | ok z => cases z; exact ih m
      dsimp only
      cases query j v with
      | none => exact tail
      | some _ => exact List.mem_cons_of_mem _ tail

private def trace (c : Course) : List Site :=
  sites c.rp.program c.handler (c.start.cu + 1) c.start c.ctx

def distinct (c : Course) : Bool := decide (((trace c).map Prod.fst).Nodup)

variable {c : Course}

private theorem unique_site (pass : distinct c = true) {q : Query} {s t : Svm.VmState} {e f : Svm.InvokeCtx}
    (a : (q, s, e) ∈ trace c) (b : (q, t, f) ∈ trace c) : s = t ∧ e = f := by
  have nd : ((trace c).map Prod.fst).Nodup := of_decide_eq_true pass
  obtain ⟨i, hi, ai⟩ := List.getElem_of_mem a
  obtain ⟨j, hj, bj⟩ := List.getElem_of_mem b
  have eq : i = j := nd.eq_of_getElem_eq (by simpa using hi) (by simpa using hj)
    (by rw [List.getElem_map, List.getElem_map, ai, bj])
  subst j
  exact Prod.mk.inj (Prod.mk.inj (ai.symm.trans bj)).2

/-- Stability for both lookup tables follows just from the inputs at the
reached sites. The token replay can therefore focus on account writes. -/
theorem stable (pass : distinct c = true) : c.TokenSteady ∧ c.ReturnsStable := by
  constructor
  · rintro key _ vs g u v ⟨s,e,s',e',_,_,_,hs,rfl,rfl,hx,rfl,_⟩
      ⟨t,f,t',f',_,_,_,ht,hv,hg,hy,rfl,_⟩
    have a := reached (q := .invoke (Inputs.question s)) (by rfl) hs
    have b := reached (q := .invoke (Inputs.question t)) (by rfl) ht
    rw [Inputs.same_question hv hg] at a
    obtain ⟨rfl, rfl⟩ := unique_site pass a b
    cases hx.symm.trans hy
    rfl
  · apply c.returnsStable_of_one_call
    intro s e t f hs ht
    exact unique_site pass (reached (q := .returned) (by rfl) hs)
      (reached (q := .returned) (by rfl) ht)

/-- The complete trace of predicted token instructions, after checking
the invocation inputs and the number of return-data reads. -/
def check (c : Course) : Option (List UInt64) :=
  if c.preflight && distinct c then Token.replay c else none

theorem checked {tags : List UInt64} (pass : check c = some tags) :
    c.preflight = true ∧ c.TokenSteady ∧ c.ReturnsStable ∧ c.Tokens ∧ Token.replay c = some tags := by
  unfold check at pass
  split at pass
  · rename_i ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨pre, dist⟩ := ok
    obtain ⟨steady, returns⟩ := stable dist
    exact ⟨pre, steady, returns, Token.tokens_of_replay pass, pass⟩
  · cases pass

end Custody

/-- Facts about the installation and the environment. The instruction
log supplies serialization, loading and success. No call-site invariant,
repeatability or guest-memory postcondition is a field. -/
structure CustodyInputs (out : Assembled) (Q : Asked) (I : Svm.Pubkey)
    (Vs : Dg → Prop) (x : Event) : Prop where
  vas : x.course.env.features.active .virtual_address_space_adjustments = false
  file : Svm.Elf.load (Svm.Elf.configFor x.course.env.features false) out.elf = .ok x.course.rp.loaded
  alike : Alike x.course.env.features out = true
  clean : x.course.Clean
  heap : 32768 ≤ x.course.env.heapSize
  short : x.course.sr.buffer.size + 8 ≤ 2 ^ 32
  clock : x.course.env.sysvars.clock = some x.course.clock ∧ x.course.clock.slot < 2 ^ 64
  rent : x.course.env.sysvars.rent = some x.course.rent ∧ UInt64.ofNat x.course.rent.lamportsPerByteYear ≠ 0 ∧
    (UInt64.ofNat x.course.rent.lamportsPerByteYear).toNat ≤ 2 ^ 32
  decoded : ∀ r, x.course.env.sysvars.epochRewards = some r → ∃ b, Svm.EpochRewardsSysvar.decode b = some r
  replay : ∃ tags, Custody.check x.course = some tags
  signs : ∀ (j : Nat) (a : Svm.InstrAccount) (k : Svm.Pubkey), x.course.instr.accounts[j]? = some a →
    a.isSigner = true → x.course.table.keys[a.indexInTxn]? = some k → ¬ Ours Q I Vs k
  told : ∀ (i : Nat) (a : Svm.Account), x.course.table.keys[i]? = some Svm.Pubkey.sysvarInstructions →
    x.course.done.txn.accounts[i]? = some a → a.owner ≠ I
  words : Words Q I Vs x.past

variable {out : Assembled} {Q : Asked} {I : Svm.Pubkey} {Vs : Dg → Prop}

/-- Derive the layout before constructing Fair. In particular the
construction of Older cannot depend on Fair.careful. -/
theorem CustodyInputs.fair {x : Event} (inputs : CustodyInputs out Q I Vs x)
    (image : Clean.build = .ok out) (set : x.course.Set) (ok : x.course.done.result = .ok ()) :
    Fair out Q I Vs x := by
  obtain ⟨_, _, _, _, _, big, _⟩ := bpf_back set.laid
    (show (Svm.bpfExecute (Svm.executeInstrN x.course.n x.course.env) x.course.env
      x.course.table x.course.instr x.course.cu x.course.rp false).result = .ok () from ok)
  obtain ⟨P, _, _, ro, _⟩ := alike_reads inputs.alike inputs.file
  rw [← set.program] at P
  have v : x.course.rp.program.version = .v3 := by
    rw [P.version, (Clean.clean_loaded image).version]; rfl
  have va : x.course.rp.program.vasAdjust = false := by rw [set.program]; exact inputs.vas
  have layout : x.course.Older := by
    refine ⟨inputs.vas, ⟨?_, ?_, va⟩, set.program, ro, set.laid, inputs.short, inputs.heap, big⟩
    · show x.course.rp.program.version.lowerRodataVaddr = true; rw [v]; rfl
    · show (x.course.rp.program.version.stackFrameGaps && !x.course.rp.program.vasAdjust) = false
      rw [v]; rfl
  obtain ⟨tags, pass⟩ := inputs.replay
  obtain ⟨pre, steady, returns, tokens, _⟩ := Custody.checked pass
  have fc : VaultCourse x.course out := ⟨image, layout, inputs.clean, inputs.file, inputs.alike,
    decoded_hash inputs.decoded, steady, pre, returns, inputs.clock.1, inputs.rent.1⟩
  exact ⟨inputs.vas, inputs.file, inputs.alike, inputs.clean, inputs.heap, inputs.short,
    inputs.clock, inputs.rent, tokens, steady, pre, returns, clean_careful fc tokens ok,
    inputs.signs, inputs.told, inputs.words⟩

/-- Admit one complete transaction executed on the mapped layout. The
history logs the corresponding copied-buffer courses. Only the transaction
result is transported between layouts, under the explicit SkipsAny exclusion. -/
theorem History.custody_today {xs : List Event} {clock : Nat} {B : Svm.Pubkey → Svm.Account}
    (was : History out Q I Vs xs clock B) (image : Clean.build = .ok out)
    (own : I ≠ Svm.Pubkey.systemProgram) (apart : ¬ Ours Q I Vs Svm.Pubkey.sysvarInstructions)
    {env : Svm.ExecEnv} {f' : Svm.FeatureSet} (F : Layouts env.features f')
    {tx : Svm.Txn} {writable : Array Bool} {t : Svm.TxnCtx} {cu now : Nat} {l : List Course}
    (went : (Svm.runInstructions {env with features := f'} tx writable t cu 0 tx.instrs.size).status = .ok ())
    (table : Layout.Fair t) (first : t.stack = []) (named : ∀ ix ∈ tx.instrs, Layout.Named t (tx.instrInfo writable ix))
    (all : ¬ SkipsAny {env with features := f'} tx writable t cu 0 tx.instrs.size)
    (on : clock ≤ now) (slot : ∀ c ∈ l, c.clock.slot = now)
    (listed : ∀ (i : Nat) (k : Svm.Pubkey), t.keys[i]? = some k → t.accounts[i]? = some (B k))
    (native : Svm.SystemNative t) (loader : Svm.Pubkey.nativeLoader ∉ t.keys)
    (log : LogAll I (Ours Q I Vs) env tx writable t cu 0 tx.instrs.size l)
    (inputs : ∀ c ∈ l, CustodyInputs out Q I Vs ⟨B, c⟩)
    (fit : Fit (look (Svm.runInstructions {env with features := f'} tx writable t cu 0 tx.instrs.size).txn B))
    (told : (look (Svm.runInstructions {env with features := f'} tx writable t cu 0 tx.instrs.size).txn
      B Svm.Pubkey.sysvarInstructions).owner ≠ I) :
    History out Q I Vs (l.reverse.map (⟨B, ·⟩) ++ xs) now
      (look (Svm.runInstructions {env with features := f'} tx writable t cu 0 tx.instrs.size).txn B) := by
  refine was.today F (Nat.le_refl _) went table first named all on slot listed native loader log ?_ fit told
  have eq := ((Layout.instructions_today_are_the_older_ones F tx writable tx.instrs.size 0 t cu
    table first named went).resolve_left all).1
  rw [← eq] at went
  have story := (told_all loader own apart tx writable tx.instrs.size 0 t cu l ⟨rfl, native⟩ log went).1
  intro c mem
  obtain ⟨_, set, ok⟩ := story_mem story c mem
  exact (inputs c mem).fair image set ok

#assert_std_axioms Custody.stable Custody.checked CustodyInputs.fair History.custody_today
end SolanaLift.Ran
