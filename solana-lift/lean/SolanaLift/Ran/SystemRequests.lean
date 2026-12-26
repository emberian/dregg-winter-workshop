-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.SystemBack
import SolanaLift.Ran.Invoke
import SolanaLift.Cpi.Callee

/-!
# Checking the *inputs* of a course's invocations

The trace is a trace of an arbitrary program. It can invoke other programs,
or pass executable accounts and the instruction sysvar. Thus we classify
the actual destinations and compare the System inputs after synchronization
and push. These checks do not compare callee outputs, balances after the
call, or returned memories. SystemLocal and CopyBack prove the result of
repeated calls. Only the two external token programs need an output law.
-/

namespace SolanaLift.Ran
open Trjitt Svm Svm.Sys SolanaLift.Layout SolanaLift.Refine SolanaLift.Vault
open Cpi (exec)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Inputs

deriving instance DecidableEq for Svm.Sys.CallerAccount

/-- The exact arguments to System.execute and the locations to which the
runtime will copy the results. Exclude unrelated account slots. -/
structure Snapshot where
  ix : InstrInfo
  copies : Array CallerAccount
  keys : Array Pubkey
  accounts : List (Option Account)
  deriving DecidableEq

def snapshot (ix : InstrInfo) (cas : Array CallerAccount) (t : TxnCtx) : Snapshot :=
  ⟨ix, cas, t.keys, (List.range ix.accounts.size).map fun i => t.accounts[idxOf ix i]?⟩

theorem snapshot_same {ix iy : InstrInfo} {cas cbs : Array CallerAccount} {t u : TxnCtx}
    (h : snapshot ix cas t = snapshot iy cbs u) :
    ix = iy ∧ cas = cbs ∧ SystemLocal.View ix {t with returnData := {}} {u with returnData := {}} := by
  obtain ⟨rfl, rfl, keys, accts⟩ := Snapshot.mk.inj h
  refine ⟨rfl, rfl, keys, fun i hi => ?_⟩
  have := congrArg (fun l => l[i]?) accts
  simpa only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq] using this

theorem same_call {c : Course} {s s' r r' : VmState} {e f : InvokeCtx}
    {ix iy : InstrInfo} {cas cbs : Array CallerAccount} {U V T W : TxnCtx} {cu du : Nat}
    {ci cj : CpiInstr} {M N : Nat} {keys names : Array ByteArray} {m n : Memory}
    (o : c.Older) (l : c.Clean) (a : At_ c s e) (b : At_ c r f)
    (g : guest s.mem = guest r.mem)
    (x : CameBack c s e s' ci M keys ix cas U cu m)
    (y : CameBack c r f r' cj N names iy cbs V du n)
    (k : U.programKey? ix = some Pubkey.systemProgram)
    (j : V.programKey? iy = some Pubkey.systemProgram)
    (p : U.push ix = .ok T) (q : V.push iy = .ok W)
    (same : snapshot ix cas T = snapshot iy cbs W) :
    guest s'.mem = guest r'.mem := by
  obtain ⟨rfl, rfl, view⟩ := snapshot_same same
  obtain ⟨_, _, p', h, hx, _⟩ := system_entry k x.native x.ok
  obtain ⟨_, _, q', h', hy, _⟩ := system_entry j y.native y.ok
  cases p.symm.trans p'
  cases q.symm.trans q'
  have returned : ∀ i, i < ix.accounts.size →
      (after c U ix cu).accounts[idxOf ix i]? = (after c V ix du).accounts[idxOf ix i]? := by
    intro i hi
    unfold after
    rw [hx, hy]
    exact SystemLocal.depends_only_on view h h' i hi
  have A := placed_ o l a
  have B := placed_ o l b
  have start1 : CopyBack.Copied (zeroed (seen c s e)) c.instr := ⟨A.ix, A.dep, A.older, o.lower.vas⟩
  have start2 : CopyBack.Copied (zeroed (seen c r f)) c.instr := ⟨B.ix, B.dep, B.older, o.lower.vas⟩
  obtain ⟨fl, d, u, left, hm⟩ := x.copied
  obtain ⟨fl', d', v, right, hn⟩ := y.copied
  rw [x.mem, y.mem, hm, hn]
  refine CopyBack.same_memory start1 start2 rfl (fun ca mem _ => ?_)
    ⟨_, guest_inj a.one b.one g⟩ left right
  obtain ⟨i, _, _, ac, _, hi, idx, _, _, _, cp⟩ := x.asked.taken.each ca mem
  obtain ⟨bound, _, eq⟩ := x.asked.allowed.first ac (by simpa using Array.mem_of_getElem? idx)
  obtain ⟨z, hz, _⟩ := x.given_ ca mem
  have lt : idxOf c.instr ca.indexInCaller < (after c U ix cu).accounts.size := by
    unfold after; rw [as_many]; exact (Array.getElem?_eq_some_iff.mp hz).1
  have he : idxOf ix i = idxOf c.instr ca.indexInCaller := by
    rw [cp.index, eq]
    unfold idxOf
    rw [Array.getD_eq_getD_getElem?, idx]
    rfl
  have same := returned i hi
  rw [he] at same
  exact ⟨by rw [cp.index]; exact bound, _, Array.getElem?_eq_getElem lt,
    same.symm.trans (Array.getElem?_eq_getElem lt)⟩

inductive Destination where
  | system (before : Snapshot)
  | token (key : Pubkey)
  deriving DecidableEq

/-- Determine the target from the synchronized table. Reject other callees
and missing programs. For System use precisely the pushed instruction. -/
def destination (p : Request) : Option Destination := do
  let key ← p.table.programKey? p.callee
  if key = Pubkey.systemProgram then
    match p.table.push p.callee with
    | .ok t => some (.system (snapshot p.callee p.copies t))
    | .error _ => none
  else if (List.range 4).map (wordAt key.bytes) ∈ Crossing.tokenKeys then some (.token key)
  else none

theorem system_dest {p : Request} {a : Snapshot} (h : destination p = some (.system a)) :
    p.table.programKey? p.callee = some Pubkey.systemProgram ∧
    ∃ t, p.table.push p.callee = .ok t ∧ snapshot p.callee p.copies t = a := by
  unfold destination at h
  cases e : p.table.programKey? p.callee with
  | none => rw [e] at h; cases h
  | some key =>
    rw [e] at h
    dsimp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · rename_i hk
      split at h
      · cases h; exact ⟨congrArg some hk, _, ‹_›, rfl⟩
      · cases h
    · split at h <;> cases h

theorem token_dest {p : Request} {key : Pubkey} (h : destination p = some (.token key)) :
    p.table.programKey? p.callee = some key ∧ (List.range 4).map (wordAt key.bytes) ∈ Crossing.tokenKeys := by
  unfold destination at h
  cases e : p.table.programKey? p.callee with
  | none => rw [e] at h; cases h
  | some k =>
    rw [e] at h
    dsimp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · split at h <;> cases h
    · split at h
      · cases h; exact ⟨rfl, ‹_›⟩
      · cases h

/-- The question consists of the five ABI arguments and the four byte arrays
in `guest`. The permissions and region offsets of `guest` are constant. -/
abbrev Question := List UInt64 × ByteArray × ByteArray × ByteArray × ByteArray

def question (s : VmState) : Question :=
  (argsOf s 5, s.mem.rodata, s.mem.stack, s.mem.heap, inputOf_ s.mem)

theorem same_question {s t : VmState} (a : argsOf s 5 = argsOf t 5) (h : guest s.mem = guest t.mem) :
    question s = question t := by
  unfold question
  rw [a]
  exact congrArg (fun m : Sbpf.GuestMem =>
    (argsOf t 5, m.rodata.data, m.stack.data, m.heap.data, m.input.data)) h

abbrev Row := Question × Option Destination

/-- Compute a row before running the handler. Use the handler to find the
next site. There is no external list of sites, accounts or outcomes. -/
def rows (p : Svm.Program) (f : Svm.SyscallHandler InvokeCtx)
    (read : VmState → InvokeCtx → Option Destination) :
    Nat → VmState → InvokeCtx → List Row
  | 0, _, _ => []
  | n+1, s, e =>
    match Svm.step p s with
    | .next t => rows p f read n t e
    | .syscall k t =>
      let rest := match f k t e with
        | ⟨.ok (), v, x⟩ => rows p f read n {v with cu := min v.cu t.cu} x
        | _ => []
      if k = sysInvoke then (question t, read t e) :: rest else rest
    | _ => []

theorem reaches (p : Svm.Program) (f : Svm.SyscallHandler InvokeCtx)
    (read : VmState → InvokeCtx → Option Destination)
    (s : VmState) (e : InvokeCtx) (n : Nat) (t : VmState) (x : InvokeCtx)
    (h : Meets p f (fun k v y => k = sysInvoke ∧ v = s ∧ y = e) n t x) :
    (question s, read s e) ∈ rows p f read n t x := by
  induction n generalizing t x with
  | zero => exact h.elim
  | succ n ih =>
    unfold rows
    unfold Meets at h
    cases a : Svm.step p t with
    | next v => rw [a] at h; exact ih _ _ h
    | exit | fault => rw [a] at h; exact h.elim
    | syscall k v =>
      rw [a] at h
      rcases h with ⟨rfl, rfl, rfl⟩ | h
      · rw [ite_eq_left rfl]; exact List.mem_cons_self
      have tail : (question s, read s e) ∈ (match f k v x with
          | ⟨.ok (), w, y⟩ => rows p f read n {w with cu := min w.cu v.cu} y
          | _ => []) := by
        cases g : f k v x with
        | mk status w y =>
          rw [g] at h
          cases status with
          | error _ => exact h.elim
          | ok z => cases z; exact ih _ _ h
      split
      · exact List.mem_cons_of_mem _ tail
      · exact tail

def check (xs : List Row) : Bool :=
  xs.all fun p => p.2.isSome && xs.all fun q => decide (p.1 ≠ q.1 ∨ p.2 = q.2)

theorem check_ok {xs : List Row} (pass : check xs = true) {q : Question} {a b : Option Destination}
    (x : (q,a) ∈ xs) (y : (q,b) ∈ xs) : ∃ k, a = some k ∧ b = some k := by
  obtain ⟨exists_, all⟩ := Bool.and_eq_true.mp (List.all_eq_true.mp pass _ x)
  have same : a = b := (of_decide_eq_true (List.all_eq_true.mp all _ y)).resolve_left (not_not.mpr rfl)
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp exists_
  exact ⟨k, hk, same.symm.trans hk⟩

end Inputs

namespace Course
open Inputs
variable {c : Course}

def preflight (c : Course) : Bool :=
  check (rows c.rp.program c.handler (fun s e => (request c s e).bind destination)
    (c.start.cu + 1) c.start c.ctx)

/-- Only requests to the two external token programs, all instruction tags. -/
def TokenAnswer (c : Course) (key : Pubkey) (vs : List UInt64) (g g' : Sbpf.GuestMem) : Prop :=
  ∃ s e s' e' ix U cu, c.Comes sysInvoke s e ∧ vs = argsOf s 5 ∧ g = guest s.mem ∧
    c.handler sysInvoke s e = ⟨.ok (), s', e'⟩ ∧ g' = guest s'.mem ∧ c.Asks s e ix U cu ∧
    U.programKey? ix = some key

def TokenSteady (c : Course) : Prop :=
  ∀ key, (List.range 4).map (wordAt key.bytes) ∈ Crossing.tokenKeys →
    ∀ vs g u v, c.TokenAnswer key vs g u → c.TokenAnswer key vs g v → u = v

theorem steady_of_inputs (o : c.Older) (l : c.Clean) (hashes : c.Hashed)
    (pass : c.preflight = true) (tokens : c.TokenSteady) : c.Steady := by
  rintro vs g u v ⟨s,e,s',e',hs,rfl,rfl,hx,rfl⟩ ⟨r,f,r',f',hr,eqv,eqg,hy,rfl⟩
  have a := at_call o l hashes hs
  have b := at_call o l hashes hr
  obtain ⟨ci,M,keys,ix,cas,U,cu,m,X⟩ := came_back o l a hx
  obtain ⟨cj,N,names,iy,cbs,V,du,n,Y⟩ := came_back o l b hy
  let read := fun s e => (request c s e).bind destination
  have x := reaches c.rp.program c.handler read s e _ _ _ hs
  have y := reaches c.rp.program c.handler read r f _ _ _ hr
  rw [same_question eqv eqg] at x
  obtain ⟨dest, dx, dy⟩ := check_ok pass x y
  simp only [read, X.request_eq, Y.request_eq, Option.bind_some] at dx dy
  cases dest with
  | system snap =>
    obtain ⟨key, T, p, eq⟩ := system_dest dx
    obtain ⟨key', W, q, eq'⟩ := system_dest dy
    exact same_call o l a b eqg X Y key key' p q (eq.trans eq'.symm)
  | token key =>
    obtain ⟨kx, tk⟩ := token_dest dx
    obtain ⟨ky, _⟩ := token_dest dy
    exact tokens key tk _ _ _ _
      ⟨s,e,s',e',ix,U,cu,hs,rfl,rfl,hx,rfl,X.asks,kx⟩
      ⟨r,f,r',f',iy,V,du,hr,eqv,eqg,hy,rfl,Y.asks,ky⟩

end Course

#assert_std_axioms Inputs.same_call Inputs.check_ok Course.steady_of_inputs
end SolanaLift.Ran
