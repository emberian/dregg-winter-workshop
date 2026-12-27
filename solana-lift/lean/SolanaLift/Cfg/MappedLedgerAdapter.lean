-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.Sound
import SolanaLift.Cpi.Layout
import SolanaLift.Cfg.TokenEffects
import SolanaLift.Cfg.Writable
import SolanaLift.SolanaSquaredRun

/-!
# Mapped return to SolanaSquared

The input and post-call state stay in the direct mapping. First pull live
data and the growth counter. On zero r0 deserialize the modified headers
against the original pre-lengths. A nonzero r0 reports the program error
without that second operation. Transaction rollback is outside bpfExecute.

No inference from the older layout is used. In the reverse direction a
successful mapped transaction only gives the disjunction with Skips in
Layout.Transaction. Layout.the_layouts_differ rules out the converse.
-/
namespace SolanaLift.Cfg
open Svm
open Receiver (Job Cut Table Visit)
open SolanaLift.SolanaSquared
open PanZk.Zkvm.SolanaSquared (Asset Backend Config Digest Exec L2State Leg amounts
  adjust legAll neg putAll solvent statementOf native net legFlow ofDeltas writable get)
set_option autoImplicit false

def pulled (j : Job) (z : Cut) :=
  pullAccounts j.sr.regions j.ix z.ctx.txn z.observe.mem

def readBack (j : Job) (z : Cut) :=
  deserializeParameters (.ofFeatures j.env.features) (pulled j z) j.ix false j.sr.preLens
    (j.sr.bufferAfter z.observe.mem.input)

variable {j : Job} {k : Codec.Key} {w : Codec.Witness} {t : Table}
  {xs : List Visit} {z : Cut}

theorem Execution.writeback (e : Execution j k w t xs z) :
    j.execute =
      if w.exitCode.toNat ≠ 0 then
        ⟨pulled j z, w.budget.toNat - w.used.toNat, .fail (programError w.exitCode.toNat)⟩
      else
        ⟨(readBack j z).2, w.budget.toNat - w.used.toNat, .ofExcept (readBack j z).1⟩ := by
  have left := e.ended.units
  have units : z.observe.cu = w.budget.toNat - w.used.toNat := by omega
  rw [e.result, Job.returned]
  simp only [bpfReturn, Id.run, e.ended.code, units, readBack, pulled]
  split <;> rfl

theorem Execution.error_return (e : Execution j k w t xs z) (failed : w.exitCode.toNat ≠ 0) :
    j.execute.txn = pulled j z ∧ j.execute.cu + w.used.toNat = w.budget.toNat ∧
      j.execute.result = .fail (programError w.exitCode.toNat) := by
  rw [e.writeback,ite_eq_left failed]
  have units := e.ended.units
  exact ⟨rfl, Nat.sub_add_cancel (by omega), rfl⟩

theorem Execution.meter (e : Execution j k w t xs z) :
    j.execute.cu + w.used.toNat = w.budget.toNat := by
  have units := e.ended.units
  rw [e.writeback]
  split <;> exact Nat.sub_add_cancel (by omega)

/-- A non-writable account can have changed only in the world returned by
a handler. This statement also holds for a failed read-back. -/
theorem Execution.readonly (e : Execution j k w t xs z) (i : Nat)
    (ro : ¬ Layout.Writes j.ix i) :
    j.execute.txn.accounts[i]? = z.ctx.txn.accounts[i]? := by
  rw [e.result]
  exact bpfReturn_readonly _ _ _ _ _ i ro

/-- All positions writable through any alias must be accounted for. The
host-world check permits CPI at writable positions, including growing or
closing accounts. It is over the actual context left by the checked calls. -/
def covered (ws cs away : List Nat) (i : Nat) := i ∈ ws ∨ i ∈ cs ∨ i ∈ away

def checkFootprint (ix : InstrInfo) (ws cs away : List Nat) : Bool :=
  (List.range ix.accounts.size).all fun j =>
    !TxnCtx.isWritableIdx ix j || (ws ++ cs ++ away).contains (Refine.idxOf ix j)

theorem checkFootprint_sound {ix : InstrInfo} {ws cs away : List Nat}
    (checked : checkFootprint ix ws cs away = true) (i : Nat) (writes : Layout.Writes ix i) :
    covered ws cs away i := by
  obtain ⟨p,bound,write,rfl⟩ := writes
  have ok := List.all_eq_true.mp checked p (List.mem_range.mpr bound)
  simpa [covered,write,or_assoc] using ok

theorem Execution.outside (e : Execution j k w t xs z) {ws cs away : List Nat}
    (footprint : ∀ i, Layout.Writes j.ix i → covered ws cs away i)
    (host : ∀ i, ¬ covered ws cs away i → z.ctx.txn.accounts[i]? = j.txn.accounts[i]?)
    (i : Nat) (hw : i ∉ ws) (hc : i ∉ cs) (ha : i ∉ away) :
    j.execute.txn.accounts[i]? = j.txn.accounts[i]? := by
  have far : ¬ covered ws cs away i := by simp [covered,hw,hc,ha]
  exact (e.readonly i (fun a => far (footprint i a))).trans (host i far)

/-- One contract leg per successful invoke-signed call, in tape order.
The public contract interpretation supplies the account position and leg
contents, including its proof. Neither a memory syscall nor a failed call
can introduce a leg. Repeated calls have distinct tape positions. -/
def successfulCpi (c : Codec.Call) :=
  c.key.toUInt32.toUInt64 == c.key && Cpi.isInvoke c.key.toUInt32.toBitVec && c.result == 0

def invocations (tape : List Codec.Call) :=
  tape.zipIdx.filter fun p => successfulCpi p.1

/-- Keep both successful ABI calls in order, including a repeated call.
The token paths' memset and log, a failed CPI, and a wide alias contribute
no leg. The indices still count those skipped records. -/
theorem invocation_order :
    let c : Codec.Call := default
    let cpp := {c with key := 0xa22b9c85, result := 0}
    let rust := {c with key := 0xd7449092, result := 0}
    (invocations [{c with key := 0x3770fb22, result := 0}, cpp, {rust with result := 1},
      {c with key := 0x207559bd, result := 0}, rust, {cpp with key := 0x1a22b9c85}, cpp]).map Prod.snd =
      [1,4,6] := by
  decide +kernel

abbrev Contract (P : Type) := Codec.Call × Nat → Nat × Leg P

def callLeg {P : Type} (name : Nat → PanZk.Zkvm.SolanaSquared.Key)
    (bind : Contract P) (p : Codec.Call × Nat) : Leg P :=
  { (bind p).2 with key := name (bind p).1 }

theorem no_extra_leg {P : Type} (name : Nat → PanZk.Zkvm.SolanaSquared.Key)
    (bind : Contract P) {tape : List Codec.Call}
    (none : ∀ c ∈ tape, successfulCpi c = false) :
    (invocations tape).map (callLeg name bind) = [] := by
  have empty : invocations tape = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨mem,success⟩ := List.mem_filter.mp hp
    have no := none _ (List.fst_mem_of_mem_zipIdx mem)
    exact Bool.false_ne_true (no.symm.trans success)
  rw [empty,List.map_nil]

/-- Both projections come from the same ordered record slice. Each selected
record names the actual installed handler, with matching arguments, return
value, CU and pre/post data. The contract binding and the ledger's verifier
still determine what that record authorizes. -/
theorem Execution.contracts {P : Type} (e : Execution j k w t xs z)
    (name : Nat → PanZk.Zkvm.SolanaSquared.Key) (bind : Contract P)
    {cs : List Nat} {legs : List (Leg P)}
    (slots : cs = (invocations w.calls.toList).map (fun p => (bind p).1))
    (bound : legs = (invocations w.calls.toList).map (callLeg name bind)) :
    legs = (invocations (xs.flatMap fun a => a.calls w)).map (callLeg name bind) ∧
    ∀ g ∈ legs, ∃ i ∈ cs, name i = g.key ∧
      ∃ c n, w.calls.toList[n]? = some c ∧ successfulCpi c = true ∧
        g = callLeg name bind (c,n) ∧
        ∃ key a b u v, j.handler key a u = .exit b v ∧ Receiver.CallMatches j.program key a b c := by
  refine ⟨by rw [e.exactTape,bound],?_⟩
  intro g hg
  rw [bound] at hg
  obtain ⟨⟨c,n⟩,mem,rfl⟩ := List.mem_map.mp hg
  have cp := List.mem_filter.mp mem
  have loc : w.calls.toList[n]? = some c := List.mem_zipIdx_iff_getElem?.mp cp.1
  refine ⟨(bind (c,n)).1,?_,rfl,c,n,loc,cp.2,rfl,e.records c (List.mem_of_getElem? loc)⟩
  rw [slots]
  exact List.mem_map.mpr ⟨(c,n),mem,rfl⟩

/-- Direct bytecode leg. The account and conservation checks range over
the computed read-back. The untouched part of Enters follows from the
writable footprint and the call context. Only success enters the ledger. -/
theorem Execution.applies {P : Type} (e : Execution j k w t xs z)
    {cfg : Config} {be : Backend P} {r : Reading} {s : L2State}
    {name : Nat → PanZk.Zkvm.SolanaSquared.Key} {t₀ : TxnCtx}
    {payer fee : Nat} (charged : FeeCharged t₀ j.txn payer fee)
    {tx : Digest} {ks : List PanZk.Zkvm.SolanaSquared.Key}
    (fresh : s.done.contains tx = false) (named : cfg.names tx = some ks)
    {ws cs away : List Nat} {legs : List (Leg P)} {exits : List (Asset × Nat)}
    {proof : P} {l : PanZk.Zkvm.SolanaSquared.Ledger}
    (footprint : ∀ i, Layout.Writes j.ix i → covered ws cs away i)
    (host : ∀ i, ¬ covered ws cs away i → z.ctx.txn.accounts[i]? = j.txn.accounts[i]?)
    (ok : (j.returned z).result = .ok ())
    (pays : payer ∈ ws) (once : ws.Nodup)
    (names : ∀ i j' a b, t₀.accounts[i]? = some a → t₀.accounts[j']? = some b →
      name i = name j' → i = j')
    (written : ∀ i ∈ ws, ∃ a b, t₀.accounts[i]? = some a ∧ (j.returned z).txn.accounts[i]? = some b ∧
      InLedger r s.accounts (name i) a ∧ writable cfg (name i) (r.account b) = true)
    (called : ∀ i ∈ cs, ∃ a b v, t₀.accounts[i]? = some a ∧ (j.returned z).txn.accounts[i]? = some b ∧
      get (name i) s.accounts = some (.vk v) ∧ net v.port native = a.lamports ∧
      net (legFlow (name i) legs) native = (b.lamports : Int) - a.lamports)
    (bind : Contract P)
    (slots : cs = (invocations w.calls.toList).map (fun p => (bind p).1))
    (bound : legs = (invocations w.calls.toList).map (callLeg name bind))
    (even : ∀ m, gain r (changes name j.txn (j.returned z).txn ws) m +
      net (legs.flatMap fun g => ofDeltas g.deltas) m + net (amounts exits) m = 0)
    (mine : ∀ k ∈ ks, k ∈ ws.map name ∨ k ∈ cs.map name ∧ k ∈ legs.map (·.key)) :
    let action : Exec P :=
      ⟨tx,writesOf r (changes name t₀ (j.returned z).txn ws),.bytecode proof,legs,exits,fee⟩
    be.bytecode (statementOf s action) proof = true →
    legAll be tx s.slot (putAll s.accounts action.writes) legs = some l →
    solvent (adjust s.vault (neg (amounts (cfg.paid exits)))) = true →
    j.execute.result = .ok () ∧ j.execute.cu + w.used.toNat = w.budget.toNat ∧
    action.legs = (invocations (xs.flatMap fun a => a.calls w)).map (callLeg name bind) ∧
      ∃ s', Entered cfg be r s name t₀ j.execute.txn ws cs away action s' := by
  intro action accepted proved backed
  have rest := e.outside footprint host
  rw [e.result] at rest
  obtain ⟨ordered,origins⟩ := e.contracts name bind slots bound
  have legged : ∀ g ∈ legs, ∃ i ∈ cs, name i = g.key := by
    intro g hg
    obtain ⟨i,hi,key,_⟩ := origins g hg
    exact ⟨i,hi,key⟩
  refine ⟨by rw [e.result]; exact ok,e.meter,ordered,?_⟩
  rw [e.result]
  exact enters_applies charged ⟨pays,once,names,written,called,legged,rest,even⟩
    accepted rfl fresh named mine proved backed

/-- A successful mapped execution can itself discharge a contract callee.
The pushed world, cleared return data, deployed program and recursion
depth are precisely those of dispatch. Pop restores the caller's stack. -/
theorem mapped_callee {free : Nat} {env : ExecEnv} {elf : ByteArray}
    {rc : Refine.RuntimeCertificate env.features elf} {before pushed : TxnCtx}
    {ix : InstrInfo} {cu : Nat} {sr : Serialized} {pk : Pubkey}
    (push : before.push ix = .ok pushed)
    (noSysvar : before.keys.findIdx? (· = Pubkey.sysvarInstructions) = none)
    (prog : pushed.programKey? ix = some pk) (plain : precompiles.contains pk = false)
    (dep : Refine.Deployed env pushed ix elf)
    (e : Execution ⟨executeInstrN free env, env, {pushed with returnData := {}},
        ix, cu, rc.loaded, sr⟩ k w t xs z) :
    let o := bpfReturn (.ofFeatures env.features) sr z.ctx.txn ix false z.observe
    o.result = .ok () → o.txn.stack = pushed.stack →
    o.txn.instrLamports ix = before.instrLamports ix →
    let c : Cpi.Callee := ⟨before,ix,cu,{o with txn := {o.txn with stack := before.stack}}⟩
    Cpi.Discharged env free c ∧ executeInstrN (free+1) env before ix cu = c.out ∧
      c.out.cu + w.used.toNat = w.budget.toNat := by
  intro o ok stack lam c
  have d : Cpi.Discharged env free c :=
    .bytecode rc push noSysvar prog plain dep e.result ok stack lam
  have m := e.meter
  rw [e.result] at m
  exact ⟨d,d.runs,m⟩

#assert_std_axioms Execution.writeback Execution.error_return Execution.meter Execution.readonly
  checkFootprint_sound Execution.outside invocation_order no_extra_leg Execution.contracts Execution.applies mapped_callee
end SolanaLift.Cfg
