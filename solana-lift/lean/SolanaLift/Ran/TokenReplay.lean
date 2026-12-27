-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.Defs
import SolanaLift.Ran.TokenWrites

/-!
# Certifying all the token invocations of one course

The caller supplies only the course. Follow its actual program from entry,
decode the C invocation at each reached site, then check the deployed
callee against a prediction from the accounts it received. The list of
certified tags is returned in execution order, with repetitions.
-/

namespace SolanaLift.Ran.Token
open Svm SolanaLift.Layout SolanaLift.Vault
set_option autoImplicit false

variable {c : Course}

/-- Include the current invocation even if its handler fails. The course
predicate speaks about reaching a syscall, before the handler returns. -/
def sites (p : Svm.Program) (f : Svm.SyscallHandler InvokeCtx) :
    Nat → VmState → InvokeCtx → List (VmState × InvokeCtx)
  | 0, _, _ => []
  | n + 1, s, e =>
    match step p s with
    | .next t => sites p f n t e
    | .syscall k t =>
      let rest := match f k t e with
        | ⟨.ok (), v, x⟩ => sites p f n { v with cu := min v.cu t.cu } x
        | _ => []
      if k = sysInvoke then (t, e) :: rest else rest
    | _ => []

/-- Enumerating the C invocation sites is exact for the reachability
relation used by `Course.Comes`, including calls to non-token programs. -/
theorem sites_iff (p : Svm.Program) (f : Svm.SyscallHandler InvokeCtx)
    (s : VmState) (e : InvokeCtx) (n : Nat) (t : VmState) (x : InvokeCtx) :
    (s, e) ∈ sites p f n t x ↔
      Meets p f (fun k v y => k = sysInvoke ∧ v = s ∧ y = e) n t x := by
  induction n generalizing t x with
  | zero => exact iff_of_false List.not_mem_nil id
  | succ n ih =>
    unfold sites Meets
    cases step p t with
    | next v => exact ih _ _
    | exit | fault => exact iff_of_false List.not_mem_nil id
    | syscall k v =>
      dsimp only
      cases f k v x with
      | mk status w y =>
        cases status with
        | error err =>
          by_cases h : k = sysInvoke
          · simp only [h, ite_true, List.mem_cons, List.not_mem_nil, or_false, true_and,
              Prod.mk.injEq, @eq_comm _ s v, @eq_comm _ e x]
          · simp only [h, ite_false, List.not_mem_nil, false_and, false_or]
        | ok z =>
          cases z
          by_cases h : k = sysInvoke
          · simp only [h, ite_true, List.mem_cons, Prod.mk.injEq, true_and, ih,
              @eq_comm _ s v, @eq_comm _ e x]
          · simp only [h, ite_false, false_and, false_or, ih]

/-- Recover the exact arguments of executeInstrN, including the traced
table after synchronizing the caller's writable accounts. -/
private def child (c : Course) (s : VmState) (e : InvokeCtx) :
    Option (InstrInfo × TxnCtx × Nat) :=
  let t : SysState := { vm := s, ctx := e, memCfg := c.rp.program.memCfg }
  match Cpi.exec (Layout.asked (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat
      (s.getReg 4).toNat (s.getReg 5).toNat) (pulled t) with
  | (.ok (ix, cas), t₁) =>
    match Cpi.exec (given cas) t₁ with
    | (.ok _, t₂) => some (ix, traced t₂.ctx.txn ix, t₂.vm.cu)
    | _ => none
  | _ => none

private theorem child_iff {s : VmState} {e : InvokeCtx} {ix : InstrInfo} {t : TxnCtx} {cu : Nat} :
    child c s e = some (ix, t, cu) ↔ c.Asks s e ix t cu := by
  constructor
  · intro h
    dsimp only [child] at h
    split at h
    · rename_i ix' cas t₁ first
      split at h
      · rename_i fl t₂ second
        cases h
        exact ⟨cas, t₁, fl, t₂, first, second, rfl, rfl⟩
      · cases h
    · cases h
  · rintro ⟨cas, t₁, fl, t₂, first, second, rfl, rfl⟩
    unfold child
    simp only [first, second]

private abbrev Call := InstrInfo × TxnCtx × Nat

private def tokenCall (q : Call) : Bool :=
  match q.2.1.programKey? q.1 with
  | some key => decide ((List.range 4).map (wordAt key.bytes) ∈ Crossing.tokenKeys)
  | none => false

private def calls (c : Course) : List Call :=
  ((sites c.rp.program c.handler (c.start.cu + 1) c.start c.ctx).filterMap fun p => child c p.1 p.2).filter tokenCall

private theorem calls_iff {ix : InstrInfo} {t : TxnCtx} {cu : Nat} :
    (ix, t, cu) ∈ calls c ↔
      (∃ s e, c.Comes sysInvoke s e ∧ c.Asks s e ix t cu) ∧
      ∃ key, t.programKey? ix = some key ∧
        (List.range 4).map (wordAt key.bytes) ∈ Crossing.tokenKeys := by
  rw [calls, List.mem_filter, List.mem_filterMap]
  apply and_congr
  · simp only [Prod.exists, sites_iff, child_iff, Course.Comes]
  · unfold tokenCall
    cases t.programKey? ix <;> simp

/-- The instructions with a prediction: those that the programs give (`Course.invokedTags`),
and the original InitializeAccount. -/
def tags : List UInt64 := 1 :: Course.invokedTags

private def tag (q : Call) := (q.1.data.get! 0).toUInt64

private def selected (qs : List Call) := qs.filter fun q => decide (tag q ∈ tags)

/-- No input witness list. A failed prediction for any invocation of a token program
rejects the whole course, and so does an instruction without a prediction. Reject empty
instruction data before reading a tag. -/
def replay (c : Course) : Option (List UInt64) :=
  let invoked := calls c
  if invoked.all (fun q => decide (0 < q.1.data.size) && decide (tag q ∈ tags)) then
    let qs := selected invoked
    if qs.all (fun q => check c.n c.env q.2.1 q.1 q.2.2) then some (qs.map tag) else none
  else none

private theorem replay_ok {ts : List UInt64} (h : replay c = some ts) :
    ts = (selected (calls c)).map tag ∧
    (∀ q ∈ selected (calls c), check c.n c.env q.2.1 q.1 q.2.2 = true) ∧ ∀ q ∈ calls c, tag q ∈ tags := by
  dsimp only [replay] at h
  split at h
  · rename_i known
    split at h
    · rename_i all
      refine ⟨(Option.some.inj h).symm, List.all_eq_true.mp all, fun q hq => ?_⟩
      have := List.all_eq_true.mp known q hq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.2
    · cases h
  · cases h

/-- Every selected call succeeds and keeps each owner, length and executable flag, including the
headers of accounts not mentioned by the instruction. -/
theorem replay_headers {ts : List UInt64} (h : replay c = some ts)
    {s : VmState} {e : InvokeCtx} {ix : InstrInfo} {t : TxnCtx} {cu : Nat} {key : Pubkey}
    (atCall : c.Comes sysInvoke s e) (asked : c.Asks s e ix t cu)
    (prog : t.programKey? ix = some key)
    (keyIn : (List.range 4).map (wordAt key.bytes) ∈ Crossing.tokenKeys)
    (tagIn : (ix.data.get! 0).toUInt64 ∈ tags) :
    (executeInstrN c.n c.env t ix cu).result = .ok () ∧
    ∀ i : Nat, (executeInstrN c.n c.env t ix cu).txn.accounts[i]?.map header =
      t.accounts[i]?.map header := by
  apply check_sound
  apply (replay_ok h).2.1 (ix, t, cu)
  exact List.mem_filter.mpr ⟨calls_iff.mpr ⟨⟨_, _, atCall, asked⟩, key, prog, keyIn⟩,
    decide_eq_true tagIn⟩

/-- A reported tag witnesses an actual reached, decoded and successfully
executed token call. In particular a nonempty receipt cannot come from
a caller which never invokes a token program. -/
theorem replay_witness {ts : List UInt64} (h : replay c = some ts) {k : UInt64} (hit : k ∈ ts) :
    ∃ s e ix t cu key, c.Comes sysInvoke s e ∧ c.Asks s e ix t cu ∧
      t.programKey? ix = some key ∧ (List.range 4).map (wordAt key.bytes) ∈ Crossing.tokenKeys ∧
      (ix.data.get! 0).toUInt64 = k ∧ k ∈ tags ∧
      (executeInstrN c.n c.env t ix cu).result = .ok () := by
  obtain ⟨eq, ok, -⟩ := replay_ok h
  rw [eq] at hit
  obtain ⟨⟨ix, t, cu⟩, sel, rfl⟩ := List.mem_map.mp hit
  obtain ⟨mem, watched⟩ := List.mem_filter.mp sel
  obtain ⟨⟨s, e, atCall, asked⟩, key, prog, keyIn⟩ := calls_iff.mp mem
  exact ⟨s, e, ix, t, cu, key, atCall, asked, prog, keyIn, rfl, of_decide_eq_true watched,
    (check_sound (ok _ sel)).1⟩

/-- What the vault's proofs take of a token program holds of a course that replays: every
invocation of one has a prediction, and no prediction changes an owner, a length or a flag.
Replay has already established success itself. -/
theorem tokens_of_replay {ts : List UInt64} (h : replay c = some ts) : c.Tokens := by
  intro s e ix t cu key reached asks prog hk _ i a b before after
  have ht := (replay_ok h).2.2 (ix, t, cu) (calls_iff.mpr ⟨⟨_, _, reached, asks⟩, key, prog, hk⟩)
  have frame := (replay_headers h reached asks prog hk ht).2 i
  rw [before, after] at frame
  simp only [Option.map_some, Option.some.injEq, header, Prod.mk.injEq] at frame
  exact ⟨frame.2.2, fun _ => frame.1, fun _ => ⟨frame.1, frame.2.1⟩⟩

/-- Run the check and retain the proof along with the trace. -/
def certify (c : Course) : Option { ts : List UInt64 // replay c = some ts ∧ c.Tokens } :=
  match h : replay c with
  | none => none
  | some ts => some ⟨ts, rfl, tokens_of_replay h⟩

#assert_std_axioms sites_iff replay_headers replay_witness tokens_of_replay
end SolanaLift.Ran.Token
