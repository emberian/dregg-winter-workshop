-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.PartialConservationSvm
import PanZk.Zkvm.SolanaSquaredL2

/-!
# A conservation step in SolanaSquared's ledger

`PanZk.Zkvm.SolanaSquared` keeps a Solana account as its lamports, its tokens and a digest of the rest, and takes an
action's writes only when they balance. Here the writes are the runtime's: for a satisfied conservation step whose words
are read off a transaction (`PartialConservation.SentAs`), the two accounts `Svm.executeInstrN` leaves are writes the
kernel accepts (`step_applies`), so a transfer or a close of a built-in program enters the ledger with nothing run, as
exactly what the runtime does.

`Reading` is how the ledger reads an account: the digest, and the asset of a token account. Wrapped SOL's asset is none,
its tokens being its lamports.
-/

namespace SolanaLift.SolanaSquared
open Svm SolanaLift.Refine SolanaLift.PartialConservation SolanaLift.Cpi
open PanZk.Zkvm.SolanaSquared (Asset Digest Balances net native heldBy get put Backend Config L2State Exec)

set_option autoImplicit false

/-- How the ledger reads an account of the runtime. -/
structure Reading where
  digest : Account → Digest
  asset : Account → Option Asset

def Reading.account (r : Reading) (a : Account) : PanZk.Zkvm.SolanaSquared.Account :=
  .svm a.lamports ((r.asset a).map fun m => (m, (tokenBalance a).toNat)) (r.digest a)

theorem holds_net (r : Reading) (a : Account) (m : Asset) : net (r.account a).holds m =
    (if native = m then (a.lamports : Int) else 0) +
      match r.asset a with
      | none => 0
      | some b => if b = m then ((tokenBalance a).toNat : Int) else 0 := by
  unfold Reading.account
  cases r.asset a <;> simp only [Option.map_none, Option.map_some, PanZk.Zkvm.SolanaSquared.Account.holds, net] <;> omega

/-- The two accounts before a step, as its words have them. -/
structure Starts (w : Nat → BitVec 64) (a₀ a₁ : Account) : Prop where
  lam₀ : a₀.lamports = (w srcLampPreW).toNat
  lam₁ : a₁.lamports = (w dstLampPreW).toNat
  bal₀ : w kindW = 1#64 ∨ w kindW = 2#64 → tokenBalance a₀ = w srcBalPreW
  bal₁ : w kindW = 1#64 → tokenBalance a₁ = w dstBalPreW

/-- What the ledger needs of its reading across a step: a transfer's accounts keep one asset; a closed account's asset, if
any, is a token it holds none of, and the closed account reads as no token account; the destination of a close, and the
accounts of a System transfer, hold the tokens they held. -/
structure Reads (r : Reading) (w : Nat → BitVec 64) (a₀ a₁ b₀ b₁ : Account) : Prop where
  token : w kindW = 1#64 → r.asset a₁ = r.asset a₀ ∧ r.asset b₀ = r.asset a₀ ∧ r.asset b₁ = r.asset a₀
  system : w kindW = 0#64 → r.asset b₀ = r.asset a₀ ∧ tokenBalance b₀ = tokenBalance a₀
  close : w kindW = 2#64 → r.asset b₀ = none ∧ (w nativeW = 1#64 → r.asset a₀ = none)
  paid : w kindW = 0#64 ∨ w kindW = 2#64 → r.asset b₁ = r.asset a₁ ∧ tokenBalance b₁ = tokenBalance a₁

/-- **A step's accounts after hold what its accounts before held**, of every asset: System transfers, SPL Token transfers
and closes, wrapped SOL's included. -/
theorem step_balances {r : Reading} {w : Nat → BitVec 64} (sat : partialConservationStep.Sat w)
    (kinds : w kindW = 0#64 ∨ (w kindW = 1#64 ∧ w token2022W = 0#64 ∧ w nativeW = 0#64) ∨ w kindW = 2#64)
    (other : w selfW = 0#64) {a₀ a₁ b₀ b₁ : Account} (st : Starts w a₀ a₁) (rd : Reads r w a₀ a₁ b₀ b₁)
    (l₀ : b₀.lamports = (w srcLampPostW).toNat) (l₁ : b₁.lamports = (w dstLampPostW).toNat)
    (t₀ : w kindW = 1#64 → tokenBalance b₀ = w srcBalPostW) (t₁ : w kindW = 1#64 → tokenBalance b₁ = w dstBalPostW) (m : Asset) :
    net (r.account b₀).holds m + net (r.account b₁).holds m = net (r.account a₀).holds m + net (r.account a₁).holds m := by
  have S := partialConservationRows_sound sat
  have hself : w selfW ≠ 1#64 := by rw [other]; decide
  have mv : ∀ n, PartialConservation.moved w n = n := fun n => by unfold PartialConservation.moved; rw [ite_eq_right hself]
  have q₀ := S.srcLamports
  have q₁ := S.dstLamports
  have net_ := S.split
  -- Lamports.
  have lam : b₀.lamports + b₁.lamports = a₀.lamports + a₁.lamports := by
    rw [l₀, l₁, st.lam₀, st.lam₁]
    rcases kinds with k | ⟨k, t22, n⟩ | k
    · have t22 : w token2022W = 0#64 := S.bits.1.resolve_right fun o => by
        rcases S.modes.1 o with c | c <;> exact absurd (k.symm.trans c) (by decide)
      have fee : (w feeW).toNat = 0 := by rw [S.fee, S.rate.2 t22]; simp [transferFee]
      simp [lampOut, lampIn, k, mv] at q₀ q₁
      omega
    · simp [lampOut, lampIn, k, n] at q₀ q₁
      omega
    · simp [lampOut, lampIn, k] at q₀ q₁
      omega
  simp only [holds_net]
  -- Tokens.
  rcases kinds with k | ⟨k, t22, n⟩ | k
  · obtain ⟨e₀, v₀⟩ := rd.system k
    obtain ⟨e₁, v₁⟩ := rd.paid (.inl k)
    rw [e₀, e₁, v₀, v₁]
    split <;> omega
  · obtain ⟨e₁, f₀, f₁⟩ := rd.token k
    have fee : (w feeW).toNat = 0 := by rw [S.fee, S.rate.2 t22]; simp [transferFee]
    have s := S.srcBalance
    have d := S.dstBalance
    simp only [balOut, balIn, k, ite_true, mv] at s d
    rw [e₁, f₀, f₁, t₀ k, t₁ k, st.bal₀ (.inl k), st.bal₁ k]
    cases r.asset a₀ with
    | none => simp only []; split <;> omega
    | some b => simp only []; split <;> split <;> omega
  · obtain ⟨e₀, nat⟩ := rd.close k
    obtain ⟨e₁, v₁⟩ := rd.paid (.inr k)
    rw [e₀, e₁, v₁]
    have zero : (match r.asset a₀ with
        | none => (0 : Int)
        | some b => if b = m then ((tokenBalance a₀).toNat : Int) else 0) = 0 := by
      cases h : r.asset a₀ with
      | none => rfl
      | some b =>
        have n0 : w nativeW = 0#64 := S.bits.2.2.2.1.resolve_right fun o => by rw [nat o] at h; cases h
        simp only [st.bal₀ (.inr k), (S.closeEmpty k).2 n0]
        split <;> rfl
    rw [zero]
    dsimp only
    split <;> omega

private theorem not_ {x a b : BitVec 64} {C : Prop} (h : x = a) (ne : a ≠ b) : x = b → C := fun e => absurd (h.symm.trans e) ne
private theorem neither {x a b c : BitVec 64} {C : Prop} (h : x = a) (nb : a ≠ b) (nc : a ≠ c) : x = b ∨ x = c → C := fun e =>
  e.elim (not_ h nb) (not_ h nc)

/-- The words of a step sent as an instruction are the accounts' it names. -/
theorem starts_of_sent {env : ExecEnv} {w : Nat → BitVec 64} {t : TxnCtx} {instr : InstrInfo} {cu src dst : Nat}
    (s : SentAs env w t instr cu src dst) {a₀ a₁ : Account} (h₀ : t.accounts[src]? = some a₀) (h₁ : t.accounts[dst]? = some a₁) :
    Starts w a₀ a₁ := by
  cases s with
  | system p _ =>
    obtain rfl := Option.some.inj (p.acc₀.symm.trans h₀)
    obtain rfl := Option.some.inj (p.acc₁.symm.trans h₁)
    exact ⟨p.lam₀, p.lam₁, neither p.kind (by decide) (by decide), not_ p.kind (by decide)⟩
  | budget p _ =>
    obtain rfl := Option.some.inj (p.acc.symm.trans h₀)
    obtain rfl := Option.some.inj (p.acc.symm.trans h₁)
    exact ⟨p.srcLamports, p.dstLamports, neither p.kind (by decide) (by decide), not_ p.kind (by decide)⟩
  | transfer _ _ p _ _ _ _ call sw dw _ _ _ _ _ _ =>
    obtain rfl := Option.some.inj (call.acc₀.symm.trans h₀)
    obtain rfl := Option.some.inj (call.acc₁.symm.trans h₁)
    exact ⟨sw.lamports.trans (by rw [p.srcLamports]), dw.lamports.trans (by rw [p.dstLamports]),
      fun _ => (congrArg UInt64.toBitVec (sw.data 8 (by decide))).trans p.srcBalance.symm,
      fun _ => (congrArg UInt64.toBitVec (dw.data 8 (by decide))).trans p.dstBalance.symm⟩
  | transferChecked _ _ p _ _ _ _ _ call sw _ dw _ _ _ _ _ _ =>
    have count := call.count
    obtain rfl := Option.some.inj ((call.hacc 0 (by omega)).symm.trans h₀)
    obtain rfl := Option.some.inj ((call.hacc 2 (by omega)).symm.trans h₁)
    exact ⟨sw.lamports.trans (by rw [p.srcLamports]), dw.lamports.trans (by rw [p.dstLamports]),
      fun _ => (congrArg UInt64.toBitVec (sw.data 8 (by decide))).trans p.srcBalance.symm,
      fun _ => (congrArg UInt64.toBitVec (dw.data 8 (by decide))).trans p.dstBalance.symm⟩
  | close p _ =>
    have count := p.count
    obtain rfl := Option.some.inj ((p.hacc 0 (by omega)).symm.trans h₀)
    obtain rfl := Option.some.inj ((p.hacc 1 (by omega)).symm.trans h₁)
    exact ⟨p.lam₀, p.lam₁, fun _ => congrArg UInt64.toBitVec p.balance, not_ p.kind (by decide)⟩

variable {P : Type}

/-- Two writes that hold what the accounts held before are accepted. -/
theorem writes_apply {cfg : Config} {be : Backend P} {s : L2State} {tx : Digest} {k₀ k₁ : PanZk.Zkvm.SolanaSquared.Key} (ne : k₀ ≠ k₁)
    {r : Reading} {a₀ a₁ b₀ b₁ : Account} (g₀ : get k₀ s.accounts = some (r.account a₀)) (g₁ : get k₁ s.accounts = some (r.account a₁))
    (fresh : s.done.contains tx = false) (backed : PanZk.Zkvm.SolanaSquared.solvent s.vault = true) {ev : PanZk.Zkvm.SolanaSquared.Evidence P}
    (accepted : PanZk.Zkvm.SolanaSquared.evidenceOk be (PanZk.Zkvm.SolanaSquared.statementOf s
      ⟨tx, [(k₀, r.account b₀), (k₁, r.account b₁)], ev, [], [], 0⟩) ev = true)
    (sum : ∀ m, net (r.account b₀).holds m + net (r.account b₁).holds m = net (r.account a₀).holds m + net (r.account a₁).holds m) :
    PanZk.Zkvm.SolanaSquared.apply cfg be s (.exec ⟨tx, [(k₀, r.account b₀), (k₁, r.account b₁)], ev, [], [], 0⟩) =
      some { s with accounts := put k₁ (r.account b₁) (put k₀ (r.account b₀) s.accounts), done := tx :: s.done } := by
  have w₀ : PanZk.Zkvm.SolanaSquared.write cfg s.accounts k₀ (r.account b₀) =
      some (put k₀ (r.account b₀) s.accounts, (r.account b₀).holds ++ PanZk.Zkvm.SolanaSquared.neg (r.account a₀).holds) := by
    unfold PanZk.Zkvm.SolanaSquared.write; rw [g₀]; rfl
  have w₁ : PanZk.Zkvm.SolanaSquared.write cfg (put k₀ (r.account b₀) s.accounts) k₁ (r.account b₁) =
      some (put k₁ (r.account b₁) (put k₀ (r.account b₀) s.accounts),
        (r.account b₁).holds ++ PanZk.Zkvm.SolanaSquared.neg (r.account a₁).holds) := by
    unfold PanZk.Zkvm.SolanaSquared.write
    rw [PanZk.Zkvm.SolanaSquared.get_put, ite_eq_right ne, g₁]; rfl
  show PanZk.Zkvm.SolanaSquared.exec cfg be s _ = _
  unfold PanZk.Zkvm.SolanaSquared.exec
  simp only [fresh, accepted, Bool.or_true, Bool.not_true, Bool.false_eq_true, ite_false, PanZk.Zkvm.SolanaSquared.writeAll, w₀, w₁,
    PanZk.Zkvm.SolanaSquared.legAll, PanZk.Zkvm.SolanaSquared.amounts, PanZk.Zkvm.SolanaSquared.neg, PanZk.Zkvm.SolanaSquared.adjust,
    List.map_nil, List.foldl_nil, backed, Bool.and_true, Nat.add_zero]
  rw [ite_eq_left]
  refine List.all_eq_true.2 fun e _ => ?_
  rw [beq_iff_eq]
  have h := sum e.1
  simp only [PanZk.Zkvm.SolanaSquared.flow, PanZk.Zkvm.SolanaSquared.net_append, PanZk.Zkvm.SolanaSquared.amounts, List.flatMap_nil,
    List.map_nil, net]
  rw [show List.map (fun e => (e.fst, -e.snd)) (r.account a₀).holds = PanZk.Zkvm.SolanaSquared.neg (r.account a₀).holds from rfl,
    show List.map (fun e => (e.fst, -e.snd)) (r.account a₁).holds = PanZk.Zkvm.SolanaSquared.neg (r.account a₁).holds from rfl,
    PanZk.Zkvm.SolanaSquared.net_neg, PanZk.Zkvm.SolanaSquared.net_neg]
  split <;> omega

/-- **A satisfied conservation step enters the ledger as the runtime's execution of its instruction.** The step's words are
the instruction's (`sent`); the ledger holds the two accounts it names; the backend accepted the step's proof. Then the
runtime leaves two accounts `b₀`, `b₁` with every other as it was (`Settles`), and the kernel takes them as writes, with
nothing run. `reads`: the ledger's reading of the four accounts is consistent (`Reads`), a fact of their data. -/
theorem step_applies {env : ExecEnv} {w : Nat → BitVec 64} (sat : partialConservationStep.Sat w)
    (kinds : w kindW = 0#64 ∨ (w kindW = 1#64 ∧ w token2022W = 0#64 ∧ w nativeW = 0#64) ∨ w kindW = 2#64) (other : w selfW = 0#64)
    {t t₁ : TxnCtx} {instr : InstrInfo} {cu src dst : Nat} (sent : SentAs env w t instr cu src dst) (free : Nat)
    (push : t.push instr = .ok t₁) (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none)
    {a₀ a₁ : Account} (h₀ : t.accounts[src]? = some a₀) (h₁ : t.accounts[dst]? = some a₁)
    {cfg : Config} {be : Backend P} {s : L2State} {tx : Digest} {k₀ k₁ : PanZk.Zkvm.SolanaSquared.Key} (ne : k₀ ≠ k₁) {r : Reading}
    (g₀ : get k₀ s.accounts = some (r.account a₀)) (g₁ : get k₁ s.accounts = some (r.account a₁))
    (fresh : s.done.contains tx = false) (backed : PanZk.Zkvm.SolanaSquared.solvent s.vault = true) {proof : P} :
    ∃ b₀ b₁, Settles w t src dst (executeInstrN (free + 1) env t instr cu) ∧
      (executeInstrN (free + 1) env t instr cu).txn.accounts[src]? = some b₀ ∧
      (executeInstrN (free + 1) env t instr cu).txn.accounts[dst]? = some b₁ ∧
      (Reads r w a₀ a₁ b₀ b₁ →
        be.builtin (PanZk.Zkvm.SolanaSquared.statementOf s ⟨tx, [(k₀, r.account b₀), (k₁, r.account b₁)], .builtin proof, [], [], 0⟩) proof = true →
        PanZk.Zkvm.SolanaSquared.apply cfg be s (.exec ⟨tx, [(k₀, r.account b₀), (k₁, r.account b₁)], .builtin proof, [], [], 0⟩) =
          some { s with accounts := put k₁ (r.account b₁) (put k₀ (r.account b₀) s.accounts), done := tx :: s.done }) := by
  have st := step_is_execution sat sent free push noSysvar
  obtain ⟨b₀, e₀, l₀⟩ := Option.map_eq_some_iff.1 st.srcLamports
  obtain ⟨b₁, e₁, l₁⟩ := Option.map_eq_some_iff.1 st.dstLamports
  refine ⟨b₀, b₁, st, e₀, e₁, fun reads accepted => writes_apply ne g₀ g₁ fresh backed accepted ?_⟩
  exact step_balances sat kinds other (starts_of_sent sent h₀ h₁) reads l₀ l₁
    (fun k => by have := st.srcBalance k; rw [e₀] at this; exact Option.some.inj this)
    (fun k => by have := st.dstBalance k; rw [e₁] at this; exact Option.some.inj this)

end SolanaLift.SolanaSquared

#assert_std_axioms SolanaLift.SolanaSquared.step_balances SolanaLift.SolanaSquared.writes_apply SolanaLift.SolanaSquared.step_applies
