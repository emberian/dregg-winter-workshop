-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.PartialConservationSvm
import PanZk.Zkvm.SolanaSquaredL2

/-!
# The runtime's executions in SolanaSquared's ledger

`PanZk.Zkvm.SolanaSquared` keeps a Solana account as its lamports, its tokens and a digest of the rest, and takes an
action's writes only when they balance. `Reading` is how the ledger reads an account of the runtime: the digest, the asset
of a token account, the asset of a mint. Wrapped SOL's asset is none, its tokens being its lamports.

* `step_applies`: for a satisfied conservation step whose words are read off a transaction
  (`PartialConservation.SentAs`), the accounts `Svm.executeInstrN` leaves are writes the kernel accepts, so a transfer or
  a close of a built-in program enters the ledger with nothing run, as exactly what the runtime does.
* `writes_apply`: any number of accounts, beside legs of keys' accounts, exits and a fee.

Runs of bytecode are in `SolanaLift.SolanaSquaredRun`.
-/

namespace SolanaLift.SolanaSquared
open Svm SolanaLift.Refine SolanaLift.PartialConservation SolanaLift.Cpi
open PanZk.Zkvm.SolanaSquared (Asset Digest Balances Ledger Leg net net_append net_neg native neg heldBy get put putAll wrote isVk
  writable flow amounts ofDeltas adjust legAll solvent statementOf evidenceOk Backend Config L2State Exec)

set_option autoImplicit false

/-- How the ledger reads an account of the runtime. -/
structure Reading where
  digest : Account → Digest
  /-- The asset of a token account. -/
  asset : Account → Option Asset
  /-- The asset of a mint. -/
  mint : Account → Option Asset
  /-- Of an account's owner and data alone. -/
  blind : ∀ a l, digest { a with lamports := l } = digest a ∧ asset { a with lamports := l } = asset a ∧
    mint { a with lamports := l } = mint a

/-- The supply field of a mint's data. -/
def mintSupply (a : Account) : Nat := (Trjitt.Sbpf.readU64LE a.data 36).toNat

def Reading.account (r : Reading) (a : Account) : PanZk.Zkvm.SolanaSquared.Account :=
  match r.mint a with
  | some m => .mint a.lamports m (mintSupply a) (r.digest a)
  | none => .svm a.lamports ((r.asset a).map fun m => (m, (tokenBalance a).toNat)) (r.digest a)

/-- What an account holds beside its lamports. -/
def Reading.tokens (r : Reading) (a : Account) : Balances :=
  match r.mint a, r.asset a with
  | some m, _ => [(m, -(mintSupply a : Int))]
  | none, some b => [(b, ((tokenBalance a).toNat : Int))]
  | none, none => []

theorem Reading.tokens_blind (r : Reading) (a : Account) (l : Nat) : r.tokens { a with lamports := l } = r.tokens a := by
  unfold Reading.tokens
  rw [(r.blind a l).2.1, (r.blind a l).2.2]
  rfl

theorem holds_split (r : Reading) (a : Account) (m : Asset) :
    net (r.account a).holds m = (if native = m then (a.lamports : Int) else 0) + net (r.tokens a) m := by
  unfold Reading.account Reading.tokens
  cases r.mint a <;> cases r.asset a <;>
    simp only [Option.map_none, Option.map_some, PanZk.Zkvm.SolanaSquared.Account.holds, net]

theorem account_not_vk (r : Reading) (a : Account) : isVk (some (r.account a)) = false := by
  unfold Reading.account; cases r.mint a <;> rfl

theorem holds_net (r : Reading) {a : Account} (plain : r.mint a = none) (m : Asset) : net (r.account a).holds m =
    (if native = m then (a.lamports : Int) else 0) +
      match r.asset a with
      | none => 0
      | some b => if b = m then ((tokenBalance a).toNat : Int) else 0 := by
  rw [holds_split]
  unfold Reading.tokens
  rw [plain]
  cases r.asset a <;> simp only [net] <;> omega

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
  plain : r.mint a₀ = none ∧ r.mint a₁ = none ∧ r.mint b₀ = none ∧ r.mint b₁ = none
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
  obtain ⟨p₀, p₁, q₀', q₁'⟩ := rd.plain
  rw [holds_net r p₀, holds_net r p₁, holds_net r q₀', holds_net r q₁']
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

/-! ## Writes of any number of accounts -/

/-- The ledger has the account `a` at `k`; or it has none there and `a` holds nothing. -/
def InLedger (r : Reading) (l : Ledger) (k : PanZk.Zkvm.SolanaSquared.Key) (a : Account) : Prop :=
  get k l = some (r.account a) ∨ (get k l = none ∧ ∀ m, net (r.account a).holds m = 0)

theorem InLedger.held {r : Reading} {l : Ledger} {k : PanZk.Zkvm.SolanaSquared.Key} {a : Account} (h : InLedger r l k a) (m : Asset) :
    net (heldBy (get k l)) m = net (r.account a).holds m := by
  rcases h with h | ⟨h, z⟩
  · rw [h]; rfl
  · rw [h, z]; rfl

theorem InLedger.not_vk {r : Reading} {l : Ledger} {k : PanZk.Zkvm.SolanaSquared.Key} {a : Account} (h : InLedger r l k a) :
    isVk (get k l) = false := by
  rcases h with h | ⟨h, _⟩
  · rw [h]; exact account_not_vk r a
  · rw [h]; rfl

/-- An account an action changes: its address, and the account before and after. -/
abbrev Change := PanZk.Zkvm.SolanaSquared.Key × Account × Account

/-- The writes of changes. -/
def writesOf (r : Reading) (cs : List Change) : List (PanZk.Zkvm.SolanaSquared.Key × PanZk.Zkvm.SolanaSquared.Account) :=
  cs.map fun c => (c.1, r.account c.2.2)

/-- What the changes add to the accounts' holdings of `m`. -/
def gain (r : Reading) (cs : List Change) (m : Asset) : Int :=
  (cs.map fun c => net (r.account c.2.2).holds m - net (r.account c.2.1).holds m).sum

theorem net_wrote {r : Reading} {l : Ledger} (m : Asset) : ∀ (cs : List Change), (∀ c ∈ cs, InLedger r l c.1 c.2.1) →
    net (wrote l (writesOf r cs)) m = gain r cs m
  | [], _ => rfl
  | c :: cs, h => by
    have rest := net_wrote m cs fun x hx => h x (List.mem_cons_of_mem _ hx)
    show net (((r.account c.2.2).holds ++ neg (heldBy (get c.1 l))) ++ wrote l (writesOf r cs)) m = _
    rw [net_append, net_append, net_neg, (h c List.mem_cons_self).held, rest]
    simp only [gain, List.map_cons, List.sum_cons]
    omega

/-- **Changes that balance are accepted**: writes of any accounts all distinct, each as the ledger has it before, with
legs, exits and a fee such that of every asset nothing is made or lost. `turn` is `rfl` for all evidence but that of a message the queue ordered. -/
theorem writes_apply {cfg : Config} {be : Backend P} {s : L2State} {r : Reading} {cs : List Change} {e : Exec P} {l : Ledger}
    (writes : e.writes = writesOf r cs) (distinct : (cs.map (·.1)).Nodup) (before : ∀ c ∈ cs, InLedger r s.accounts c.1 c.2.1)
    (ok : ∀ c ∈ cs, writable cfg c.1 (r.account c.2.2) = true) (does : e.does cfg = true) (fresh : s.done.contains e.tx = false)
    (accepted : evidenceOk be (statementOf s e) e.evidence = true) (turn : PanZk.Zkvm.SolanaSquared.inTurn cfg s e.tx e.evidence = true)
    (legs : legAll be e.tx s.slot (putAll s.accounts (writesOf r cs)) e.legs = some l)
    (even : ∀ m, gain r cs m + net (e.legs.flatMap fun g => ofDeltas g.deltas) m + net (amounts e.exits) m +
      (if native = m then (e.fee : Int) else 0) = 0)
    (backed : solvent (adjust s.vault (neg (amounts (cfg.paid e.exits)))) = true) :
    PanZk.Zkvm.SolanaSquared.apply cfg be s (.exec e) = some { s with
      accounts := l, vault := adjust s.vault (neg (amounts (cfg.paid e.exits))), fees := s.fees + e.fee, done := e.tx :: s.done } := by
  refine PanZk.Zkvm.SolanaSquared.exec_accepts does fresh (.inr accepted) ?_ ?_ (by rw [writes]; exact legs) (fun m => ?_) backed (.inr turn)
  · rw [writes, writesOf, List.map_map]; exact distinct
  · intro w hw
    rw [writes] at hw
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hw
    exact ⟨ok c hc, (before c hc).not_vk⟩
  · have g := net_wrote (l := s.accounts) m cs before
    have h := even m
    simp only [flow, net_append, writes, g, net]
    omega

/-- An action's accounts take part when every account its transaction names is one it writes or has a leg of. -/
theorem does_of_names {cfg : Config} {e : Exec P} {ks : List PanZk.Zkvm.SolanaSquared.Key} (some_ : e.writes ≠ [])
    (names : cfg.names e.tx = some ks) (mine : ∀ k ∈ ks, k ∈ e.writes.map (·.1) ∨ k ∈ e.legs.map (·.key)) : e.does cfg = true := by
  unfold PanZk.Zkvm.SolanaSquared.Exec.does PanZk.Zkvm.SolanaSquared.Exec.touches
  rw [names, Bool.and_eq_true]
  refine ⟨?_, List.all_eq_true.2 fun k m => List.contains_iff_mem.2 (List.mem_append.2 (mine k m))⟩
  cases h : e.writes with
  | nil => exact absurd h some_
  | cons _ _ => rfl

/-- An account an instruction names and leaves as it was: its position, its address, the account. -/
abbrev Kept := Nat × PanZk.Zkvm.SolanaSquared.Key × Account

theorem gain_kept (r : Reading) (m : Asset) : ∀ kept : List Kept, gain r (kept.map fun x => (x.2.1, x.2.2, x.2.2)) m = 0
  | [] => rfl
  | x :: kept => by
    have h := gain_kept r m kept
    simp only [gain, List.map_cons, List.sum_cons] at h ⊢
    omega

/-- **A satisfied conservation step enters the ledger as the runtime's execution of its instruction.** The step's words are
the instruction's (`sent`); the ledger holds the two accounts it moves between, and the others its transaction names
(`kept`: a mint, an authority); the backend accepted the step's proof. Then the runtime leaves two accounts `b₀`, `b₁` with
every other as it was (`Settles`), and the kernel takes them as writes, with nothing run. `reads`: the ledger's reading of
the four accounts is consistent (`Reads`), a fact of their data. -/
theorem step_applies {env : ExecEnv} {w : Nat → BitVec 64} (sat : partialConservationStep.Sat w)
    (kinds : w kindW = 0#64 ∨ (w kindW = 1#64 ∧ w token2022W = 0#64 ∧ w nativeW = 0#64) ∨ w kindW = 2#64) (other : w selfW = 0#64)
    {t t₁ : TxnCtx} {instr : InstrInfo} {cu src dst : Nat} (sent : SentAs env w t instr cu src dst) (free : Nat)
    (push : t.push instr = .ok t₁) (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none)
    {a₀ a₁ : Account} (h₀ : t.accounts[src]? = some a₀) (h₁ : t.accounts[dst]? = some a₁)
    {cfg : Config} {be : Backend P} {s : L2State} {tx : Digest} {k₀ k₁ : PanZk.Zkvm.SolanaSquared.Key} {r : Reading} {kept : List Kept}
    (at_ : ∀ x ∈ kept, x.1 ≠ src ∧ x.1 ≠ dst ∧ t.accounts[x.1]? = some x.2.2) (distinct : (k₀ :: k₁ :: kept.map (·.2.1)).Nodup)
    (g₀ : get k₀ s.accounts = some (r.account a₀)) (g₁ : get k₁ s.accounts = some (r.account a₁))
    (gk : ∀ x ∈ kept, get x.2.1 s.accounts = some (r.account x.2.2) ∧ writable cfg x.2.1 (r.account x.2.2) = true)
    {ks : List PanZk.Zkvm.SolanaSquared.Key} (names : cfg.names tx = some ks) (mine : ∀ k ∈ ks, k ∈ k₀ :: k₁ :: kept.map (·.2.1))
    (fresh : s.done.contains tx = false) (backed : solvent s.vault = true) {proof : P} :
    ∃ b₀ b₁, Settles w t src dst (executeInstrN (free + 1) env t instr cu) ∧
      (executeInstrN (free + 1) env t instr cu).txn.accounts[src]? = some b₀ ∧
      (executeInstrN (free + 1) env t instr cu).txn.accounts[dst]? = some b₁ ∧
      (∀ x ∈ kept, (executeInstrN (free + 1) env t instr cu).txn.accounts[x.1]? = some x.2.2) ∧
      (Reads r w a₀ a₁ b₀ b₁ →
        let ws := writesOf r ((k₀, a₀, b₀) :: (k₁, a₁, b₁) :: kept.map fun x => (x.2.1, x.2.2, x.2.2))
        be.builtin (statementOf s ⟨tx, ws, .builtin proof, [], [], 0⟩) proof = true →
        PanZk.Zkvm.SolanaSquared.apply cfg be s (.exec ⟨tx, ws, .builtin proof, [], [], 0⟩) =
          some { s with accounts := putAll s.accounts ws, done := tx :: s.done }) := by
  have st := step_is_execution sat sent free push noSysvar
  obtain ⟨b₀, e₀, l₀⟩ := Option.map_eq_some_iff.1 st.srcLamports
  obtain ⟨b₁, e₁, l₁⟩ := Option.map_eq_some_iff.1 st.dstLamports
  refine ⟨b₀, b₁, st, e₀, e₁, fun x hx => (st.others _ (at_ x hx).1 (at_ x hx).2.1).trans (at_ x hx).2.2, fun reads => ?_⟩
  intro ws accepted
  have sum := step_balances sat kinds other (starts_of_sent sent h₀ h₁) reads l₀ l₁
    (fun k => by have := st.srcBalance k; rw [e₀] at this; exact Option.some.inj this)
    (fun k => by have := st.dstBalance k; rw [e₁] at this; exact Option.some.inj this)
  have keys : ((k₀, a₀, b₀) :: (k₁, a₁, b₁) :: kept.map fun x => (x.2.1, x.2.2, x.2.2) : List Change).map (·.1) =
      k₀ :: k₁ :: kept.map (·.2.1) := by simp [List.map_map, Function.comp_def]
  have svm : ∀ {k : PanZk.Zkvm.SolanaSquared.Key} {b : Account}, r.mint b = none → writable cfg k (r.account b) = true := fun h => by
    unfold Reading.account; rw [h]; rfl
  have applied := writes_apply (cfg := cfg) (be := be) (s := s) (r := r) (e := ⟨tx, ws, .builtin proof, [], [], 0⟩) rfl (keys ▸ distinct)
    (fun c hc => by
      rcases List.mem_cons.1 hc with rfl | hc
      · exact .inl g₀
      rcases List.mem_cons.1 hc with rfl | hc
      · exact .inl g₁
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
      exact .inl (gk x hx).1)
    (fun c hc => by
      rcases List.mem_cons.1 hc with rfl | hc
      · exact svm reads.plain.2.2.1
      rcases List.mem_cons.1 hc with rfl | hc
      · exact svm reads.plain.2.2.2
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
      exact (gk x hx).2)
    (does_of_names (List.cons_ne_nil _ _) names fun k m => .inl (by
      show k ∈ (writesOf r _).map (·.1)
      rw [writesOf, List.map_map]; exact keys ▸ mine k m))
    fresh accepted rfl rfl
    (fun m => by
      have k := gain_kept r m kept
      have h := sum m
      simp only [gain, List.map_cons, List.sum_cons, List.flatMap_nil, amounts, List.map_nil, net] at k ⊢
      split <;> omega)
    backed
  exact applied

end SolanaLift.SolanaSquared

#assert_std_axioms SolanaLift.SolanaSquared.step_balances SolanaLift.SolanaSquared.writes_apply SolanaLift.SolanaSquared.step_applies
