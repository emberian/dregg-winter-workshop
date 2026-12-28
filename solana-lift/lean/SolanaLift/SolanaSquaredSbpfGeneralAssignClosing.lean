-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralAssignBank
import SolanaLift.SolanaSquaredSbpfGeneralClosing
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAssignHandler

/-! An ordered System assignment in the general book. The posted input
supplies the actual keys and lifetime. We exclude a reserved payer,
a no-op and self-assignment. In particular, no signature check is inferred
from a signer bit. The inbox authenticates the message and its salt.
The initial root names the program, but Assign never loads its ELF.

The instruction runs for any native System account and environment.
A bank execution additionally needs the bank's own admission, status,
rent and account loading facts (Loaded). A Solana² lifetime need not be
a recent blockhash of an arbitrary Solana bank. -/

namespace SolanaLift.SolanaSquared.SbpfGeneral.Assign

open Svm PanZk.Zkvm PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared (Backend SvmStatement Config L2State Action Exec statementOf applyAll
  exec_clears ordered_in_turn clear_some get put writeAll write legAllCfg)
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked IsComp Word Dg Broken BookCfg wide feeW
  Good StateIn RootIn rootOf)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence
open PanZk.Zkvm.SolanaSquared.DeployedPrograms (Named Shown a_program_stays)
open SolanaLift.SolanaSquared.SbpfEvidence (pubkeyOfDg dgOfPubkey dgOfPubkey_pubkeyOfDg dgOfPubkey_zero)
open SolanaLift.Refine (executedOk)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel} {P : Type} {cfg : Config}
  {m : Heap} {p q : Word} {y inst root : Dg}

def request (a : Assignment.Visit H Q m sponge p y q) : Request :=
  ⟨pubkeyOfDg a.payer, pubkeyOfDg a.owner, pubkeyOfDg a.input.lifetime, a.lam.toNat⟩

def Eligible (r : Request) : Prop :=
  r.payer ∉ reservedKeys ∧ r.owner ≠ Pubkey.systemProgram ∧ r.owner ≠ r.payer

instance (r : Request) : Decidable (Eligible r) := by unfold Eligible; infer_instance

def domain (H : Comp) (Q : Asked) (sponge : SpongeRel) : AssignmentDomain H Q sponge :=
  fun _ _ _ _ _ _ a => Eligible (request a)

theorem from_words (a : Assignment.Visit H Q m sponge p y q) :
    (request a).message.staticKeys = #[pubkeyOfDg a.input.payer, Pubkey.systemProgram] ∧
    (request a).message.recentBlockhash = (pubkeyOfDg a.input.lifetime).bytes ∧
    (request a).message.instrs = #[⟨1, #[0], Bytes.le 4 1 ++ (pubkeyOfDg a.input.owner).bytes⟩] ∧
    System.decode (request a).instr.data = some (.assign (pubkeyOfDg a.owner)) := by
  rw [show a.input.payer = a.payer from a.payload.signer.symm,
    show a.input.owner = a.owner from a.payload.target.symm]
  exact ⟨rfl, rfl, rfl, decode _⟩

private theorem read_empty (H : Comp) (key : Dg) (n : Nat) (owner : Pubkey) :
    (readingOf H key none).account ⟨n, .empty, owner, false⟩ =
      .svm n none (wide (dataHashSpec (dgOfPubkey owner) (0, []))) := by
  simp [readingOf, Reading.account, dataHashSpec, tokenData, tokenLive,
    show ByteArray.empty.size = 0 from rfl, dataWords, SolanaLift.SolanaSquared.SbpfEvidence.bytesToWords]

theorem charged_once (r : Request) (sys : Account) :
    FeeCharged (r.table sys (r.balance + 5000)) (r.charged sys) 0 r.message.signatureFee := by
  refine ⟨⟨wallet (r.balance + 5000), rfl, by rw [r.fee]; change 5000 ≤ r.balance + 5000; omega,
    by rw [r.fee]; simp only [wallet, Nat.add_sub_cancel] <;> rfl⟩, ?_⟩
  intro j ne
  match j with
  | 0 => exact absurd rfl ne
  | 1 => rfl
  | k + 2 =>
    rw [Array.getElem?_eq_none (by change 2 ≤ k + 2; omega),
      Array.getElem?_eq_none (by change 2 ≤ k + 2; omega)]

/-- A theorem about the exact posted statement, using the same ordinary
account reading as the invoked program path. -/
structure Received (a : Assignment.Visit H Q m sponge p y q) (sv : SvmStatement) : Prop where
  rights : Eligible (request a)
  statement : sv = a.statement
  flags : (request a).locks = #[true, false] ∧
    (request a).instr.accounts = #[⟨0, 0, true, true⟩]
  owner : (request a).changed.owner = pubkeyOfDg a.owner
  data : (request a).changed.data = (wallet (request a).balance).data
  charged : ∀ sys, FeeCharged ((request a).table sys (a.lam.toNat + 5000))
    ((request a).charged sys) 0 sv.fee
  before : sv.before = [(wide a.payer, some ((readingOf H a.payer none).account
    (wallet (a.lam.toNat + 5000))))]
  after : sv.after = [(wide a.payer, (readingOf H a.payer none).account (request a).changed)]
  native : ∀ env (sys : Account), sys.owner = Pubkey.nativeLoader →
    executeTopLevel env ((request a).charged sys) (request a).instr 3000 0 =
      ⟨(request a).finished sys, 2850, .ok ()⟩
  bank : ∀ (b : Bank) (adm : Admitted) (sys : Account), (request a).Loaded b adm sys →
    executeTxn b (request a).message = .ok (executedOk b (request a).message adm
      a.lam.toNat ((request a).finished sys) 2850) ∧
    adm.before = #[wallet (a.lam.toNat + 5000), sys] ∧ adm.writable = #[true, false] ∧
    adm.budget.priorityFee = 0 ∧ (request a).message.signatureFee = sv.fee

theorem received (a : Assignment.Visit H Q m sponge p y q) (ok : Eligible (request a)) :
    Received a a.statement := by
  have flags := (request a).privileges ok.1
  obtain ⟨old, new, _, _, _⟩ := a.effects.statement
  refine ⟨ok, rfl, ⟨flags.1, by rw [flags.2.1]⟩, rfl, rfl, charged_once (request a),
    ?_, ?_, fun env sys h => (request a).top env sys h ok.1 ok.2.1 3000 (by decide),
    fun _ _ _ loaded => (request a).bank_run loaded ok.1 ok.2.1 a.effects.rent⟩
  · rw [Assignment.Witness.statement, old, wallet, read_empty,
      show dgOfPubkey Pubkey.systemProgram = Dg.zero from dgOfPubkey_zero]
  · rw [Assignment.Witness.statement, new]
    change _ = [(wide a.payer, (readingOf H a.payer none).account
      ⟨a.lam.toNat, .empty, pubkeyOfDg a.owner, false⟩)]
    rw [read_empty, dgOfPubkey_pubkeyOfDg]

/-- Native dispatch only reads the System account's loader here.
The top-level theorem quantifies over every such account. -/
def builtin : Account := ⟨1, .empty, Pubkey.nativeLoader, true⟩

def runCheck (env : ExecEnv) (a : Assignment.Visit H Q m sponge p y q) (sv : SvmStatement) : Bool :=
  let r := request a
  decide (Eligible r) &&
    let out := executeTopLevel env (r.charged builtin) r.instr 3000 0
    match out.result with
    | .ok () => decide (out.cu = 2850 ∧ sv.fee = r.message.signatureFee ∧
        sv.after = [(wide a.payer, (readingOf H a.payer none).account (acct out.txn 0))])
    | .error _ => false

theorem eligible_of_run {env : ExecEnv} {a : Assignment.Visit H Q m sponge p y q} {sv : SvmStatement}
    (check : runCheck env a sv = true) : Eligible (request a) :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp check).1

def handler (H : Comp) (Q : Asked) (sponge : SpongeRel)
    (env : ExecEnv) (inst root : Dg) (base : Backend P) :
    Backend (P ⊕ Assignment.Ticket H Q sponge) :=
  { Assignment.withHandler H Q sponge inst root base with
    ordered := fun sv proof => proof.elim (fun _ => false)
      (fun t => t.check inst root sv && runCheck env t.visit sv) }

theorem handler_iff {env : ExecEnv} {base : Backend P}
    (t : Assignment.Ticket H Q sponge) (sv : SvmStatement) :
    (handler H Q sponge env inst root base).ordered sv (.inr t) = true ↔
      inst = t.atInst ∧ root = t.atRoot ∧ Received t.visit sv := by
  change (t.check inst root sv && runCheck env t.visit sv) = true ↔ _
  rw [Bool.and_eq_true, t.check_iff]
  constructor
  · rintro ⟨⟨i, r, rfl⟩, check⟩
    exact ⟨i, r, received t.visit (eligible_of_run check)⟩
  · rintro ⟨i, r, result⟩
    refine ⟨⟨i, r, result.statement⟩, ?_⟩
    unfold runCheck
    dsimp only
    rw [Bool.and_eq_true]
    refine ⟨decide_eq_true result.rights, ?_⟩
    rw [result.native env builtin rfl]
    exact decide_eq_true ⟨rfl, by rw [result.statement]; rfl, result.after⟩

theorem refused {env : ExecEnv} {base : Backend P}
    (t : Assignment.Ticket H Q sponge) (sv : SvmStatement)
    (bad : (request t.visit).payer ∈ reservedKeys ∨ (request t.visit).owner = Pubkey.systemProgram ∨
      (request t.visit).owner = (request t.visit).payer ∨ root ≠ t.atRoot ∨ sv.fee ≠ 5000) :
    (handler H Q sponge env inst root base).ordered sv (.inr t) = false := by
  apply Bool.eq_false_iff.mpr
  intro checked
  obtain ⟨_, eq, ok⟩ := (handler_iff t sv).mp checked
  rcases bad with h | h | h | h | h
  · exact ok.rights.1 h
  · exact ok.rights.2.1 h
  · exact ok.rights.2.2 h
  · exact h eq
  · exact h (congrArg SvmStatement.fee ok.statement)

theorem accepts (envFor : Dg → Dg → ExecEnv) (base : Dg → Dg → Backend P) :
    AcceptsAssignments (domain H Q sponge)
      (fun i r => handler H Q sponge (envFor i r) i r (base i r)) := by
  intro mem i r ptr claim next a opened manifest ok
  let t : Assignment.Ticket H Q sponge := ⟨mem, i, r, ptr, claim, next, a, opened, manifest⟩
  exact ⟨.inr t, (handler_iff t a.statement).mpr ⟨rfl, rfl, received a ok⟩⟩

abbrev Proof (P : Type) (H : Comp) (Q : Asked) (sponge : SpongeRel) :=
  (P ⊕ Assignment.Ticket H Q sponge) ⊕ MarkedRun H Q sponge

noncomputable def receiver (H : Comp) (Q : Asked) (sponge : SpongeRel) (cfg : Config)
    (load : Loader) (env : ExecEnv) (inst root : Dg) (be : Backend P) :
    Backend (Proof P H Q sponge) :=
  let base := handler H Q sponge env inst root be
  withRefusals H Q cfg load (addAssignments (domain H Q sponge) inst root base
    (withMarkedRuns H Q sponge env inst root base))

variable {load : Loader} {env : ExecEnv} {be : Backend P}

/-- The actual receiver for slots 6 and 7. No assignment acceptance
premise. Other handlers and the failure loader keep their own contracts. -/
theorem joined {Says : Dg → (Nat → Word) → Prop} {ns : List Dg}
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg)
    (envFor : Dg → Dg → ExecEnv) (base : Dg → Dg → Backend P) (proof : P)
    (slots : ∀ j name S, 5 < j → j < 8 → ns[j]? = some name → Says name S →
      PublicReady (MarkedDomain H Q sponge envFor) (domain H Q sponge) load S) :
    PanZk.Zkvm.SolanaSquared.Closing.JoinedAt H Q
      (fun i r => receiver H Q sponge cfg load (envFor i r) i r (base i r)) Says ns :=
  joined_withPosted hs hp nb bc envFor
    (fun i r => handler H Q sponge (envFor i r) i r (base i r))
    (.inl proof) (accepts envFor base) slots

theorem ordered (a : Assignment.Visit H Q m sponge p y q)
    (opened : Deployment H Q m root) (manifest : Manifest m sponge inst)
    (ok : Eligible (request a)) :
    let t : Assignment.Ticket H Q sponge := ⟨m, inst, root, p, y, q, a, opened, manifest⟩
    (receiver H Q sponge cfg load env inst root be).ordered a.statement (.inl (.inr t)) = true ∧
    Received a a.statement := by
  let t : Assignment.Ticket H Q sponge := ⟨m, inst, root, p, y, q, a, opened, manifest⟩
  refine ⟨?_, received a ok⟩
  unfold receiver
  exact added_ordered.mpr (.inr ⟨.inr t, rfl, (handler_iff t a.statement).mpr
    ⟨rfl, rfl, received a ok⟩, m, p, y, q, a, opened, manifest, ok, rfl⟩)

private theorem splitAt {E : Type} {b : Backend E} {s mid last : L2State}
    {x : Exec E} {pre post : List (Action E)}
    (prefixRun : applyAll cfg b s pre = some mid)
    (all : applyAll cfg b s (pre ++ .exec x :: post) = some last) :
    ∃ after, PanZk.Zkvm.SolanaSquared.exec cfg b mid x = some after ∧
      applyAll cfg b after post = some last := by
  induction pre generalizing s with
  | nil =>
    cases prefixRun
    simp only [List.nil_append, applyAll] at all
    split at all
    · cases all
    · exact ⟨_, by assumption, all⟩
  | cons hd tl ih =>
    simp only [List.cons_append, applyAll] at prefixRun all
    split at prefixRun
    · cases prefixRun
    · rename_i s' step
      rw [step] at all
      exact ih prefixRun all

/-- The application changes the named wallet and charges exactly one
fee. It consumed the salt of this payload at the preceding inbox index. -/
theorem step {E : Type} {b : Backend E} {mid after : L2State} {x : Exec E} {proof : E}
    (bc : BookCfg H Q cfg) (a : Assignment.Visit H Q m sponge p y q)
    (statement : statementOf mid x = a.statement) (ord : x.evidence = .ordered proof)
    (writes : x.writes ≠ []) (run : PanZk.Zkvm.SolanaSquared.exec cfg b mid x = some after) :
    x.writes = [(wide a.payer, Assignment.given a.owner a.lam)] ∧
    get (wide a.payer) mid.accounts = some (PanZk.Zkvm.SolanaSquared.Book.wallet (a.lam + feeW)) ∧
    after.accounts = put (wide a.payer) (Assignment.given a.owner a.lam) mid.accounts ∧
    after.fees = mid.fees + 5000 ∧ x.tx = wide a.tx ∧ mid.slot = a.slot.toNat ∧
    ∃ d, 0 < mid.inbox ∧ cfg.deposits[mid.inbox - 1]? = some d ∧ d.call = some (wide a.salt) := by
  have ws : x.writes = [(wide a.payer, Assignment.given a.owner a.lam)] :=
    congrArg SvmStatement.after statement
  have tx : x.tx = wide a.tx := congrArg SvmStatement.tx statement
  have fee : x.fee = 5000 := congrArg SvmStatement.fee statement
  have noneCalled : x.legs.map (fun g => (g.key, g.commitment, g.deltas)) = [] :=
    congrArg SvmStatement.calls statement
  have legs := List.map_eq_nil_iff.mp noneCalled
  have old := congrArg SvmStatement.before statement
  simp only [statementOf, ws, List.map_cons, List.map_nil] at old
  have prior : get (wide a.payer) mid.accounts =
      some (PanZk.Zkvm.SolanaSquared.Book.wallet (a.lam + feeW)) := (Prod.mk.inj (List.cons.inj old).1).2
  have clear := (exec_clears run).2
  obtain ⟨d, salt, pos, last, call, bound⟩ := ordered_in_turn clear writes ord
  have hash := bc.salt a.salt Dg.zero [a.payer] a.effects.payload a.effects.names_in
  rw [tx, a.effects.transaction] at bound
  have same := Option.some.inj (bound.symm.trans hash)
  obtain ⟨_, _, l, _, l', changed, done, _, _, final⟩ := clear_some clear
  rw [ws] at changed
  simp only [writeAll, write, prior, PanZk.Zkvm.SolanaSquared.writable,
    Assignment.given, PanZk.Zkvm.SolanaSquared.isVk, PanZk.Zkvm.SolanaSquared.Book.wallet,
    Bool.not_false, Bool.and_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at changed
  rw [legs] at done
  have eq : l = l' := Option.some.inj done
  refine ⟨ws, prior, ?_, ?_, tx, congrArg SvmStatement.slot statement, d, pos, last,
    call.trans (congrArg some same)⟩
  · rw [final]; exact eq.symm.trans changed.1.symm
  · rw [final, fee]

/-- Assignment branch of applyAll_posted, at the state after precisely
the preceding actions. We use the submitted ticket itself, without
inferring equality of two payloads from their account hashes. The
selected name persists to that point unless a preceding action
showed authority under the deployment key. -/
theorem applied {s last : L2State} {pre post : List (Action (Proof P H Q sponge))}
    {x : Exec (Proof P H Q sponge)} {proof : P ⊕ Assignment.Ticket H Q sponge}
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge) (nb : ¬ Broken H Q)
    (bc : BookCfg H Q cfg) (good : Good s) (within : StateIn H Q s) (asked : RootIn H Q s)
    (ord : x.evidence = .ordered (.inl proof)) (writes : x.writes ≠ [])
    (all : applyAll cfg (receiver H Q sponge cfg load env inst (rootOf H s) be) s
      (pre ++ .exec x :: post) = some last) :
    let b := receiver H Q sponge cfg load env inst (rootOf H s) be
    ∃ mid after, applyAll cfg b s pre = some mid ∧
      PanZk.Zkvm.SolanaSquared.exec cfg b mid x = some after ∧ applyAll cfg b after post = some last ∧
      ∃ t : Assignment.Ticket H Q sponge, proof = .inr t ∧
        let a := t.visit
        let mem := t.mem
        Deployment H Q mem (rootOf H s) ∧ Manifest mem sponge inst ∧ Received a (statementOf mid x) ∧
        Named s.accounts (wide a.owner) (wide deployedKey) (wide (laterName mem a.image)) ∧
        (Named mid.accounts (wide a.owner) (wide deployedKey) (wide (laterName mem a.image)) ∨
          ∃ act ∈ pre, Shown b (wide a.owner) (wide deployedKey) act) ∧
        x.writes = [(wide a.payer, Assignment.given a.owner a.lam)] ∧
        get (wide a.payer) mid.accounts = some (PanZk.Zkvm.SolanaSquared.Book.wallet (a.lam + feeW)) ∧
        after.accounts = put (wide a.payer) (Assignment.given a.owner a.lam) mid.accounts ∧
        after.fees = mid.fees + 5000 ∧ x.tx = wide a.tx ∧ mid.slot = a.slot.toNat ∧
        ∃ d, 0 < mid.inbox ∧ cfg.deposits[mid.inbox - 1]? = some d ∧ d.call = some (wide a.salt) := by
  let base := handler H Q sponge env inst (rootOf H s) be
  obtain ⟨mid, earlier, accepted⟩ := applyAll_posted (A := domain H Q sponge)
    (be := base) (load := load) (env := env) (inst := inst) (root := rootOf H s) ord writes all
  obtain ⟨after, ran, later⟩ := splitAt earlier all
  rcases accepted with ⟨w, h, _⟩ | ⟨v, h, checked, _⟩
  · cases h
  cases Sum.inl.inj h
  cases proof with
  | inl orig => cases checked
  | inr t =>
    obtain ⟨i, r, result⟩ := (handler_iff (env := env) (base := be) (inst := inst)
      (root := rootOf H s) t (statementOf mid x)).mp checked
    have opened : Deployment H Q t.mem (rootOf H s) := by rw [r]; exact t.deployment
    have first := t.visit.owner_named hs hp opened nb good within asked
    exact ⟨mid, after, earlier, ran, later, t, rfl, opened, by rw [i]; exact t.manifest, result,
      first, a_program_stays pre earlier first, step bc t.visit result.statement ord writes ran⟩

#assert_std_axioms from_words charged_once received eligible_of_run handler_iff refused accepts joined ordered step applied

end SolanaLift.SolanaSquared.SbpfGeneral.Assign
