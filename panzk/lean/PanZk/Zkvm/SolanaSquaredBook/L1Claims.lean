-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Sound

/-!
# Claims the L1 program establishes itself

A proof of the step book names what it does not check by one digest. Off chain a receiver checks a bundle of statements with
their proofs (`settles_with_claims`). L1 is given no statement: a call holds evidence, the program finds out what the evidence
shows (`Call.finds`) and chains the digest of that (`established`). It settles a batch when the chain is the digest in the proof.

`l1_claims_chain_settles`: then some actions of the kernel take the vault's state to the header's, under the verifiers `l1Backend`,
which accept what the program saw and nothing else. No quorum is in the hypothesis. `corrupt_committee_cannot_settle_unverified_claim`
says it the other way about: a batch with one claim the calls did not establish is refused, whoever signed its header.

`Native` is what the program computes or asks the runtime for: the Ed25519 precompile, the digests of keys, a key's program run on a
state, the gates of a treasury's circuit evaluated on given wires, whether it has finished the check of a certificate about a floor and a
circuit, and a transaction's message carried out on the accounts given with it. What the last two of a treasury mean is
`SolanaSquaredBook/L1Vault`. The theorems hold for any such functions. That `carries` is
the runtime's own execution is a statement about the interpreter (`dsig_solana_wire::claim_run`) and is not made here; it is
compared with the executor of the sBPF book in tests.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-- Whose key it is: an Ed25519 signer's; a program's, with its circuit and owner; a treasury's, with its floor, its circuit and its owner. -/
inductive KeyOf where
  | signer (pk : Digest)
  | program (prog : Dg) (circuit owner : Digest)
  | vault (floor : Dg) (circuit owner : Digest)

/-- Who signs for it. -/
def KeyOf.owner : KeyOf → Digest
  | .signer pk => pk
  | .program _ _ owner => owner
  | .vault _ _ owner => owner

/-- What the program computes or is told by the runtime. `M` is a signed message with the accounts it names as they were. -/
structure Native (M : Type) where
  /-- The precompile accepted a signature by this key of this message. -/
  signs : Digest → Digest → Bool
  /-- The digest an account's verifier key goes by, and whether the program made it: it hashes the key of every call itself. -/
  vk : KeyOf → Dg
  made : KeyOf → Bool
  /-- The program with this digest, run on a state. -/
  runs : Dg → Nat → Option Nat
  /-- The gates of the circuit with this digest hold from one count to another on these wires: row by row the private ones and the output. -/
  satisfied : Digest → Nat → Nat → List (List Nat × Nat) → Bool
  /-- There is a finished check, under the key the instance names, of a certificate of the statement about the floor and the circuit with
  these digests. -/
  admitted : Dg → Digest → Bool
  /-- The commitment to a state. -/
  cell : Nat → Dg
  /-- What the holder of a key signs to consent to the change with this digest. -/
  consentTo : Dg → Digest
  /-- A message carried out: its transaction's digest, its fee and what it did. -/
  carries : M → Option (Dg × Word × List EvItem)
  /-- The same of a message without its signatures: its first item is `posted`, and the claim is one of a transaction that an entry of the queue
  opened, or of none. -/
  ordered : M → Option (Dg × Word × List EvItem)
  /-- L1 carried the message with this salt out, on the accounts that paths open under a root, with these lamports for the account that pays for it, and
  came to an instruction that it does not carry out. For an account, a path shows its place is taken or
  the instance has no Solana runtime (`ClaimRun.noAccounts`). -/
  stuck : M → Dg → Dg → Dg → Word → Word → Bool
  /-- There is a finished check, for accounts under the key with this digest, of a proof of the statement with this digest. -/
  proves : Dg → Dg → Bool

/-- `claim_run::stuck` after reading reason 7 (`NO_ACCOUNTS`). The Solana flag
comes from opening the claims account for the instance. No payload follows the
reason byte and the four claim blocks still carry `kAccount`. -/
def ClaimRun.noAccounts (solana remaining : UInt64) : Bool :=
  remaining == 0 && solana != 1

theorem ClaimRun.noAccounts_iff {solana remaining : UInt64} :
    noAccounts solana remaining = true ↔ remaining = 0 ∧ solana ≠ 1 := by
  simp [noAccounts]

/-- What L1 saw. -/
inductive Seen (M : Type) where
  | signer (pk : Digest)
  | program (prog : Dg) (circuit owner : Digest) (before after : Nat)
  | vault (floor : Dg) (circuit owner : Digest) (before after : Nat) (wires : List (List Nat × Nat))
  | tx (m : M)
  /-- A one-time signature, which the book itself checks. -/
  | oneTime (sig : Sig) (path : List Dg)
  /-- A finished check of a proof under the account's own key. -/
  | proof
  /-- The account of the transaction with this address signed it: with its own key, or a program for an address of its. -/
  | address (k : Dg)

variable {M : Type}

/-- The keys L1 reads. -/
def Seen.key : Seen M → Option KeyOf
  | .signer pk => some (.signer pk)
  | .program prog circuit owner _ _ => some (.program prog circuit owner)
  | .vault floor circuit owner _ _ _ => some (.vault floor circuit owner)
  | _ => none

open Classical in
/-- The kernel's verifiers as L1 has them. A leg under a program's key is the program's run, not a proof of a circuit, so the key refines
its program as its floor whatever its circuit is. A leg under a treasury's key is its circuit's gates evaluated, and moves out what the
count gained; its floor is the certificate's to show. -/
noncomputable def l1Backend (H : Comp) (Q : Asked) (N : Native M) (inst : Dg) : Backend (Seen M) where
  builtin _ _ := false
  bytecode st p := match p with
    | .tx m => decide (∃ tx fee items slot, N.carries m = some (tx, fee, items) ∧ st = stOf tx slot fee items)
    | _ => false
  ordered st p := match p with
    | .tx m => decide (∃ tx fee items slot, N.ordered m = some (tx, fee, items) ∧ st = stOf tx slot fee items)
    | _ => false
  leg vk st p := decide (∃ (tx key com : Dg) (d0 a d1 : Word) (before v : Dg) (nonce slot : Word), vk = wide v ∧
    st = legSt tx key com d0 a d1 before nonce slot ∧
    match p with
    | .signer pk => N.made (.signer pk) = true ∧ v = N.vk (.signer pk) ∧ N.signs pk (wide (chain H (legOf tx key com d0 a d1 before v inst nonce slot))) = true
    | .program prog circuit owner i o => N.made (.program prog circuit owner) = true ∧ v = N.vk (.program prog circuit owner) ∧ N.runs prog i = some o ∧ before = N.cell i ∧ com = N.cell o ∧
        N.signs owner (wide (chain H (legOf tx key com d0 a d1 before v inst nonce slot))) = true
    | .vault floor circuit owner i o ws => N.made (.vault floor circuit owner) = true ∧ v = N.vk (.vault floor circuit owner) ∧ N.satisfied circuit i o ws = true ∧ before = N.cell i ∧ com = N.cell o ∧
        (a = 0#64 ∧ d1 = 0#64 ∧ d0.toInt = (i : Int) - o) ∧ N.signs owner (wide (chain H (legOf tx key com d0 a d1 before v inst nonce slot))) = true
    | .oneTime ps path => ∃ u : Word, slot.toNat ≤ u.toNat ∧ SigOk H Q v nonce.toNat (chain H (legOf tx key com d0 a d1 before v inst nonce u)) ps path
    | .proof => N.proves v (chain H (legOf tx key com d0 a d1 before v inst nonce slot)) = true
    | .tx _ | .address _ => False)
  handover vk u key n next p := match p with
    | .oneTime ps path => decide (∃ (v k x : Dg) (m : Word), vk = wide v ∧ key = wide k ∧ next = wide x ∧ n = m.toNat ∧
        u = wide (chain H (handoverOf k x m)) ∧ SigOk H Q v m.toNat (chain H (changeOf H v k x m inst)) ps path)
    | p => decide (∃ k, Seen.key p = some k ∧ N.made k = true ∧ vk = wide (N.vk k) ∧ N.signs k.owner (N.consentTo (nar u)) = true)
  floor f vk p := match p with
    | .program prog circuit owner _ _ => decide (N.made (.program prog circuit owner) = true ∧ f = wide prog ∧ vk = wide (N.vk (.program prog circuit owner)))
    | .vault floor circuit owner _ _ _ =>
      decide (N.made (.vault floor circuit owner) = true ∧ f = wide floor ∧ vk = wide (N.vk (.vault floor circuit owner)) ∧ N.admitted floor circuit = true)
    | _ => false
  stuck r d p := match p with
    | .tx m => decide (∃ (root k s : Dg) (n kind : Word), r = wide root ∧ d = entryOf k s n kind ∧ N.stuck m root k s n kind = true)
    | _ => false

theorem l1Backend_sigs (N : Native M) (inst : Dg) : TakesSigs H Q (l1Backend H Q N inst) inst where
  leg tx key com d0 a d1 before vk nonce slot u ps path _ still h := ⟨.oneTime ps path, by
    classical
    exact decide_eq_true ⟨tx, key, com, d0, a, d1, before, vk, nonce, slot, rfl, rfl, u, still, h⟩⟩
  change vk key next n ps path _ _ h := ⟨.oneTime ps path, by
    classical
    exact decide_eq_true ⟨vk, key, next, n, rfl, rfl, rfl, rfl, rfl, h⟩⟩

/-- One call: evidence, and no statement of what it shows. -/
inductive Call (M : Type) where
  | leg (tx key com : Dg) (d0 a d1 : Word) (nonce slot : Word) (before : Dg) (pk : Digest)
  | programLeg (tx key : Dg) (d0 a d1 : Word) (nonce slot : Word) (prog : Dg) (circuit owner : Digest) (i o : Nat)
  | vaultLeg (tx key : Dg) (d0 a d1 : Word) (nonce slot : Word) (floor : Dg) (circuit owner : Digest) (i o : Nat)
      (wires : List (List Nat × Nat))
  /-- A leg under any key, by a finished check of a proof of it. -/
  | provenLeg (tx key com : Dg) (d0 a d1 : Word) (before vk : Dg) (nonce slot : Word)
  | consent (by_ : Seen M) (key next : Dg) (nonce : Word)
  | floor (prog : Dg) (circuit owner : Digest)
  | vaultFloor (floor : Dg) (circuit owner : Digest)
  | transaction (m : M) (slot : Word)
  /-- A message that nobody signed here, for a transaction that an entry of the queue opened. -/
  | order (m : M) (slot : Word)
  /-- An entry that does not stay in the state with a root. -/
  | stuck (m : M) (root k s : Dg) (n kind : Word)

/-- What the program finds a call to show, or `none`: it refuses. -/
def Call.finds (H : Comp) (N : Native M) (inst : Dg) : Call M → Option (Discharge (Seen M))
  | .leg tx key com d0 a d1 nonce slot before pk =>
    if N.made (.signer pk) = true ∧ N.signs pk (wide (chain H (legOf tx key com d0 a d1 before (N.vk (.signer pk)) inst nonce slot))) = true then
      some (.leg tx key com d0 a d1 before (N.vk (.signer pk)) nonce slot (.signer pk)) else none
  | .programLeg tx key d0 a d1 nonce slot prog circuit owner i o =>
    if N.made (.program prog circuit owner) = true ∧ N.runs prog i = some o ∧
        N.signs owner (wide (chain H (legOf tx key (N.cell o) d0 a d1 (N.cell i) (N.vk (.program prog circuit owner)) inst nonce slot))) = true then
      some (.leg tx key (N.cell o) d0 a d1 (N.cell i) (N.vk (.program prog circuit owner)) nonce slot (.program prog circuit owner i o)) else none
  | .vaultLeg tx key d0 a d1 nonce slot fl circuit owner i o ws =>
    if N.made (.vault fl circuit owner) = true ∧ N.satisfied circuit i o ws = true ∧ (a = 0#64 ∧ d1 = 0#64 ∧ d0.toInt = (i : Int) - o) ∧
        N.signs owner (wide (chain H (legOf tx key (N.cell o) d0 a d1 (N.cell i) (N.vk (.vault fl circuit owner)) inst nonce slot))) = true then
      some (.leg tx key (N.cell o) d0 a d1 (N.cell i) (N.vk (.vault fl circuit owner)) nonce slot (.vault fl circuit owner i o ws)) else none
  | .provenLeg tx key com d0 a d1 before vk nonce slot =>
    if N.proves vk (chain H (legOf tx key com d0 a d1 before vk inst nonce slot)) = true then
      some (.leg tx key com d0 a d1 before vk nonce slot .proof) else none
  | .consent p key next nonce =>
    match Seen.key p with
    | some k =>
      if N.made k = true ∧ N.signs k.owner (N.consentTo (chain H (handoverOf key next nonce))) = true then some (.consent (N.vk k) key next nonce p) else none
    | none => none
  | .floor prog circuit owner =>
    if N.made (.program prog circuit owner) = true then some (.floor prog (N.vk (.program prog circuit owner)) (.program prog circuit owner 0 0)) else none
  | .vaultFloor fl circuit owner =>
    if N.made (.vault fl circuit owner) = true ∧ N.admitted fl circuit = true then
      some (.floor fl (N.vk (.vault fl circuit owner)) (.vault fl circuit owner 0 0 [])) else none
  | .transaction m slot =>
    match N.carries m with
    | some (tx, fee, items) =>
      if ((items.filterMap EvItem.write?).map (·.1)).Nodup ∧ items.all EvItem.good = true ∧ orderedAs items (Evidence.bytecode (Seen.tx m)) = true then
        some (.evidence tx slot fee items (.bytecode (.tx m))) else none
    | none => none
  | .order m slot =>
    match N.ordered m with
    | some (tx, fee, items) =>
      if ((items.filterMap EvItem.write?).map (·.1)).Nodup ∧ items.all EvItem.good = true ∧ orderedAs items (Evidence.ordered (Seen.tx m)) = true then
        some (.evidence tx slot fee items (.ordered (.tx m))) else none
    | none => none
  | .stuck m root k s n kind => if N.stuck m root k s n kind = true then some (.stuck root k s n kind (.tx m)) else none

/-- **What a call shows holds**, for the verifiers that are L1's own sight. -/
theorem Call.finds_ok {N : Native M} {inst : Dg} {c : Call M} {d : Discharge (Seen M)} (h : c.finds H N inst = some d) :
    d.ok (H := H) (l1Backend H Q N inst) = true := by
  classical
  cases c with
  | leg tx key com d0 a d1 nonce slot before pk =>
    simp only [Call.finds] at h
    split at h
    · rename_i s; cases h
      exact decide_eq_true ⟨tx, key, com, d0, a, d1, before, _, nonce, slot, rfl, rfl, s.1, rfl, s.2⟩
    · cases h
  | programLeg tx key d0 a d1 nonce slot prog circuit owner i o =>
    simp only [Call.finds] at h
    split at h
    · rename_i s; cases h
      exact decide_eq_true ⟨tx, key, _, d0, a, d1, _, _, nonce, slot, rfl, rfl, s.1, rfl, s.2.1, rfl, rfl, s.2.2⟩
    · cases h
  | vaultLeg tx key d0 a d1 nonce slot fl circuit owner i o ws =>
    simp only [Call.finds] at h
    split at h
    · rename_i s; cases h
      exact decide_eq_true ⟨tx, key, _, d0, a, d1, _, _, nonce, slot, rfl, rfl, s.1, rfl, s.2.1, rfl, rfl, s.2.2.1, s.2.2.2⟩
    · cases h
  | provenLeg tx key com d0 a d1 before vk nonce slot =>
    simp only [Call.finds] at h
    split at h
    · rename_i s; cases h
      exact decide_eq_true ⟨tx, key, com, d0, a, d1, before, vk, nonce, slot, rfl, rfl, s⟩
    · cases h
  | consent p key next nonce =>
    simp only [Call.finds] at h
    split at h
    · rename_i k e
      split at h
      · rename_i s; cases h
        have all : ∃ q, Seen.key p = some q ∧ N.made q = true ∧ wide (N.vk k) = wide (N.vk q) ∧
          N.signs q.owner (N.consentTo (nar (wide (chain H (handoverOf key next nonce))))) = true := ⟨k, e, s.1, rfl, by rw [nar_wide]; exact s.2⟩
        cases p with
        | oneTime => cases e
        | _ => exact decide_eq_true all
      · cases h
    · cases h
  | floor prog circuit owner =>
    simp only [Call.finds] at h
    split at h
    · rename_i s; cases h
      exact decide_eq_true ⟨s, rfl, rfl⟩
    · cases h
  | vaultFloor fl circuit owner =>
    simp only [Call.finds] at h
    split at h
    · rename_i s; cases h
      exact decide_eq_true ⟨s.1, rfl, rfl, s.2⟩
    · cases h
  | transaction m slot =>
    simp only [Call.finds] at h
    split at h
    · rename_i tx fee items e
      split at h
      · rename_i g; cases h
        simp only [Discharge.ok, evidenceOk, l1Backend, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨g.1, g.2.1⟩, g.2.2⟩, tx, fee, items, slot, e, rfl⟩
      · cases h
    · cases h
  | order m slot =>
    simp only [Call.finds] at h
    split at h
    · rename_i tx fee items e
      split at h
      · rename_i g; cases h
        simp only [Discharge.ok, evidenceOk, l1Backend, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨g.1, g.2.1⟩, g.2.2⟩, tx, fee, items, slot, e, rfl⟩
      · cases h
    · cases h
  | stuck m root k s n kind =>
    simp only [Call.finds] at h
    split at h
    · rename_i g; cases h
      exact decide_eq_true ⟨root, k, s, n, kind, rfl, rfl, g⟩
    · cases h

/-- With reason 7 as the decoded native evidence, the live book can consume the
account and issue its indexed BACK in one action. Only the inbox advances.
The proof needs no fact about the prior contents of the account's place. -/
theorem ClaimRun.no_accounts_step {N : Native M} {c : Cx} {k back what : Dg} {n : Word}
    {solana : UInt64} (off : solana ≠ 1) (m : M)
    (decoded : N.stuck m (chain H (topBlocks H c)) k what n kAccount = noAccounts solana 0)
    (idle : c.op = 0#64) (room : c.inbox + 1#64 ≠ 0#64) (amount : n.toNat < lim) :
    let root := chain H (topBlocks H c)
    let claim := chain H (stuckOf root k what n kAccount)
    Step H All 17 c
      { claims := [claim], deposits := [⟨k, n, kAccount, carried H back what⟩],
        exits := [givenBack back n c.inbox], acts := 1 }
      { c with inbox := c.inbox + 1#64 } ∧
      Held H All (l1Backend H All N c.inst) c.inst claim := by
  intro root claim
  have found : (Call.stuck m root k what n kAccount).finds H N c.inst =
      some (.stuck root k what n kAccount (.tx m)) := by
    have ok : N.stuck m root k what n kAccount = true := decoded.trans (noAccounts_iff.mpr ⟨rfl, off⟩)
    exact if_pos ok
  exact ⟨.bounce c k back what n kAccount (.inr rfl) idle room amount trivial
      (chainIn_all _ _) (chainIn_all _ _) (chainIn_all _ _),
    _, .stuck root k what n kAccount (.tx m) (Call.finds_ok (Q := All) found), chainIn_all _ _, rfl⟩

/-- The statements the calls show, in order; `none` when one is refused. -/
def found (H : Comp) (N : Native M) (inst : Dg) : List (Call M) → Option (List (Discharge (Seen M)))
  | [] => some []
  | c :: cs => do return (← c.finds H N inst) :: (← found H N inst cs)

/-- The digest in the account of claims after the calls (`claim_run::Head::claims`), begun at `x`. -/
def established (H : Comp) (N : Native M) (inst : Dg) (x : Dg) : List (Call M) → Option Dg
  | [] => some x
  | c :: cs => do established H N inst (H x ((← c.finds H N inst).claim H inst)) cs

/-- **The account's digest is the chain of what was found**, one link a call. -/
theorem established_eq {N : Native M} {inst : Dg} : ∀ {cs : List (Call M)} {x y : Dg}, established H N inst x cs = some y →
    ∃ ds, found H N inst cs = some ds ∧ ds.length = cs.length ∧ y = chainFrom H x (ds.map (Discharge.claim H inst))
  | [], x, y, h => ⟨[], rfl, rfl, (Option.some.inj h).symm⟩
  | c :: cs, x, y, h => by
    simp only [established, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, e, h⟩ := h
    obtain ⟨ds, e', len, q⟩ := established_eq h
    exact ⟨d :: ds, by simp [found, e, e'], by simp [len], q⟩

theorem found_ok {N : Native M} {inst : Dg} : ∀ {cs : List (Call M)} {ds : List (Discharge (Seen M))}, found H N inst cs = some ds →
    ds.all (Discharge.ok (H := H) (l1Backend H Q N inst)) = true
  | [], ds, h => by cases h; rfl
  | c :: cs, ds, h => by
    simp only [found, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨d, e, ds', e', rfl⟩ := h
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨Call.finds_ok e, found_ok e'⟩

/-- L1 hashed the blocks of what the calls show. -/
def Hashing (H : Comp) (Q : Asked) (N : Native M) (inst : Dg) (cs : List (Call M)) : Prop :=
  ∀ ds, found H N inst cs = some ds → (∀ d ∈ ds, d.Hashed H Q inst) ∧ ChainIn H Q Dg.zero (ds.map (Discharge.claim H inst))

/-- What L1 has when it is asked to settle: who signed the header, the outputs of the proof it checked, and the account of claims beside
it. It settles when a quorum signed, and the proof leaves no claim or those the account established. -/
def settlesOnL1 (quorum : Nat) (signers : List Nat) (claims : Dg) (account : Option Dg) : Prop :=
  quorum ≤ signers.length ∧ (claims = Dg.zero ∨ account = some claims)

/-- **A batch L1 settles is the kernel's.** L1 checked a proof of the step book whose outputs name the claims `claims`, the deposits `ds`
and the exits `es`; it carried out the calls `cs`; and it settled. Then some `n` actions of the kernel take the vault's state to the one
under `post`, and what each action rests on is what L1 saw. Nothing is assumed of the signers. -/
theorem l1_claims_chain_settles {cfg : Config} (bc : BookCfg H Q cfg) (N : Native M) {pre inst post claims : Dg} {x : Left} (h : BookStep H Q pre inst post x)
    (hin : zeroAc.In H Q x) {n : Word} {ds es : List Crossing} (hd : ChainIn H Q Dg.zero (inBlocks ds)) (he : ChainIn H Q Dg.zero (outBlocks es))
    (outs : (zeroAc.after H x).words = n :: (claims.words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words)))
    {cs : List (Call M)} (hq : Hashing H Q N inst cs) {quorum : Nat} {signers : List Nat} (settled : settlesOnL1 quorum signers claims (established H N inst Dg.zero cs))
    {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (e : rootOf H s = pre) (nd : NextDeposits H Q cfg s.inbox ds) :
    Broken H Q ∨ ∃ (acts : List (Action (Seen M))) (s' : L2State), applyAll cfg (l1Backend H Q N inst) s acts = some s' ∧ Good s' ∧ StateIn H Q s' ∧
      RootIn H Q s' ∧ rootOf H s' = post ∧ w64 acts.length = n ∧ acts.flatMap exitsOf = es.map fun e => e.pays H := by
  haveI : Nonempty (Seen M) := ⟨.oneTime default []⟩
  rcases settled.2 with rfl | a
  · exact settles bc (l1Backend_sigs N inst) h hin hd he outs g w ri e nd
  · obtain ⟨bundle, f, _, rfl⟩ := established_eq a
    exact (settles_with_claims bc (l1Backend_sigs N inst) h hin (found_ok f) (hq _ f).1 (hq _ f).2 hd he outs g w ri e nd).imp id (·.2)

/-- **A corrupt committee settles no claim L1 did not establish.** Let the whole committee sign. If a batch's proof leaves a claim whose
statement does not hold for L1's own sight, L1 does not settle it, whatever calls are made: or two different blocks it hashed collide. -/
theorem corrupt_committee_cannot_settle_unverified_claim (N : Native M) {inst claims y : Dg} {x : Left} (hc : ChainIn H Q Dg.zero x.claims)
    (outs : claims = chain H x.claims) (m : y ∈ x.claims) (no : ¬ Held H Q (l1Backend H Q N inst) inst y) {cs : List (Call M)}
    (hq : Hashing H Q N inst cs) (quorum : Nat) (signers : List Nat) :
    Broken H Q ∨ ¬ settlesOnL1 quorum signers claims (established H N inst Dg.zero cs) := by
  by_cases nb : Broken H Q
  · exact .inl nb
  refine .inr fun st => ?_
  rcases st.2 with z | a
  · refine absurd (outs.symm.trans z) (chain_ne_zero nb hc ?_)
    rintro q; rw [q] at m; cases m
  · obtain ⟨bundle, f, _, q⟩ := established_eq a
    have e : x.claims = bundle.map (Discharge.claim H inst) := chain_eq nb hc (hq _ f).2 (outs.symm.trans q)
    rw [e] at m
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 m
    exact no (Discharge.held (List.all_eq_true.1 (found_ok f) d hd) ((hq _ f).1 d hd))

/-- **A theft the whole committee signs.** A batch claims that the transaction `tx` of the message `m` did `lie`. L1 carries `m` out and
finds it did something else. The claim is then not the one established, so with every member's signature, and with `m` shown, L1
refuses the batch. -/
#tooth tooth_committee_signs_a_false_write : ∀ (N : Native M) {inst tx : Dg} {fee slot : Word} {did lie : List EvItem} {m : M},
    N.carries m = some (tx, fee, did) → lie ≠ did → (∀ i ∈ lie, i.In H Q tx) → (∀ i ∈ did, i.In H Q tx) →
    ChainIn H Q Dg.zero (evBlocks H tx slot fee lie) → ChainIn H Q Dg.zero (evBlocks H tx slot fee did) →
    Q Dg.zero (chain H (evBlocks H tx slot fee lie)) → Q Dg.zero (chain H (evBlocks H tx slot fee did)) → ∀ (n : Nat),
    Broken H Q ∨ ¬ settlesOnL1 n (List.range n) (chain H [chain H (evBlocks H tx slot fee lie)])
      (established H N inst Dg.zero [.transaction m slot]) := by
  intro N inst tx fee slot did lie m c ne hl hd ql qd al ad n
  by_cases nb : Broken H Q
  · exact .inl nb
  refine .inr fun st => ?_
  rcases st.2 with z | a
  · exact chain_ne_zero (l := [_]) nb ⟨al, trivial⟩ (by simp) z
  · simp only [established, Call.finds, c, Option.bind_eq_bind] at a
    split at a
    · have a := Option.some.inj a
      have e := chain_eq (l := [chain H (evBlocks H tx slot fee did)]) (m := [chain H (evBlocks H tx slot fee lie)]) nb ⟨ad, trivial⟩ ⟨al, trivial⟩ a
      have e := chain_eq nb qd ql (List.cons.inj e).1
      simp only [evBlocks, List.cons.injEq, true_and] at e
      exact ne (items_inj nb hl hd (List.append_inj' e rfl).1.symm)
    · cases a

/-- **No signatures stand for a claim**: a proof that leaves one, beside no account of claims, is refused with the whole committee's. -/
#tooth tooth_a_quorum_is_no_evidence : ∀ {claims : Dg}, claims ≠ Dg.zero → ∀ n : Nat, ¬ settlesOnL1 n (List.range n) claims none :=
  fun ne _ st => st.2.elim ne (fun h => by cases h)

/-- And a batch with no claims asks for no account. -/
theorem a_quorum_and_no_claims (n : Nat) : settlesOnL1 n (List.range n) Dg.zero none := ⟨by simp, .inl rfl⟩

#assert_std_axioms ClaimRun.noAccounts_iff ClaimRun.no_accounts_step l1Backend_sigs Call.finds_ok established_eq found_ok l1_claims_chain_settles corrupt_committee_cannot_settle_unverified_claim
  tooth_committee_signs_a_false_write tooth_a_quorum_is_no_evidence a_quorum_and_no_claims

end PanZk.Zkvm.SolanaSquared.Book
