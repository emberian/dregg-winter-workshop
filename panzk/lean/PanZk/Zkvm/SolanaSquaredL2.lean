-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.FixedPointSemVmSpec
import PanZk.Bushel.Spec
import PanZk.ZkLean.VkRefinement
import Dsig.Tactics.KernelDecide

/-!
# SolanaSquared: one ledger of Solana accounts and accounts with their own verifier keys

The state (`L2State`) is a ledger whose accounts are Solana's (`svm`, `mint`) or a `VkAccount`: a verifier key anyone
may choose, a commitment only proofs under that key change, balances (`port`) the kernel keeps, and optionally the
digest of an upgrade floor. Beside it are the registered keys, the L1 bridge vault's balances, fees held, the L1
deposits taken in, the transactions done, and the slot.

`apply` is the kernel: one total function, which a recursion's leaf proves and the L1 court re-executes. One `Exec`
carries every way to act, cleared together:

* `writes`, accounts of the ledger after instructions of Solana programs. The evidence says how they were
  established: conservation steps of the built-in programs with nothing run (`SolanaLift.PartialConservationSvm`), or
  runs of bytecode whose invocations are joined (`SolanaLift.SbpfZkExec.invoking_refines`);
* `legs`, updates of `VkAccount`s: each a proof under the account's own key of a statement naming the transaction,
  the account, its nonce, its commitments before and after and the assets it moves. An intent cleared against
  several cells is legs alone; a Solana program that calls a `VkAccount` is writes and legs;
* `exits`, what leaves to L1.

**What the theorems say, and what they need.**

* `solanaSquared_zero_inflation`: over any batch, of each asset, what the ledger holds changes by what the vault took
  in less what it paid out. It holds **for every backend**, one that accepts every proof included: the kernel computes
  what each account holds, before and after, and refuses an action that does not balance. A key's owner can prove
  anything about its own state and mints nothing. `solanaSquared_bridged`: for an asset of the bridge no account of the
  ledger is a mint, so holdings are backed by the vault one for one. A mint of the ledger's own counts its supply as a
  debt, so its asset's holdings grow by what its program issues.
* `vkAccount_needs_its_key`: a `VkAccount` changes only by a proof under its own key, an upgrade, or a deposit to it.
* `solanaSquared_upgrade_preserves_floor`: an account with a floor keeps it, and every update it ever takes is one the
  floor allows, across upgrades, given that an accepted floor proof is true (`FloorSound`). `floorHolds_of_admits` is
  that fact for a floor that is a canonical program and a key whose circuit is admitted for it (`VkAdmits`).
* `solanaSquared_court_never_slashes_honest`: the L1 court re-executes one step of a claimed trace on an opened state.
  A trace of kernel steps is never refuted, or two states are exhibited with one commitment; a claim that is not
  such a trace is refuted at some step (`court_refutes_false`). `proven_claim_unrefuted` gives the first for the trace a
  verified recursion proves (`fixed_point_semvm_verifier_sound`), and `honest_bond_never_falls` says what a proposer's
  bond does under any list of challenges.
-/

namespace PanZk.Zkvm.SolanaSquared

open PanZk.Bushel (DeltaVec AssetDelta)

set_option autoImplicit false

/-! ## Balances -/

/-- Commitments, addresses and keys are 50-byte digests; assets have the 64-bit ids of their registration. -/
abbrev Digest := Dsig.Digest50
abbrev Key := Dsig.Digest50
abbrev Asset := PanZk.Bushel.AssetId

/-- Lamports. -/
def native : Asset := 0#64

/-- Amounts of assets. Entries of one asset add up. -/
abbrev Balances := List (Asset × Int)

/-- How much of `a`. -/
def net : Balances → Asset → Int
  | [], _ => 0
  | (b, n) :: l, a => (if b = a then n else 0) + net l a

theorem net_append (x y : Balances) (a : Asset) : net (x ++ y) a = net x a + net y a := by
  induction x with
  | nil => simp [net]
  | cons e x ih => obtain ⟨b, n⟩ := e; simp only [List.cons_append, net, ih]; omega

def neg (x : Balances) : Balances := x.map fun e => (e.1, -e.2)

theorem net_neg (x : Balances) (a : Asset) : net (neg x) a = -net x a := by
  induction x with
  | nil => rfl
  | cons e x ih =>
    obtain ⟨b, n⟩ := e
    show (if b = a then -n else 0) + net (neg x) a = -((if b = a then n else 0) + net x a)
    rw [ih]; split <;> omega

/-- Every asset adds up to nothing. -/
def balanced (x : Balances) : Bool := x.all fun e => net x e.1 == 0

theorem balanced_net {x : Balances} (h : balanced x = true) (a : Asset) : net x a = 0 := by
  by_cases m : ∃ e ∈ x, e.1 = a
  · obtain ⟨e, he, rfl⟩ := m
    exact eq_of_beq (List.all_eq_true.1 h e he)
  · have : ∀ y : Balances, (∀ e ∈ y, e.1 ≠ a) → net y a = 0 := by
      intro y
      induction y with
      | nil => intro _; rfl
      | cons e y ih =>
        obtain ⟨b, n⟩ := e
        intro hy
        rw [net, ih fun e he => hy e (List.mem_cons_of_mem _ he), if_neg (hy (b, n) List.mem_cons_self)]; rfl
    exact this x fun e he q => m ⟨e, he, q⟩

/-- Add `n` of `a`. -/
def bump (a : Asset) (n : Int) : Balances → Balances
  | [] => [(a, n)]
  | (b, m) :: l => if b = a then (b, m + n) :: l else (b, m) :: bump a n l

theorem net_bump (a : Asset) (n : Int) (c : Asset) : ∀ l, net (bump a n l) c = net l c + if a = c then n else 0
  | [] => by simp [bump, net]
  | (b, m) :: l => by
    unfold bump
    split
    · rename_i h; subst h; simp only [net]; split <;> omega
    · simp only [net, net_bump a n c l]; omega

/-- A leg's asset movements as amounts. -/
def ofDeltas (ds : DeltaVec) : Balances := ds.map fun d => (d.asset, d.delta.toInt)

theorem net_ofDeltas (ds : DeltaVec) (a : Asset) : net (ofDeltas ds) a = DeltaVec.net ds a := by
  induction ds with
  | nil => rfl
  | cons d ds ih => show (if d.asset = a then d.delta.toInt else 0) + net (ofDeltas ds) a = _; rw [ih]; rfl

def adjust (port : Balances) (x : Balances) : Balances := x.foldl (fun p e => bump e.1 e.2 p) port

theorem net_adjust (a : Asset) : ∀ (x port : Balances), net (adjust port x) a = net port a + net x a
  | [], port => by simp [adjust, net]
  | (b, n) :: x, port => by
    show net (adjust (bump b n port) x) a = _
    rw [net_adjust a x, net_bump]; simp only [net]; omega

/-! ## The state -/

/-- An account that is a verifier key's. -/
structure VkAccount where
  vk : Digest
  /-- What every key this account ever has must refine. -/
  floor : Option Digest
  commitment : Digest
  port : Balances
  nonce : Nat
  deriving DecidableEq, Repr

inductive Account where
  /-- A Solana account: its lamports, its tokens when it is a token account, and the digest of its owner and data. A
  wrapped SOL account's tokens are its lamports and are not counted twice: it is given with none. -/
  | svm (lamports : Nat) (token : Option (Asset × Nat)) (data : Digest)
  /-- A mint of the ledger's own. -/
  | mint (lamports : Nat) (asset : Asset) (supply : Nat) (data : Digest)
  | vk (v : VkAccount)
  deriving DecidableEq, Repr

/-- What an account holds. A mint owes its supply. -/
def Account.holds : Account → Balances
  | .svm l none _ => [(native, (l : Int))]
  | .svm l (some (a, n)) _ => [(native, (l : Int)), (a, (n : Int))]
  | .mint l b s _ => [(native, (l : Int)), (b, -(s : Int))]
  | .vk v => v.port

abbrev Ledger := List (Key × Account)

def get (k : Key) : Ledger → Option Account
  | [] => none
  | (j, a) :: l => if j = k then some a else get k l

def put (k : Key) (v : Account) : Ledger → Ledger
  | [] => [(k, v)]
  | (j, a) :: l => if j = k then (k, v) :: l else (j, a) :: put k v l

def held (l : Ledger) : Balances := l.flatMap fun e => e.2.holds

def heldBy (o : Option Account) : Balances := (o.map Account.holds).getD []

theorem get_put (k : Key) (v : Account) (j : Key) : ∀ l, get j (put k v l) = if k = j then some v else get j l
  | [] => by simp only [put, get]
  | (i, a) :: l => by
    unfold put
    split
    · rename_i h; subst h; simp only [get]; split <;> rfl
    · rename_i h
      simp only [get, get_put k v j l]
      split
      · rename_i e; subst e; rw [if_neg (Ne.symm h)]
      · rfl

theorem held_put (k : Key) (v : Account) (a : Asset) : ∀ l,
    net (held (put k v l)) a = net (held l) a - net (heldBy (get k l)) a + net (v.holds) a
  | [] => by simp [put, held, get, heldBy, net]
  | (j, x) :: l => by
    have cons : ∀ (e : Key × Account) (m : Ledger), net (held (e :: m)) a = net (e.2.holds) a + net (held m) a :=
      fun e m => by show net (e.2.holds ++ held m) a = _; rw [net_append]
    unfold put
    split
    · rename_i h; subst h
      rw [cons, cons]; simp only [get, ite_true, heldBy, Option.map_some, Option.getD_some]; omega
    · rename_i h
      rw [cons, cons, held_put k v a l]; simp only [get, if_neg h]; omega

structure L2State where
  accounts : Ledger
  /-- Keys anyone registered. -/
  registry : List Digest
  /-- The L1 bridge vault's balances. -/
  vault : Balances
  /-- Lamports of fees the proposers have not drawn. -/
  fees : Nat
  /-- How many of L1's deposits were taken in. -/
  inbox : Nat
  /-- Transactions done. -/
  done : List Digest
  /-- The `$DREGG` the proposers bonded. The court moves it (`settle`), not the kernel. -/
  bondPool : Nat
  slot : Nat
  deriving DecidableEq, Repr

/-- What the ledger holds of an asset. -/
def supply (s : L2State) (a : Asset) : Int := net (held s.accounts) a + if native = a then (s.fees : Int) else 0

/-! ## Actions -/

/-- A deposit L1 recorded. -/
structure Deposit where
  asset : Asset
  amount : Nat
  to : Key
  deriving DecidableEq, Repr

structure Config where
  /-- Assets that come from L1. -/
  bridged : Asset → Bool
  /-- The asset id a mint's address was registered with. -/
  assetOf : Key → Asset
  /-- L1's deposits, in order. -/
  deposits : List Deposit
  /-- The digest of an account of the System program without data. -/
  empty : Digest

variable {P : Type}

/-- An update of a `VkAccount`. -/
structure Leg (P : Type) where
  key : Key
  commitment : Digest
  deltas : DeltaVec
  proof : P

/-- What a leg's proof states: the public words of a proof under the account's key. -/
structure LegStatement where
  tx : Digest
  key : Key
  nonce : Nat
  slot : Nat
  before : Digest
  after : Digest
  deltas : DeltaVec

/-- How the Solana accounts an action writes were established. -/
inductive Evidence (P : Type) where
  /-- Conservation steps of the built-in programs. Nothing was run. -/
  | builtin (proof : P)
  /-- Runs of deployed bytecode, their invocations joined. -/
  | bytecode (proof : P)

structure Exec (P : Type) where
  tx : Digest
  writes : List (Key × Account)
  evidence : Evidence P
  legs : List (Leg P)
  /-- What leaves to L1. -/
  exits : List (Asset × Nat)
  fee : Nat

/-- What the evidence for an action's writes states: the accounts before and after, what the transaction asked of
`VkAccount`s, what left and the fee. -/
structure SvmStatement where
  tx : Digest
  slot : Nat
  before : List (Key × Option Account)
  after : List (Key × Account)
  calls : List (Key × Digest × DeltaVec)
  exits : List (Asset × Nat)
  fee : Nat

inductive Action (P : Type) where
  | exec (e : Exec P)
  /-- Any key may be registered. -/
  | register (vk : Digest)
  /-- A new `VkAccount`, empty. With a floor, a proof that its key refines it. -/
  | create (key : Key) (vk : Digest) (floor : Option Digest) (commitment : Digest) (admission : P)
  /-- A new key for an account: authorized by a leg under the present one, and admitted by the floor. -/
  | upgrade (tx : Digest) (key : Key) (vk : Digest) (auth : P) (admission : P)
  /-- The next deposit of L1's queue. -/
  | deposit
  | tick

/-- The verifiers the kernel calls. -/
structure Backend (P : Type) where
  builtin : SvmStatement → P → Bool
  bytecode : SvmStatement → P → Bool
  /-- A proof under a user's key. -/
  leg : Digest → LegStatement → P → Bool
  /-- The present key agrees to the next one: transaction, account, nonce, next key. -/
  handover : Digest → Digest → Key → Nat → Digest → P → Bool
  /-- A proof that a key refines a floor. -/
  floor : Digest → Digest → P → Bool

/-! ## The kernel -/

def solvent (x : Balances) : Bool := x.all fun e => decide (0 ≤ e.2)

/-- What a Solana program may leave at `k`. -/
def writable (cfg : Config) (k : Key) : Account → Bool
  | .vk _ => false
  | .mint _ b _ _ => b == cfg.assetOf k && !cfg.bridged b && b != native
  | .svm .. => true

def isVk : Option Account → Bool
  | some (.vk _) => true
  | _ => false

/-- One write: neither the account before nor after is a `VkAccount`, and no mint is of a bridged asset. Returns what the
write added to the ledger. -/
def write (cfg : Config) (l : Ledger) (k : Key) (v : Account) : Option (Ledger × Balances) :=
  if writable cfg k v && !isVk (get k l) then some (put k v l, v.holds ++ neg (heldBy (get k l))) else none

def writeAll (cfg : Config) : Ledger → List (Key × Account) → Option (Ledger × Balances)
  | l, [] => some (l, [])
  | l, (k, v) :: ws =>
    match write cfg l k v with
    | none => none
    | some (l', x) =>
      match writeAll cfg l' ws with
      | none => none
      | some (l'', y) => some (l'', x ++ y)

/-- A `VkAccount` after an accepted leg. -/
def VkAccount.after (v : VkAccount) (g : Leg P) : VkAccount :=
  { v with commitment := g.commitment, port := adjust v.port (ofDeltas g.deltas), nonce := v.nonce + 1 }

/-- What the proof of a leg must state. -/
def VkAccount.states (v : VkAccount) (tx : Digest) (slot : Nat) (g : Leg P) : LegStatement :=
  ⟨tx, g.key, v.nonce, slot, v.commitment, g.commitment, g.deltas⟩

/-- One leg: a proof under the account's own key, and balances that stay nonnegative. -/
def leg (be : Backend P) (tx : Digest) (slot : Nat) (l : Ledger) (g : Leg P) : Option Ledger :=
  match get g.key l with
  | some (.vk v) =>
    if be.leg v.vk (v.states tx slot g) g.proof && solvent (v.after g).port then some (put g.key (.vk (v.after g)) l)
    else none
  | _ => none

def legAll (be : Backend P) (tx : Digest) (slot : Nat) : Ledger → List (Leg P) → Option Ledger
  | l, [] => some l
  | l, g :: gs =>
    match leg be tx slot l g with
    | none => none
    | some l' => legAll be tx slot l' gs

def amounts (x : List (Asset × Nat)) : Balances := x.map fun e => (e.1, (e.2 : Int))

def statementOf (s : L2State) (e : Exec P) : SvmStatement where
  tx := e.tx
  slot := s.slot
  before := e.writes.map fun w => (w.1, get w.1 s.accounts)
  after := e.writes
  calls := e.legs.map fun g => (g.key, g.commitment, g.deltas)
  exits := e.exits
  fee := e.fee

def evidenceOk (be : Backend P) (st : SvmStatement) : Evidence P → Bool
  | .builtin p => be.builtin st p
  | .bytecode p => be.bytecode st p

/-- What an action moves, in all: it must come to nothing. -/
def flow (e : Exec P) (written : Balances) : Balances :=
  written ++ e.legs.flatMap (fun g => ofDeltas g.deltas) ++ amounts e.exits ++ [(native, (e.fee : Int))]

def exec (cfg : Config) (be : Backend P) (s : L2State) (e : Exec P) : Option L2State :=
  if s.done.contains e.tx then none
  else if !(e.writes.isEmpty || evidenceOk be (statementOf s e) e.evidence) then none
  else match writeAll cfg s.accounts e.writes with
    | none => none
    | some (l, written) =>
      match legAll be e.tx s.slot l e.legs with
      | none => none
      | some l' =>
        let vault := adjust s.vault (neg (amounts e.exits))
        if balanced (flow e written) && solvent vault then
          some { s with accounts := l', vault, fees := s.fees + e.fee, done := e.tx :: s.done }
        else none

/-- Add a deposit to an account that can hold its asset. -/
def creditTo (a : Asset) (n : Nat) : Account → Option Account
  | .svm l none d => if a = native then some (.svm (l + n) none d) else none
  | .svm l (some (b, m)) d =>
    if a = native then some (.svm (l + n) (some (b, m)) d)
    else if b = a then some (.svm l (some (b, m + n)) d) else none
  | .mint l b s d => if a = native then some (.mint (l + n) b s d) else none
  | .vk v => some (.vk { v with port := bump a n v.port })

/-- The account a deposit goes to, after it. Lamports make an account where there is none, so the queue never waits
for one: whoever deposits chooses the address. -/
def credited (cfg : Config) (d : Deposit) : Option Account → Option Account
  | some v => creditTo d.asset d.amount v
  | none => if d.asset = native then some (.svm d.amount none cfg.empty) else none

def admits (be : Backend P) (floor : Option Digest) (vk : Digest) (p : P) : Bool :=
  match floor with
  | none => true
  | some f => be.floor f vk p

/-- **The kernel.** -/
def apply (cfg : Config) (be : Backend P) (s : L2State) : Action P → Option L2State
  | .exec e => exec cfg be s e
  | .register vk => some { s with registry := vk :: s.registry }
  | .create k vk floor c p =>
    if (get k s.accounts).isNone && s.registry.contains vk && admits be floor vk p then
      some { s with accounts := put k (.vk ⟨vk, floor, c, [], 0⟩) s.accounts }
    else none
  | .upgrade tx k vk auth p =>
    match get k s.accounts with
    | some (.vk v) =>
      if !s.done.contains tx && s.registry.contains vk && be.handover v.vk tx k v.nonce vk auth && admits be v.floor vk p then
        some { s with accounts := put k (.vk { v with vk, nonce := v.nonce + 1 }) s.accounts, done := tx :: s.done }
      else none
    | _ => none
  | .deposit =>
    match cfg.deposits[s.inbox]? with
    | none => none
    | some d =>
      if !cfg.bridged d.asset then none
      else match credited cfg d (get d.to s.accounts) with
        | none => none
        | some v => some { s with accounts := put d.to v s.accounts, vault := bump d.asset d.amount s.vault, inbox := s.inbox + 1 }
  | .tick => some { s with slot := s.slot + 1 }

def applyAll (cfg : Config) (be : Backend P) (s : L2State) : List (Action P) → Option L2State
  | [] => some s
  | a :: as =>
    match apply cfg be s a with
    | none => none
    | some s' => applyAll cfg be s' as

/-! ## Conservation -/

theorem write_held {cfg : Config} {l l' : Ledger} {k : Key} {v : Account} {x : Balances}
    (h : write cfg l k v = some (l', x)) (a : Asset) :
    net (held l') a = net (held l) a + net x a ∧ l' = put k v l := by
  unfold write at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [held_put, net_append, net_neg]
    exact ⟨by omega, rfl⟩
  · cases h

theorem writeAll_held {cfg : Config} (a : Asset) : ∀ (ws : List (Key × Account)) {l l' : Ledger} {x : Balances},
    writeAll cfg l ws = some (l', x) → net (held l') a = net (held l) a + net x a
  | [], l, l', x, h => by
    simp only [writeAll, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp [net]
  | (k, v) :: ws, l, l', x, h => by
    simp only [writeAll] at h
    split at h
    · cases h
    · rename_i l₁ y e
      split at h
      · cases h
      · rename_i l₂ z e₂
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [writeAll_held a ws e₂, (write_held e a).1, net_append]; omega

/-- What a leg that is accepted did. -/
theorem leg_some {be : Backend P} {tx : Digest} {slot : Nat} {l l' : Ledger} {g : Leg P}
    (h : leg be tx slot l g = some l') : ∃ v, get g.key l = some (.vk v) ∧
      be.leg v.vk (v.states tx slot g) g.proof = true ∧ solvent (v.after g).port = true ∧
      l' = put g.key (.vk (v.after g)) l := by
  unfold leg at h
  split at h
  · rename_i v e
    split at h
    · rename_i c
      simp only [Bool.and_eq_true] at c
      exact ⟨v, e, c.1, c.2, (Option.some.inj h).symm⟩
    · cases h
  · cases h

theorem leg_held {be : Backend P} {tx : Digest} {slot : Nat} {l l' : Ledger} {g : Leg P}
    (h : leg be tx slot l g = some l') (a : Asset) :
    net (held l') a = net (held l) a + net (ofDeltas g.deltas) a := by
  obtain ⟨v, e, _, _, rfl⟩ := leg_some h
  rw [held_put, e]
  simp only [heldBy, Option.map_some, Option.getD_some, Account.holds, VkAccount.after, net_adjust]; omega

theorem legAll_held {be : Backend P} {tx : Digest} {slot : Nat} (a : Asset) : ∀ (gs : List (Leg P)) {l l' : Ledger},
    legAll be tx slot l gs = some l' →
      net (held l') a = net (held l) a + net (gs.flatMap fun g => ofDeltas g.deltas) a
  | [], l, l', h => by simp only [legAll, Option.some.injEq] at h; subst h; simp [net]
  | g :: gs, l, l', h => by
    simp only [legAll] at h
    split at h
    · cases h
    · rename_i l₁ e
      rw [legAll_held a gs h, leg_held e a, List.flatMap_cons, net_append]; omega

/-- What an executed action was and did. -/
theorem exec_some {cfg : Config} {be : Backend P} {s s' : L2State} {e : Exec P} (h : exec cfg be s e = some s') :
    s.done.contains e.tx = false ∧ (e.writes = [] ∨ evidenceOk be (statementOf s e) e.evidence = true) ∧
    ∃ l written l', writeAll cfg s.accounts e.writes = some (l, written) ∧ legAll be e.tx s.slot l e.legs = some l' ∧
      balanced (flow e written) = true ∧ solvent (adjust s.vault (neg (amounts e.exits))) = true ∧
      s' = { s with accounts := l', vault := adjust s.vault (neg (amounts e.exits)), fees := s.fees + e.fee,
                    done := e.tx :: s.done } := by
  unfold exec at h
  split at h
  · cases h
  rename_i fresh
  split at h
  · cases h
  rename_i ev
  split at h
  · cases h
  rename_i l written ew
  split at h
  · cases h
  rename_i l' el
  simp only at h
  split at h
  · rename_i c
    simp only [Bool.and_eq_true] at c
    refine ⟨by simpa using fresh, ?_, l, written, l', ew, el, c.1, c.2, (Option.some.inj h).symm⟩
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, List.isEmpty_iff] at ev
    exact ev
  · cases h

theorem creditTo_holds {a : Asset} {n : Nat} {v v' : Account} (h : creditTo a n v = some v') (c : Asset) :
    net (v'.holds) c = net (v.holds) c + if a = c then (n : Int) else 0 := by
  cases v with
  | svm l t d =>
    cases t with
    | none =>
      simp only [creditTo] at h
      split at h
      · rename_i e; subst e
        obtain rfl := (Option.some.inj h).symm
        simp only [Account.holds, net]; split <;> omega
      · cases h
    | some t =>
      obtain ⟨b, m⟩ := t
      simp only [creditTo] at h
      split at h
      · rename_i e; subst e
        obtain rfl := (Option.some.inj h).symm
        simp only [Account.holds, net]; split <;> split <;> omega
      · split at h
        · rename_i e; subst e
          obtain rfl := (Option.some.inj h).symm
          simp only [Account.holds, net]; split <;> split <;> omega
        · cases h
  | mint l b s d =>
    simp only [creditTo] at h
    split at h
    · rename_i e; subst e
      obtain rfl := (Option.some.inj h).symm
      simp only [Account.holds, net]; split <;> split <;> omega
    · cases h
  | vk v =>
    obtain rfl := (Option.some.inj h).symm
    simp only [Account.holds, net_bump]

theorem credited_cases {cfg : Config} {d : Deposit} {o : Option Account} {v : Account} (h : credited cfg d o = some v) :
    (∃ old, o = some old ∧ creditTo d.asset d.amount old = some v) ∨
      (o = none ∧ d.asset = native ∧ v = .svm d.amount none cfg.empty) := by
  cases o with
  | some old => exact .inl ⟨old, rfl, h⟩
  | none =>
    simp only [credited] at h
    split at h
    · exact .inr ⟨rfl, by assumption, (Option.some.inj h).symm⟩
    · cases h

theorem credited_holds {cfg : Config} {d : Deposit} {o : Option Account} {v : Account} (h : credited cfg d o = some v)
    (c : Asset) : net (v.holds) c = net (heldBy o) c + if d.asset = c then (d.amount : Int) else 0 := by
  rcases credited_cases h with ⟨old, rfl, ec⟩ | ⟨rfl, e, rfl⟩
  · exact creditTo_holds ec c
  · simp only [Account.holds, heldBy, Option.map_none, Option.getD_none, net, e]; omega

/-- **Lamports are always taken in**: no deposit of them holds up the ones behind it. -/
theorem native_deposit_taken {cfg : Config} {be : Backend P} {s : L2State} {d : Deposit}
    (next : cfg.deposits[s.inbox]? = some d) (lam : d.asset = native) (br : cfg.bridged native = true) :
    (apply cfg be s .deposit).isSome = true := by
  have : ∀ o, (credited cfg d o).isSome = true := by
    intro o
    cases o with
    | none => simp [credited, lam]
    | some v =>
      cases v with
      | svm l t x => cases t <;> simp [credited, creditTo, lam]
      | mint l b s x => simp [credited, creditTo, lam]
      | vk v => simp [credited, creditTo]
  obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (this (get d.to s.accounts))
  simp [apply, next, lam, br, e]

/-- **One action changes what the ledger holds by what the vault's balance changes.** -/
theorem apply_conserves {cfg : Config} {be : Backend P} {s s' : L2State} {act : Action P}
    (h : apply cfg be s act = some s') (a : Asset) : supply s' a - supply s a = net s'.vault a - net s.vault a := by
  cases act with
  | exec e =>
    obtain ⟨_, _, l, written, l', ew, el, bal, _, rfl⟩ := exec_some h
    have b := balanced_net bal a
    have w := writeAll_held a _ ew
    have g := legAll_held a _ el
    simp only [flow, net_append, net] at b
    simp only [supply, net_adjust, net_neg]
    split at b <;> rename_i c <;> simp only [c, ite_true, ite_false] <;> omega
  | register vk => obtain rfl := (Option.some.inj h).symm; simp [supply]
  | create k vk floor c p =>
    simp only [apply] at h
    split at h
    · rename_i cond
      obtain rfl := (Option.some.inj h).symm
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at cond
      simp only [supply, held_put, cond.1.1, heldBy, Option.map_none, Option.getD_none, Account.holds, net]; omega
    · cases h
  | upgrade tx k vk auth p =>
    simp only [apply] at h
    split at h
    · rename_i v e
      split at h
      · obtain rfl := (Option.some.inj h).symm
        simp only [supply, held_put, e, heldBy, Option.map_some, Option.getD_some, Account.holds]; omega
      · cases h
    · cases h
  | deposit =>
    simp only [apply] at h
    split at h
    · cases h
    rename_i d ed
    split at h
    · cases h
    split at h
    · cases h
    rename_i v ev
    obtain rfl := (Option.some.inj h).symm
    have cr := credited_holds ev a
    simp only [supply, held_put, net_bump, cr]; omega
  | tick => obtain rfl := (Option.some.inj h).symm; simp [supply]

/-- **No action of any mix mints.** Over a batch of Solana transactions, conservation steps, proofs under keys anyone
registered, upgrades, deposits and exits, and for every asset: what the ledger holds changes by exactly what the L1
vault took in less what it paid out. Nothing is assumed of the verifiers: this is the kernel's own arithmetic. -/
theorem solanaSquared_zero_inflation {cfg : Config} {be : Backend P} (a : Asset) :
    ∀ (acts : List (Action P)) {s s' : L2State}, applyAll cfg be s acts = some s' →
      supply s' a - supply s a = net s'.vault a - net s.vault a
  | [], s, s', h => by obtain rfl := (Option.some.inj h).symm; omega
  | act :: acts, s, s', h => by
    simp only [applyAll] at h
    split at h
    · cases h
    · rename_i s₁ e
      have h₁ := apply_conserves e a
      have h₂ := solanaSquared_zero_inflation a acts h
      omega

/-! ### Assets of the bridge are backed one for one -/

/-- No account of the ledger is a mint of a bridged asset. -/
def Unissued (cfg : Config) (l : Ledger) : Prop :=
  ∀ e ∈ l, ∀ n b m d, e.2 = .mint n b m d → cfg.bridged b = false

theorem mem_put {k : Key} {v : Account} {e : Key × Account} : ∀ {l : Ledger}, e ∈ put k v l → e = (k, v) ∨ e ∈ l
  | [], h => .inl (List.mem_singleton.1 h)
  | (j, a) :: l, h => by
    unfold put at h
    split at h
    · rcases List.mem_cons.1 h with h | h
      · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.1 h with h | h
      · exact .inr (h ▸ List.mem_cons_self)
      · exact (mem_put h).imp_right (List.mem_cons_of_mem _)

theorem Unissued.put {cfg : Config} {l : Ledger} (u : Unissued cfg l) (k : Key) {v : Account}
    (hv : ∀ n b m d, v = .mint n b m d → cfg.bridged b = false) : Unissued cfg (put k v l) := by
  intro e he n b m d h
  rcases mem_put he with rfl | he
  · exact hv n b m d h
  · exact u e he n b m d h

theorem mem_of_get {k : Key} {v : Account} : ∀ {l : Ledger}, get k l = some v → ∃ j, (j, v) ∈ l
  | (j, a) :: l, h => by
    unfold get at h
    split at h
    · exact ⟨j, by rw [Option.some.inj h]; exact List.mem_cons_self⟩
    · obtain ⟨i, hi⟩ := mem_of_get h; exact ⟨i, List.mem_cons_of_mem _ hi⟩

theorem writeAll_unissued {cfg : Config} : ∀ (ws : List (Key × Account)) {l l' : Ledger} {x : Balances},
    writeAll cfg l ws = some (l', x) → Unissued cfg l → Unissued cfg l'
  | [], l, l', x, h, u => by
    simp only [writeAll, Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ u
  | (k, v) :: ws, l, l', x, h, u => by
    simp only [writeAll] at h
    split at h
    · cases h
    · rename_i l₁ y e
      split at h
      · cases h
      · rename_i l₂ z e₂
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine writeAll_unissued ws e₂ ?_
        rw [(write_held e native).2]
        refine u.put k fun n b m d hv => ?_
        subst hv
        unfold write at e
        split at e
        · rename_i c
          simp only [writable, Bool.and_eq_true, Bool.not_eq_true'] at c
          exact c.1.1.2
        · cases e

theorem legAll_unissued {cfg : Config} {be : Backend P} {tx : Digest} {slot : Nat} : ∀ (gs : List (Leg P)) {l l' : Ledger},
    legAll be tx slot l gs = some l' → Unissued cfg l → Unissued cfg l'
  | [], l, l', h, u => by simp only [legAll, Option.some.injEq] at h; exact h ▸ u
  | g :: gs, l, l', h, u => by
    simp only [legAll] at h
    split at h
    · cases h
    · rename_i l₁ e
      obtain ⟨v, _, _, _, rfl⟩ := leg_some e
      exact legAll_unissued gs h (u.put _ fun _ _ _ _ hv => by cases hv)

theorem apply_unissued {cfg : Config} {be : Backend P} {s s' : L2State} {act : Action P}
    (h : apply cfg be s act = some s') (u : Unissued cfg s.accounts) : Unissued cfg s'.accounts := by
  cases act with
  | exec e =>
    obtain ⟨_, _, l, written, l', ew, el, _, _, rfl⟩ := exec_some h
    exact legAll_unissued _ el (writeAll_unissued _ ew u)
  | register vk => obtain rfl := (Option.some.inj h).symm; exact u
  | create k vk floor c p =>
    simp only [apply] at h
    split at h
    · obtain rfl := (Option.some.inj h).symm
      exact u.put _ fun _ _ _ _ hv => by cases hv
    · cases h
  | upgrade tx k vk auth p =>
    simp only [apply] at h
    split at h
    · split at h
      · obtain rfl := (Option.some.inj h).symm
        exact u.put _ fun _ _ _ _ hv => by cases hv
      · cases h
    · cases h
  | deposit =>
    simp only [apply] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    rename_i v ev
    obtain rfl := (Option.some.inj h).symm
    refine u.put _ fun n b m d hv => ?_
    subst hv
    rcases credited_cases ev with ⟨old, eo, ec⟩ | ⟨_, _, q⟩
    rotate_left
    · cases q
    cases old with
    | svm l t d =>
      cases t with
      | none => simp only [creditTo] at ec; split at ec <;> cases ec
      | some t => obtain ⟨_, _⟩ := t; simp only [creditTo] at ec; split at ec <;> try split at ec <;> cases ec
                  all_goals cases ec
    | mint l b s d =>
      simp only [creditTo] at ec
      split at ec
      · obtain ⟨j, hj⟩ := mem_of_get eo
        cases ec
        exact u _ hj _ _ _ _ rfl
      · cases ec
    | vk v => cases ec
  | tick => obtain rfl := (Option.some.inj h).symm; exact u

theorem applyAll_unissued {cfg : Config} {be : Backend P} : ∀ (acts : List (Action P)) {s s' : L2State},
    applyAll cfg be s acts = some s' → Unissued cfg s.accounts → Unissued cfg s'.accounts
  | [], s, s', h, u => by obtain rfl := (Option.some.inj h).symm; exact u
  | act :: acts, s, s', h, u => by
    simp only [applyAll] at h
    split at h
    · cases h
    · rename_i s₁ e; exact applyAll_unissued acts h (apply_unissued e u)

/-- What accounts that are not mints hold of an asset, and the fees held. -/
def circulating (s : L2State) (a : Asset) : Int :=
  net (s.accounts.flatMap fun e => match e.2 with | .mint n _ _ _ => [(native, (n : Int))] | v => v.holds) a +
    if native = a then (s.fees : Int) else 0

theorem supply_circulating {cfg : Config} {s : L2State} (u : Unissued cfg s.accounts) {a : Asset}
    (br : cfg.bridged a = true) : supply s a = circulating s a := by
  unfold supply circulating held
  congr 1
  generalize s.accounts = l at u
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.flatMap_cons, net_append]
    rw [ih fun x hx => u x (List.mem_cons_of_mem _ hx)]
    congr 1
    cases h : e.2 with
    | mint n b m d =>
      have := u e List.mem_cons_self n b m d h
      have ne : b ≠ a := fun q => by rw [q, br] at this; cases this
      simp only [Account.holds, net, if_neg ne]; omega
    | svm _ _ _ => rfl
    | vk _ => rfl

/-- **A bridged asset is backed one for one**: if what circulates is what the vault holds, it stays so over any batch,
whoever's keys the batch's proofs are under. -/
theorem solanaSquared_bridged {cfg : Config} {be : Backend P} {acts : List (Action P)} {s s' : L2State}
    (h : applyAll cfg be s acts = some s') (u : Unissued cfg s.accounts) {a : Asset} (br : cfg.bridged a = true)
    (backed : circulating s a = net s.vault a) : circulating s' a = net s'.vault a := by
  have z := solanaSquared_zero_inflation a acts h
  rw [supply_circulating u br, supply_circulating (applyAll_unissued acts h u) br] at z
  omega

/-! ## A `VkAccount` changes by its own key -/

theorem writeAll_vk {cfg : Config} {k : Key} {v : VkAccount} : ∀ (ws : List (Key × Account)) {l l' : Ledger} {x : Balances},
    writeAll cfg l ws = some (l', x) → get k l = some (.vk v) → get k l' = some (.vk v)
  | [], l, l', x, h, g => by simp only [writeAll, Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ g
  | (j, u) :: ws, l, l', x, h, g => by
    simp only [writeAll] at h
    split at h
    · cases h
    · rename_i l₁ y e
      split at h
      · cases h
      · rename_i l₂ z e₂
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine writeAll_vk ws e₂ ?_
        rw [(write_held e native).2, get_put]
        split
        · rename_i q; subst q
          unfold write at e
          rw [g] at e
          simp [isVk] at e
        · exact g

/-- The updates an account `k` takes from a list of legs, each accepted under the key the account has. -/
inductive Updated (be : Backend P) (tx : Digest) (slot : Nat) (k : Key) : VkAccount → VkAccount → Prop where
  | same (v : VkAccount) : Updated be tx slot k v v
  | leg {v w : VkAccount} (g : Leg P) (key : g.key = k) (ok : be.leg v.vk (v.states tx slot g) g.proof = true)
      (rest : Updated be tx slot k (v.after g) w) : Updated be tx slot k v w

theorem Updated.floor_eq {be : Backend P} {tx : Digest} {slot : Nat} {k : Key} {v w : VkAccount}
    (u : Updated be tx slot k v w) : w.floor = v.floor := by
  induction u with
  | same => rfl
  | leg _ _ _ _ ih => exact ih

theorem legAll_vk {be : Backend P} {tx : Digest} {slot : Nat} {k : Key} : ∀ (gs : List (Leg P)) {l l' : Ledger} {v : VkAccount},
    legAll be tx slot l gs = some l' → get k l = some (.vk v) → ∃ w, get k l' = some (.vk w) ∧ Updated be tx slot k v w
  | [], l, l', v, h, g => by simp only [legAll, Option.some.injEq] at h; exact ⟨v, h ▸ g, .same v⟩
  | x :: gs, l, l', v, h, g => by
    simp only [legAll] at h
    split at h
    · cases h
    · rename_i l₁ e
      obtain ⟨u, gu, ok, _, rfl⟩ := leg_some e
      by_cases q : x.key = k
      · subst q
        obtain rfl := Account.vk.inj (Option.some.inj (gu.symm.trans g))
        obtain ⟨w, gw, up⟩ := legAll_vk gs h (by rw [get_put, if_pos rfl])
        exact ⟨w, gw, .leg x rfl ok up⟩
      · exact legAll_vk gs h (by rw [get_put, if_neg q]; exact g)

/-- The upgrade that was accepted for an account. -/
structure Upgraded (be : Backend P) (s : L2State) (k : Key) (v w : VkAccount) (tx vk : Digest) (auth p : P) : Prop where
  fresh : s.done.contains tx = false
  registered : vk ∈ s.registry
  handover : be.handover v.vk tx k v.nonce vk auth = true
  admitted : admits be v.floor vk p = true
  after : w = { v with vk, nonce := v.nonce + 1 }

/-- **A `VkAccount` stays, and changes by its own key alone**: after any action it is a `VkAccount` with the same floor,
and it is as it was, or has taken legs each proved under its key, or had its key replaced with its present key's
consent, or was paid a deposit. -/
theorem vkAccount_needs_its_key {cfg : Config} {be : Backend P} {s s' : L2State} {act : Action P}
    (h : apply cfg be s act = some s') {k : Key} {v : VkAccount} (g : get k s.accounts = some (.vk v)) :
    ∃ w, get k s'.accounts = some (.vk w) ∧ w.floor = v.floor ∧
      (w = v ∨ (∃ e, act = .exec e ∧ Updated be e.tx s.slot k v w) ∨
        (∃ tx vk auth p, act = .upgrade tx k vk auth p ∧ Upgraded be s k v w tx vk auth p) ∨
        ∃ d, cfg.deposits[s.inbox]? = some d ∧ d.to = k ∧ w = { v with port := bump d.asset d.amount v.port }) := by
  cases act with
  | exec e =>
    obtain ⟨_, _, l, written, l', ew, el, _, _, rfl⟩ := exec_some h
    obtain ⟨w, gw, up⟩ := legAll_vk _ el (writeAll_vk _ ew g)
    exact ⟨w, gw, up.floor_eq, .inr (.inl ⟨e, rfl, up⟩)⟩
  | register vk => obtain rfl := (Option.some.inj h).symm; exact ⟨v, g, rfl, .inl rfl⟩
  | create j vk floor c p =>
    simp only [apply] at h
    split at h
    · rename_i cond
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at cond
      obtain rfl := (Option.some.inj h).symm
      have ne : j ≠ k := fun q => by rw [q, g] at cond; cases cond.1.1
      exact ⟨v, by rw [get_put, if_neg ne]; exact g, rfl, .inl rfl⟩
    · cases h
  | upgrade tx j vk auth p =>
    simp only [apply] at h
    split at h
    · rename_i u gu
      split at h
      · rename_i cond
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at cond
        obtain rfl := (Option.some.inj h).symm
        by_cases q : j = k
        · subst q
          obtain rfl := Account.vk.inj (Option.some.inj (gu.symm.trans g))
          exact ⟨{ u with vk, nonce := u.nonce + 1 }, by rw [get_put, if_pos rfl], rfl, .inr (.inr (.inl ⟨tx, vk, auth, p, rfl,
            ⟨cond.1.1.1, List.contains_iff_mem.1 cond.1.1.2, cond.1.2, cond.2, rfl⟩⟩))⟩
        · exact ⟨v, by rw [get_put, if_neg q]; exact g, rfl, .inl rfl⟩
      · cases h
    · cases h
  | deposit =>
    simp only [apply] at h
    split at h
    · cases h
    rename_i d ed
    split at h
    · cases h
    split at h
    · cases h
    rename_i u eu
    obtain rfl := (Option.some.inj h).symm
    by_cases q : d.to = k
    · subst q
      rw [g] at eu
      obtain rfl := (Option.some.inj eu).symm
      exact ⟨{ v with port := bump d.asset d.amount v.port }, by rw [get_put, if_pos rfl], rfl, .inr (.inr (.inr ⟨d, ed, rfl, rfl⟩))⟩
    · exact ⟨v, by rw [get_put, if_neg q]; exact g, rfl, .inl rfl⟩
  | tick => obtain rfl := (Option.some.inj h).symm; exact ⟨v, g, rfl, .inl rfl⟩

/-- A transaction done is not done again. -/
theorem no_replay {cfg : Config} {be : Backend P} {s : L2State} {e : Exec P} (h : e.tx ∈ s.done) :
    apply cfg be s (.exec e) = none := by
  show exec cfg be s e = none
  unfold exec; rw [if_pos (List.contains_iff_mem.2 h)]

/-! ## Floors -/

/-- What each floor allows an update to be. -/
abbrev Floors := Digest → LegStatement → Prop

/-- Every update a key accepts is one the floor allows. -/
def FloorHolds (be : Backend P) (allows : Floors) (f vk : Digest) : Prop :=
  ∀ st p, be.leg vk st p = true → allows f st

/-- An accepted floor proof is true. Discharged by the soundness of the verifier of `.zolean` proofs. -/
def FloorSound (be : Backend P) (allows : Floors) : Prop :=
  ∀ f vk p, be.floor f vk p = true → FloorHolds be allows f vk

/-- Every account with a floor has a key that refines it. -/
def Floored (be : Backend P) (allows : Floors) (s : L2State) : Prop :=
  ∀ k v f, get k s.accounts = some (.vk v) → v.floor = some f → FloorHolds be allows f v.vk

theorem Updated.vk_eq {be : Backend P} {tx : Digest} {slot : Nat} {k : Key} {v w : VkAccount} (u : Updated be tx slot k v w) :
    w.vk = v.vk := by
  induction u with
  | same => rfl
  | leg _ _ _ _ ih => exact ih

theorem admits_floor {be : Backend P} {allows : Floors} (sound : FloorSound be allows) {o : Option Digest} {vk : Digest} {p : P}
    (h : admits be o vk p = true) {f : Digest} (e : o = some f) : FloorHolds be allows f vk := by
  subst e; exact sound f vk p h

theorem writeAll_isVk {cfg : Config} {k : Key} : ∀ (ws : List (Key × Account)) {l l' : Ledger} {x : Balances},
    writeAll cfg l ws = some (l', x) → ∀ v, get k l' = some (.vk v) → get k l = some (.vk v)
  | [], l, l', x, h, v, g => by simp only [writeAll, Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ g
  | (j, u) :: ws, l, l', x, h, v, g => by
    simp only [writeAll] at h
    split at h
    · cases h
    · rename_i l₁ y e
      split at h
      · cases h
      · rename_i l₂ z e₂
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have g₁ := writeAll_isVk ws e₂ v g
        rw [(write_held e native).2, get_put] at g₁
        split at g₁
        · obtain rfl := (Option.some.inj g₁)
          unfold write at e
          simp [writable] at e
        · exact g₁

theorem legAll_isVk {be : Backend P} {tx : Digest} {slot : Nat} {k : Key} : ∀ (gs : List (Leg P)) {l l' : Ledger},
    legAll be tx slot l gs = some l' → ∀ w, get k l' = some (.vk w) → ∃ v, get k l = some (.vk v)
  | [], l, l', h, w, g => by simp only [legAll, Option.some.injEq] at h; exact ⟨w, h ▸ g⟩
  | x :: gs, l, l', h, w, g => by
    simp only [legAll] at h
    split at h
    · cases h
    · rename_i l₁ e
      obtain ⟨u, gu, _, _, rfl⟩ := leg_some e
      obtain ⟨v, gv⟩ := legAll_isVk gs h w g
      rw [get_put] at gv
      split at gv
      · rename_i q; exact ⟨u, q ▸ gu⟩
      · exact ⟨v, gv⟩

/-- **No upgrade leaves the floor**: a state whose floored accounts refine their floors steps to one. -/
theorem apply_floored {cfg : Config} {be : Backend P} {allows : Floors} (sound : FloorSound be allows) {s s' : L2State}
    {act : Action P} (h : apply cfg be s act = some s') (fl : Floored be allows s) : Floored be allows s' := by
  intro k w f gw ef
  cases gk : get k s.accounts with
  | some a =>
    cases a with
    | vk v =>
      obtain ⟨w', gw', floor, how⟩ := vkAccount_needs_its_key h gk
      obtain rfl := Account.vk.inj (Option.some.inj (gw'.symm.trans gw))
      have ev : v.floor = some f := floor ▸ ef
      rcases how with rfl | ⟨e, rfl, up⟩ | ⟨tx, vk, auth, p, rfl, up⟩ | ⟨d, _, _, rfl⟩
      · exact fl k _ f gk ef
      · rw [up.vk_eq]; exact fl k v f gk ev
      · rw [up.after]; exact admits_floor sound up.admitted ev
      · exact fl k v f gk ev
    | svm n t d => exact absurd gw (other h (by rw [gk]; intro v q; cases q) (by rw [gk]; rfl) w)
    | mint n b m d => exact absurd gw (other h (by rw [gk]; intro v q; cases q) (by rw [gk]; rfl) w)
  | none =>
    -- An account that was not there: the action created it, with its floor admitted.
    cases act with
    | exec e =>
      obtain ⟨_, _, l, written, l', ew, el, _, _, rfl⟩ := exec_some h
      obtain ⟨v, gv⟩ := legAll_isVk _ el w gw
      have := writeAll_isVk _ ew v gv
      rw [gk] at this; cases this
    | register vk => obtain rfl := (Option.some.inj h).symm; rw [gk] at gw; cases gw
    | create j vk floor c p =>
      simp only [apply] at h
      split at h
      · rename_i cond
        simp only [Bool.and_eq_true] at cond
        obtain rfl := (Option.some.inj h).symm
        rw [get_put] at gw
        split at gw
        · obtain rfl := (Account.vk.inj (Option.some.inj gw))
          exact admits_floor sound cond.2 ef
        · rw [gk] at gw; cases gw
      · cases h
    | upgrade tx j vk auth p =>
      simp only [apply] at h
      split at h
      · rename_i u gu
        split at h
        · obtain rfl := (Option.some.inj h).symm
          rw [get_put] at gw
          split at gw
          · rename_i q; rw [← q, gu] at gk; cases gk
          · rw [gk] at gw; cases gw
        · cases h
      · cases h
    | deposit =>
      simp only [apply] at h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      rename_i d _ _ u eu
      obtain rfl := (Option.some.inj h).symm
      rw [get_put] at gw
      split at gw
      · rename_i q
        rw [q, gk] at eu
        rcases credited_cases eu with ⟨_, eo, _⟩ | ⟨_, _, rfl⟩
        · cases eo
        · cases gw
      · rw [gk] at gw; cases gw
    | tick => obtain rfl := (Option.some.inj h).symm; rw [gk] at gw; cases gw
where
  /-- An account that is there and is not a `VkAccount` does not become one. -/
  other {cfg : Config} {be : Backend P} {s s' : L2State} {act : Action P} (h : apply cfg be s act = some s') {k : Key}
      (no : ∀ v, get k s.accounts ≠ some (.vk v)) (there : (get k s.accounts).isSome = true) (w : VkAccount) :
      get k s'.accounts ≠ some (.vk w) := by
    intro gw
    cases act with
    | exec e =>
      obtain ⟨_, _, l, written, l', ew, el, _, _, rfl⟩ := exec_some h
      obtain ⟨v, gv⟩ := legAll_isVk _ el w gw
      exact no v (writeAll_isVk _ ew v gv)
    | register vk => obtain rfl := (Option.some.inj h).symm; exact no w gw
    | create j vk floor c p =>
      simp only [apply] at h
      split at h
      · rename_i cond
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at cond
        obtain rfl := (Option.some.inj h).symm
        rw [get_put] at gw
        split at gw
        · rename_i q; rw [← q, cond.1.1] at there; cases there
        · exact no w gw
      · cases h
    | upgrade tx j vk auth p =>
      simp only [apply] at h
      split at h
      · rename_i u gu
        split at h
        · obtain rfl := (Option.some.inj h).symm
          rw [get_put] at gw
          split at gw
          · rename_i q; exact no u (q ▸ gu)
          · exact no w gw
        · cases h
      · cases h
    | deposit =>
      simp only [apply] at h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      rename_i d _ _ u eu
      obtain rfl := (Option.some.inj h).symm
      rw [get_put] at gw
      split at gw
      · rename_i q
        obtain rfl := Option.some.inj gw
        rcases credited_cases eu with ⟨old, eo, ec⟩ | ⟨_, _, e⟩
        rotate_left
        · cases e
        cases old with
        | svm l t d =>
          cases t with
          | none => simp only [creditTo] at ec; split at ec <;> cases ec
          | some t => obtain ⟨_, _⟩ := t; simp only [creditTo] at ec; split at ec <;> try split at ec <;> cases ec
                      all_goals cases ec
        | mint l b s d => simp only [creditTo] at ec; split at ec <;> cases ec
        | vk v => exact no v (q ▸ eo)
      · exact no w gw
    | tick => obtain rfl := (Option.some.inj h).symm; exact no w gw

/-- The updates that legs of an accepted action made to an account are ones its floor allows. -/
inductive AllAllowed (allows : Floors) (f : Digest) (tx : Digest) (slot : Nat) : VkAccount → VkAccount → Prop where
  | same (v : VkAccount) : AllAllowed allows f tx slot v v
  | leg {v w : VkAccount} (g : Leg P) (ok : allows f (v.states tx slot g)) (rest : AllAllowed allows f tx slot (v.after g) w) :
      AllAllowed allows f tx slot v w

theorem Updated.allowed {be : Backend P} {allows : Floors} {f tx : Digest} {slot : Nat} {k : Key} {v w : VkAccount}
    (u : Updated be tx slot k v w) (h : FloorHolds be allows f v.vk) : AllAllowed (P := P) allows f tx slot v w := by
  induction u with
  | same v => exact .same v
  | leg g _ ok _ ih => exact .leg g (h _ _ ok) (ih h)

/-- **An account with a floor keeps to it for good.** Over any batch from a state whose floored accounts refine their
floors: the account at `k` with floor `f` is still there with floor `f`, its key still refines `f`, and at every action
of the batch its commitment and balances changed only by updates `f` allows, by a deposit to it, or not at all, however
often its key was replaced. -/
theorem solanaSquared_upgrade_preserves_floor {cfg : Config} {be : Backend P} {allows : Floors}
    (sound : FloorSound be allows) {k : Key} {f : Digest} : ∀ (acts : List (Action P)) {s s' : L2State},
    applyAll cfg be s acts = some s' → Floored be allows s → ∀ {v : VkAccount}, get k s.accounts = some (.vk v) →
      v.floor = some f → Floored be allows s' ∧
      (∃ w, get k s'.accounts = some (.vk w) ∧ w.floor = some f ∧ FloorHolds be allows f w.vk) ∧
      ∀ (pre : List (Action P)) (act : Action P) (post : List (Action P)), acts = pre ++ act :: post →
        ∃ m m' x y, applyAll cfg be s pre = some m ∧ apply cfg be m act = some m' ∧
          get k m.accounts = some (.vk x) ∧ get k m'.accounts = some (.vk y) ∧
          ((∃ tx slot, AllAllowed (P := P) allows f tx slot x y) ∨ (y.commitment = x.commitment ∧ y.port = x.port) ∨
            ∃ d : Deposit, d ∈ cfg.deposits ∧ d.to = k ∧ y = { x with port := bump d.asset d.amount x.port })
  | [], s, s', h, fl, v, g, ef => by
    obtain rfl := (Option.some.inj h).symm
    exact ⟨fl, ⟨v, g, ef, fl k v f g ef⟩, fun pre act post q => by simp at q⟩
  | a :: acts, s, s', h, fl, v, g, ef => by
    simp only [applyAll] at h
    split at h
    · cases h
    rename_i s₁ e
    obtain ⟨w, gw, floor, how⟩ := vkAccount_needs_its_key e g
    obtain ⟨fl', last, each⟩ := solanaSquared_upgrade_preserves_floor sound acts h (apply_floored sound e fl) gw (floor.trans ef)
    refine ⟨fl', last, fun pre act post q => ?_⟩
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at q
      obtain ⟨rfl, rfl⟩ := q
      refine ⟨s, s₁, v, w, rfl, e, g, gw, ?_⟩
      rcases how with rfl | ⟨x, _, up⟩ | ⟨tx, vk, auth, p, _, up⟩ | ⟨d, ed, to_, rfl⟩
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inl ⟨_, _, up.allowed (fl k v f g ef)⟩
      · rw [up.after]; exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inr (.inr ⟨d, List.mem_of_getElem? ed, to_, rfl⟩)
    | cons b pre =>
      simp only [List.cons_append, List.cons.injEq] at q
      obtain ⟨rfl, rfl⟩ := q
      obtain ⟨m, m', x, y, r, rest⟩ := each pre act post rfl
      exact ⟨m, m', x, y, by simp only [applyAll, e]; exact r, rest⟩

section Admitted
open PanZk.ZkLean.VkRefinement (CanonProg CircuitDesc CircuitSat ExecCanon VkAdmits)

/-- A floor that is a canonical program: the update's output is the program's on its input. -/
def programFloor (prog : CanonProg) (input output : LegStatement → Nat) (st : LegStatement) : Prop :=
  ExecCanon prog (input st) = some (output st)

/-- **An admitted circuit's key refines the program's floor.** `legSound`: a proof the backend accepts under `vk` has a
satisfying assignment of the circuit `vk` names, on the statement's words. `adm`: the public statement a `.zolean`
proof of the pair establishes. Two circuits admitted for one program are upgrades of each other. -/
theorem floorHolds_of_admits {be : Backend P} {allows : Floors} {f vk : Digest} {prog : CanonProg} {circuit : CircuitDesc}
    {input output : LegStatement → Nat} (floor : allows f = programFloor prog input output)
    (legSound : ∀ st p, be.leg vk st p = true → ∃ wit, CircuitSat circuit (input st) (output st) wit)
    (adm : VkAdmits (.mk prog circuit)) : FloorHolds be allows f vk := by
  intro st p h
  obtain ⟨wit, sat⟩ := legSound st p h
  obtain ⟨sound, _⟩ := adm
  rw [floor]; exact sound _ _ wit sat

end Admitted

/-! ## What L1 holds, and its court -/

/-- The commitments L1 holds of a state. -/
structure Header where
  accountTreeRoot : Digest
  vkRegistryRoot : Digest
  l1BridgeVaultBalances : Balances
  dreggBondPool : Nat
  slot : Nat
  deriving DecidableEq, Repr

/-- The hashes of a header. The account tree's root covers the ledger and the kernel's own counters. -/
structure Commit where
  accounts : Ledger × Nat × Nat × List Digest → Digest
  registry : List Digest → Digest

def header (H : Commit) (s : L2State) : Header where
  accountTreeRoot := H.accounts (s.accounts, s.fees, s.inbox, s.done)
  vkRegistryRoot := H.registry s.registry
  l1BridgeVaultBalances := s.vault
  dreggBondPool := s.bondPool
  slot := s.slot

/-- Two preimages of one root. -/
def Collision (H : Commit) : Prop :=
  (∃ x y, x ≠ y ∧ H.accounts x = H.accounts y) ∨ ∃ x y, x ≠ y ∧ H.registry x = H.registry y

theorem header_inj {H : Commit} {s t : L2State} (h : header H s = header H t) : s = t ∨ Collision H := by
  simp only [header, Header.mk.injEq] at h
  obtain ⟨ha, hr, hv, hb, hs⟩ := h
  by_cases a : (s.accounts, s.fees, s.inbox, s.done) = (t.accounts, t.fees, t.inbox, t.done)
  · by_cases r : s.registry = t.registry
    · simp only [Prod.mk.injEq] at a
      cases s; cases t; simp only at *
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a
      subst hv hb hs r
      exact .inl rfl
    · exact .inr (.inr ⟨_, _, r, hr⟩)
  · exact .inr (.inl ⟨_, _, a, ha⟩)

/-- What a proposer claims of a batch: the header it starts from, and after each action the header it leaves. -/
structure Claim (P : Type) where
  start : Header
  steps : List (Action P × Header)

/-- From `s` the claimed steps are the kernel's. -/
def Runs (H : Commit) (cfg : Config) (be : Backend P) : L2State → List (Action P × Header) → Prop
  | _, [] => True
  | s, (a, h) :: rest => ∃ s', apply cfg be s a = some s' ∧ header H s' = h ∧ Runs H cfg be s' rest

/-- A claim that is the kernel's run. -/
def Honest (H : Commit) (cfg : Config) (be : Backend P) (c : Claim P) : Prop :=
  ∃ s, header H s = c.start ∧ Runs H cfg be s c.steps

/-- **The court.** The challenger names a step and opens the state before it. The court checks the opening against the
claimed header, runs the kernel once and refutes the claim when the header it gets is not the one claimed. -/
def refutes (H : Commit) (cfg : Config) (be : Backend P) : Header → List (Action P × Header) → Nat → L2State → Bool
  | _, [], _, _ => false
  | h, (a, h') :: _, 0, s => decide (header H s = h) && (apply cfg be s a).map (header H) != some h'
  | _, (_, h') :: rest, i + 1, s => refutes H cfg be h' rest i s

theorem runs_unrefuted {H : Commit} {cfg : Config} {be : Backend P} : ∀ (steps : List (Action P × Header)) (s : L2State),
    Runs H cfg be s steps → ∀ i t, refutes H cfg be (header H s) steps i t = true → Collision H
  | [], _, _, _, _, h => by cases h
  | (a, h') :: rest, s, ⟨s', e, eh, r⟩, 0, t, h => by
    simp only [refutes, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases header_inj h.1 with rfl | col
    · rw [e] at h; simp [eh] at h
    · exact col
  | (a, h') :: rest, s, ⟨s', e, eh, r⟩, i + 1, t, h => by
    simp only [refutes] at h
    rw [← eh] at h
    exact runs_unrefuted rest s' r i t h

/-- **An honest claim is never refuted**: whatever step a challenger names and whatever state they open, a refutation of
a claim that is the kernel's run exhibits two preimages of one root. -/
theorem solanaSquared_court_never_slashes_honest {H : Commit} {cfg : Config} {be : Backend P} {c : Claim P}
    (honest : Honest H cfg be c) (i : Nat) (t : L2State) (h : refutes H cfg be c.start c.steps i t = true) : Collision H := by
  obtain ⟨s, e, r⟩ := honest
  exact runs_unrefuted c.steps s r i t (e ▸ h)

/-- **A false claim has a refutation.** From a state `s` with the claimed starting header, a claim whose steps are not the
kernel's is refuted at some step, by the state the kernel reaches there: anyone who runs the batch finds it. -/
theorem court_refutes_false {H : Commit} {cfg : Config} {be : Backend P} : ∀ (steps : List (Action P × Header)) (s : L2State),
    ¬ Runs H cfg be s steps → ∃ i t, refutes H cfg be (header H s) steps i t = true
  | [], _, h => absurd trivial h
  | (a, h') :: rest, s, no => by
    by_cases e : (apply cfg be s a).map (header H) = some h'
    · obtain ⟨s', ea, eh⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨i, t, r⟩ := court_refutes_false rest s' fun r => no ⟨s', ea, eh, r⟩
      exact ⟨i + 1, t, by simp only [refutes]; rw [← eh]; exact r⟩
    · exact ⟨0, s, by simp [refutes, e]⟩

/-! ### The claim a recursion proves -/

section Recursion
open PanZk.Zkvm.FixedPointSemVmVerifier

/-- One step of the kernel between two headers: what a leaf's proof establishes. -/
def KernelStep (H : Commit) (cfg : Config) (be : Backend P) (x : Header × Header) : Prop :=
  ∃ s a s', header H s = x.1 ∧ apply cfg be s a = some s' ∧ header H s' = x.2

/-- A chain of kernel steps is an honest claim with those headers, or a collision. -/
theorem honest_of_chain {H : Commit} {cfg : Config} {be : Backend P} : ∀ {xs : List (Header × Header)} {h h' : Header},
    ChainTransitions xs h h' → (∀ x ∈ xs, KernelStep H cfg be x) →
      Collision H ∨ ∃ s steps, header H s = h ∧ Runs H cfg be s steps ∧ steps.map (·.2) = xs.map (·.2) := by
  intro xs h h' ch
  induction ch with
  | single a b =>
    intro all
    obtain ⟨s, act, s', e, ap, e'⟩ := all _ List.mem_cons_self
    exact .inr ⟨s, [(act, b)], e, ⟨s', ap, e', trivial⟩, rfl⟩
  | @cons a b c rest _ ih =>
    intro all
    obtain ⟨s, act, s', e, ap, e'⟩ := all _ List.mem_cons_self
    rcases ih fun x hx => all x (List.mem_cons_of_mem _ hx) with col | ⟨t, steps, et, r, hs⟩
    · exact .inl col
    · rcases header_inj (e'.trans et.symm) with rfl | col
      · exact .inr ⟨s, (act, b) :: steps, e, ⟨s', ap, e', r⟩, by simp only [List.map_cons, hs]⟩
      · exact .inl col

/-- **The batch a verified recursion proves is never refuted.** For a recursion node the fixed-point verifier accepts
(`verified`), whose leaves are steps of the kernel (`leaves`: what the leaf key's soundness gives of each leaf proof it
accepted, with outcome 0 and a sound plan, `AllLeavesSound`): there is a claim from the root's header before to its
header after, with one header a leaf, that is the kernel's run, and any refutation of it exhibits a collision. -/
theorem proven_claim_unrefuted {Vk : Type} [DecidableEq Vk] {H : Commit} {cfg : Config} {be : Backend P} {selfVk : Vk} {out : Nat}
    {u : UniformPlanConfig} {cl : FixedPointPublicClaim Vk Header} {cs : List (FixedPointTree Vk Header)}
    (verified : FixedPointTree.TreeVerified (.recFold selfVk out u cl cs))
    (leaves : ∀ x ∈ (FixedPointTree.recFold selfVk out u cl cs).leafTransitions, KernelStep H cfg be x) :
    FixedPointTree.AllLeavesSound cl.leafVk cl.budget (.recFold selfVk out u cl cs) ∧
    (Collision H ∨ ∃ c : Claim P, c.start = cl.preState ∧ Honest H cfg be c ∧
      c.steps.map (·.2) = (FixedPointTree.recFold selfVk out u cl cs).leafTransitions.map (·.2) ∧
      ∀ i t, refutes H cfg be c.start c.steps i t = true → Collision H) := by
  obtain ⟨_, sound⟩ := fixed_point_semvm_verifier_sound (.recFold selfVk out u cl cs)
  obtain ⟨all, chain⟩ := sound selfVk out u cl cs rfl verified
  refine ⟨all, ?_⟩
  rcases honest_of_chain chain leaves with col | ⟨s, steps, e, r, hs⟩
  · exact .inl col
  · have honest : Honest H cfg be ⟨cl.preState, steps⟩ := ⟨s, e, r⟩
    exact .inr ⟨⟨cl.preState, steps⟩, rfl, honest, hs, solanaSquared_court_never_slashes_honest honest⟩

end Recursion

/-! ### The bonds -/

/-- `$DREGG` at stake over one claim: the proposer's bond, what challengers put up and got, and what was burned. -/
structure Bonds where
  proposer : Nat
  challengers : Int
  burned : Nat
  deriving DecidableEq, Repr

/-- One challenge, which costs `stake`: refuted, the proposer's bond goes, half to the challenger and the rest burned; not
refuted, the stake is the proposer's. -/
def settle (stake : Nat) (b : Bonds) (refuted : Bool) : Bonds :=
  if refuted then ⟨0, b.challengers + (b.proposer / 2 : Nat), b.burned + (b.proposer - b.proposer / 2)⟩
  else ⟨b.proposer + stake, b.challengers - stake, b.burned⟩

/-- The bonds move and are not made. -/
theorem settle_conserves (stake : Nat) (b : Bonds) (r : Bool) :
    ((settle stake b r).proposer : Int) + (settle stake b r).challengers + (settle stake b r).burned =
      b.proposer + b.challengers + b.burned := by
  unfold settle; split <;> simp only [] <;> omega

def settleAll (H : Commit) (cfg : Config) (be : Backend P) (c : Claim P) (stake : Nat) (b : Bonds)
    (cs : List (Nat × L2State)) : Bonds :=
  cs.foldl (fun b x => settle stake b (refutes H cfg be c.start c.steps x.1 x.2)) b

/-- **Challenging an honest claim pays the proposer.** Under any list of challenges an honest proposer's bond grows by every
stake put up against it, or a collision is exhibited. -/
theorem honest_bond_never_falls {H : Commit} {cfg : Config} {be : Backend P} {c : Claim P} (honest : Honest H cfg be c)
    (stake : Nat) : ∀ (cs : List (Nat × L2State)) (b : Bonds),
      Collision H ∨ (settleAll H cfg be c stake b cs).proposer = b.proposer + stake * cs.length
  | [], b => .inr (by simp [settleAll])
  | x :: cs, b => by
    cases r : refutes H cfg be c.start c.steps x.1 x.2 with
    | true => exact .inl (solanaSquared_court_never_slashes_honest honest x.1 x.2 r)
    | false =>
      rcases honest_bond_never_falls honest stake cs (settle stake b false) with col | e
      · exact .inl col
      · refine .inr ?_
        show (settleAll H cfg be c stake (settle stake b (refutes H cfg be c.start c.steps x.1 x.2)) cs).proposer = _
        rw [r, e]
        simp only [settle, Bool.false_eq_true, ite_false, List.length_cons, Nat.mul_succ]; omega

/-! ## A batch of every kind, and what is refused

The floor here is a real one: the canonical program that takes 5 off its input once, with two circuits admitted for it
(`VkRefinement.Proofs`), a key each. The verifier of a leg checks the relation those circuits state; the one of writes
accepts everything, so that what is refused below is refused by the kernel. -/

namespace Example
set_option exponentiation.threshold 512
open PanZk.ZkLean.VkRefinement (CanonProg CircuitDesc CircuitSat VkAdmits)

/-- `assert 5 ≤ balance; balance := balance - 5`, run once. -/
def spend5 : CanonProg :=
  .mk (.loop (.lit (.succ .zero)) (.seq (.assertLe (.lit 5) (.reg .r0)) (.set .r0 (.sub (.reg .r0) (.lit 5))))) (.reg .r0)

/-- One row, two gates: `5 * 1 = w`, `w + out = in`. -/
def folded : CircuitDesc :=
  .mk (.succ .zero) (.cons (.mul (.lit 5) (.lit (.succ .zero)) (.wit .zero)) (.cons (.add (.wit .zero) .out .inp) .nil))

/-- One gate a debit: `5 + out = in`. -/
def unrolled : CircuitDesc := .mk (.succ .zero) (.cons (.add (.lit 5) .out .inp) .nil)

theorem folded_admitted : VkAdmits (.mk spend5 folded) := PanZk.ZkLean.VkRefinement.Proofs.debit_admitted (.succ .zero) 5
theorem unrolled_admitted : VkAdmits (.mk spend5 unrolled) :=
  PanZk.ZkLean.VkRefinement.Proofs.debit_naive_admitted (.succ .zero) 5

def usd : Asset := 7#64
def payer : Key := 1#400
def wallet : Key := 2#400
def cell : Key := 3#400
def pool : Key := 4#400
def keyUnrolled : Digest := 10#400
def keyFolded : Digest := 11#400
def keyAny : Digest := 12#400
def floor5 : Digest := 100#400

def input (st : LegStatement) : Nat := st.before.toNat
def output (st : LegStatement) : Nat := st.after.toNat

def be : Backend Unit where
  builtin _ _ := true
  bytecode _ _ := true
  leg vk st _ := if vk = keyUnrolled ∨ vk = keyFolded then decide (5 + output st = input st) else decide (vk = keyAny)
  handover _ _ _ _ _ _ := true
  floor f vk _ := decide (f = floor5) && (decide (vk = keyUnrolled) || decide (vk = keyFolded))

def allows : Floors := fun f => if f = floor5 then programFloor spend5 input output else fun _ => False

/-- An accepted leg under either key has a satisfying assignment of that key's circuit. -/
theorem leg_sat {vk : Digest} {c : CircuitDesc} (hv : vk = keyUnrolled ∨ vk = keyFolded)
    (hc : ∀ i o, 5 + o = i → ∃ wit, CircuitSat c i o wit) (st : LegStatement) (p : Unit) (h : be.leg vk st p = true) :
    ∃ wit, CircuitSat c (input st) (output st) wit := by
  simp only [be, if_pos hv, decide_eq_true_eq] at h
  exact hc _ _ h

/-- The floor's verifier accepts only keys that refine it. -/
theorem floorSound : FloorSound be allows := by
  intro f vk p h
  simp only [be, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, h⟩ := h
  have fl : allows floor5 = programFloor spend5 input output := by unfold allows; rw [if_pos rfl]
  have add5 : ∀ o, PanZk.ZkLean.VkRefinement.add 5 o = 5 + o := by
    intro o; induction o with
    | zero => rfl
    | succ o ih => exact congrArg Nat.succ ih
  rcases h with rfl | rfl
  · refine floorHolds_of_admits fl (leg_sat (.inl rfl) fun i o e => ⟨fun _ _ => 0, ?_⟩) unrolled_admitted
    exact ⟨i, rfl, (add5 o).trans e, trivial⟩
  · refine floorHolds_of_admits fl (leg_sat (.inr rfl) fun i o e => ⟨fun _ _ => 5, ?_⟩) folded_admitted
    exact ⟨i, rfl, rfl, (add5 o).trans e, trivial⟩

def cfg : Config where
  bridged a := a == usd
  assetOf _ := 0#64
  deposits := [⟨usd, 500, cell⟩]
  empty := 0#400

def start : L2State where
  accounts := [(payer, .svm 1000 none 0#400), (wallet, .svm 50 (some (usd, 0)) 0#400),
    (cell, .vk ⟨keyUnrolled, some floor5, 100#400, [], 0⟩), (pool, .vk ⟨keyAny, none, 0#400, [(native, 300)], 0⟩)]
  registry := [keyUnrolled, keyFolded, keyAny]
  vault := []
  fees := 0
  inbox := 0
  done := []
  bondPool := 1000
  slot := 9

/-- A builtin transfer of 20 lamports from the payer to the wallet, with a fee of 5. -/
def transfer : Exec Unit := ⟨1#400, [(payer, .svm 975 none 0#400), (wallet, .svm 70 (some (usd, 0)) 0#400)], .builtin (), [], [], 5⟩

/-- A program's transaction that calls the cell: 200 of the cell's dollars go to the wallet. -/
def callsCell : Exec Unit :=
  ⟨2#400, [(wallet, .svm 70 (some (usd, 200)) 0#400)], .bytecode (), [⟨cell, 95#400, [⟨usd, -200#64⟩], ()⟩], [], 0⟩

/-- An intent: the cell gives 100 dollars for 30 of the pool's lamports. -/
def swap : Exec Unit :=
  ⟨3#400, [], .builtin (), [⟨cell, 90#400, [⟨usd, -100#64⟩, ⟨native, 30#64⟩], ()⟩,
    ⟨pool, 1#400, [⟨usd, 100#64⟩, ⟨native, -30#64⟩], ()⟩], [], 0⟩

/-- 40 dollars leave the pool for L1. -/
def leave : Exec Unit := ⟨5#400, [], .builtin (), [⟨pool, 2#400, [⟨usd, -40#64⟩], ()⟩], [(usd, 40)], 0⟩

def batch : List (Action Unit) :=
  [.deposit, .exec transfer, .exec callsCell, .exec swap, .upgrade 4#400 cell keyFolded () (), .exec leave, .tick]

/-- Every kind of action in one batch, accepted; the cell has its new key, and the vault 460 of the 500 dollars. -/
theorem batch_runs : ∃ s, applyAll cfg be start batch = some s ∧
    get cell s.accounts = some (.vk ⟨keyFolded, some floor5, 90#400, [(usd, 200), (native, 30)], 3⟩) ∧
    circulating s usd = 460 ∧ net s.vault usd = 460 ∧ s.fees = 5 :=
  ⟨(applyAll cfg be start batch).get (by kernel_decide), by kernel_decide⟩

theorem start_floored : Floored be allows start := by
  intro k v f g e
  have : v.vk = keyUnrolled ∧ v.floor = some floor5 ∨ v.floor = none := by
    simp only [start, get] at g
    split at g
    · cases g
    · split at g
      · cases g
      · split at g
        · obtain rfl := Account.vk.inj (Option.some.inj g); exact .inl ⟨rfl, rfl⟩
        · split at g
          · obtain rfl := Account.vk.inj (Option.some.inj g); exact .inr rfl
          · cases g
  rcases this with ⟨hv, hf⟩ | h
  · rw [hf] at e; obtain rfl := Option.some.inj e
    rw [hv]; exact floorSound _ _ () (by decide)
  · rw [h] at e; cases e

/-- The three theorems on that batch: their hypotheses hold of it. -/
theorem batch_backed : ∃ s, applyAll cfg be start batch = some s ∧ circulating s usd = net s.vault usd ∧ Floored be allows s := by
  obtain ⟨s, h, _⟩ := batch_runs
  refine ⟨s, h, solanaSquared_bridged h ?_ rfl rfl, ?_⟩
  · intro e he n b m d q
    simp only [start, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> cases q
  · exact (solanaSquared_upgrade_preserves_floor (k := cell) (f := floor5) floorSound batch h start_floored
      (v := ⟨keyUnrolled, some floor5, 100#400, [], 0⟩) rfl rfl).1

/-! ### Refused -/

/-- The pool's key accepts every proof, and its owner proves it moved 100 dollars in from nowhere: refused, though the
proof was accepted. -/
theorem inflation_refused :
    be.leg keyAny ⟨6#400, pool, 0, 9, 0#400, 1#400, [⟨usd, 100#64⟩]⟩ () = true ∧
      apply cfg be start (.exec ⟨6#400, [], .builtin (), [⟨pool, 1#400, [⟨usd, 100#64⟩], ()⟩], [], 0⟩) = none := by
  kernel_decide

/-- Balances may not go below nothing to make another's: refused with the deltas adding up. -/
theorem debt_refused : apply cfg be start (.exec ⟨6#400, [(wallet, .svm 50 (some (usd, 100)) 0#400)], .bytecode (),
    [⟨pool, 1#400, [⟨usd, -100#64⟩], ()⟩], [], 0⟩) = none := by kernel_decide

/-- Writes that make lamports: refused, though the evidence was accepted. -/
theorem written_inflation_refused :
    apply cfg be start (.exec ⟨6#400, [(payer, .svm 1001 none 0#400)], .bytecode (), [], [], 0⟩) = none := by kernel_decide

/-- A program's write to a `VkAccount`, and a mint of the bridge's dollars: refused. -/
theorem write_refused :
    apply cfg be start (.exec ⟨6#400, [(pool, .svm 300 none 0#400)], .bytecode (), [], [], 0⟩) = none ∧
      apply { cfg with assetOf := fun _ => usd } be start (.exec ⟨6#400, [(9#400, .mint 0 usd 100 0#400),
        (wallet, .svm 50 (some (usd, 100)) 0#400)], .bytecode (), [], [], 0⟩) = none := by kernel_decide

/-- An upgrade to a key the floor does not admit, and to one nobody registered: refused. -/
theorem upgrade_refused :
    apply cfg be start (.upgrade 6#400 cell keyAny () ()) = none ∧
      apply cfg be { start with registry := [keyUnrolled] } (.upgrade 6#400 cell keyFolded () ()) = none := by kernel_decide

/-- A transfer done twice, and a deposit taken twice: the second is refused. -/
theorem double_spend_refused :
    applyAll cfg be start [.exec transfer, .exec transfer] = none ∧ applyAll cfg be start [.deposit, .deposit] = none := by
  kernel_decide

/-- Lamports to an address with no account make one. -/
theorem deposit_makes_an_account :
    ((apply { cfg with bridged := fun _ => true, deposits := [⟨native, 5, 9#400⟩] } be start .deposit).bind
      fun s => get 9#400 s.accounts) = some (.svm 5 none 0#400) := by kernel_decide

/-- A commitment with no collision on the states used here, for running the court. -/
def H : Commit where
  accounts x := BitVec.ofNat 400 ((x.1.map fun e => match e.2 with | .svm l _ _ => l | _ => 7).sum + 10000 * x.2.1)
  registry r := BitVec.ofNat 400 r.length

/-- The court on the transfer: the true claim stands against its own opening; a claim that the state did not change is
refuted by it. -/
theorem court_runs :
    let after := (apply cfg be start (.exec transfer)).map (header H)
    refutes H cfg be (header H start) [(.exec transfer, after.get (by kernel_decide))] 0 start = false ∧
      refutes H cfg be (header H start) [(.exec transfer, header H start)] 0 start = true := by kernel_decide

end Example

#assert_std_axioms solanaSquared_zero_inflation solanaSquared_bridged vkAccount_needs_its_key no_replay apply_floored
  solanaSquared_upgrade_preserves_floor floorHolds_of_admits solanaSquared_court_never_slashes_honest court_refutes_false
  proven_claim_unrefuted honest_bond_never_falls settle_conserves Example.floorSound Example.batch_runs Example.batch_backed
  Example.inflation_refused Example.debt_refused Example.written_inflation_refused Example.write_refused
  Example.upgrade_refused Example.double_spend_refused Example.court_runs native_deposit_taken
  Example.deposit_makes_an_account

end PanZk.Zkvm.SolanaSquared
