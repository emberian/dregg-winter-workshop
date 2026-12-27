-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.FixedPointSemVmSpec
import PanZk.Bushel.Spec
import PanZk.ZkLean.VkRefinement
import Dsig.Tactics.KernelDecide
import Dsig.Tooth
import Dsig.Compiler.SlabKeccak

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

* `solanaSquared_zero_inflation`: over any batch, of each asset that the vault counts, what the ledger holds changes by what the vault took
  in less what it paid out. It holds **for every backend**, one that accepts every proof included: the kernel computes
  what each account holds, before and after, and refuses an action that does not balance. A key's owner can prove
  anything about its own state and mints nothing. `solanaSquared_bridged`: for an asset of the bridge no account of the
  ledger is a mint, so holdings are backed by the vault one for one. A mint of the ledger's own counts its supply as a
  debt, so its asset's holdings grow by what its program issues.
* `deposit_never_waits`: whatever is deposited on L1, to whatever address, the queue moves on. A deposit is credited, or, when
  no account can take it, leaves again to its own address (`Action.refund`): one of the two, and the state says which.
* `vkAccount_needs_its_key`: a `VkAccount` changes only by a proof under its own key, an upgrade, or a deposit to it.
* `no_stranger_can_squat_derived_account`: an account of a key is made at the address of its key, floor and first commitment (`Config.home`), so nobody
  makes another there; `lamports_before_the_account`: lamports that came to the address first are the account's.
* `no_foreign_tx_squatting`: for a transaction distinguished from the action's handover digest, an intended account in its message
  must take part in the action that first marks it done, by accepted evidence about that transaction or a proof under its own key.
* `solanaSquared_upgrade_preserves_floor`: an account with a floor keeps it, and every update it ever takes is one the
  floor allows, across upgrades, given that an accepted floor proof is true (`FloorSound`). `floorHolds_of_admits` is
  that fact for a floor that is a canonical program and a key whose circuit is admitted for it (`VkAdmits`).
* `solanaSquared_court_never_slashes_honest`: the L1 court re-executes one step of a claimed trace on an opened state.
  A trace of kernel steps is never refuted, unless what the trace's states and the opened one gave the hashes is
  `Broken`: two entries of that list differ and have one digest. A claim that is not such a trace is refuted at some step
  (`court_refutes_false`). `proven_claim_unrefuted` gives the first for the trace a verified recursion proves
  (`fixed_point_semvm_verifier_sound`), and `honest_bond_never_falls` says what a proposer's bond does under any list of
  challenges. `SolanaSquaredBook/Court.lean` has the same of the step book's trees, down to the blocks they compress.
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

/-- Domain separation tag `"DRGRIGHT/v1"` (11 ASCII bytes) for derived bearer sub-assets issued by a `VkAccount`. -/
def drgRightTag : List UInt8 := [0x44, 0x52, 0x47, 0x52, 0x49, 0x47, 0x48, 0x54, 0x2F, 0x76, 0x31]

theorem drgRightTag_eq : drgRightTag = "DRGRIGHT/v1".toUTF8.toList := by kernel_decide

/-- Canonical 69-byte message `"DRGRIGHT/v1" || home (50B LE) || kind (8B LE)` hashed by one-block RFC 9861 `TurboSHAKE256` (`0x1F`). -/
def subAssetMsg (home : Key) (kind : BitVec 64) : List UInt8 :=
  drgRightTag ++ home.toLeBytes ++ Dsig.Compiler.SlabKeccak.le8 kind

@[simp] theorem subAssetMsg_length (home : Key) (kind : BitVec 64) :
    (subAssetMsg home kind).length = 69 := by
  simp [subAssetMsg, drgRightTag, Dsig.Compiler.SlabKeccak.le8]

theorem le8_inj {x y : BitVec 64} (h : Dsig.Compiler.SlabKeccak.le8 x = Dsig.Compiler.SlabKeccak.le8 y) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have ht : i / 8 < 8 := by omega
  have hu : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have hbyte : Dsig.Compiler.SlabKeccak.byteOf x (i / 8) = Dsig.Compiler.SlabKeccak.byteOf y (i / 8) := by
    rw [← Dsig.Compiler.SlabKeccak.byteAt_le8 x (i / 8) ht, ← Dsig.Compiler.SlabKeccak.byteAt_le8 y (i / 8) ht, h]
  have hbit := congrArg (fun b : UInt8 => b.toNat.testBit (i % 8)) hbyte
  rw [Dsig.Compiler.SlabKeccak.byteOf_bit x (i / 8) (i % 8) hu,
    Dsig.Compiler.SlabKeccak.byteOf_bit y (i / 8) (i % 8) hu,
    show 8 * (i / 8) + i % 8 = i by omega] at hbit
  exact hbit

/-- The 69-byte `"DRGRIGHT/v1"` preimage determines both the issuing `home` `VkAccount` address and the 64-bit `kind` uniquely. -/
theorem subAssetMsg_inj {h₁ h₂ : Key} {k₁ k₂ : BitVec 64}
    (e : subAssetMsg h₁ k₁ = subAssetMsg h₂ k₂) : h₁ = h₂ ∧ k₁ = k₂ := by
  unfold subAssetMsg at e
  rw [List.append_assoc, List.append_assoc] at e
  obtain ⟨eHome, eKind⟩ := List.append_inj (List.append_cancel_left e) (by simp)
  exact ⟨Dsig.Digest50.toLeBytes_inj eHome, le8_inj eKind⟩

/-- Full 50-byte `TurboSHAKE256("DRGRIGHT/v1" || home || kind)` digest of a derived sub-asset. -/
def subAssetDigest (home : Key) (kind : BitVec 64) : Digest :=
  Dsig.Compiler.SlabKeccak.turboShake256Block50Digest (subAssetMsg home kind) 0x1F

/-- Derived 64-bit bearer sub-asset id `"DRGRIGHT/v1"` issued solely by the `VkAccount` at `home` for sub-kind `kind`.
Bit 63 is set so every derived bearer sub-asset is unconditionally distinct from `native` (`0#64`). -/
def subAsset (home : Key) (kind : BitVec 64) : Asset :=
  Dsig.Compiler.SlabKeccak.turboShakeOut (subAssetMsg home kind) 0x1F 0 ||| (1#64 <<< 63)

theorem subAsset_ne_native (home : Key) (kind : BitVec 64) : subAsset home kind ≠ native := by
  intro h
  have hbit := congrArg (fun x : BitVec 64 => x.getLsbD 63) h
  simp only [subAsset, BitVec.getLsbD_or, show (1#64 <<< 63 : BitVec 64).getLsbD 63 = true by decide,
    Bool.or_true, show native.getLsbD 63 = false by decide] at hbit
  cases hbit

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
        rw [net, ih fun e he => hy e (List.mem_cons_of_mem _ he), ite_eq_right (hy (b, n) List.mem_cons_self)]; rfl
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
  /-- How many updates it has had, and more after a change of key (`firstOfNext`). -/
  nonce : Nat
  deriving DecidableEq, Repr

/-- How many counts a key has. A key whose owner signs with one-time keys has as many of those, and the count says which one signs. -/
def generation : Nat := 1024

/-- **A change of key begins the next generation**: the first count that no key before had. An account goes on counting, so no count comes twice, and what was signed
for one is good at no other; and each new key has all the counts of a generation before it. -/
def firstOfNext (n : Nat) : Nat := (n / generation + 1) * generation

theorem lt_firstOfNext (n : Nat) : n < firstOfNext n := by
  unfold firstOfNext generation; omega

/-- **An update is for a count of the generation that the account is in**: `skip` counts are left out, and the one after them has the account's key still. A key signs for its own generation
alone, so nobody who signs again has to leave out more. And whoever makes a batch names the count where nobody signed it, for a key that is a program: without this rule two updates would
take an account to its last count, and nothing could be done with it after (`SolanaSquaredBook/Rotation.always_a_next`). -/
def inKey (nonce skip : Nat) : Bool := (nonce + skip) / generation == nonce / generation

@[simp] theorem inKey_zero (n : Nat) : inKey n 0 = true := by simp [inKey]

theorem inKey_iff {n skip : Nat} : inKey n skip = true ↔ (n + skip) / generation = n / generation := beq_iff_eq

theorem firstOfNext_mod (n : Nat) : firstOfNext n % generation = 0 := Nat.mul_mod_left _ _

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
      · rename_i e; subst e; rw [ite_eq_right (Ne.symm h)]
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
      rw [cons, cons, held_put k v a l]; simp only [get, ite_eq_right h]; omega

structure L2State where
  accounts : Ledger
  /-- Keys anyone registered. -/
  registry : List Digest
  /-- The L1 bridge vault's balances. -/
  vault : Balances
  /-- Lamports of fees that no batch has drawn (`Action.draw`). -/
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
  /-- The message that whoever made it ordered, by its salt: it runs when the deposit is taken in, or the deposit goes back. -/
  call : Option Digest := none
  /-- The digest of the owner and the data of an account that comes down whole (`AccountHomes`). -/
  account : Option Digest := none
  /-- The registry entry without which nobody is credited: that of a mint of L1. -/
  entry : Option Digest := none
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
  /-- The place of an address in the ledger's tree. A ledger committed by a tree with fewer places than addresses has an
  account at one address of a place alone, and a deposit makes no account where the place is taken. -/
  place : Key → Nat := BitVec.toNat
  /-- The accounts of the ledger that the transaction with a digest names, programs aside, as the receiver reads them off
  its message. None when it was given no such message. -/
  names : Digest → Option (List Key)
  /-- The salt of the transaction with a digest, which is its message's. -/
  salt : Digest → Option Digest := fun _ => none
  /-- The digest a change of key is done under: of the account, its nonce and the next key. -/
  handoverTx : Key → Nat → Digest → Digest
  /-- The address of an account that is made: of its key, its floor, its first commitment and a number its maker chose. -/
  home : Digest → Option Digest → Digest → Nat → Key
  /-- Derived bearer sub-asset id `"DRGRIGHT/v1"` issued solely by the `VkAccount` at `home` for sub-kind `kind`. -/
  subAsset : Key → BitVec 64 → Asset := SolanaSquared.subAsset
  /-- Preimage opening of an active derived bearer sub-asset to its unique issuing `home` `VkAccount` and `kind`. -/
  subAssetOwner : Asset → Option (Key × BitVec 64) := fun _ => none
  /-- Assets of L1 whose reserve the state does not count beside the ledger: what the ledger holds is the count (`supply_gains`). Never lamports (`counted`). -/
  aside : Asset → Bool := fun _ => false
  /-- Whether an account has room for so much more of an asset, where the ledger's commitment has not room for every balance. Lamports always have. -/
  room : Account → Asset → Nat → Bool := fun _ _ _ => true

/-- The state's vault has a balance of `a`. -/
def Config.counted (cfg : Config) (a : Asset) : Bool := a == native || !cfg.aside a

/-- The exits that the state's vault pays. -/
def Config.paid (cfg : Config) (x : List (Asset × Nat)) : List (Asset × Nat) := x.filter fun e => cfg.counted e.1

@[simp] theorem counted_native (cfg : Config) : cfg.counted native = true := by simp [Config.counted]

theorem counted_of {cfg : Config} {a : Asset} (h : cfg.aside a = false) : cfg.counted a = true := by simp [Config.counted, h]

@[simp] theorem paid_nil (cfg : Config) : cfg.paid [] = [] := rfl

/-- Where nothing is set aside the vault pays every exit. -/
theorem paid_all {cfg : Config} (h : ∀ a, cfg.aside a = false) (x : List (Asset × Nat)) : cfg.paid x = x :=
  List.filter_eq_self.2 fun e _ => counted_of (h e.1)

variable {P : Type}

/-- An update of a `VkAccount`. -/
structure Leg (P : Type) where
  key : Key
  commitment : Digest
  deltas : DeltaVec
  proof : P
  /-- How many of the account's nonces it leaves out. What its holder signed for those, and nobody took, is of no use to anybody after it: so whoever signs again signs for a nonce
  that nothing was signed for. None past the generation of the account's key (`inKey`). -/
  skip : Nat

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
  /-- The same, of a message its signers signed on L1: the deposit last taken in ordered it, and nobody signed it here. -/
  | ordered (proof : P)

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
  /-- A new `VkAccount`, at the address `Config.home` gives it, with the lamports that came there before it. With a floor, a proof that its
  key refines it. -/
  | create (vk : Digest) (floor : Option Digest) (commitment : Digest) (number : Nat) (admission : P)
  /-- A new key for an account: authorized under the present one, and admitted by the floor. It names no transaction: it is
  done under a digest of what it does. -/
  | upgrade (key : Key) (vk : Digest) (skip : Nat) (auth : P) (admission : P)
  /-- The next deposit of L1's queue. -/
  | deposit
  /-- The next deposit of L1's queue, `d`, which no account can take, or whose message is not run: it leaves again. -/
  | refund (d : Deposit)
  | tick
  /-- `n` lamports of the fees leave for whoever settles the batch on the layer above. Nobody signs it: it can go to nobody else. -/
  | draw (n : Nat)

/-- The verifiers the kernel calls. -/
structure Backend (P : Type) where
  builtin : SvmStatement → P → Bool
  bytecode : SvmStatement → P → Bool
  ordered : SvmStatement → P → Bool := fun _ _ => false
  /-- A proof under a user's key. -/
  leg : Digest → LegStatement → P → Bool
  /-- The present key agrees to the next one: transaction, account, nonce, next key. -/
  handover : Digest → Digest → Key → Nat → Digest → P → Bool
  /-- A proof that a key refines a floor. -/
  floor : Digest → Digest → P → Bool
  /-- That an entry with something beside lamports does not stay in the state with a commitment: a call does not run, an account cannot be let in. No action of
  the kernel asks for it: a batch that gives such an entry back claims it. -/
  stuck : Digest → Deposit → P → Bool := fun _ _ _ => false

/-! ## The kernel -/

def solvent (x : Balances) : Bool := x.all fun e => decide (0 ≤ e.2)

/-- Whether `a` is an active non-bridged, non-native derived sub-asset whose sole issuer is `home`. -/
def isHomeSubAsset (cfg : Config) (home : Key) (a : Asset) : Bool :=
  match cfg.subAssetOwner a with
  | some (h, kind) => (h == home) && (cfg.subAsset h kind == a) && !cfg.bridged a && (a != native)
  | none => false

/-- What `isHomeSubAsset` reads: the opening names `home` and a kind whose derived id is `a`, and `a` is neither bridged
nor lamports. -/
theorem isHomeSubAsset_some {cfg : Config} {home : Key} {a : Asset} (h : isHomeSubAsset cfg home a = true) :
    ∃ kind, cfg.subAssetOwner a = some (home, kind) ∧ cfg.subAsset home kind = a ∧ cfg.bridged a = false ∧
      a ≠ native := by
  unfold isHomeSubAsset at h
  split at h
  · rename_i h' kind ho
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨hh, hs⟩, hb⟩, hn⟩ := h
    subst hh
    exact ⟨kind, ho, hs, hb, hn⟩
  · cases h

theorem isHomeSubAsset_unique_home {cfg : Config} {h₁ h₂ : Key} {a : Asset}
    (e₁ : isHomeSubAsset cfg h₁ a = true) (e₂ : isHomeSubAsset cfg h₂ a = true) : h₁ = h₂ := by
  obtain ⟨_, o₁, _⟩ := isHomeSubAsset_some e₁
  obtain ⟨_, o₂, _⟩ := isHomeSubAsset_some e₂
  exact (Prod.mk.inj (Option.some.inj (o₁.symm.trans o₂))).1

theorem isHomeSubAsset_not_bridged {cfg : Config} {home : Key} {a : Asset}
    (h : isHomeSubAsset cfg home a = true) : cfg.bridged a = false := by
  obtain ⟨_, _, _, hb, _⟩ := isHomeSubAsset_some h
  exact hb

theorem isHomeSubAsset_ne_native {cfg : Config} {home : Key} {a : Asset}
    (h : isHomeSubAsset cfg home a = true) : a ≠ native := by
  obtain ⟨_, _, _, _, hn⟩ := isHomeSubAsset_some h
  exact hn

/-- Solvency of a `VkAccount` port at `home`: every asset balance entry is nonnegative except `home`'s own derived bearer sub-assets,
where negative balance records `home`'s outstanding issued bearer supply (just as `Account.mint` records `-supply`). -/
def portSolvent (cfg : Config) (home : Key) (x : Balances) : Bool :=
  x.all fun e => decide (0 ≤ e.2) || isHomeSubAsset cfg home e.1

theorem portSolvent_of_solvent (cfg : Config) (home : Key) {x : Balances} (h : solvent x = true) :
    portSolvent cfg home x = true := by
  refine List.all_eq_true.2 fun e he => ?_
  rw [List.all_eq_true.1 h e he, Bool.true_or]

theorem net_nonneg_of_portSolvent {cfg : Config} {home : Key} {a : Asset}
    (hna : isHomeSubAsset cfg home a = false) :
    ∀ {x : Balances}, portSolvent cfg home x = true → 0 ≤ net x a
  | [], _ => by simp [net]
  | (b, n) :: l, h => by
    simp only [portSolvent, List.all_cons, Bool.and_eq_true] at h
    have ih := net_nonneg_of_portSolvent hna h.2
    simp only [net]
    by_cases hba : b = a
    · subst hba
      rw [hna, Bool.or_false, decide_eq_true_eq] at h
      have := h.1
      simp only [ite_true]
      omega
    · simp only [ite_eq_right hba]
      omega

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
  { v with commitment := g.commitment, port := adjust v.port (ofDeltas g.deltas), nonce := v.nonce + g.skip + 1 }

/-- What the proof of a leg must state. -/
def VkAccount.states (v : VkAccount) (tx : Digest) (slot : Nat) (g : Leg P) : LegStatement :=
  ⟨tx, g.key, v.nonce + g.skip, slot, v.commitment, g.commitment, g.deltas⟩

/-- One leg: a proof under the account's own key, balances that stay nonnegative, and a count of the key's generation. -/
def leg (be : Backend P) (tx : Digest) (slot : Nat) (l : Ledger) (g : Leg P) : Option Ledger :=
  match get g.key l with
  | some (.vk v) =>
    if be.leg v.vk (v.states tx slot g) g.proof && solvent (v.after g).port && inKey v.nonce g.skip then some (put g.key (.vk (v.after g)) l)
    else none
  | _ => none

def legAll (be : Backend P) (tx : Digest) (slot : Nat) : Ledger → List (Leg P) → Option Ledger
  | l, [] => some l
  | l, g :: gs =>
    match leg be tx slot l g with
    | none => none
    | some l' => legAll be tx slot l' gs

/-- One leg with `Config`-aware `DRGRIGHT/v1` bearer sub-asset issuance at `g.key`: every non-home asset stays nonnegative,
while `g.key` may carry negative supply debt on its own `isHomeSubAsset cfg g.key` sub-assets. -/
def legCfg (cfg : Config) (be : Backend P) (tx : Digest) (slot : Nat) (l : Ledger) (g : Leg P) : Option Ledger :=
  match get g.key l with
  | some (.vk v) =>
    if be.leg v.vk (v.states tx slot g) g.proof && portSolvent cfg g.key (v.after g).port && inKey v.nonce g.skip then
      some (put g.key (.vk (v.after g)) l)
    else none
  | _ => none

def legAllCfg (cfg : Config) (be : Backend P) (tx : Digest) (slot : Nat) : Ledger → List (Leg P) → Option Ledger
  | l, [] => some l
  | l, g :: gs =>
    match legCfg cfg be tx slot l g with
    | none => none
    | some l' => legAllCfg cfg be tx slot l' gs

theorem legCfg_of_leg (cfg : Config) {be : Backend P} {tx : Digest} {slot : Nat} {l l' : Ledger} {g : Leg P}
    (h : leg be tx slot l g = some l') : legCfg cfg be tx slot l g = some l' := by
  unfold leg at h
  unfold legCfg
  split at h
  · rename_i v e
    split at h
    · rename_i c
      simp only [Bool.and_eq_true] at c
      rw [c.1.1, portSolvent_of_solvent cfg g.key c.1.2, c.2]
      simpa using h
    · cases h
  · cases h

theorem legAllCfg_of_legAll (cfg : Config) {be : Backend P} {tx : Digest} {slot : Nat} :
    ∀ {gs : List (Leg P)} {l l' : Ledger}, legAll be tx slot l gs = some l' → legAllCfg cfg be tx slot l gs = some l'
  | [], _, _, h => by simpa [legAll, legAllCfg] using h
  | g :: gs, l, l', h => by
    simp only [legAll] at h
    split at h
    · cases h
    · rename_i l₁ e
      simp only [legAllCfg, legCfg_of_leg cfg e]
      exact legAllCfg_of_legAll cfg h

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
  | .ordered p => be.ordered st p

/-- Whose turn it is: evidence without signatures is of the message that the deposit last taken in ordered. -/
def inTurn (cfg : Config) (s : L2State) (tx : Digest) : Evidence P → Bool
  | .ordered _ => s.inbox != 0 && (cfg.salt tx).isSome && ((cfg.deposits[s.inbox - 1]?).bind (·.call)) == cfg.salt tx
  | _ => true

/-- What an action moves, in all: it must come to nothing. -/
def flow (e : Exec P) (written : Balances) : Balances :=
  written ++ e.legs.flatMap (fun g => ofDeltas g.deltas) ++ amounts e.exits ++ [(native, (e.fee : Int))]

/-- The accounts an action changes. -/
def Exec.touches (e : Exec P) : List Key := e.writes.map (·.1) ++ e.legs.map (·.key)

/-- **Whose transaction it is**: an action does the transaction of its digest only when it touches an account, and every
account the transaction names is one it writes or has a leg of. Otherwise anyone could use up the digest of a transaction
whose accounts they leave as they were. -/
def Exec.does (cfg : Config) (e : Exec P) : Bool :=
  !e.touches.isEmpty &&
    match cfg.names e.tx with
    | none => false
    | some ks => ks.all fun k => e.touches.contains k

/-- An action cleared, whoever's transaction it is. -/
def clear (cfg : Config) (be : Backend P) (s : L2State) (e : Exec P) : Option L2State :=
  if s.done.contains e.tx then none
  else if !(e.writes.isEmpty || (evidenceOk be (statementOf s e) e.evidence && inTurn cfg s e.tx e.evidence)) then none
  else match writeAll cfg s.accounts e.writes with
    | none => none
    | some (l, written) =>
      match legAllCfg cfg be e.tx s.slot l e.legs with
      | none => none
      | some l' =>
        let vault := adjust s.vault (neg (amounts (cfg.paid e.exits)))
        if balanced (flow e written) && solvent vault then
          some { s with accounts := l', vault, fees := s.fees + e.fee, done := e.tx :: s.done }
        else none

def exec (cfg : Config) (be : Backend P) (s : L2State) (e : Exec P) : Option L2State :=
  if e.does cfg then clear cfg be s e else none

/-- Add a deposit to an account that can hold its asset. -/
def creditTo (a : Asset) (n : Nat) : Account → Option Account
  | .svm l none d => if a = native then some (.svm (l + n) none d) else none
  | .svm l (some (b, m)) d =>
    if a = native then some (.svm (l + n) (some (b, m)) d)
    else if b = a then some (.svm l (some (b, m + n)) d) else none
  | .mint l b s d => if a = native then some (.mint (l + n) b s d) else none
  | .vk v => some (.vk { v with port := bump a n v.port })

/-- No account of the ledger is at the place of `k`. -/
def free (cfg : Config) (k : Key) (l : Ledger) : Bool := l.all fun e => cfg.place e.1 != cfg.place k

/-- Where the account `d` brings is put: at its address, if nothing is there but lamports, which it then has too. -/
def arrived (cfg : Config) (l : Ledger) (d : Deposit) (x : Digest) : Option Account :=
  match get d.to l with
  | some (.svm n none y) => if d.asset = native ∧ y = cfg.empty then some (.svm (n + d.amount) none x) else none
  | some _ => none
  | none => if d.asset = native ∧ free cfg d.to l = true then some (.svm d.amount none x) else none

/-- The account a deposit goes to, after it. Lamports make an account where there is none and the place is free. `none`:
no account can take the deposit. -/
def credited (cfg : Config) (l : Ledger) (d : Deposit) : Option Account :=
  if !cfg.bridged d.asset then none
  else match d.account with
  | some x => arrived cfg l d x
  | none => match get d.to l with
    | some v => if d.asset = native ∨ cfg.room v d.asset d.amount = true then creditTo d.asset d.amount v else none
    | none => if d.asset = native ∧ free cfg d.to l = true then some (.svm d.amount none cfg.empty) else none

/-- The same in the state: where the deposit is of a mint of L1, only when that is registered. -/
def taken (cfg : Config) (s : L2State) (d : Deposit) : Option Account :=
  if d.entry.all s.registry.contains then credited cfg s.accounts d else none

theorem taken_some {cfg : Config} {s : L2State} {d : Deposit} {v : Account} (h : taken cfg s d = some v) : credited cfg s.accounts d = some v := by
  unfold taken at h; split at h
  · exact h
  · cases h

@[simp] theorem taken_plain {cfg : Config} {s : L2State} {d : Deposit} (h : d.entry = none) : taken cfg s d = credited cfg s.accounts d := by
  simp [taken, h]

def admits (be : Backend P) (floor : Option Digest) (vk : Digest) (p : P) : Bool :=
  match floor with
  | none => true
  | some f => be.floor f vk p

/-- A new key for the account at `k`, done under `tx`, for its nonce `n`. The key has the counts of the next generation. -/
def rekey (be : Backend P) (s : L2State) (tx : Digest) (k : Key) (v : VkAccount) (n : Nat) (vk : Digest) (auth p : P) : Option L2State :=
  if !s.done.contains tx && s.registry.contains vk && be.handover v.vk tx k n vk auth && admits be v.floor vk p && n / generation == v.nonce / generation then
    some { s with accounts := put k (.vk { v with vk, nonce := firstOfNext n }) s.accounts, done := tx :: s.done }
  else none

/-- What a new account has: what was at its address, if that was nothing or lamports alone. `none`: something else is there. -/
def waiting (cfg : Config) : Option Account → Option Balances
  | none => some []
  | some (.svm n none x) => if x = cfg.empty then some [(native, (n : Int))] else none
  | some _ => none

/-- **The kernel.** -/
def apply (cfg : Config) (be : Backend P) (s : L2State) : Action P → Option L2State
  | .exec e => exec cfg be s e
  | .register vk => some { s with registry := vk :: s.registry }
  | .create vk floor c n p =>
    match waiting cfg (get (cfg.home vk floor c n) s.accounts) with
    | none => none
    | some port =>
      if s.registry.contains vk && admits be floor vk p then
        some { s with accounts := put (cfg.home vk floor c n) (.vk ⟨vk, floor, c, port, 0⟩) s.accounts }
      else none
  | .upgrade k vk skip auth p =>
    match get k s.accounts with
    | some (.vk v) => rekey be s (cfg.handoverTx k (v.nonce + skip) vk) k v (v.nonce + skip) vk auth p
    | _ => none
  | .deposit =>
    match cfg.deposits[s.inbox]? with
    | none => none
    | some d =>
      match taken cfg s d with
      | none => none
      | some v => some { s with accounts := put d.to v s.accounts, vault := if cfg.counted d.asset then bump d.asset d.amount s.vault else s.vault, inbox := s.inbox + 1 }
  | .refund d => if cfg.deposits[s.inbox]? = some d ∧ (taken cfg s d = none ∨ d.call.isSome = true ∨ d.account.isSome = true) then some { s with inbox := s.inbox + 1 } else none
  | .tick => some { s with slot := s.slot + 1 }
  | .draw n => if n ≤ s.fees ∧ (n : Int) ≤ net s.vault native then some { s with fees := s.fees - n, vault := bump native (-(n : Int)) s.vault } else none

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
      exact ⟨v, e, c.1.1, c.1.2, (Option.some.inj h).symm⟩
    · cases h
  · cases h

/-- And it is for a count of the generation its account is in. -/
theorem leg_inKey {be : Backend P} {tx : Digest} {slot : Nat} {l l' : Ledger} {g : Leg P} (h : leg be tx slot l g = some l') {v : VkAccount}
    (at_ : get g.key l = some (.vk v)) : inKey v.nonce g.skip = true := by
  unfold leg at h
  simp only [at_] at h
  split at h
  · rename_i c
    simp only [Bool.and_eq_true] at c
    exact c.2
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

theorem legCfg_some {cfg : Config} {be : Backend P} {tx : Digest} {slot : Nat} {l l' : Ledger} {g : Leg P}
    (h : legCfg cfg be tx slot l g = some l') : ∃ v, get g.key l = some (.vk v) ∧
      be.leg v.vk (v.states tx slot g) g.proof = true ∧ portSolvent cfg g.key (v.after g).port = true ∧
      l' = put g.key (.vk (v.after g)) l := by
  unfold legCfg at h
  split at h
  · rename_i v e
    split at h
    · rename_i c
      simp only [Bool.and_eq_true] at c
      exact ⟨v, e, c.1.1, c.1.2, (Option.some.inj h).symm⟩
    · cases h
  · cases h

theorem legCfg_inKey {cfg : Config} {be : Backend P} {tx : Digest} {slot : Nat} {l l' : Ledger} {g : Leg P}
    (h : legCfg cfg be tx slot l g = some l') {v : VkAccount}
    (at_ : get g.key l = some (.vk v)) : inKey v.nonce g.skip = true := by
  unfold legCfg at h
  simp only [at_] at h
  split at h
  · rename_i c
    simp only [Bool.and_eq_true] at c
    exact c.2
  · cases h

theorem legCfg_held {cfg : Config} {be : Backend P} {tx : Digest} {slot : Nat} {l l' : Ledger} {g : Leg P}
    (h : legCfg cfg be tx slot l g = some l') (a : Asset) :
    net (held l') a = net (held l) a + net (ofDeltas g.deltas) a := by
  obtain ⟨v, e, _, _, rfl⟩ := legCfg_some h
  rw [held_put, e]
  simp only [heldBy, Option.map_some, Option.getD_some, Account.holds, VkAccount.after, net_adjust]; omega

theorem legAllCfg_held {cfg : Config} {be : Backend P} {tx : Digest} {slot : Nat} (a : Asset) : ∀ (gs : List (Leg P)) {l l' : Ledger},
    legAllCfg cfg be tx slot l gs = some l' →
      net (held l') a = net (held l) a + net (gs.flatMap fun g => ofDeltas g.deltas) a
  | [], l, l', h => by simp only [legAllCfg, Option.some.injEq] at h; subst h; simp [net]
  | g :: gs, l, l', h => by
    simp only [legAllCfg] at h
    split at h
    · cases h
    · rename_i l₁ e
      rw [legAllCfg_held a gs h, legCfg_held e a, List.flatMap_cons, net_append]; omega

/-- What an executed action was and did. -/
theorem clear_some {cfg : Config} {be : Backend P} {s s' : L2State} {e : Exec P} (h : clear cfg be s e = some s') :
    s.done.contains e.tx = false ∧ (e.writes = [] ∨ evidenceOk be (statementOf s e) e.evidence = true) ∧
    ∃ l written l', writeAll cfg s.accounts e.writes = some (l, written) ∧ legAllCfg cfg be e.tx s.slot l e.legs = some l' ∧
      balanced (flow e written) = true ∧ solvent (adjust s.vault (neg (amounts (cfg.paid e.exits)))) = true ∧
      s' = { s with accounts := l', vault := adjust s.vault (neg (amounts (cfg.paid e.exits))), fees := s.fees + e.fee,
                    done := e.tx :: s.done } := by
  unfold clear at h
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
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff] at ev
    exact ev.imp_right (·.1)
  · cases h

/-- **Nobody uses an order that is not theirs**: writes on the word of an order are of the message that the deposit last taken in named. -/
theorem ordered_in_turn {cfg : Config} {be : Backend P} {s s' : L2State} {e : Exec P} {p : P} (h : clear cfg be s e = some s')
    (some_ : e.writes ≠ []) (o : e.evidence = .ordered p) :
    ∃ d m, 0 < s.inbox ∧ cfg.deposits[s.inbox - 1]? = some d ∧ d.call = some m ∧ cfg.salt e.tx = some m := by
  unfold clear at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i ev
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff] at ev
  have t := (ev.resolve_left some_).2
  rw [o] at t
  simp only [inTurn, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at t
  obtain ⟨⟨n, is⟩, eq⟩ := t
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 is
  rw [hm] at eq
  obtain ⟨d, hd, hc⟩ := Option.bind_eq_some_iff.1 eq
  exact ⟨d, m, by omega, hd, hc, hm⟩

theorem exec_clears {cfg : Config} {be : Backend P} {s s' : L2State} {e : Exec P} (h : exec cfg be s e = some s') :
    e.does cfg = true ∧ clear cfg be s e = some s' := by
  unfold exec at h
  split at h
  · exact ⟨by assumption, h⟩
  · cases h

/-- What an upgrade that is accepted did. -/
theorem rekey_some {be : Backend P} {s s' : L2State} {tx : Digest} {k : Key} {v : VkAccount} {n : Nat} {vk : Digest} {auth p : P}
    (h : rekey be s tx k v n vk auth p = some s') : s.done.contains tx = false ∧ vk ∈ s.registry ∧
      be.handover v.vk tx k n vk auth = true ∧ admits be v.floor vk p = true ∧
      s' = { s with accounts := put k (.vk { v with vk, nonce := firstOfNext n }) s.accounts, done := tx :: s.done } := by
  unfold rekey at h
  split at h
  · rename_i c
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at c
    exact ⟨c.1.1.1.1, List.contains_iff_mem.1 c.1.1.1.2, c.1.1.2, c.1.2, (Option.some.inj h).symm⟩
  · cases h

/-- What an accepted change of key was and did: the account was a key's, its floor admitted the new key, and it has the new
key and the first count of the next generation; nothing else of it changed. -/
theorem upgrade_some {cfg : Config} {be : Backend P} {s s' : L2State} {k : Key} {vk : Digest} {skip : Nat} {auth p : P}
    (h : apply cfg be s (.upgrade k vk skip auth p) = some s') :
    ∃ v, get k s.accounts = some (.vk v) ∧ admits be v.floor vk p = true ∧
      s' = { s with accounts := put k (.vk { v with vk, nonce := firstOfNext (v.nonce + skip) }) s.accounts,
                    done := cfg.handoverTx k (v.nonce + skip) vk :: s.done } := by
  simp only [apply] at h
  split at h
  · rename_i v gv
    obtain ⟨_, _, _, adm, rfl⟩ := rekey_some h
    exact ⟨v, gv, adm, rfl⟩
  · cases h

/-- And it is for a count of the generation its account is in. -/
theorem rekey_inKey{be : Backend P} {s s' : L2State} {tx : Digest} {k : Key} {v : VkAccount} {n : Nat} {vk : Digest} {auth p : P}
    (h : rekey be s tx k v n vk auth p = some s') : n / generation = v.nonce / generation := by
  unfold rekey at h
  split at h
  · rename_i c
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    exact c.2
  · cases h

/-- What a new account has was there. -/
theorem waiting_holds {cfg : Config} {o : Option Account} {port : Balances} (h : waiting cfg o = some port) (a : Asset) :
    net port a = net (heldBy o) a := by
  unfold waiting at h
  split at h
  · obtain rfl := Option.some.inj h; rfl
  · split at h
    · obtain rfl := Option.some.inj h; rfl
    · cases h
  · cases h

/-- Nothing with a key was there. -/
theorem waiting_no_key {cfg : Config} {port : Balances} {v : VkAccount} : waiting cfg (some (.vk v)) ≠ some port := by simp [waiting]

theorem create_some {cfg : Config} {be : Backend P} {s s' : L2State} {vk : Digest} {floor : Option Digest} {c : Digest} {n : Nat} {p : P}
    (h : apply cfg be s (.create vk floor c n p) = some s') : ∃ port, waiting cfg (get (cfg.home vk floor c n) s.accounts) = some port ∧
      vk ∈ s.registry ∧ admits be floor vk p = true ∧
      s' = { s with accounts := put (cfg.home vk floor c n) (.vk ⟨vk, floor, c, port, 0⟩) s.accounts } := by
  simp only [apply] at h
  split at h
  · cases h
  · rename_i port e
    split at h
    · rename_i c
      simp only [Bool.and_eq_true, List.contains_iff_mem] at c
      exact ⟨port, e, c.1, c.2, (Option.some.inj h).symm⟩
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

theorem credited_cases {cfg : Config} {l : Ledger} {d : Deposit} {v : Account} (h : credited cfg l d = some v) :
    (∃ old, get d.to l = some old ∧ creditTo d.asset d.amount old = some v) ∨
      (∃ n x, get d.to l = some (.svm n none cfg.empty) ∧ d.asset = native ∧ v = .svm (n + d.amount) none x) ∨
      (get d.to l = none ∧ d.asset = native ∧ ∃ x, v = .svm d.amount none x) := by
  unfold credited at h
  split at h
  · cases h
  split at h
  · unfold arrived at h
    split at h
    · rename_i e
      split at h
      · rename_i c; obtain ⟨a, rfl⟩ := c; exact .inr (.inl ⟨_, _, e, a, (Option.some.inj h).symm⟩)
      · cases h
    · cases h
    · rename_i e
      split at h
      · rename_i c; exact .inr (.inr ⟨e, c.1, _, (Option.some.inj h).symm⟩)
      · cases h
  split at h
  · rename_i old e
    split at h
    · exact .inl ⟨old, e, h⟩
    · cases h
  · rename_i e
    split at h
    · rename_i c; exact .inr (.inr ⟨e, c.1, _, (Option.some.inj h).symm⟩)
    · cases h

theorem credited_holds {cfg : Config} {l : Ledger} {d : Deposit} {v : Account} (h : credited cfg l d = some v)
    (c : Asset) : net (v.holds) c = net (heldBy (get d.to l)) c + if d.asset = c then (d.amount : Int) else 0 := by
  rcases credited_cases h with ⟨old, eo, ec⟩ | ⟨n, x, eo, e, rfl⟩ | ⟨eo, e, x, rfl⟩
  · rw [eo]; exact creditTo_holds ec c
  · rw [eo]; simp only [Account.holds, heldBy, Option.map_some, Option.getD_some, net, e]; split <;> omega
  · rw [eo]; simp only [Account.holds, heldBy, Option.map_none, Option.getD_none, net, e]; omega

theorem creditTo_native {n : Nat} (v : Account) : ∃ w, creditTo native n v = some w := by
  cases v with
  | svm l t x => cases t <;> simp [creditTo]
  | mint l b s x => simp [creditTo]
  | vk v => simp [creditTo]

/-- **When lamports are not credited**: another account is at the address's place. -/
theorem native_uncredited {cfg : Config} {l : Ledger} {d : Deposit} (lam : d.asset = native) (br : cfg.bridged native = true)
    (alone : d.account = none) : credited cfg l d = none ↔ get d.to l = none ∧ free cfg d.to l = false := by
  unfold credited
  rw [lam, br, alone]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, true_and]
  cases get d.to l with
  | some v => obtain ⟨w, e⟩ := creditTo_native (n := d.amount) v; simp [e]
  | none => cases free cfg d.to l <;> simp

/-- **No deposit holds up the ones behind it.** Whatever is next in L1's queue, of any asset and for any address, exactly one
of the two actions on it is accepted: it is credited, or it leaves again. No proposer chooses between them. Of one that ordered a message the
proposer may choose, and `call_never_waits` says that it can always go on. -/
theorem deposit_never_waits {cfg : Config} {be : Backend P} {s : L2State} {d : Deposit} (next : cfg.deposits[s.inbox]? = some d)
    (plain : d.call = none) (alone : d.account = none) :
    ((apply cfg be s .deposit).isSome = true ∧ apply cfg be s (.refund d) = none) ∨
      (apply cfg be s .deposit = none ∧ apply cfg be s (.refund d) = some { s with inbox := s.inbox + 1 }) := by
  simp only [apply, next, true_and, plain, alone]
  cases taken cfg s d with
  | none => exact .inr ⟨rfl, by simp⟩
  | some v => exact .inl ⟨rfl, by simp⟩

theorem call_never_waits {cfg : Config} {be : Backend P} {s : L2State} {d : Deposit} (next : cfg.deposits[s.inbox]? = some d)
    (call : d.call.isSome = true) : apply cfg be s (.refund d) = some { s with inbox := s.inbox + 1 } := by
  simp only [apply, next, true_and, call, true_or, or_true, ite_true]

/-- **An account that comes down is in nobody's way**: it can always go back whole. And when it is let in, it is there with the owner and the
data it left with, in the ledger's digest, and nothing that had data was there before. -/
theorem account_never_waits {cfg : Config} {be : Backend P} {s : L2State} {d : Deposit} (next : cfg.deposits[s.inbox]? = some d)
    (acc : d.account.isSome = true) : apply cfg be s (.refund d) = some { s with inbox := s.inbox + 1 } := by
  simp only [apply, next, true_and, acc, or_true, ite_true]

theorem account_arrives {cfg : Config} {be : Backend P} {s s' : L2State} {d : Deposit} {x : Digest} (next : cfg.deposits[s.inbox]? = some d)
    (acc : d.account = some x) (h : apply cfg be s .deposit = some s') :
    (∃ n, get d.to s'.accounts = some (.svm (n + d.amount) none x)) ∧
      ∀ a, get d.to s.accounts = some a → ∃ n, a = .svm n none cfg.empty := by
  simp only [apply, next] at h
  split at h
  · cases h
  rename_i v e
  obtain rfl := (Option.some.inj h).symm
  have e := taken_some e
  simp only [credited, acc] at e
  split at e
  · cases e
  unfold arrived at e
  simp only [get_put, ite_true]
  split at e
  · rename_i n y g
    split at e
    · rename_i c
      obtain rfl := (Option.some.inj e).symm
      exact ⟨⟨n, rfl⟩, fun a ha => by rw [g] at ha; cases ha; exact ⟨n, by rw [c.2]⟩⟩
    · cases e
  · cases e
  · rename_i g
    split at e
    · obtain rfl := (Option.some.inj e).symm
      exact ⟨⟨0, by rw [Nat.zero_add]⟩, fun a ha => by rw [g] at ha; cases ha⟩
    · cases e

theorem refund_some {cfg : Config} {be : Backend P} {s s' : L2State} {d : Deposit} (h : apply cfg be s (.refund d) = some s') :
    cfg.deposits[s.inbox]? = some d ∧ (taken cfg s d = none ∨ d.call.isSome = true ∨ d.account.isSome = true) ∧ s' = { s with inbox := s.inbox + 1 } := by
  simp only [apply] at h
  split at h
  · rename_i c; exact ⟨c.1, c.2, (Option.some.inj h).symm⟩
  · cases h

theorem draw_some {cfg : Config} {be : Backend P} {s s' : L2State} {n : Nat} (h : apply cfg be s (.draw n) = some s') :
    n ≤ s.fees ∧ (n : Int) ≤ net s.vault native ∧ s' = { s with fees := s.fees - n, vault := bump native (-(n : Int)) s.vault } := by
  simp only [apply] at h
  split at h
  · rename_i c; exact ⟨c.1, c.2, (Option.some.inj h).symm⟩
  · cases h

theorem net_paid {cfg : Config} {a : Asset} (k : cfg.counted a = true) : ∀ x : List (Asset × Nat), net (amounts (cfg.paid x)) a = net (amounts x) a
  | [] => rfl
  | (b, n) :: x => by
    have ih := net_paid k x
    simp only [Config.paid, List.filter_cons] at ih ⊢
    by_cases e : b = a
    · subst e; simp only [k, ite_true, amounts, List.map_cons, net] at ih ⊢; omega
    · split <;> simp only [amounts, List.map_cons, net, ite_eq_right e] at ih ⊢ <;> omega

/-- **One action changes what the ledger holds by what the vault's balance changes**, of every asset that the vault counts. Of another `supply_gains` says it. -/
theorem apply_conserves {cfg : Config} {be : Backend P} {s s' : L2State} {act : Action P}
    (h : apply cfg be s act = some s') (a : Asset) (k : cfg.counted a = true := by first | exact counted_native _ | rfl | assumption) : supply s' a - supply s a = net s'.vault a - net s.vault a := by
  cases act with
  | exec e =>
    obtain ⟨_, _, l, written, l', ew, el, bal, _, rfl⟩ := clear_some (exec_clears h).2
    have b := balanced_net bal a
    have w := writeAll_held a _ ew
    have g := legAllCfg_held a _ el
    simp only [flow, net_append, net] at b
    simp only [supply, net_adjust, net_neg, net_paid k]
    split at b <;> rename_i c <;> simp only [c, ite_true, ite_false] <;> omega
  | register vk => obtain rfl := (Option.some.inj h).symm; simp [supply]
  | draw n =>
    obtain ⟨le, _, rfl⟩ := draw_some h
    simp only [supply, net_bump]
    split <;> omega
  | create vk floor c n p =>
    obtain ⟨port, e, _, _, rfl⟩ := create_some h
    simp only [supply, held_put, ← waiting_holds e a, Account.holds]; omega
  | upgrade k vk skip auth p =>
    simp only [apply] at h
    split at h
    · rename_i v e
      obtain ⟨_, _, _, _, rfl⟩ := rekey_some h
      simp only [supply, held_put, e, heldBy, Option.map_some, Option.getD_some, Account.holds]; omega
    · cases h
  | deposit =>
    simp only [apply] at h
    split at h
    · cases h
    rename_i d ed
    split at h
    · cases h
    rename_i v ev
    obtain rfl := (Option.some.inj h).symm
    have cr := credited_holds (taken_some ev) a
    by_cases e : d.asset = a
    · subst e; simp only [supply, held_put, k, ite_true, net_bump, cr]; omega
    · simp only [ite_eq_right e] at cr
      split <;> simp only [supply, held_put, net_bump, ite_eq_right e, cr] <;> omega
  | refund d => obtain ⟨_, _, rfl⟩ := refund_some h; simp [supply]
  | tick => obtain rfl := (Option.some.inj h).symm; simp [supply]

/-- What an action adds to the ledger's fees, and what it takes out of them. -/
def Action.fee : Action P → Nat
  | .exec e => e.fee
  | _ => 0

def Action.drawn : Action P → Nat
  | .draw n => n
  | _ => 0

theorem apply_fees {cfg : Config} {be : Backend P} {s s' : L2State} {act : Action P} (h : apply cfg be s act = some s') :
    s'.fees + act.drawn = s.fees + act.fee := by
  cases act with
  | exec e => obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := clear_some (exec_clears h).2; rfl
  | register => obtain rfl := (Option.some.inj h).symm; rfl
  | draw n => obtain ⟨le, _, rfl⟩ := draw_some h; exact Nat.sub_add_cancel le
  | create => obtain ⟨_, _, _, _, rfl⟩ := create_some h; rfl
  | upgrade k vk skip auth p =>
    simp only [apply] at h
    split at h
    · obtain ⟨_, _, _, _, rfl⟩ := rekey_some h; rfl
    · cases h
  | deposit =>
    simp only [apply] at h
    split at h
    · cases h
    split at h
    · cases h
    obtain rfl := (Option.some.inj h).symm; rfl
  | refund => obtain ⟨_, _, rfl⟩ := refund_some h; rfl
  | tick => obtain rfl := (Option.some.inj h).symm; rfl

/-- **Every lamport of fees is held or was drawn.** Over any batch, what the ledger holds of fees after it and what the batch drew are what it held before and what its transactions paid. -/
theorem fees_held_or_drawn {cfg : Config} {be : Backend P} : ∀ (acts : List (Action P)) {s s' : L2State}, applyAll cfg be s acts = some s' →
    s'.fees + (acts.map Action.drawn).sum = s.fees + (acts.map Action.fee).sum
  | [], s, s', h => by obtain rfl := (Option.some.inj h).symm; rfl
  | act :: acts, s, s', h => by
    simp only [applyAll] at h
    split at h
    · cases h
    · rename_i m e
      have a := apply_fees e
      have b := fees_held_or_drawn acts h
      simp only [List.map_cons, List.sum_cons]
      omega

theorem zero_inflation_of {cfg : Config} {be : Backend P} (a : Asset) (k : cfg.counted a = true) :
    ∀ (acts : List (Action P)) {s s' : L2State}, applyAll cfg be s acts = some s' →
      supply s' a - supply s a = net s'.vault a - net s.vault a
  | [], s, s', h => by obtain rfl := (Option.some.inj h).symm; omega
  | act :: acts, s, s', h => by
    simp only [applyAll] at h
    split at h
    · cases h
    · rename_i s₁ e
      have h₁ := apply_conserves e a k
      have h₂ := zero_inflation_of a k acts h
      omega

/-- **No action of any mix mints.** Over a batch of Solana transactions, conservation steps, proofs under keys anyone
registered, upgrades, deposits and exits, and for every asset that the vault counts: what the ledger holds changes by exactly what the L1
vault took in less what it paid out. Nothing is assumed of the verifiers: this is the kernel's own arithmetic. -/
theorem solanaSquared_zero_inflation {cfg : Config} {be : Backend P} (a : Asset) (acts : List (Action P)) {s s' : L2State} (h : applyAll cfg be s acts = some s')
    (k : cfg.counted a = true := by first | exact counted_native _ | rfl | assumption) :
    supply s' a - supply s a = net s'.vault a - net s.vault a := zero_inflation_of a k acts h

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

theorem legAllCfg_unissued {cfg : Config} {be : Backend P} {tx : Digest} {slot : Nat} : ∀ (gs : List (Leg P)) {l l' : Ledger},
    legAllCfg cfg be tx slot l gs = some l' → Unissued cfg l → Unissued cfg l'
  | [], l, l', h, u => by simp only [legAllCfg, Option.some.injEq] at h; exact h ▸ u
  | g :: gs, l, l', h, u => by
    simp only [legAllCfg] at h
    split at h
    · cases h
    · rename_i l₁ e
      obtain ⟨v, _, _, _, rfl⟩ := legCfg_some e
      exact legAllCfg_unissued gs h (u.put _ fun _ _ _ _ hv => by cases hv)

theorem apply_unissued {cfg : Config} {be : Backend P} {s s' : L2State} {act : Action P}
    (h : apply cfg be s act = some s') (u : Unissued cfg s.accounts) : Unissued cfg s'.accounts := by
  cases act with
  | exec e =>
    obtain ⟨_, _, l, written, l', ew, el, _, _, rfl⟩ := clear_some (exec_clears h).2
    exact legAllCfg_unissued _ el (writeAll_unissued _ ew u)
  | register vk => obtain rfl := (Option.some.inj h).symm; exact u
  | draw n => obtain ⟨_, _, rfl⟩ := draw_some h; exact u
  | create vk floor c n p =>
    obtain ⟨_, _, _, _, rfl⟩ := create_some h
    exact u.put _ fun _ _ _ _ hv => by cases hv
  | upgrade k vk skip auth p =>
    simp only [apply] at h
    split at h
    · obtain ⟨_, _, _, _, rfl⟩ := rekey_some h
      exact u.put _ fun _ _ _ _ hv => by cases hv
    · cases h
  | deposit =>
    simp only [apply] at h
    split at h
    · cases h
    split at h
    · cases h
    rename_i v ev
    obtain rfl := (Option.some.inj h).symm
    refine u.put _ fun n b m d hv => ?_
    subst hv
    rcases credited_cases (taken_some ev) with ⟨old, eo, ec⟩ | ⟨_, _, _, _, q⟩ | ⟨_, _, _, q⟩
    rotate_left
    · cases q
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
  | refund d => obtain ⟨_, _, rfl⟩ := refund_some h; exact u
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
      simp only [Account.holds, net, ite_eq_right ne]; omega
    | svm _ _ _ => rfl
    | vk _ => rfl

/-- **A bridged asset is backed one for one**: if what circulates is what the vault holds, it stays so over any batch,
whoever's keys the batch's proofs are under. -/
theorem solanaSquared_bridged {cfg : Config} {be : Backend P} {acts : List (Action P)} {s s' : L2State}
    (h : applyAll cfg be s acts = some s') (u : Unissued cfg s.accounts) {a : Asset} (br : cfg.bridged a = true)
    (backed : circulating s a = net s.vault a) (k : cfg.counted a = true := by first | exact counted_native _ | rfl | assumption) :
    circulating s' a = net s'.vault a := by
  have z := zero_inflation_of a k acts h
  rw [supply_circulating u br, supply_circulating (applyAll_unissued acts h u) br] at z
  omega

/-! ### Derived bearer sub-assets (`DRGRIGHT/v1`) have a sole issuer and exact 1-for-1 bearer backing -/

/-- No Solana `Account.mint` issues `a`. -/
def Unminted (a : Asset) (l : Ledger) : Prop :=
  ∀ e ∈ l, ∀ n b m d, e.2 = .mint n b m d → b ≠ a

/-- Every `VkAccount` entry in `l` satisfies `portSolvent` at its own key. -/
def EntriesPortSolvent (cfg : Config) (l : Ledger) : Prop :=
  ∀ e ∈ l, ∀ v, e.2 = .vk v → portSolvent cfg e.1 v.port = true

theorem mem_key_of_get {k : Key} {v : Account} : ∀ {l : Ledger}, get k l = some v → (k, v) ∈ l
  | (j, a) :: l, h => by
    unfold get at h
    split at h
    · rename_i hj; subst hj
      rw [Option.some.inj h]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_key_of_get h)

theorem Unminted.put {a : Asset} {l : Ledger} (u : Unminted a l) (k : Key) {v : Account}
    (hv : ∀ n b m d, v = .mint n b m d → b ≠ a) : Unminted a (put k v l) := by
  intro e he n b m d h
  rcases mem_put he with rfl | he
  · exact hv n b m d h
  · exact u e he n b m d h

theorem EntriesPortSolvent.put {cfg : Config} {l : Ledger} (ps : EntriesPortSolvent cfg l) (k : Key) {v : Account}
    (hv : ∀ w, v = .vk w → portSolvent cfg k w.port = true) : EntriesPortSolvent cfg (put k v l) := by
  intro e he w h
  rcases mem_put he with rfl | he
  · exact hv w h
  · exact ps e he w h

theorem portSolvent_bump_nat {cfg : Config} {k : Key} (a : Asset) (n : Nat) :
    ∀ {port : Balances}, portSolvent cfg k port = true → portSolvent cfg k (bump a (n : Int) port) = true
  | [], _ => by simp [portSolvent, bump]
  | (b, m) :: l, h => by
    simp only [portSolvent, List.all_cons, Bool.and_eq_true] at h
    unfold bump
    split
    · simp only [portSolvent, List.all_cons, Bool.and_eq_true]
      refine ⟨?_, h.2⟩
      rcases Bool.or_eq_true_iff.1 h.1 with hm | hsub
      · have hm' : 0 ≤ m := of_decide_eq_true hm
        exact Bool.or_eq_true_iff.2 (.inl (decide_eq_true (by omega)))
      · exact Bool.or_eq_true_iff.2 (.inr hsub)
    · simp only [portSolvent, List.all_cons, Bool.and_eq_true]
      exact ⟨h.1, portSolvent_bump_nat a n h.2⟩

theorem portSolvent_waiting {cfg : Config} {k : Key} {o : Option Account} {port : Balances}
    (h : waiting cfg o = some port) : portSolvent cfg k port = true := by
  unfold waiting at h
  split at h
  · obtain rfl := Option.some.inj h; rfl
  · split at h
    · obtain rfl := Option.some.inj h; simp [portSolvent]
    · cases h
  · cases h

theorem writeAll_subAsset_inv {cfg : Config} {a : Asset} (noMint : ∀ k, cfg.assetOf k ≠ a) :
    ∀ (ws : List (Key × Account)) {l l' : Ledger} {x : Balances},
      writeAll cfg l ws = some (l', x) →
      Unminted a l → EntriesPortSolvent cfg l →
      Unminted a l' ∧ EntriesPortSolvent cfg l'
  | [], l, l', x, h, u, ps => by
    simp only [writeAll, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h.1 ▸ u, h.1 ▸ ps⟩
  | (k, v) :: ws, l, l', x, h, u, ps => by
    simp only [writeAll] at h
    split at h
    · cases h
    · rename_i l₁ y e
      split at h
      · cases h
      · rename_i l₂ z e₂
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        have el₁ := (write_held e native).2
        refine writeAll_subAsset_inv noMint ws e₂ ?_ ?_
        · rw [el₁]
          refine u.put k fun n b m d hv => ?_
          subst hv
          unfold write at e
          split at e
          · rename_i c
            simp only [writable, Bool.and_eq_true, beq_iff_eq] at c
            rw [c.1.1.1]
            exact noMint k
          · cases e
        · rw [el₁]
          refine ps.put k fun w hv => ?_
          subst hv
          unfold write at e
          simp [writable] at e

theorem legAllCfg_subAsset_inv {cfg : Config} {be : Backend P} {tx : Digest} {slot : Nat} {a : Asset} :
    ∀ (gs : List (Leg P)) {l l' : Ledger},
      legAllCfg cfg be tx slot l gs = some l' →
      Unminted a l → EntriesPortSolvent cfg l →
      Unminted a l' ∧ EntriesPortSolvent cfg l'
  | [], l, l', h, u, ps => by
    simp only [legAllCfg, Option.some.injEq] at h
    exact ⟨h ▸ u, h ▸ ps⟩
  | g :: gs, l, l', h, u, ps => by
    simp only [legAllCfg] at h
    split at h
    · cases h
    · rename_i l₁ e
      obtain ⟨v, _, _, sol, rfl⟩ := legCfg_some e
      exact legAllCfg_subAsset_inv gs h
        (u.put _ fun _ _ _ _ hv => by cases hv)
        (ps.put _ fun w hv => by obtain rfl := Account.vk.inj hv; exact sol)

theorem apply_subAsset_inv {cfg : Config} {be : Backend P} {a : Asset}
    (noMint : ∀ k, cfg.assetOf k ≠ a) {s s' : L2State} {act : Action P}
    (h : apply cfg be s act = some s')
    (u : Unminted a s.accounts) (ps : EntriesPortSolvent cfg s.accounts) :
    Unminted a s'.accounts ∧ EntriesPortSolvent cfg s'.accounts := by
  cases act with
  | exec e =>
    obtain ⟨_, _, l, written, l', ew, el, _, _, rfl⟩ := clear_some (exec_clears h).2
    obtain ⟨u₁, ps₁⟩ := writeAll_subAsset_inv noMint _ ew u ps
    exact legAllCfg_subAsset_inv _ el u₁ ps₁
  | register _ => obtain rfl := (Option.some.inj h).symm; exact ⟨u, ps⟩
  | draw _ => obtain ⟨_, _, rfl⟩ := draw_some h; exact ⟨u, ps⟩
  | create vk floor c n p =>
    obtain ⟨port, ew, _, _, rfl⟩ := create_some h
    exact ⟨u.put _ (fun _ _ _ _ hv => by cases hv),
      ps.put _ (fun w hv => by obtain rfl := Account.vk.inj hv; exact portSolvent_waiting ew)⟩
  | upgrade k vk skip auth p =>
    simp only [apply] at h
    split at h
    · rename_i v gv
      obtain ⟨_, _, _, _, rfl⟩ := rekey_some h
      have hv := ps (k, .vk v) (mem_key_of_get gv) v rfl
      exact ⟨u.put _ (fun _ _ _ _ q => by cases q),
        ps.put _ (fun w q => by obtain rfl := Account.vk.inj q; exact hv)⟩
    · cases h
  | deposit =>
    simp only [apply] at h
    split at h
    · cases h
    rename_i d ed
    split at h
    · cases h
    rename_i v ev
    obtain rfl := (Option.some.inj h).symm
    refine ⟨u.put _ fun n b m dg hv => ?_, ps.put _ fun w hv => ?_⟩
    · subst hv
      rcases credited_cases (taken_some ev) with ⟨old, eo, ec⟩ | ⟨_, _, _, _, q⟩ | ⟨_, _, _, q⟩
      · cases old with
        | svm _ t _ =>
          cases t with
          | none => simp only [creditTo] at ec; split at ec <;> cases ec
          | some t => obtain ⟨_, _⟩ := t; simp only [creditTo] at ec; split at ec <;> try split at ec <;> cases ec
                      all_goals cases ec
        | mint _ b _ _ =>
          simp only [creditTo] at ec
          split at ec
          · cases ec
            exact u (d.to, _) (mem_key_of_get eo) _ _ _ _ rfl
          · cases ec
        | vk _ => cases ec
      · cases q
      · cases q
    · subst hv
      rcases credited_cases (taken_some ev) with ⟨old, eo, ec⟩ | ⟨_, _, _, _, q⟩ | ⟨_, _, _, q⟩
      · cases old with
        | svm _ t _ =>
          cases t with
          | none => simp only [creditTo] at ec; split at ec <;> cases ec
          | some t => obtain ⟨_, _⟩ := t; simp only [creditTo] at ec; split at ec <;> try split at ec <;> cases ec
                      all_goals cases ec
        | mint _ _ _ _ => simp only [creditTo] at ec; split at ec <;> cases ec
        | vk oldv =>
          simp only [creditTo, Option.some.injEq, Account.vk.injEq] at ec
          subst ec
          exact portSolvent_bump_nat d.asset d.amount (ps (d.to, .vk oldv) (mem_key_of_get eo) oldv rfl)
      · cases q
      · cases q
  | refund _ => obtain ⟨_, _, rfl⟩ := refund_some h; exact ⟨u, ps⟩
  | tick => obtain rfl := (Option.some.inj h).symm; exact ⟨u, ps⟩

theorem applyAll_subAsset_inv {cfg : Config} {be : Backend P} {a : Asset}
    (noMint : ∀ k, cfg.assetOf k ≠ a) :
    ∀ (acts : List (Action P)) {s s' : L2State},
      applyAll cfg be s acts = some s' →
      Unminted a s.accounts → EntriesPortSolvent cfg s.accounts →
      Unminted a s'.accounts ∧ EntriesPortSolvent cfg s'.accounts
  | [], _, _, h, u, ps => by obtain rfl := (Option.some.inj h).symm; exact ⟨u, ps⟩
  | act :: acts, _, _, h, u, ps => by
    simp only [applyAll] at h
    split at h
    · cases h
    · rename_i s₁ e
      obtain ⟨u₁, ps₁⟩ := apply_subAsset_inv noMint e u ps
      exact applyAll_subAsset_inv noMint acts h u₁ ps₁

/-- Total bearer holdings of `a` across all accounts other than `home`. -/
def bearerCirculating (home : Key) (l : Ledger) (a : Asset) : Int :=
  net ((l.filter fun e => e.1 != home).flatMap fun e => e.2.holds) a

theorem nodup_keys_put (k : Key) (v : Account) :
    ∀ {l : Ledger}, (l.map (·.1)).Nodup → ((put k v l).map (·.1)).Nodup
  | [], _ => by simp [put]
  | (j, x) :: l, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    unfold put
    split
    · rename_i hjk; subst hjk
      simp only [List.map_cons, List.nodup_cons]
      exact h
    · rename_i hjk
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun m => ?_, nodup_keys_put k v h.2⟩
      have mem_keys : ∀ {m' : Ledger}, j ∈ (put k v m').map (·.1) → j = k ∨ j ∈ m'.map (·.1) := by
        intro m' hm
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
        rcases mem_put he with rfl | he'
        · exact .inl rfl
        · exact .inr (List.mem_map_of_mem (f := (·.1)) he')
      rcases mem_keys m with rfl | hm
      · exact hjk rfl
      · exact h.1 hm

theorem applyAll_nodup_keys {cfg : Config} {be : Backend P} :
    ∀ (acts : List (Action P)) {s s' : L2State},
      applyAll cfg be s acts = some s' → (s.accounts.map (·.1)).Nodup → (s'.accounts.map (·.1)).Nodup
  | [], _, _, h, nd => by obtain rfl := (Option.some.inj h).symm; exact nd
  | act :: acts, s, s', h, nd => by
    simp only [applyAll] at h
    split at h
    · cases h
    · rename_i s₁ e
      have step : (s₁.accounts.map (·.1)).Nodup := by
        cases act with
        | exec ex =>
          obtain ⟨_, _, l, _, l', ew, el, _, _, rfl⟩ := clear_some (exec_clears e).2
          have wnd : ∀ (ws : List (Key × Account)) {l₀ l₁ : Ledger} {x : Balances},
              writeAll cfg l₀ ws = some (l₁, x) → (l₀.map (·.1)).Nodup → (l₁.map (·.1)).Nodup := by
            intro ws
            induction ws with
            | nil => intro l₀ l₁ x hw hnd; simp only [writeAll, Option.some.injEq, Prod.mk.injEq] at hw; exact hw.1 ▸ hnd
            | cons kv ws ih =>
              intro l₀ l₁ x hw hnd
              simp only [writeAll] at hw
              split at hw
              · cases hw
              · rename_i la y e₁
                split at hw
                · cases hw
                · simp only [Option.some.injEq, Prod.mk.injEq] at hw
                  rw [← hw.1]
                  exact ih ‹_› (by rw [(write_held e₁ native).2]; exact nodup_keys_put _ _ hnd)
          have lnd : ∀ (gs : List (Leg P)) {l₀ l₁ : Ledger},
              legAllCfg cfg be ex.tx s.slot l₀ gs = some l₁ → (l₀.map (·.1)).Nodup → (l₁.map (·.1)).Nodup := by
            intro gs
            induction gs with
            | nil => intro l₀ l₁ hl hnd; simp only [legAllCfg, Option.some.injEq] at hl; exact hl ▸ hnd
            | cons g gs ih =>
              intro l₀ l₁ hl hnd
              simp only [legAllCfg] at hl
              split at hl
              · cases hl
              · rename_i la e₁
                obtain ⟨_, _, _, _, rfl⟩ := legCfg_some e₁
                exact ih hl (nodup_keys_put _ _ hnd)
          exact lnd _ el (wnd _ ew nd)
        | register _ => obtain rfl := (Option.some.inj e).symm; exact nd
        | draw _ => obtain ⟨_, _, rfl⟩ := draw_some e; exact nd
        | create _ _ _ _ _ => obtain ⟨_, _, _, _, rfl⟩ := create_some e; exact nodup_keys_put _ _ nd
        | upgrade _ _ _ _ _ =>
          simp only [apply] at e
          split at e
          · obtain ⟨_, _, _, _, rfl⟩ := rekey_some e; exact nodup_keys_put _ _ nd
          · cases e
        | deposit =>
          simp only [apply] at e
          split at e
          · cases e
          split at e
          · cases e
          obtain rfl := (Option.some.inj e).symm; exact nodup_keys_put _ _ nd
        | refund _ => obtain ⟨_, _, rfl⟩ := refund_some e; exact nd
        | tick => obtain rfl := (Option.some.inj e).symm; exact nd
      exact applyAll_nodup_keys acts h step

theorem get_eq_none_of_not_mem_keys {k : Key} : ∀ {l : Ledger}, k ∉ l.map (·.1) → get k l = none
  | [], _ => rfl
  | (j, v) :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [get, ite_eq_right (Ne.symm h.1)]
    exact get_eq_none_of_not_mem_keys h.2

theorem net_amounts_nonneg (a : Asset) : ∀ xs : List (Asset × Nat), 0 ≤ net (amounts xs) a
  | [] => by simp [amounts, net]
  | p :: xs => by
    have ih := net_amounts_nonneg a xs
    show 0 ≤ (if p.1 = a then (p.2 : Int) else 0) + net (amounts xs) a
    split <;> omega

theorem net_nonneg_of_solvent {a : Asset} : ∀ {x : Balances}, solvent x = true → 0 ≤ net x a
  | [], _ => by simp [net]
  | (b, n) :: l, h => by
    simp only [solvent, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := net_nonneg_of_solvent (a := a) (x := l) h.2
    have := h.1
    simp only [net]
    split <;> omega

theorem held_split_home (home : Key) (a : Asset) :
    ∀ {l : Ledger}, (l.map (·.1)).Nodup →
      net (held l) a = bearerCirculating home l a + net (heldBy (get home l)) a
  | [], _ => by simp [held, bearerCirculating, heldBy, get, net]
  | (k, v) :: l, nd => by
    simp only [List.map_cons, List.nodup_cons] at nd
    have ih := held_split_home home a nd.2
    have hd : net (held ((k, v) :: l)) a = net v.holds a + net (held l) a := by
      show net (v.holds ++ held l) a = _
      rw [net_append]
    by_cases hkh : k = home
    · subst hkh
      have hb : bearerCirculating k ((k, v) :: l) a = bearerCirculating k l a := by
        unfold bearerCirculating
        rw [List.filter_cons_of_neg (by simp)]
      have hg : get k ((k, v) :: l) = some v := by rw [get, ite_eq_left rfl]
      rw [hd, ih, hb, hg, get_eq_none_of_not_mem_keys nd.1]
      simp only [heldBy, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, net]
      omega
    · have hb : bearerCirculating home ((k, v) :: l) a = net v.holds a + bearerCirculating home l a := by
        unfold bearerCirculating
        rw [List.filter_cons_of_pos (by simpa using hkh), List.flatMap_cons, net_append]
      have hg : get home ((k, v) :: l) = get home l := by rw [get, ite_eq_right hkh]
      rw [hd, ih, hb, hg]
      omega

theorem nonbridged_vault_zero {cfg : Config} {be : Backend P} {a : Asset} (nbr : cfg.bridged a = false) :
    ∀ (acts : List (Action P)) {s s' : L2State},
      applyAll cfg be s acts = some s' → net s.vault a = 0 → net s'.vault a = 0
  | [], _, _, h, vz => by obtain rfl := (Option.some.inj h).symm; exact vz
  | act :: acts, s, s', h, vz => by
    simp only [applyAll] at h
    split at h
    · cases h
    · rename_i s₁ e
      have step : net s₁.vault a = 0 := by
        cases act with
        | exec ex =>
          obtain ⟨_, _, _, _, _, _, _, _, sv, rfl⟩ := clear_some (exec_clears e).2
          have ge0 : 0 ≤ net (adjust s.vault (neg (amounts (cfg.paid ex.exits)))) a := net_nonneg_of_solvent sv
          have le0 : net (adjust s.vault (neg (amounts (cfg.paid ex.exits)))) a ≤ 0 := by
            rw [net_adjust, vz, net_neg]
            have := net_amounts_nonneg a (cfg.paid ex.exits)
            omega
          show net (adjust s.vault (neg (amounts (cfg.paid ex.exits)))) a = 0
          omega
        | register _ => obtain rfl := (Option.some.inj e).symm; exact vz
        | draw n =>
          obtain ⟨_, le, rfl⟩ := draw_some e
          show net (bump native (-(n : Int)) s.vault) a = 0
          rw [net_bump, vz]
          split
          · rename_i q; rw [q, vz] at le; omega
          · rfl
        | create _ _ _ _ _ => obtain ⟨_, _, _, _, rfl⟩ := create_some e; exact vz
        | upgrade _ _ _ _ _ =>
          simp only [apply] at e
          split at e
          · obtain ⟨_, _, _, _, rfl⟩ := rekey_some e; exact vz
          · cases e
        | deposit =>
          simp only [apply] at e
          split at e
          · cases e
          rename_i d ed
          split at e
          · cases e
          rename_i v ev
          obtain rfl := (Option.some.inj e).symm
          have ev := taken_some ev
          unfold credited at ev
          split at ev
          · cases ev
          rename_i hbr
          simp only [Bool.not_eq_true', Bool.not_eq_false] at hbr
          have hne : d.asset ≠ a := fun q => by rw [q, nbr] at hbr; cases hbr
          show net (if cfg.counted d.asset then bump d.asset d.amount s.vault else s.vault) a = 0
          split
          · rw [net_bump, vz, ite_eq_right hne]; omega
          · exact vz
        | refund _ => obtain ⟨_, _, rfl⟩ := refund_some e; exact vz
        | tick => obtain rfl := (Option.some.inj e).symm; exact vz
      exact nonbridged_vault_zero nbr acts h step

/-- **Sole-issuer conservation for `DRGRIGHT/v1` bearer sub-assets.**
For any derived bearer sub-asset `a` owned by `home` (`isHomeSubAsset cfg home a = true`, not registered to any SPL `Account.mint`),
starting from a duplicate-free ledger with zero net supply and zero vault balance of `a`:
after ANY batch of actions under ANY verifier backend (including adversarial verifiers for other accounts):
1. Every account other than `home` holds a nonnegative balance of `a` (no stranger can ever issue or short `a`);
2. Total bearer holdings of `a` across all non-home accounts equal `- net (heldBy (get home s'.accounts)) a` one-for-one. -/
theorem subAsset_sole_issuer_backed {cfg : Config} {be : Backend P} {home : Key} {a : Asset}
    (own : isHomeSubAsset cfg home a = true)
    (noMint : ∀ k, cfg.assetOf k ≠ a)
    {acts : List (Action P)} {s s' : L2State}
    (run : applyAll cfg be s acts = some s')
    (nd : (s.accounts.map (·.1)).Nodup)
    (u0 : Unminted a s.accounts)
    (ps0 : EntriesPortSolvent cfg s.accounts)
    (sup0 : supply s a = 0)
    (v0 : net s.vault a = 0)
    (k : cfg.counted a = true := by first | exact counted_native _ | rfl | assumption) :
    (∀ e ∈ s'.accounts, e.1 ≠ home → 0 ≤ net e.2.holds a) ∧
      bearerCirculating home s'.accounts a = - net (heldBy (get home s'.accounts)) a := by
  have nbr := isHomeSubAsset_not_bridged own
  have nnat := isHomeSubAsset_ne_native own
  obtain ⟨u', ps'⟩ := applyAll_subAsset_inv noMint acts run u0 ps0
  have nd' := applyAll_nodup_keys acts run nd
  have vz' := nonbridged_vault_zero nbr acts run v0
  have z := zero_inflation_of a k acts run
  rw [sup0, v0, vz'] at z
  have sup' : supply s' a = 0 := by omega
  unfold supply at sup'
  rw [ite_eq_right (Ne.symm nnat), held_split_home home a nd'] at sup'
  refine ⟨fun e he hne => ?_, by omega⟩
  cases hacc : e.2 with
  | svm l t _ =>
    cases t with
    | none => simp only [Account.holds, net]; split <;> omega
    | some p => simp only [Account.holds, net]; split <;> split <;> omega
  | mint l b m d =>
    have hb := u' e he l b m d hacc
    simp only [Account.holds, net, ite_eq_right hb]
    split <;> omega
  | vk v =>
    have hps := ps' e he v hacc
    have hnot : isHomeSubAsset cfg e.1 a = false := by
      cases ho : isHomeSubAsset cfg e.1 a with
      | false => rfl
      | true => exact absurd (isHomeSubAsset_unique_home ho own) hne
    exact net_nonneg_of_portSolvent hnot hps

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
        obtain ⟨w, gw, up⟩ := legAll_vk gs h (by rw [get_put, ite_eq_left rfl])
        exact ⟨w, gw, .leg x rfl ok up⟩
      · exact legAll_vk gs h (by rw [get_put, ite_eq_right q]; exact g)

theorem legAllCfg_vk {cfg : Config} {be : Backend P} {tx : Digest} {slot : Nat} {k : Key} : ∀ (gs : List (Leg P)) {l l' : Ledger} {v : VkAccount},
    legAllCfg cfg be tx slot l gs = some l' → get k l = some (.vk v) → ∃ w, get k l' = some (.vk w) ∧ Updated be tx slot k v w
  | [], l, l', v, h, g => by simp only [legAllCfg, Option.some.injEq] at h; exact ⟨v, h ▸ g, .same v⟩
  | x :: gs, l, l', v, h, g => by
    simp only [legAllCfg] at h
    split at h
    · cases h
    · rename_i l₁ e
      obtain ⟨u, gu, ok, _, rfl⟩ := legCfg_some e
      by_cases q : x.key = k
      · subst q
        obtain rfl := Account.vk.inj (Option.some.inj (gu.symm.trans g))
        obtain ⟨w, gw, up⟩ := legAllCfg_vk gs h (by rw [get_put, ite_eq_left rfl])
        exact ⟨w, gw, .leg x rfl ok up⟩
      · exact legAllCfg_vk gs h (by rw [get_put, ite_eq_right q]; exact g)

/-- The upgrade that was accepted for an account. -/
structure Upgraded (cfg : Config) (be : Backend P) (s : L2State) (k : Key) (v w : VkAccount) (vk : Digest) (skip : Nat) (auth p : P) : Prop where
  fresh : s.done.contains (cfg.handoverTx k (v.nonce + skip) vk) = false
  registered : vk ∈ s.registry
  handover : be.handover v.vk (cfg.handoverTx k (v.nonce + skip) vk) k (v.nonce + skip) vk auth = true
  admitted : admits be v.floor vk p = true
  after : w = { v with vk, nonce := firstOfNext (v.nonce + skip) }

/-- **A `VkAccount` stays, and changes by its own key alone**: after any action it is a `VkAccount` with the same floor,
and it is as it was, or has taken legs each proved under its key, or had its key replaced with its present key's
consent, or was paid a deposit. -/
theorem vkAccount_needs_its_key {cfg : Config} {be : Backend P} {s s' : L2State} {act : Action P}
    (h : apply cfg be s act = some s') {k : Key} {v : VkAccount} (g : get k s.accounts = some (.vk v)) :
    ∃ w, get k s'.accounts = some (.vk w) ∧ w.floor = v.floor ∧
      (w = v ∨ (∃ e, act = .exec e ∧ Updated be e.tx s.slot k v w) ∨
        (∃ vk skip auth p, act = .upgrade k vk skip auth p ∧ Upgraded cfg be s k v w vk skip auth p) ∨
        ∃ d, cfg.deposits[s.inbox]? = some d ∧ d.to = k ∧ w = { v with port := bump d.asset d.amount v.port }) := by
  cases act with
  | exec e =>
    obtain ⟨_, _, l, written, l', ew, el, _, _, rfl⟩ := clear_some (exec_clears h).2
    obtain ⟨w, gw, up⟩ := legAllCfg_vk _ el (writeAll_vk _ ew g)
    exact ⟨w, gw, up.floor_eq, .inr (.inl ⟨e, rfl, up⟩)⟩
  | register vk => obtain rfl := (Option.some.inj h).symm; exact ⟨v, g, rfl, .inl rfl⟩
  | draw _ => obtain ⟨_, _, rfl⟩ := draw_some h; exact ⟨v, g, rfl, .inl rfl⟩
  | create vk floor c n p =>
    obtain ⟨_, e, _, _, rfl⟩ := create_some h
    have ne : cfg.home vk floor c n ≠ k := fun q => by rw [q, g] at e; exact waiting_no_key e
    exact ⟨v, by rw [get_put, ite_eq_right ne]; exact g, rfl, .inl rfl⟩
  | upgrade j vk skip auth p =>
    simp only [apply] at h
    split at h
    · rename_i u gu
      obtain ⟨fresh, reg, hand, adm, rfl⟩ := rekey_some h
      by_cases q : j = k
      · subst q
        obtain rfl := Account.vk.inj (Option.some.inj (gu.symm.trans g))
        exact ⟨{ u with vk, nonce := firstOfNext (u.nonce + skip) }, by rw [get_put, ite_eq_left rfl], rfl, .inr (.inr (.inl ⟨vk, skip, auth, p, rfl,
          ⟨fresh, reg, hand, adm, rfl⟩⟩))⟩
      · exact ⟨v, by rw [get_put, ite_eq_right q]; exact g, rfl, .inl rfl⟩
    · cases h
  | deposit =>
    simp only [apply] at h
    split at h
    · cases h
    rename_i d ed
    split at h
    · cases h
    rename_i u eu
    obtain rfl := (Option.some.inj h).symm
    by_cases q : d.to = k
    · subst q
      obtain ⟨old, eo, ec⟩ := (credited_cases (taken_some eu)).resolve_right fun r => by
        rw [g] at r; rcases r with ⟨_, _, e, _⟩ | ⟨e, _⟩ <;> cases e
      obtain rfl := Option.some.inj (g.symm.trans eo)
      obtain rfl := (Option.some.inj ec).symm
      exact ⟨{ v with port := bump d.asset d.amount v.port }, by rw [get_put, ite_eq_left rfl], rfl, .inr (.inr (.inr ⟨d, ed, rfl, rfl⟩))⟩
    · exact ⟨v, by rw [get_put, ite_eq_right q]; exact g, rfl, .inl rfl⟩
  | refund d => obtain ⟨_, _, rfl⟩ := refund_some h; exact ⟨v, g, rfl, .inl rfl⟩
  | tick => obtain rfl := (Option.some.inj h).symm; exact ⟨v, g, rfl, .inl rfl⟩

/-- A transaction done is not done again. -/
theorem no_replay {cfg : Config} {be : Backend P} {s : L2State} {e : Exec P} (h : e.tx ∈ s.done) :
    apply cfg be s (.exec e) = none := by
  show exec cfg be s e = none
  unfold exec clear; rw [ite_eq_left (List.contains_iff_mem.2 h)]; exact ite_self _

/-! ## A transaction is done by its own accounts -/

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

/-- Every leg of an accepted list was proved under the key its account had before the list. -/
theorem legAll_each {be : Backend P} {tx : Digest} {slot : Nat} : ∀ (gs : List (Leg P)) {l l' : Ledger},
    legAll be tx slot l gs = some l' → ∀ g ∈ gs, ∃ v u : VkAccount, get g.key l = some (.vk v) ∧ u.vk = v.vk ∧
      be.leg v.vk (u.states tx slot g) g.proof = true
  | [], _, _, _, _, m => by cases m
  | x :: gs, l, l', h, g, m => by
    simp only [legAll] at h
    split at h
    · cases h
    rename_i l₁ e
    obtain ⟨u, gu, ok, _, rfl⟩ := leg_some e
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨u, u, gu, rfl, ok⟩
    · obtain ⟨v, w, gv, same, acc⟩ := legAll_each gs h g m
      rw [get_put] at gv
      split at gv
      · rename_i q
        obtain rfl := Account.vk.inj (Option.some.inj gv)
        exact ⟨u, w, q ▸ gu, same, acc⟩
      · exact ⟨v, w, gv, same, acc⟩

theorem legAllCfg_each {cfg : Config} {be : Backend P} {tx : Digest} {slot : Nat} : ∀ (gs : List (Leg P)) {l l' : Ledger},
    legAllCfg cfg be tx slot l gs = some l' → ∀ g ∈ gs, ∃ v u : VkAccount, get g.key l = some (.vk v) ∧ u.vk = v.vk ∧
      be.leg v.vk (u.states tx slot g) g.proof = true
  | [], _, _, _, _, m => by cases m
  | x :: gs, l, l', h, g, m => by
    simp only [legAllCfg] at h
    split at h
    · cases h
    rename_i l₁ e
    obtain ⟨u, gu, ok, _, rfl⟩ := legCfg_some e
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨u, u, gu, rfl, ok⟩
    · obtain ⟨v, w, gv, same, acc⟩ := legAllCfg_each gs h g m
      rw [get_put] at gv
      split at gv
      · rename_i q
        obtain rfl := Account.vk.inj (Option.some.inj gv)
        exact ⟨u, w, q ▸ gu, same, acc⟩
      · exact ⟨v, w, gv, same, acc⟩

/-- What did the transaction `tx`, for one account `k` it names: accepted evidence of a statement about `tx` that writes
`k`, or a leg proved under `k`'s own key of a statement that names `tx`. -/
def Consents (be : Backend P) (s : L2State) (tx : Digest) (e : Exec P) (k : Key) : Prop :=
  (k ∈ e.writes.map (·.1) ∧ (statementOf s e).tx = tx ∧ evidenceOk be (statementOf s e) e.evidence = true) ∨
    ∃ (v u : VkAccount) (g : Leg P), get k s.accounts = some (.vk v) ∧ u.vk = v.vk ∧ g ∈ e.legs ∧ g.key = k ∧
      be.leg v.vk (u.states tx s.slot g) g.proof = true

/-- A new done digest comes from an execution with evidence for all the names in its message,
or from a change of key authorized under the old key. A configuration may give the two the same digest. -/
theorem done_by_exec_or_upgrade {cfg : Config} {be : Backend P} {s s' : L2State} {act : Action P} {tx : Digest}
    (h : apply cfg be s act = some s') (now : tx ∈ s'.done) (before : tx ∉ s.done) :
    (∃ e ks, act = .exec e ∧ e.tx = tx ∧ e.touches ≠ [] ∧ cfg.names tx = some ks ∧ ∀ k ∈ ks, Consents be s tx e k) ∨
      ∃ k v vk skip auth p, act = .upgrade k vk skip auth p ∧ get k s.accounts = some (.vk v) ∧ tx = cfg.handoverTx k (v.nonce + skip) vk ∧
        be.handover v.vk tx k (v.nonce + skip) vk auth = true := by
  cases act with
  | exec e =>
    obtain ⟨does, h⟩ := exec_clears h
    obtain ⟨_, ev, l, written, l', ew, el, _, _, rfl⟩ := clear_some h
    obtain rfl : tx = e.tx := (List.mem_cons.1 now).resolve_right before
    unfold Exec.does at does
    rw [Bool.and_eq_true] at does
    obtain ⟨some_, all⟩ := does
    split at all
    · cases all
    rename_i ks names
    refine .inl ⟨e, ks, rfl, rfl, (fun z => by rw [z] at some_; cases some_), names, fun k m => ?_⟩
    have t := List.contains_iff_mem.1 (List.all_eq_true.1 all k m)
    rcases List.mem_append.1 t with t | t
    · refine .inl ⟨t, rfl, ev.resolve_left fun z => ?_⟩
      rw [z] at t; cases t
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 t
      obtain ⟨v, u, gv, same, acc⟩ := legAllCfg_each _ el g hg
      exact .inr ⟨v, u, g, writeAll_isVk _ ew v gv, same, hg, rfl, acc⟩
  | register vk => obtain rfl := (Option.some.inj h).symm; exact absurd now before
  | draw _ => obtain ⟨_, _, rfl⟩ := draw_some h; exact absurd now before
  | create vk floor c n p => obtain ⟨_, _, _, _, rfl⟩ := create_some h; exact absurd now before
  | upgrade k vk skip auth p =>
    simp only [apply] at h
    split at h
    · rename_i v gv
      obtain ⟨_, _, hand, _, rfl⟩ := rekey_some h
      obtain rfl := (List.mem_cons.1 now).resolve_right before
      exact .inr ⟨k, v, vk, skip, auth, p, rfl, gv, rfl, hand⟩
    · cases h
  | deposit =>
    simp only [apply] at h
    split at h
    · cases h
    split at h
    · cases h
    obtain rfl := (Option.some.inj h).symm; exact absurd now before
  | refund d => obtain ⟨_, _, rfl⟩ := refund_some h; exact absurd now before
  | tick => obtain rfl := (Option.some.inj h).symm; exact absurd now before

/-- The receiver has identified the intended account in this message. For a change of key it compares
the transaction digest to the one computed for this action and the current account nonce.
The action that first puts the digest in `done` must execute the transaction,
touch this account and have its consent. The backend defines what the accepted evidence establishes. -/
theorem no_foreign_tx_squatting {cfg : Config} {be : Backend P} {s s' : L2State} {act : Action P} {tx : Digest}
    {ks : List Key} {who : Key} (names : cfg.names tx = some ks) (named : who ∈ ks)
    (separate : ∀ k v vk skip auth p, act = .upgrade k vk skip auth p →
      get k s.accounts = some (.vk v) → tx ≠ cfg.handoverTx k (v.nonce + skip) vk)
    (h : apply cfg be s act = some s') (now : tx ∈ s'.done) (before : tx ∉ s.done) :
    ∃ e, act = .exec e ∧ e.tx = tx ∧ who ∈ e.touches ∧ Consents be s tx e who ∧
      ∀ k ∈ ks, Consents be s tx e k := by
  rcases done_by_exec_or_upgrade h now before with
    ⟨e, js, ha, et, _, names', all⟩ | ⟨k, v, vk, skip, auth, p, ha, gv, eq, _⟩
  · obtain rfl := Option.some.inj (names.symm.trans names')
    have agreed := all who named
    refine ⟨e, ha, et, ?_, agreed, all⟩
    rcases agreed with ⟨m, _⟩ | ⟨_, _, g, _, _, m, eq, _⟩
    · exact List.mem_append.2 (.inl m)
    · exact List.mem_append.2 (.inr (List.mem_map.2 ⟨g, m, eq⟩))
  · exact absurd eq (separate k v vk skip auth p ha gv)

/-! ## What the kernel accepts -/

/-- The ledger after writes. -/
def putAll (l : Ledger) (ws : List (Key × Account)) : Ledger := ws.foldl (fun l w => put w.1 w.2 l) l

theorem get_putAll_other {k : Key} : ∀ (ws : List (Key × Account)) (l : Ledger), k ∉ ws.map (·.1) → get k (putAll l ws) = get k l
  | [], _, _ => rfl
  | w :: ws, l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    show get k (putAll (put w.1 w.2 l) ws) = _
    rw [get_putAll_other ws _ h.2, get_put, ite_eq_right (Ne.symm h.1)]

theorem get_putAll {k : Key} {v : Account} : ∀ (ws : List (Key × Account)) (l : Ledger), (ws.map (·.1)).Nodup → (k, v) ∈ ws →
    get k (putAll l ws) = some v
  | w :: ws, l, d, m => by
    simp only [List.map_cons, List.nodup_cons] at d
    show get k (putAll (put w.1 w.2 l) ws) = _
    rcases List.mem_cons.1 m with rfl | m
    · rw [get_putAll_other ws _ d.1, get_put, ite_eq_left rfl]
    · exact get_putAll ws _ d.2 m

/-- What writes add to a ledger, each account against what it held in `l`. -/
def wrote (l : Ledger) (ws : List (Key × Account)) : Balances := ws.flatMap fun w => w.2.holds ++ neg (heldBy (get w.1 l))

/-- Writes of accounts all distinct, none of them a key's. -/
theorem writeAll_eq {cfg : Config} : ∀ (ws : List (Key × Account)) (l : Ledger), (ws.map (·.1)).Nodup →
    (∀ w ∈ ws, writable cfg w.1 w.2 = true ∧ isVk (get w.1 l) = false) → writeAll cfg l ws = some (putAll l ws, wrote l ws)
  | [], _, _, _ => rfl
  | (k, v) :: ws, l, d, ok => by
    simp only [List.map_cons, List.nodup_cons] at d
    have away : ∀ w ∈ ws, get w.1 (put k v l) = get w.1 l := fun w m => by
      rw [get_put, ite_eq_right fun e : k = w.1 => d.1 (e ▸ List.mem_map_of_mem (f := (·.1)) m)]
    have h := ok (k, v) List.mem_cons_self
    have e : write cfg l k v = some (put k v l, v.holds ++ neg (heldBy (get k l))) := by
      unfold write; simp only [h.1, h.2, Bool.not_false, Bool.and_self, ite_true]
    have rest := writeAll_eq ws (put k v l) d.2 fun w m => ⟨(ok w (List.mem_cons_of_mem _ m)).1, by
      rw [away w m]; exact (ok w (List.mem_cons_of_mem _ m)).2⟩
    have same : wrote (put k v l) ws = wrote l ws := by
      unfold wrote
      rw [List.flatMap_def, List.flatMap_def]
      exact congrArg List.flatten (List.map_congr_left fun w m => by rw [away w m])
    simp only [writeAll, e, rest, same]
    rfl

/-- Legs leave every account that is not a key's. -/
theorem legAll_other {be : Backend P} {tx : Digest} {slot : Nat} {k : Key} : ∀ (gs : List (Leg P)) {l l' : Ledger},
    legAll be tx slot l gs = some l' → k ∉ gs.map (·.key) → get k l' = get k l
  | [], l, l', h, _ => by simp only [legAll, Option.some.injEq] at h; rw [h]
  | g :: gs, l, l', h, m => by
    simp only [List.map_cons, List.mem_cons, not_or] at m
    simp only [legAll] at h
    split at h
    · cases h
    rename_i l₁ e
    obtain ⟨v, _, _, _, rfl⟩ := leg_some e
    rw [legAll_other gs h m.2, get_put, ite_eq_right (Ne.symm m.1)]

theorem legAllCfg_other {cfg : Config} {be : Backend P} {tx : Digest} {slot : Nat} {k : Key} : ∀ (gs : List (Leg P)) {l l' : Ledger},
    legAllCfg cfg be tx slot l gs = some l' → k ∉ gs.map (·.key) → get k l' = get k l
  | [], l, l', h, _ => by simp only [legAllCfg, Option.some.injEq] at h; rw [h]
  | g :: gs, l, l', h, m => by
    simp only [List.map_cons, List.mem_cons, not_or] at m
    simp only [legAllCfg] at h
    split at h
    · cases h
    rename_i l₁ e
    obtain ⟨v, _, _, _, rfl⟩ := legCfg_some e
    rw [legAllCfg_other gs h m.2, get_put, ite_eq_right (Ne.symm m.1)]

/-- What an accepted list of legs moves into the account at `k`. -/
def legFlow (k : Key) (gs : List (Leg P)) : Balances := (gs.filter fun g => g.key == k).flatMap fun g => ofDeltas g.deltas

/-- An account's balances after its legs are those before and what its legs moved. -/
theorem legAll_port {be : Backend P} {tx : Digest} {slot : Nat} {k : Key} : ∀ (gs : List (Leg P)) {l l' : Ledger} {v w : VkAccount},
    legAll be tx slot l gs = some l' → get k l = some (.vk v) → get k l' = some (.vk w) →
      ∀ a, net w.port a = net v.port a + net (legFlow k gs) a
  | [], l, l', v, w, h, g, g', a => by
    simp only [legAll, Option.some.injEq] at h
    subst h
    obtain rfl := Account.vk.inj (Option.some.inj (g.symm.trans g'))
    simp [legFlow, net]
  | x :: gs, l, l', v, w, h, g, g', a => by
    simp only [legAll] at h
    split at h
    · cases h
    rename_i l₁ e
    obtain ⟨u, gu, _, _, rfl⟩ := leg_some e
    by_cases q : x.key = k
    · subst q
      obtain rfl := Account.vk.inj (Option.some.inj (gu.symm.trans g))
      rw [legAll_port gs h (by rw [get_put, ite_eq_left rfl]) g' a]
      simp only [legFlow, List.filter_cons, beq_self_eq_true, ite_true, List.flatMap_cons, net_append, VkAccount.after, net_adjust]
      omega
    · rw [legAll_port gs h (by rw [get_put, ite_eq_right q]; exact g) g' a]
      simp only [legFlow, List.filter_cons, beq_iff_eq, ite_eq_right q]

theorem legAllCfg_port {cfg : Config} {be : Backend P} {tx : Digest} {slot : Nat} {k : Key} : ∀ (gs : List (Leg P)) {l l' : Ledger} {v w : VkAccount},
    legAllCfg cfg be tx slot l gs = some l' → get k l = some (.vk v) → get k l' = some (.vk w) →
      ∀ a, net w.port a = net v.port a + net (legFlow k gs) a
  | [], l, l', v, w, h, g, g', a => by
    simp only [legAllCfg, Option.some.injEq] at h
    subst h
    obtain rfl := Account.vk.inj (Option.some.inj (g.symm.trans g'))
    simp [legFlow, net]
  | x :: gs, l, l', v, w, h, g, g', a => by
    simp only [legAllCfg] at h
    split at h
    · cases h
    rename_i l₁ e
    obtain ⟨u, gu, _, _, rfl⟩ := legCfg_some e
    by_cases q : x.key = k
    · subst q
      obtain rfl := Account.vk.inj (Option.some.inj (gu.symm.trans g))
      rw [legAllCfg_port gs h (by rw [get_put, ite_eq_left rfl]) g' a]
      simp only [legFlow, List.filter_cons, beq_self_eq_true, ite_true, List.flatMap_cons, net_append, VkAccount.after, net_adjust]
      omega
    · rw [legAllCfg_port gs h (by rw [get_put, ite_eq_right q]; exact g) g' a]
      simp only [legFlow, List.filter_cons, beq_iff_eq, ite_eq_right q]

theorem exec_accepts_cfg {cfg : Config} {be : Backend P} {s : L2State} {e : Exec P} {l : Ledger} (does : e.does cfg = true)
    (fresh : s.done.contains e.tx = false) (evidence : e.writes = [] ∨ evidenceOk be (statementOf s e) e.evidence = true)
    (distinct : (e.writes.map (·.1)).Nodup)
    (ok : ∀ w ∈ e.writes, writable cfg w.1 w.2 = true ∧ isVk (get w.1 s.accounts) = false)
    (legs : legAllCfg cfg be e.tx s.slot (putAll s.accounts e.writes) e.legs = some l)
    (even : ∀ a, net (flow e (wrote s.accounts e.writes)) a = 0)
    (backed : solvent (adjust s.vault (neg (amounts (cfg.paid e.exits)))) = true) (turn : e.writes = [] ∨ inTurn cfg s e.tx e.evidence = true) :
    apply cfg be s (.exec e) = some { s with accounts := l, vault := adjust s.vault (neg (amounts (cfg.paid e.exits))),
                                             fees := s.fees + e.fee, done := e.tx :: s.done } := by
  have ev : (!(e.writes.isEmpty || (evidenceOk be (statementOf s e) e.evidence && inTurn cfg s e.tx e.evidence))) = false := by
    rcases evidence with h | h
    · rw [h]; rfl
    rcases turn with t | t
    · rw [t]; rfl
    · rw [h, t, Bool.and_self, Bool.or_true]; rfl
  have b : balanced (flow e (wrote s.accounts e.writes)) = true :=
    List.all_eq_true.2 fun x _ => beq_iff_eq.2 (even x.1)
  show exec cfg be s e = _
  unfold exec clear
  simp only [does, fresh, ev, writeAll_eq _ _ distinct ok, legs, b, backed, Bool.and_self, ite_true, Bool.false_eq_true, ite_false]

/-- **When the kernel accepts an execution, and what it leaves**: the transaction is new and its accounts take part; the
evidence is accepted; the writes are of distinct accounts, none a key's; the legs are accepted on the ledger after them;
nothing is made or lost, every account counted against what the ledger held; the vault can pay. -/
theorem exec_accepts {cfg : Config} {be : Backend P} {s : L2State} {e : Exec P} {l : Ledger} (does : e.does cfg = true)
    (fresh : s.done.contains e.tx = false) (evidence : e.writes = [] ∨ evidenceOk be (statementOf s e) e.evidence = true)
    (distinct : (e.writes.map (·.1)).Nodup)
    (ok : ∀ w ∈ e.writes, writable cfg w.1 w.2 = true ∧ isVk (get w.1 s.accounts) = false)
    (legs : legAll be e.tx s.slot (putAll s.accounts e.writes) e.legs = some l)
    (even : ∀ a, net (flow e (wrote s.accounts e.writes)) a = 0)
    (backed : solvent (adjust s.vault (neg (amounts (cfg.paid e.exits)))) = true) (turn : e.writes = [] ∨ inTurn cfg s e.tx e.evidence = true) :
    apply cfg be s (.exec e) = some { s with accounts := l, vault := adjust s.vault (neg (amounts (cfg.paid e.exits))),
                                             fees := s.fees + e.fee, done := e.tx :: s.done } :=
  exec_accepts_cfg does fresh evidence distinct ok (legAllCfg_of_legAll cfg legs) even backed turn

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

theorem legAllCfg_isVk {cfg : Config} {be : Backend P} {tx : Digest} {slot : Nat} {k : Key} : ∀ (gs : List (Leg P)) {l l' : Ledger},
    legAllCfg cfg be tx slot l gs = some l' → ∀ w, get k l' = some (.vk w) → ∃ v, get k l = some (.vk v)
  | [], l, l', h, w, g => by simp only [legAllCfg, Option.some.injEq] at h; exact ⟨w, h ▸ g⟩
  | x :: gs, l, l', h, w, g => by
    simp only [legAllCfg] at h
    split at h
    · cases h
    · rename_i l₁ e
      obtain ⟨u, gu, _, _, rfl⟩ := legCfg_some e
      obtain ⟨v, gv⟩ := legAllCfg_isVk gs h w g
      rw [get_put] at gv
      split at gv
      · rename_i q; exact ⟨u, q ▸ gu⟩
      · exact ⟨v, gv⟩

/-- **An account of a key is there by one kind of action.** Where none was, only `create` leaves one, at the address of what it makes. -/
theorem vk_by_create {cfg : Config} {be : Backend P} {s s' : L2State} {act : Action P} (h : apply cfg be s act = some s') {k : Key}
    (no : ∀ v, get k s.accounts ≠ some (.vk v)) {w : VkAccount} (gw : get k s'.accounts = some (.vk w)) :
    ∃ n p, act = .create w.vk w.floor w.commitment n p ∧ k = cfg.home w.vk w.floor w.commitment n ∧
      waiting cfg (get k s.accounts) = some w.port ∧ w.nonce = 0 ∧ w.vk ∈ s.registry ∧ admits be w.floor w.vk p = true := by
  cases act with
  | exec e =>
    obtain ⟨_, _, l, written, l', ew, el, _, _, rfl⟩ := clear_some (exec_clears h).2
    obtain ⟨v, gv⟩ := legAllCfg_isVk _ el w gw
    exact absurd (writeAll_isVk _ ew v gv) (no v)
  | register vk => obtain rfl := (Option.some.inj h).symm; exact absurd gw (no w)
  | draw _ => obtain ⟨_, _, rfl⟩ := draw_some h; exact absurd gw (no w)
  | create vk floor c n p =>
    obtain ⟨port, e, reg, adm, rfl⟩ := create_some h
    rw [get_put] at gw
    split at gw
    · rename_i q
      obtain rfl := Account.vk.inj (Option.some.inj gw)
      exact ⟨n, p, rfl, q.symm, q ▸ e, rfl, reg, adm⟩
    · exact absurd gw (no w)
  | upgrade j vk skip auth p =>
    simp only [apply] at h
    split at h
    · rename_i u gu
      obtain ⟨_, _, _, _, rfl⟩ := rekey_some h
      rw [get_put] at gw
      split at gw
      · rename_i q; exact absurd (q ▸ gu) (no u)
      · exact absurd gw (no w)
    · cases h
  | deposit =>
    simp only [apply] at h
    split at h
    · cases h
    split at h
    · cases h
    rename_i d _ u eu
    obtain rfl := (Option.some.inj h).symm
    rw [get_put] at gw
    split at gw
    · rename_i q
      obtain rfl := Option.some.inj gw
      rcases credited_cases (taken_some eu) with ⟨old, eo, ec⟩ | ⟨_, _, _, _, x⟩ | ⟨_, _, _, x⟩
      · cases old with
        | svm l t x => cases t <;> simp only [creditTo] at ec <;> (repeat' split at ec) <;> simp at ec
        | mint l b s x => simp only [creditTo] at ec; split at ec <;> simp at ec
        | vk v => rw [q] at eo; exact absurd eo (no v)
      · cases x
      · cases x
    · exact absurd gw (no w)
  | refund d => obtain ⟨_, _, rfl⟩ := refund_some h; exact absurd gw (no w)
  | tick => obtain rfl := (Option.some.inj h).symm; exact absurd gw (no w)

/-- **No upgrade leaves the floor**: a state whose floored accounts refine their floors steps to one. -/
theorem apply_floored {cfg : Config} {be : Backend P} {allows : Floors} (sound : FloorSound be allows) {s s' : L2State}
    {act : Action P} (h : apply cfg be s act = some s') (fl : Floored be allows s) : Floored be allows s' := by
  intro k w f gw ef
  by_cases had : ∃ v, get k s.accounts = some (.vk v)
  · obtain ⟨v, gk⟩ := had
    obtain ⟨w', gw', floor, how⟩ := vkAccount_needs_its_key h gk
    obtain rfl := Account.vk.inj (Option.some.inj (gw'.symm.trans gw))
    have ev : v.floor = some f := floor ▸ ef
    rcases how with rfl | ⟨e, rfl, up⟩ | ⟨vk, _, auth, p, rfl, up⟩ | ⟨d, _, _, rfl⟩
    · exact fl k _ f gk ef
    · rw [up.vk_eq]; exact fl k v f gk ev
    · rw [up.after]; exact admits_floor sound up.admitted ev
    · exact fl k v f gk ev
  · obtain ⟨_, _, _, _, _, _, _, adm⟩ := vk_by_create h (fun v g => had ⟨v, g⟩) gw
    exact admits_floor sound adm ef

/-! ## Whose address it is

A deposit, a payment and an exit name an account by its address alone, so whoever could make an account at an address of their choice could wait
at somebody else's. An account is made at the address of what it is made of. -/

/-- **Nobody takes a derived account's address.** `k` is the address of an account under `vk` with `floor` and `c`, and nothing else in the batch is
made there: `sole`, of the accounts the batch makes, which holds of a hash without a collision among what it was given. Then whatever the batch did,
if an account of a key is at `k` after it and none was before, it was made as `k` says, by the one action that could, and it had what had come there. -/
theorem no_stranger_can_squat_derived_account {cfg : Config} {be : Backend P} {vk c : Digest} {floor : Option Digest} {n : Nat} :
    ∀ (acts : List (Action P)) {s s' : L2State}, applyAll cfg be s acts = some s' →
      (∀ vk' floor' c' n' p, Action.create vk' floor' c' n' p ∈ acts → cfg.home vk' floor' c' n' = cfg.home vk floor c n →
        vk' = vk ∧ floor' = floor ∧ c' = c) →
      (∀ v, get (cfg.home vk floor c n) s.accounts ≠ some (.vk v)) → ∀ w, get (cfg.home vk floor c n) s'.accounts = some (.vk w) →
      ∃ pre n' p post t t' port, acts = pre ++ .create vk floor c n' p :: post ∧ applyAll cfg be s pre = some t ∧
        apply cfg be t (.create vk floor c n' p) = some t' ∧ waiting cfg (get (cfg.home vk floor c n) t.accounts) = some port ∧
        get (cfg.home vk floor c n) t'.accounts = some (.vk ⟨vk, floor, c, port, 0⟩)
  | [], s, s', h, _, no, w, gw => by obtain rfl := Option.some.inj h; exact absurd gw (no w)
  | a :: as, s, s', h, sole, no, w, gw => by
    simp only [applyAll] at h
    split at h
    · cases h
    rename_i m e
    by_cases now : ∃ v, get (cfg.home vk floor c n) m.accounts = some (.vk v)
    · obtain ⟨v, gv⟩ := now
      obtain ⟨n', p, rfl, at_, port, zero, _, _⟩ := vk_by_create e no gv
      obtain ⟨e₁, e₂, e₃⟩ := sole _ _ _ _ _ List.mem_cons_self at_.symm
      obtain ⟨v₁, v₂, v₃, v₄, v₅⟩ := v
      simp only at e₁ e₂ e₃ port zero e gv
      subst e₁ e₂ e₃ zero
      exact ⟨[], n', p, as, s, m, v₄, rfl, rfl, e, port, gv⟩
    · obtain ⟨pre, n', p, post, t, t', port, rfl, r, x⟩ := no_stranger_can_squat_derived_account as h
        (fun _ _ _ _ _ i => sole _ _ _ _ _ (List.mem_cons_of_mem _ i)) (fun v g => now ⟨v, g⟩) w gw
      exact ⟨a :: pre, n', p, post, t, t', port, rfl, by simp only [applyAll, e]; exact r, x⟩

/-- **Lamports that come first are not in the way.** Whatever lamports were deposited to an address before its account is made, the account can be made
and has them. -/
theorem lamports_before_the_account {cfg : Config} {be : Backend P} {s : L2State} {vk c : Digest} {n : Nat} {p : P} (known : vk ∈ s.registry)
    (there : get (cfg.home vk none c n) s.accounts = none ∨ ∃ l, get (cfg.home vk none c n) s.accounts = some (.svm l none cfg.empty)) :
    ∃ s', apply cfg be s (.create vk none c n p) = some s' ∧ ∃ w, get (cfg.home vk none c n) s'.accounts = some (.vk w) ∧
      w.vk = vk ∧ w.commitment = c ∧ ∀ a, net w.port a = net (heldBy (get (cfg.home vk none c n) s.accounts)) a := by
  have w : ∃ port, waiting cfg (get (cfg.home vk none c n) s.accounts) = some port := by
    rcases there with g | ⟨l, g⟩ <;> rw [g]
    · exact ⟨_, rfl⟩
    · exact ⟨[(native, (l : Int))], by simp [waiting]⟩
  obtain ⟨port, e⟩ := w
  refine ⟨{ s with accounts := put (cfg.home vk none c n) (.vk ⟨vk, none, c, port, 0⟩) s.accounts },
    by simp only [apply, e, List.contains_iff_mem.2 known, admits, Bool.and_self, ite_true], ⟨vk, none, c, port, 0⟩, ?_, rfl, rfl, waiting_holds e⟩
  rw [get_put, ite_eq_left rfl]

/-- A state none of whose accounts names a floor, an empty ledger say. -/
theorem floored_of_unfloored {be : Backend P} {allows : Floors} {s : L2State}
    (none_ : ∀ k v, get k s.accounts = some (.vk v) → v.floor = none) : Floored be allows s := fun k v f g e => by
  rw [none_ k v g] at e; cases e

/-- **Every state reached from one without floors is floored**, so `Floored` is no assumption about a ledger that began
empty: an account gets its floor and its keys only by proofs the floor's verifier accepted. -/
theorem applyAll_floored {cfg : Config} {be : Backend P} {allows : Floors} (sound : FloorSound be allows) :
    ∀ (acts : List (Action P)) {s s' : L2State}, applyAll cfg be s acts = some s' →
      (∀ k v, get k s.accounts = some (.vk v) → v.floor = none) → Floored be allows s' := by
  have go : ∀ (acts : List (Action P)) {s s' : L2State}, applyAll cfg be s acts = some s' →
      Floored be allows s → Floored be allows s' := by
    intro acts
    induction acts with
    | nil => intro s s' h fl; obtain rfl := (Option.some.inj h).symm; exact fl
    | cons a acts ih =>
      intro s s' h fl
      simp only [applyAll] at h
      split at h
      · cases h
      · rename_i s₁ e; exact ih h (apply_floored sound e fl)
  exact fun acts s s' h none_ => go acts h (floored_of_unfloored none_)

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
      rcases how with rfl | ⟨x, _, up⟩ | ⟨vk, _, auth, p, _, up⟩ | ⟨d, ed, to_, rfl⟩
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

/-- One input of a header's hashes. -/
inductive Preimage where
  | accounts (x : Ledger × Nat × Nat × List Digest)
  | registry (r : List Digest)
  deriving DecidableEq, Repr

/-- What the header of `s` hashed. -/
def hashed (s : L2State) : List Preimage := [.accounts (s.accounts, s.fees, s.inbox, s.done), .registry s.registry]

/-- Two different inputs of one hash with one digest. -/
def Clash (H : Commit) : Preimage → Preimage → Prop
  | .accounts x, .accounts y => x ≠ y ∧ H.accounts x = H.accounts y
  | .registry x, .registry y => x ≠ y ∧ H.registry x = H.registry y
  | _, _ => False

instance (H : Commit) : ∀ x y, Decidable (Clash H x y)
  | .accounts _, .accounts _ => inferInstanceAs (Decidable (_ ∧ _))
  | .registry _, .registry _ => inferInstanceAs (Decidable (_ ∧ _))
  | .accounts _, .registry _ => inferInstanceAs (Decidable False)
  | .registry _, .accounts _ => inferInstanceAs (Decidable False)

/-- **The list `Q` of what was hashed holds a collision.** `Q` is finite and each theorem below names it, so this is decided
by looking at it (`Example.tooth_broken_is_decided`). That two inputs of one digest exist somewhere is true of every `H`, by counting, and would
say nothing. -/
def Broken (H : Commit) (Q : List Preimage) : Prop := ∃ x ∈ Q, ∃ y ∈ Q, Clash H x y

instance (H : Commit) (Q : List Preimage) : Decidable (Broken H Q) := inferInstanceAs (Decidable (∃ x ∈ Q, ∃ y ∈ Q, Clash H x y))

theorem Broken.mono {H : Commit} {Q R : List Preimage} (sub : ∀ x ∈ Q, x ∈ R) : Broken H Q → Broken H R :=
  fun ⟨x, hx, y, hy, c⟩ => ⟨x, sub x hx, y, sub y hy, c⟩

/-- One header is of one state, unless the four inputs hashed for the two are broken. -/
theorem header_inj {H : Commit} {s t : L2State} (h : header H s = header H t) : s = t ∨ Broken H (hashed s ++ hashed t) := by
  simp only [header, Header.mk.injEq] at h
  obtain ⟨ha, hr, hv, hb, hs⟩ := h
  by_cases a : (s.accounts, s.fees, s.inbox, s.done) = (t.accounts, t.fees, t.inbox, t.done)
  · by_cases r : s.registry = t.registry
    · simp only [Prod.mk.injEq] at a
      cases s; cases t; simp only at *
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a
      subst hv hb hs r
      exact .inl rfl
    · exact .inr ⟨.registry s.registry, by simp [hashed], .registry t.registry, by simp [hashed], r, hr⟩
  · exact .inr ⟨.accounts (s.accounts, s.fees, s.inbox, s.done), by simp [hashed],
      .accounts (t.accounts, t.fees, t.inbox, t.done), by simp [hashed], a, ha⟩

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

/-- The states the kernel goes through on the claimed actions, the first included. -/
def states (cfg : Config) (be : Backend P) : L2State → List (Action P × Header) → List L2State
  | s, [] => [s]
  | s, (a, _) :: rest => s :: match apply cfg be s a with
    | none => []
    | some s' => states cfg be s' rest

/-- What a trace from `s` hashed: the inputs of every header on it. -/
def traced (cfg : Config) (be : Backend P) (s : L2State) (steps : List (Action P × Header)) : List Preimage :=
  (states cfg be s steps).flatMap hashed

/-- **The court.** The challenger names a step and opens the state before it. The court checks the opening against the
claimed header, runs the kernel once and refutes the claim when the header it gets is not the one claimed. -/
def refutes (H : Commit) (cfg : Config) (be : Backend P) : Header → List (Action P × Header) → Nat → L2State → Bool
  | _, [], _, _ => false
  | h, (a, h') :: _, 0, s => decide (header H s = h) && (apply cfg be s a).map (header H) != some h'
  | _, (_, h') :: rest, i + 1, s => refutes H cfg be h' rest i s

/-- **What a refutation of the kernel's own run is**: at some action of it, an opened state with the header of the run's state
there, on which the kernel does something else. -/
theorem refuted_at {H : Commit} {cfg : Config} {be : Backend P} : ∀ (steps : List (Action P × Header)) (s : L2State),
    Runs H cfg be s steps → ∀ i t, refutes H cfg be (header H s) steps i t = true →
      ∃ m ∈ states cfg be s steps, ∃ a h, (a, h) ∈ steps ∧ header H t = header H m ∧
        (apply cfg be m a).map (header H) = some h ∧ (apply cfg be t a).map (header H) ≠ some h
  | [], _, _, _, _, h => by cases h
  | (a, h') :: rest, s, ⟨s', e, eh, r⟩, 0, t, h => by
    simp only [refutes, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    exact ⟨s, List.mem_cons_self, a, h', List.mem_cons_self, h.1, by rw [e]; simp [eh], h.2⟩
  | (a, h') :: rest, s, ⟨s', e, eh, r⟩, i + 1, t, h => by
    simp only [refutes] at h
    rw [← eh] at h
    obtain ⟨m, hm, a', h'', ha, x⟩ := refuted_at rest s' r i t h
    exact ⟨m, by simp only [states, e]; exact List.mem_cons_of_mem _ hm, a', h'', List.mem_cons_of_mem _ ha, x⟩

/-- **An honest claim is never refuted**: whatever step a challenger names and whatever state they open, a refutation of a claim
that is the kernel's run from `s` shows a collision among what was hashed for the run's states and the opened one. -/
theorem solanaSquared_court_never_slashes_honest {H : Commit} {cfg : Config} {be : Backend P} {c : Claim P} {s : L2State}
    (start : header H s = c.start) (run : Runs H cfg be s c.steps) (i : Nat) (t : L2State)
    (h : refutes H cfg be c.start c.steps i t = true) : Broken H (hashed t ++ traced cfg be s c.steps) := by
  obtain ⟨m, hm, a, h', _, e, good, bad⟩ := refuted_at c.steps s run i t (start ▸ h)
  rcases header_inj e with rfl | b
  · exact absurd good bad
  · refine b.mono fun x hx => ?_
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨m, hm, hx⟩)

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

/-- One step of the kernel between two headers, both states' inputs in `Q`: what a leaf's proof establishes. -/
def KernelStep (H : Commit) (cfg : Config) (be : Backend P) (Q : List Preimage) (x : Header × Header) : Prop :=
  ∃ s a s', header H s = x.1 ∧ apply cfg be s a = some s' ∧ header H s' = x.2 ∧ ∀ y ∈ hashed s ++ hashed s', y ∈ Q

/-- A chain of kernel steps is an honest claim with those headers whose states' inputs are in `Q`, or `Q` is broken. -/
theorem honest_of_chain {H : Commit} {cfg : Config} {be : Backend P} {Q : List Preimage} : ∀ {xs : List (Header × Header)} {h h' : Header},
    ChainTransitions xs h h' → (∀ x ∈ xs, KernelStep H cfg be Q x) →
      Broken H Q ∨ ∃ s steps, header H s = h ∧ Runs H cfg be s steps ∧ steps.map (·.2) = xs.map (·.2) ∧ ∀ y ∈ traced cfg be s steps, y ∈ Q := by
  intro xs h h' ch
  induction ch with
  | single a b =>
    intro all
    obtain ⟨s, act, s', e, ap, e', sub⟩ := all _ List.mem_cons_self
    exact .inr ⟨s, [(act, b)], e, ⟨s', ap, e', trivial⟩, rfl, by simpa [traced, states, ap] using sub⟩
  | @cons a b c rest _ ih =>
    intro all
    obtain ⟨s, act, s', e, ap, e', sub⟩ := all _ List.mem_cons_self
    rcases ih fun x hx => all x (List.mem_cons_of_mem _ hx) with br | ⟨t, steps, et, r, hs, sub'⟩
    · exact .inl br
    · have tq : ∀ y ∈ hashed t, y ∈ Q := fun y hy => sub' y (by
        cases steps <;> simp only [traced, states, List.flatMap_cons] <;> exact List.mem_append_left _ hy)
      rcases header_inj (e'.trans et.symm) with rfl | br
      · refine .inr ⟨s, (act, b) :: steps, e, ⟨s', ap, e', r⟩, by simp only [List.map_cons, hs], fun y hy => ?_⟩
        simp only [traced, states, ap, List.flatMap_cons] at hy
        rcases List.mem_append.1 hy with hy | hy
        · exact sub y (List.mem_append_left _ hy)
        · exact sub' y hy
      · refine .inl (br.mono fun y hy => ?_)
        rcases List.mem_append.1 hy with hy | hy
        · exact sub y (List.mem_append_right _ hy)
        · exact tq y hy

/-- **The batch a verified recursion proves is never refuted.** For a recursion node the fixed-point verifier accepts
(`verified`), whose leaves are steps of the kernel on states whose inputs are in `Q` (`leaves`: what the leaf key's soundness
gives of each leaf proof it accepted, with outcome 0 and a sound plan, `AllLeavesSound`): `Q` is broken, or there is a claim
from the root's header before to its header after, with one header a leaf, that is the kernel's run, and a refutation of it
by a state `t` breaks `Q` with what was hashed for `t`. -/
theorem proven_claim_unrefuted {Vk : Type} [DecidableEq Vk] {H : Commit} {cfg : Config} {be : Backend P} {Q : List Preimage} {selfVk : Vk}
    {out : Nat} {u : UniformPlanConfig} {cl : FixedPointPublicClaim Vk Header} {cs : List (FixedPointTree Vk Header)}
    (verified : FixedPointTree.TreeVerified (.recFold selfVk out u cl cs))
    (leaves : ∀ x ∈ (FixedPointTree.recFold selfVk out u cl cs).leafTransitions, KernelStep H cfg be Q x) :
    FixedPointTree.AllLeavesSound cl.leafVk cl.budget (.recFold selfVk out u cl cs) ∧
    (Broken H Q ∨ ∃ c : Claim P, c.start = cl.preState ∧ Honest H cfg be c ∧
      c.steps.map (·.2) = (FixedPointTree.recFold selfVk out u cl cs).leafTransitions.map (·.2) ∧
      ∀ i t, refutes H cfg be c.start c.steps i t = true → Broken H (hashed t ++ Q)) := by
  obtain ⟨all, chain⟩ := fixed_point_semvm_verifier_sound verified
  refine ⟨all, ?_⟩
  rcases honest_of_chain chain leaves with br | ⟨s, steps, e, r, hs, sub⟩
  · exact .inl br
  · refine .inr ⟨⟨cl.preState, steps⟩, rfl, ⟨s, e, r⟩, hs, fun i t h => ?_⟩
    refine (solanaSquared_court_never_slashes_honest (c := ⟨cl.preState, steps⟩) e r i t h).mono fun y hy => ?_
    rcases List.mem_append.1 hy with hy | hy
    · exact List.mem_append_left _ hy
    · exact List.mem_append_right _ (sub y hy)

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

/-- **Challenging an honest claim pays the proposer.** Under any list of challenges the bond of a proposer whose claim is the
kernel's run from `s` grows by every stake put up against it, unless what was hashed for the run's states and the opened
ones is broken. -/
theorem honest_bond_never_falls {H : Commit} {cfg : Config} {be : Backend P} {c : Claim P} {s : L2State} (start : header H s = c.start)
    (run : Runs H cfg be s c.steps) (stake : Nat) : ∀ (cs : List (Nat × L2State)) (b : Bonds),
      Broken H ((cs.flatMap fun x => hashed x.2) ++ traced cfg be s c.steps) ∨
        (settleAll H cfg be c stake b cs).proposer = b.proposer + stake * cs.length
  | [], b => .inr (by simp [settleAll])
  | x :: cs, b => by
    cases r : refutes H cfg be c.start c.steps x.1 x.2 with
    | true =>
      refine .inl ((solanaSquared_court_never_slashes_honest start run x.1 x.2 r).mono fun y hy => ?_)
      rw [List.flatMap_cons, List.append_assoc]
      rcases List.mem_append.1 hy with hy | hy
      · exact List.mem_append_left _ hy
      · exact List.mem_append_right _ (List.mem_append_right _ hy)
    | false =>
      rcases honest_bond_never_falls start run stake cs (settle stake b false) with br | e
      · exact .inl (br.mono fun y hy => by rw [List.flatMap_cons, List.append_assoc]; exact List.mem_append_right _ hy)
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
  simp only [be, ite_eq_left hv, decide_eq_true_eq] at h
  exact hc _ _ h

/-- The floor's verifier accepts only keys that refine it. -/
theorem floorSound : FloorSound be allows := by
  intro f vk p h
  simp only [be, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, h⟩ := h
  have fl : allows floor5 = programFloor spend5 input output := by unfold allows; rw [ite_eq_left rfl]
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
  deposits := [⟨usd, 500, cell, none, none, none⟩]
  empty := 0#400
  names tx := some (if tx = 1#400 then [payer, wallet] else if tx = 2#400 then [wallet, cell] else if tx = 3#400 then [cell, pool]
    else if tx = 5#400 then [pool] else [])
  handoverTx k n vk := 0x68#400 <<< 392 ||| k <<< 256 ||| BitVec.ofNat 400 n <<< 128 ||| vk
  home vk floor c n := 0x61#400 <<< 392 ||| (floor.getD 0#400) <<< 256 ||| c <<< 128 ||| BitVec.ofNat 400 n <<< 64 ||| vk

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
  ⟨2#400, [(wallet, .svm 70 (some (usd, 200)) 0#400)], .bytecode (), [⟨cell, 95#400, [⟨usd, -200#64⟩], (), 0⟩], [], 0⟩

/-- An intent: the cell gives 100 dollars for 30 of the pool's lamports. -/
def swap : Exec Unit :=
  ⟨3#400, [], .builtin (), [⟨cell, 90#400, [⟨usd, -100#64⟩, ⟨native, 30#64⟩], (), 0⟩,
    ⟨pool, 1#400, [⟨usd, 100#64⟩, ⟨native, -30#64⟩], (), 0⟩], [], 0⟩

/-- 40 dollars leave the pool for L1. -/
def leave : Exec Unit := ⟨5#400, [], .builtin (), [⟨pool, 2#400, [⟨usd, -40#64⟩], (), 0⟩], [(usd, 40)], 0⟩

def batch : List (Action Unit) :=
  [.deposit, .exec transfer, .exec callsCell, .exec swap, .upgrade cell keyFolded 0 () (), .exec leave, .tick]

/-- Every kind of action in one batch, accepted; the cell has its new key, and the vault 460 of the 500 dollars. -/
theorem batch_runs : ∃ s, applyAll cfg be start batch = some s ∧
    get cell s.accounts = some (.vk ⟨keyFolded, some floor5, 90#400, [(usd, 200), (native, 30)], 1024⟩) ∧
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
      apply cfg be start (.exec ⟨6#400, [], .builtin (), [⟨pool, 1#400, [⟨usd, 100#64⟩], (), 0⟩], [], 0⟩) = none := by
  kernel_decide

/-- Balances may not go below nothing to make another's: refused with the deltas adding up. -/
theorem debt_refused : apply cfg be start (.exec ⟨6#400, [(wallet, .svm 50 (some (usd, 100)) 0#400)], .bytecode (),
    [⟨pool, 1#400, [⟨usd, -100#64⟩], (), 0⟩], [], 0⟩) = none := by kernel_decide

/-- Writes that make lamports: refused, though the evidence was accepted. -/
theorem written_inflation_refused :
    apply cfg be start (.exec ⟨6#400, [(payer, .svm 1001 none 0#400)], .bytecode (), [], [], 0⟩) = none := by kernel_decide

/-- A program's write to a `VkAccount`, and a mint of the bridge's dollars: refused. -/
theorem write_refused :
    apply cfg be start (.exec ⟨6#400, [(pool, .svm 300 none 0#400)], .bytecode (), [], [], 0⟩) = none ∧
      apply { cfg with assetOf := fun _ => usd } be start (.exec ⟨6#400, [(9#400, .mint 0 usd 100 0#400),
        (wallet, .svm 50 (some (usd, 100)) 0#400)], .bytecode (), [], [], 0⟩) = none := by kernel_decide

/-- **Nobody uses up the counts of an account.** The pool's key takes every proof, whatever count it is for, so whoever makes a batch names the count: a leg, or a change of key, that leaves out all
counts to the end is refused, and so is one for the first count of the next generation. One that leaves out what its generation has is taken. -/
#tooth tooth_the_last_count_is_not_named :
    let leg := fun skip => apply cfg be start (.exec ⟨5#400, [], .builtin (), [⟨pool, 2#400, [], (), skip⟩], [], 0⟩)
    let change := fun skip => apply cfg be start (.upgrade pool keyFolded skip () ())
    leg (2 ^ 64 - 2) = none ∧ leg 1024 = none ∧ ((leg 1023).map fun s => get pool s.accounts) = some (some (.vk ⟨keyAny, none, 2#400, [(native, 300)], 1024⟩)) ∧
      change (2 ^ 64 - 2) = none ∧ change 1024 = none ∧ ((change 1023).map fun s => get pool s.accounts) = some (some (.vk ⟨keyFolded, none, 0#400, [(native, 300)], 1024⟩)) := by
  kernel_decide

/-- An upgrade to a key the floor does not admit, and to one nobody registered: refused. -/
theorem upgrade_refused :
    apply cfg be start (.upgrade cell keyAny 0 () ()) = none ∧
      apply cfg be { start with registry := [keyUnrolled] } (.upgrade cell keyFolded 0 () ()) = none := by kernel_decide

/-- A transfer done twice, and a deposit taken twice: the second is refused. -/
theorem double_spend_refused :
    applyAll cfg be start [.exec transfer, .exec transfer] = none ∧ applyAll cfg be start [.deposit, .deposit] = none := by
  kernel_decide

/-! Two ways to use up the digest of the payer's transfer before the payer sends it, and what refuses them. -/

/-- An action that does nothing, and one leg of the pool, whose owner proves anything, that moves nothing: each under the
transfer's digest. -/
def idle : Exec Unit := ⟨1#400, [], .builtin (), [], [], 0⟩
def idleLeg : Exec Unit := ⟨1#400, [], .builtin (), [⟨pool, 0#400, [], (), 0⟩], [], 0⟩

/-- **Without the rule on whose transaction it is** (`clear`), both are accepted and the transfer is then refused as done.
The kernel refuses both, and takes the transfer. That an action touches some account is not enough: the second does. -/
#tooth tooth_idle_action_uses_up_a_transfer :
    ((clear cfg be start idle).map fun s => (s.done, (apply cfg be s (.exec transfer)).isSome)) = some ([1#400], false) ∧
      ((clear cfg be start idleLeg).map fun s => (s.done, (apply cfg be s (.exec transfer)).isSome)) = some ([1#400], false) ∧
      apply cfg be start (.exec idle) = none ∧ apply cfg be start (.exec idleLeg) = none ∧
      (apply cfg be start (.exec transfer)).isSome = true := by kernel_decide

/-- **Under a digest of the submitter's choice** (`rekey`), an owner's change of key uses up the transfer's too. The kernel's
own digest for it leaves the transfer to be done. -/
#tooth tooth_chosen_upgrade_digest_uses_up_a_transfer :
    ((rekey be start 1#400 cell ⟨keyUnrolled, some floor5, 100#400, [], 0⟩ 0 keyFolded () ()).map fun s =>
        (s.done, (apply cfg be s (.exec transfer)).isSome)) = some ([1#400], false) ∧
      ((apply cfg be start (.upgrade cell keyFolded 0 () ())).map fun s => (apply cfg be s (.exec transfer)).isSome) = some true := by
  kernel_decide

/-- Both receiver checks matter. Erasing the message's names admits the unrelated pool leg.
Reusing the transfer digest for a handover lets a change of the cell's key consume it. -/
#tooth tooth_missing_names_or_overlapping_namespace :
    let unnamed := { cfg with names := fun _ => some [] }
    let overlap := { cfg with handoverTx := fun _ _ _ => transfer.tx }
    (apply unnamed be start (.exec idleLeg)).map (·.done) = some [transfer.tx] ∧
      apply cfg be start (.exec idleLeg) = none ∧
      overlap.names transfer.tx = some [payer, wallet] ∧
      (apply overlap be start (.upgrade cell keyFolded 0 () ())).map (·.done) = some [transfer.tx] ∧
      (apply cfg be start (.upgrade cell keyFolded 0 () ())).map (·.done) ≠ some [transfer.tx] := by
  kernel_decide

/-- Lamports to an address with no account make one. -/
theorem deposit_makes_an_account :
    ((apply { cfg with bridged := fun _ => true, deposits := [⟨native, 5, 9#400, none, none, none⟩] } be start .deposit).bind
      fun s => get 9#400 s.accounts) = some (.svm 5 none 0#400) := by kernel_decide

/-- **Somebody else's key at an address.** The pool's owner names the wallet's key's address by no account of their own: an account they make is at
another. And five lamports sent ahead to the address of an account do not stop it from being made, and are the account's. -/
#tooth tooth_an_account_is_where_it_says :
    let c : Config := { cfg with bridged := fun _ => true, deposits := [⟨native, 5, cfg.home keyFolded none 7#400 0, none, none, none⟩] }
    let mine := c.home keyFolded none 7#400 0
    (∀ n < 8, ((apply c be start (.create keyAny none 7#400 n ())).map fun s => get mine s.accounts) = some none) ∧
      ((applyAll c be start [.deposit, .create keyAny none 7#400 0 (), .create keyFolded none 7#400 0 ()]).map fun s => get mine s.accounts) =
        some (some (.vk ⟨keyFolded, none, 7#400, [(native, 5)], 0⟩)) ∧
      applyAll c be start [.create keyFolded none 7#400 0 (), .create keyFolded none 7#400 0 ()] = none := by kernel_decide

/-- **A deposit that no account can take, with one behind it.** The first is for an address whose place the pool's account has,
of a ledger with sixteen places. It is not credited, whoever proposes; it leaves again, the pool's account is as it was, and
the deposit behind it is taken in. Where it can be credited it may not be sent back. -/
#tooth tooth_a_colliding_deposit_does_not_wait :
    let c : Config := { cfg with bridged := fun _ => true, place := fun k => k.toNat % 16, deposits := [⟨native, 5, 20#400, none, none, none⟩, ⟨native, 7, pool, none, none, none⟩] }
    apply c be start .deposit = none ∧ apply c be start (.refund ⟨native, 6, 20#400, none, none, none⟩) = none ∧
      ((applyAll c be start [.refund ⟨native, 5, 20#400, none, none, none⟩, .deposit]).map fun s => (s.inbox, get 20#400 s.accounts, get pool s.accounts)) =
        some (2, none, some (.vk ⟨keyAny, none, 0#400, [(native, 307)], 0⟩)) ∧
      applyAll c be start [.refund ⟨native, 5, 20#400, none, none, none⟩, .refund ⟨native, 7, pool, none, none, none⟩] = none := by kernel_decide

/-- **A message ordered on L1.** The deposit gives the wallet 30 lamports and orders the transfer with the salt 77, under a backend that takes orders.
It runs once the deposit is taken in, and not before, nor when the deposit was another's, nor under another salt; or the deposit goes back and
it does not run. -/
#tooth tooth_an_order_runs_in_its_turn :
    let at_ := fun call => { cfg with bridged := fun _ => true, deposits := [⟨native, 30, wallet, call, none, none⟩], salt := fun tx => if tx = 1#400 then some 77#400 else none }
    let c := at_ (some 77#400)
    let b := { be with ordered := fun _ _ => true, bytecode := fun _ _ => false }
    let t : Exec Unit := ⟨1#400, [(payer, .svm 975 none 0#400), (wallet, .svm 100 (some (usd, 0)) 0#400)], .ordered (), [], [], 5⟩
    (applyAll c b start [.deposit, .exec t]).isSome = true ∧ applyAll c b start [.exec t] = none ∧
      applyAll (at_ none) b start [.deposit, .exec t] = none ∧ applyAll (at_ (some 78#400)) b start [.deposit, .exec t] = none ∧
      (applyAll c b start [.refund ⟨native, 30, wallet, some 77#400, none, none⟩]).isSome = true ∧
      applyAll c b start [.refund ⟨native, 30, wallet, some 77#400, none, none⟩, .exec t] = none ∧
      applyAll c b start [.deposit, .exec t, .exec t] = none := by kernel_decide

/-- A commitment for running the court. It has collisions, and none on the states used here (`tooth_broken_is_decided`). -/
def H : Commit where
  accounts x := BitVec.ofNat 400 ((x.1.map fun e => match e.2 with | .svm l _ _ => l | _ => 7).sum + 10000 * x.2.1)
  registry r := BitVec.ofNat 400 r.length

/-- The court on the transfer: the true claim stands against its own opening; a claim that the state did not change is
refuted by it. -/
theorem court_runs :
    let after := (apply cfg be start (.exec transfer)).map (header H)
    refutes H cfg be (header H start) [(.exec transfer, after.get (by kernel_decide))] 0 start = false ∧
      refutes H cfg be (header H start) [(.exec transfer, header H start)] 0 start = true := by kernel_decide

/-- **`Broken` is a fact about the inputs that were hashed.** `H` counts a registry's keys, so it has collisions. The inputs of
the honest claim on the transfer and of its own opening have none, so nothing refutes that claim with that opening;
with a state that has another key registered they have one, and its header is the same. -/
#tooth tooth_broken_is_decided :
    let after := ((apply cfg be start (.exec transfer)).map (header H)).get (by kernel_decide)
    let steps := [(Action.exec transfer, after)]
    let other : L2State := { start with registry := [keyUnrolled, keyFolded, 13#400] }
    ¬ Broken H (hashed start ++ traced cfg be start steps) ∧
      Broken H (hashed other ++ traced cfg be start steps) ∧ header H other = header H start ∧ other ≠ start := by kernel_decide

end Example

#assert_std_axioms fees_held_or_drawn draw_some subAsset_ne_native subAssetMsg_inj subAsset_sole_issuer_backed upgrade_some leg_inKey rekey_inKey Example.tooth_the_last_count_is_not_named applyAll_floored solanaSquared_zero_inflation solanaSquared_bridged vkAccount_needs_its_key no_replay done_by_exec_or_upgrade no_foreign_tx_squatting
  Example.tooth_missing_names_or_overlapping_namespace
  vk_by_create no_stranger_can_squat_derived_account lamports_before_the_account
  exec_accepts legAll_port apply_floored
  solanaSquared_upgrade_preserves_floor floorHolds_of_admits solanaSquared_court_never_slashes_honest court_refutes_false
  proven_claim_unrefuted honest_bond_never_falls settle_conserves Example.floorSound Example.batch_runs Example.batch_backed
  Example.inflation_refused Example.debt_refused Example.written_inflation_refused Example.write_refused
  Example.upgrade_refused Example.double_spend_refused Example.court_runs deposit_never_waits call_never_waits account_never_waits account_arrives ordered_in_turn Example.tooth_an_order_runs_in_its_turn native_uncredited
  Example.tooth_a_colliding_deposit_does_not_wait
  Example.deposit_makes_an_account Example.tooth_idle_action_uses_up_a_transfer
  Example.tooth_chosen_upgrade_digest_uses_up_a_transfer refuted_at Example.tooth_broken_is_decided

end PanZk.Zkvm.SolanaSquared
