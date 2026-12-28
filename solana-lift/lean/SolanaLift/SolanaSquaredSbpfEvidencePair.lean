-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CleanEnqueueRun
import SolanaLift.SolanaSquaredSbpfInstructions
import SolanaLift.SolanaSquaredSbpfGeneralRun
import SolanaLift.SolanaSquaredSbpfGeneralLedger
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceSound
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputBalances
import PanZk.Zkvm.SolanaSquaredBook.SettleV3SpanRegions
import Svm.Spec.Crypto.Keccak256

/-!
# One paid V3 message, two successful top-level calls

The trust boundary is a vault enqueue, including its actual signer and
the two authenticated journal tips. The inner bytes have no signatures.
The reference slot bounds the enqueue time. The ledger slot, which can
differ, appears in the claim. Only the first account table gets a fee.

The pair reader must supply the two sparse openings and the net account
pass. No premise asks the single-instruction parser to accept a pair.
This is a receiver theorem, conditional on those component projections.
-/

namespace SolanaLift.SolanaSquared.SbpfGeneral.Pair

open Svm PanZk.Zkvm PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared (Backend Config L2State SvmStatement native net heldBy)
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked IsComp Dg D50 Word w64 wide
  headD50 BookCfg EvItem ChainIn chain chainFrom feeW stOf Broken block_inj chain_eq
  kLink keccakF24 linked spanCrossing spanDepositOf SpanTaken NextDeposits kCall)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence
open SolanaLift.SolanaSquared.SbpfEvidence (pubkeyOfDg dgOfPubkey bytesToWords wordsToBytes)
open Instructions (Opened one run paid table)

abbrev InboxRecord := PanZk.Zkvm.SolanaSquared.Book.Record

set_option autoImplicit false

variable {env : ExecEnv} {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
  {directory : Dg → Option D50} {cfg : Config} {s : L2State}

/-- Hash the bare legacy message, including its count, both instructions
and the nonce in the final eight bytes of the lifetime. -/
def payload (msg : ByteArray) : Dg :=
  headDgOf (bytesToWords (Svm.Crypto.Keccak256.hash ("SSQPLD01".toUTF8 ++ msg)) 4)

/-- Inputs from the authenticated L1 enqueue. The signer is the payer of
that invocation. Its signature covers the outer transaction. -/
structure Enqueued (prev tip signer : Dg) (lag : Word) (entry : InboxRecord) (raw : ByteArray) : Prop where
  enabled : lag.getLsbD 63 = true
  payer : entry.recipient = signer
  digest : entry.payload = payload raw
  link : linked keccakF24 prev [entry] = tip

section
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit OrderFill
open SolanaLift.Vault.Clean.Inbox

/-- A producer at the actual OP_ENQUEUE boundary. Account 0 supplies
the signer, account 1 the vault and both tips, account 2 the new record.
The raw input slice and the payload hash are explicit read obligations.
The new tip is never taken on trust from the record under examination. -/
structure Enqueue (vault prev tip signer : Dg) (lag : Word) (entry : InboxRecord) (raw : ByteArray) where
  S : Runtime
  K : List UInt8 → Nat → UInt64
  g₀ : GuestMem
  g : GuestMem
  out : GuestMem
  A : Nat → Nat
  L : Nat → Nat
  c : Nat
  D : Nat
  l : Nat
  calls : AccountScan.Calls S
  hashes : Hashes S K
  compatible : Compatible K
  began : Began g₀ g c A L D l
  account : Clean.IsVault g (D + l) (A 1)
  dispatched : Clean.Dispatched S g out Clean.opEnqueue
  id : vault = dgOf g (.ofNat (A 1 + aKey))
  before : prev = digest g (A 1) Clean.v3InboxChain
  after : tip = digest out (A 1) Clean.v3InboxChain
  record : entry = atRecord out (A 2)
  flags : lag = (wAt g (.ofNat (A 1 + (aData + Clean.v3LagSlots)))).toBitVec
  enabled : lag.getLsbD 63 = true
  privilege : g.load .b1 (.ofNat (A 0 + aSigner)) = some 1
  wallet : signer = dgOf g (.ofNat (A 0 + aKey))
  recipient : entry.recipient = signer
  length : l = Clean.enqueueHeaderIxLen + raw.size
  bytes : raw.data.toList = bytesAt g (.ofNat (D + Clean.enqueueHeaderIxLen)) raw.size
  hashed : entry.payload = payload raw

theorem Enqueue.authenticates {vault prev tip signer : Dg} {lag : Word}
    {entry : InboxRecord} {raw : ByteArray} (src : Enqueue vault prev tip signer lag entry raw) :
    Enqueued prev tip signer lag entry raw ∧
    digest src.out (src.A 2) Clean.inChain = tip ∧
    entry.seq.toNat + 1 < 2^64 := by
  obtain ⟨seq, before, room, _⟩ := enqueue_count src.calls src.began src.account src.dispatched
  obtain ⟨number, ch⟩ := enqueue_chained src.calls src.hashes src.compatible src.began
    src.account src.dispatched (begin_at (saved := fun _ => Dg.zero) before)
  refine ⟨⟨src.enabled, src.recipient, src.hashed, ?_⟩, ?_, ?_⟩
  · rw [src.before]
    exact (congrArg (fun r => linked keccakF24 (digest src.g (src.A 1) Clean.v3InboxChain) [r])
      src.record).trans (ch.last.symm.trans src.after.symm)
  · exact (ch.history 0 (by simp)).trans (ch.last.symm.trans src.after.symm)
  · rw [src.record, number]
    simpa only [List.length_nil, Nat.add_zero, w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt seq.toNat_lt]
      using room

end

/-- The exact competing inputs. No assumption of globally injective hashes. -/
def Clash (prev : Dg) (entry r : InboxRecord) (raw msg : ByteArray) : Prop :=
  (entry ≠ r ∧ kLink keccakF24 prev entry = kLink keccakF24 prev r) ∨
  (raw ≠ msg ∧ payload raw = payload msg)

variable {prev tip signer : Dg} {lag ref : Word} {entry r : InboxRecord} {raw msg : ByteArray}

theorem Enqueued.bind (a : Enqueued prev tip signer lag entry raw)
    (link : kLink keccakF24 prev r = tip) (digest : r.payload = payload msg) :
    (entry = r ∧ raw = msg ∧ r.recipient = signer ∧ lag.getLsbD 63 = true) ∨
      Clash prev entry r raw msg := by
  by_cases same : entry = r
  · subst entry
    by_cases bytes : raw = msg
    · exact .inl ⟨rfl, bytes, a.payer, a.enabled⟩
    · exact .inr (.inr ⟨bytes, a.digest.symm.trans digest⟩)
  · exact .inr (.inl ⟨same, a.link.trans link.symm⟩)

/-- `old` is the balance before the deposit. The queue index is a
natural number, so wrapping a cursor cannot select an earlier deposit. -/
structure Queue (H : Comp) (Q : Asked) (cfg : Config) (s : L2State)
    (prev tip : Dg) (ref : Word) (r : InboxRecord) (old : Nat) : Prop where
  link : kLink keccakF24 prev r = tip
  index : r.seq.toNat = s.inbox
  posted : r.posted.toNat ≤ ref.toNat
  sol : r.mint = Dg.zero
  kind : r.kind = 1#64
  decimals : r.decimals = 0#64
  positive : 0 < r.amount.toNat
  bound : old + r.amount.toNat < 2^62
  carried : Q r.refund r.payload
  next : cfg.deposits[s.inbox]? = some (spanDepositOf H r)
  wallet : PanZk.Zkvm.SolanaSquared.get (wide r.recipient) s.accounts =
    some (.svm old none cfg.empty)

variable {old : Nat}

theorem Queue.taken (q : Queue H Q cfg s prev tip ref r old) :
    SpanTaken H ref (w64 s.inbox) [r] [spanCrossing H r] ∧
    NextDeposits H Q cfg s.inbox [spanCrossing H r] ∧
    (spanCrossing H r).kind = kCall := by
  have seq : r.seq = w64 s.inbox := by rw [← q.index, w64, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have t : SpanTaken H ref (w64 s.inbox) [r] [spanCrossing H r] :=
    .cons seq q.posted rfl (.nil _)
  refine ⟨t, t.next _ ?_ ?_, (PanZk.Zkvm.SolanaSquared.Book.spanCrossing_kind_kCall H r).2
    ⟨q.sol, q.kind⟩⟩
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    simpa only [PanZk.Zkvm.SolanaSquared.Book.Record.SpanCarried, q.sol, q.kind, ite_true] using q.carried
  · intro j hj
    have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst j
    exact q.next

open PanZk.Zkvm.SolanaSquared (put bump Action apply get get_put inTurn)

def credit (cfg : Config) (s : L2State) (r : InboxRecord) (old : Nat) : L2State :=
  { s with accounts := put (wide r.recipient) (.svm (old + r.amount.toNat) none cfg.empty) s.accounts
           vault := bump native r.amount.toNat s.vault
           inbox := s.inbox + 1 }

theorem Queue.deposit {E : Type} (q : Queue H Q cfg s prev tip ref r old)
    (bc : BookCfg H Q cfg) (be : Backend E) :
    apply cfg be s .deposit = some (credit cfg s r old) ∧
    get (wide r.recipient) (credit cfg s r old).accounts =
      some (.svm (old + r.amount.toNat) none cfg.empty) := by
  constructor
  · simp only [apply, q.next, spanDepositOf, q.sol, q.kind, ite_true,
      PanZk.Zkvm.SolanaSquared.taken, PanZk.Zkvm.SolanaSquared.credited,
      PanZk.Zkvm.SolanaSquared.creditTo, bc.native, q.wallet, Option.all_none,
      Bool.not_true, Bool.false_eq_true, ite_false, true_or, credit,
      show cfg.counted native = true from rfl]
  · simp only [credit, get_put, ite_true]

/-- All table indices are transaction indices, including the one program
key, which is read-only and excluded from the ledger writes. -/
structure Frame where
  tx : Txn
  msg : ByteArray
  x : CompiledInstr
  y : CompiledInstr
  cut : Nat
  payer : Account
  before : Array Account
  mid : Array Account
  final : Array Account
  mark : Dg → Option Word
  slot : Word

namespace Frame

def start (f : Frame) := 37 + 32 * f.tx.staticKeys.size
def initial (f : Frame) := table f.tx f.before
def charged (f : Frame) := paid f.tx f.before f.payer
def key (f : Frame) (i : Nat) := dgOfPubkey ((f.tx.staticKeys[i]?).getD Pubkey.zero)
def positions (f : Frame) := (List.range f.tx.staticKeys.size).filter (· != f.x.programIdx)
def keys (f : Frame) := f.positions.map f.key
def txid (f : Frame) (H : Comp) := chain H (H (payload f.msg) Dg.zero :: f.keys)
def read (f : Frame) (H : Comp) (i : Nat) (a : Array Account) :=
  (readingOf H (f.key i) (f.mark (f.key i))).account (acct (table f.tx a) i)
def write (f : Frame) (H : Comp) (i : Nat) :=
  EvItem.write (f.key i) (some (f.read H i f.before)) (f.read H i f.final)
def items (f : Frame) (H : Comp) := EvItem.posted :: f.positions.map (f.write H)
def statement (f : Frame) (H : Comp) := stOf (f.txid H) f.slot feeW (f.items H)

end Frame

/-- Two consecutive decodes to EOF, independent of the two receipt
checks. The program positions in the tagged heap are eight bytes later. -/
structure Parsed (f : Frame) (life : ByteArray) (r : InboxRecord) : Prop where
  decode : Svm.Wire.legacyMessage.dec ⟨f.msg, 0⟩ = some (f.tx.toMessageBody, ⟨f.msg, f.msg.size⟩)
  bytes : f.tx.messageBytes = f.msg
  bound : f.msg.size ≤ 3584
  legacy : f.tx.format = .legacy
  signer : f.tx.numSignatures = 1
  writable : f.tx.numReadonlySigned = 0
  readonly : f.tx.numReadonlyUnsigned < f.tx.staticKeys.size
  distinct : f.tx.staticKeys.toList.Nodup
  addresses : ∀ i, i < f.tx.staticKeys.size → f.tx.staticKeys[i]? = some (pubkeyOfDg (f.key i))
  signerKey : f.tx.staticKeys[0]? = some (pubkeyOfDg r.recipient)
  lifetime : f.tx.recentBlockhash.extract 0 24 = life
  size : life.size = 24
  noSysvar : Pubkey.sysvarInstructions ∉ f.tx.staticKeys.toList
  program : 0 < f.x.programIdx ∧ f.x.programIdx < f.tx.staticKeys.size ∧
    f.tx.isWritableInMessage f.x.programIdx = false
  same : f.y.programIdx = f.x.programIdx
  ordinary : ∀ k, f.tx.staticKeys[f.x.programIdx]? = some k →
    k ≠ Pubkey.computeBudgetProgram ∧ k ∉ precompiles
  valid : ∀ i ∈ f.x.accounts.toList ++ f.y.accounts.toList, i < f.tx.staticKeys.size
  fee : f.tx.signatureFee = lamportsPerSignature
  order : f.tx.instrs.toList = [f.x, f.y]
  first : Svm.Wire.instr.dec ⟨f.msg, f.start⟩ = some (f.x, ⟨f.msg, f.cut⟩)
  second : Svm.Wire.instr.dec ⟨f.msg, f.cut⟩ = some (f.y, ⟨f.msg, f.msg.size⟩)
  between : f.start < f.cut ∧ f.cut < f.msg.size
  sizes : f.x.accounts.size < 128 ∧ f.x.data.size < 16384 ∧
    f.y.accounts.size < 128 ∧ f.y.data.size < 16384

variable {f : Frame} {life : ByteArray} {a b : Opened env H mem sponge directory}

theorem Parsed.payer (p : Parsed f life r) : f.key 0 = r.recipient := by
  rw [Frame.key, p.signerKey, Option.getD_some, SbpfEvidence.dgOfPubkey_pubkeyOfDg]

theorem Parsed.ordered (p : Parsed f life r) {x y : CompiledInstr} {cut : Nat}
    (first : Svm.Wire.instr.dec ⟨f.msg, f.start⟩ = some (x, ⟨f.msg, cut⟩))
    (second : Svm.Wire.instr.dec ⟨f.msg, cut⟩ = some (y, ⟨f.msg, f.msg.size⟩)) :
    x = f.x ∧ y = f.y ∧ cut = f.cut := by
  have eq := Option.some.inj (first.symm.trans p.first)
  have atCut : cut = f.cut := congrArg (fun v : CompiledInstr × Svm.Bincode.Rd => v.2.pos) eq
  subst cut
  exact ⟨congrArg Prod.fst eq, congrArg Prod.fst (Option.some.inj (second.symm.trans p.second)), rfl⟩

theorem Parsed.noPrefix (p : Parsed f life r) (x : CompiledInstr) :
    Svm.Wire.instr.dec ⟨f.msg, f.start⟩ ≠ some (x, ⟨f.msg, f.msg.size⟩) := by
  intro h
  exact (Nat.ne_of_lt p.between.2) (congrArg (fun v : CompiledInstr × Svm.Bincode.Rd => v.2.pos) (Option.some.inj (p.first.symm.trans h)))

/-- The calls share the complete intermediate bank table, including the
payer and every repeated position. Each receipt already has an empty tape. -/
structure TwoCalls (f : Frame) (life : ByteArray) (r : InboxRecord) (old : Nat)
    (a b : Opened env H mem sponge directory) : Prop where
  parsed : Parsed f life r
  slot : env.slot = f.slot.toNat
  size : f.before.size = f.tx.staticKeys.size
  middle : f.mid.size = f.before.size
  endSize : f.final.size = f.before.size
  wallet : f.before[0]? = some f.payer
  owner : f.payer.owner = Pubkey.systemProgram
  empty : f.payer.data.size = 0
  plain : f.payer.executable = false
  unmarked : f.mark r.recipient = none
  credit : f.payer.lamports = old + r.amount.toNat
  funds : lamportsPerSignature ≤ f.payer.lamports
  program : f.key f.x.programIdx = a.program.key
  fixed : b.program = a.program
  first : Instructions.Step f.tx 0 f.charged.accounts f.x a f.mid
  second : Instructions.Step f.tx 1 f.mid f.y b f.final

def units (a b : Opened env H mem sponge directory) := a.call.cu.toNat + b.call.cu.toNat

theorem TwoCalls.checks (w : TwoCalls f life r old a b) :
    Instructions.Checks f.tx f.msg 0 f.start f.charged.accounts f.tx.instrs.toList [a,b] f.final (units a b) := by
  obtain ⟨xa, xd, ya, yd⟩ := w.parsed.sizes
  rw [w.parsed.order]
  exact .next w.parsed.first w.parsed.between.1 xa xd w.first
    (.next w.parsed.second w.parsed.between.2 ya yd w.second .done)

theorem TwoCalls.fee (w : TwoCalls f life r old a b) :
    FeeCharged f.initial f.charged 0 5000 ∧
    f.charged.accounts[0]? = some { f.payer with lamports := old + r.amount.toNat - 5000 } := by
  have orig : f.initial.accounts[0]? = some f.payer := w.wallet
  have changeAt := SolanaLift.Refine.setAccount_get
    { f.payer with lamports := f.payer.lamports - 5000 } orig
  have h := (changeAt 0).trans (ite_eq_left rfl)
  refine ⟨⟨⟨f.payer, orig, w.funds, h⟩, fun j ne => (changeAt j).trans (ite_eq_right (Ne.symm ne))⟩, ?_⟩
  rw [← w.credit]
  exact h

structure Ran (f : Frame) (a b : Opened env H mem sponge directory) : Prop where
  one : Instructions.one f.tx 0 f.charged.accounts f.x a.program = some (f.mid, a.call.cu.toNat)
  two : Instructions.one f.tx 1 f.mid f.y b.program = some (f.final, b.call.cu.toNat)
  all : run f.tx 0 f.charged.accounts f.tx.instrs.toList [a.program,b.program] =
    some (f.final, units a b)
  limits : a.call.cu.toNat ≤ 200000 ∧ b.call.cu.toNat ≤ 200000 ∧ units a b ≤ 400000

theorem TwoCalls.sound (hs : IsComp H Q sponge) (w : TwoCalls f life r old a b) :
    Ran f a b ∨ a.broken ∨ b.broken := by
  obtain ⟨_, bound, result⟩ := w.checks.sound hs
  rw [w.parsed.order] at bound
  rcases result with ok | ⟨q, hq, bad⟩
  · obtain ⟨l, first | bad⟩ := w.first.sound hs
    · obtain ⟨m, second | bad⟩ := w.second.sound hs
      · exact .inl ⟨first, second, ok, l, m, bound⟩
      · exact .inr (.inr bad)
    · exact .inr (.inl bad)
  · rcases List.mem_cons.mp hq with rfl | h
    · exact .inr (.inl bad)
    · rw [List.mem_singleton.mp h] at bad
      exact .inr (.inr bad)

/-- Failure has no successor, in particular none exposing the first
write. This says nothing about the separate singleton refund handler. -/
theorem failedSecond (p : Parsed f life r)
    {d e : DeployedSparse env} {u : Nat}
    (ok : one f.tx 0 f.charged.accounts f.x d = some (f.mid, u))
    (bad : one f.tx 1 f.mid f.y e = none) :
    run f.tx 0 f.charged.accounts f.tx.instrs.toList [d,e] = none := by
  rw [p.order]
  exact Instructions.failed_second ok bad

/-- The tape check and the two roots of region 46, at its own base.
The shared dictionary and tape subregions can be checked separately
from the new parent. The returned receipt contains that actual dictionary. -/
theorem openMachine {base segs len cu changes : Word} {img : List Word}
    (d : DeployedSparse env) (hs : IsComp H Q sponge)
    (tabs : OpTabBothOk mem (mem 14#64).1 (mem 14#64).2)
    (m : MachineRun H Q mem sponge base segs len cu img changes)
    (length : img.length = 18) (known : directory d.key = some (d.name H))
    (named : headD50 (programNameSpec img) = d.name H)
    (empty : SbpfChipletSound.heapCells mem (base + m.hdr.getD 44 0#64)
      (m.hdr.getD 45 0#64).toNat = SbpfWordSem.tapeCells []) :
    TouchResult H Q mem m.dict segs (m.hdr.getD 18 0#64) changes ∧
    ∃ o : Opened env H mem sponge directory,
      o.program = d ∧ o.receipt.base = base ∧ o.receipt.ret = m.ret ∧
      o.receipt.img = img ∧ o.call = callAt mem m.dict m.hdr len cu [] := by
  obtain ⟨touch, t, tape, receipt, image, ptr, ret⟩ :=
    machine_receipt d hs tabs (provides_touches hs) asks_provides m length
  have e : t = [] := SbpfWordSem.tape_inj tape.sized.2 (by simp)
    (List.append_cancel_right (tape.cells.symm.trans empty))
  subst t
  exact ⟨touch, ⟨d, _, receipt, known, by rw [image]; exact named, rfl⟩, rfl, ptr, ret, image, rfl⟩

/-- The chain digest starts in the second half of cell 4. -/
def chainLife (mem : Heap) := wordsToBytes ((heapWords mem 4#64 2).drop 1) 24

/-- The common suffix of region 45. Its region 31 and 33 calls use
the original account and distinctness contracts. The outer descriptor
must supply those calls, with no change to their arguments. -/
structure Net (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel)
    (f : Frame) (vault inst ptx claim : Dg) (p changes : Word) where
  manifest : Manifest mem sponge inst
  identity : (heapWords mem 1#64 7).take 7 = vault.words ++ [0#64,0#64,0#64]
  slot : (mem (p + 1#64)).1 = f.slot
  bytes : (mem (p + 2#64)).2 = w64 f.msg.size
  packed : ∀ i, i < (f.msg.size + 8 + 7) / 8 →
    MlDsaBook.wd mem (inputMsg mem p) i =
      w64 (Svm.loadLE ("SSQPLD01".toUTF8 ++ f.msg) (8 * i) (min 8 (f.msg.size + 8 - 8 * i)))
  count : keyCount mem (inputMsg mem p) = w64 f.tx.staticKeys.size
  lower : 1 < (keyCount mem (inputMsg mem p)).toNat
  upper : (keyCount mem (inputMsg mem p)).toNat < 128
  effects : AccountCall H Q mem sponge p (inputMsg mem p) (w64 f.msg.size)
    (keyCount mem (inputMsg mem p)) (mem (p + 3#64)).2 f.slot 0#64 changes
    (f.key f.x.programIdx) ptx claim
  /-- Agreement on this one preimage of region 30 with the SVM byte hash. -/
  salt : effects.salt = payload f.msg

variable {vault inst ptx claim : Dg} {p changes : Word} {rows : List AccountRow}

/-- Output of the actual net account pass, before relating either column
to a bank. Retain the net count separately from each invocation count. -/
structure Rows (n : Net H Q mem sponge f vault inst ptx claim p changes)
    (rows : List AccountRow) : Prop where
  accounts : AccountSequence H Q mem (ProgramOk mem) (CurveOk mem) p n.effects.invoked rows
  effects : Effects H Q ptx f.slot claim (.posted :: rows.flatMap AccountRow.items)
  keys : ChainIn H Q (txSeed H n.effects.salt) (rows.flatMap AccountRow.keys)
  tx : ptx = chainFrom H (txSeed H n.effects.salt) (rows.flatMap AccountRow.keys)
  changed : changes = w64 (rows.map (AccountRow.changed mem)).sum
  distinct : (((rows.flatMap AccountRow.items).filterMap EvItem.write?).map (·.1)).Nodup

theorem Net.project (n : Net H Q mem sponge f vault inst ptx claim p changes)
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge) : ∃ rows, Rows n rows := by
  obtain ⟨result, keys⟩ := n.effects.distinct
  have sorted := keys.use (Provides.restrict provides_distinct (fun _ hc => hc.1)) rfl
  have checked := n.effects.accounts.use
    (Provides.restrict (account_provides hs hp program_provides curve_provides) (fun _ hc => hc.1)) rfl
  obtain ⟨rs, eff, seq, asks, tx, count⟩ :=
    AccountOk.effects (tx0 := txSeed H n.effects.salt) (tx := ptx) (slot := f.slot)
      checked (Nat.lt_trans (by decide : 0 < 1) n.lower) sorted n.effects.claimAsked
      n.effects.txEq n.effects.balanced n.effects.endAsked n.effects.claimEq
  exact ⟨rs, seq, eff, asks, tx, count, seq.nodup sorted⟩

/-- The two ledger columns. Both are indexed by message key, never
instruction position. A repeated key in the second input gives one write. -/
structure Columns (H : Comp) (mem : Heap) (f : Frame) (v : AccountRow) : Prop where
  key : f.key v.view.i.toNat = v.view.key
  crossing : f.mark v.view.key = (if v.view.came then some v.view.mark else none)
  before : Column H v.view.key (f.mark v.view.key) (acct f.initial v.view.i.toNat)
    v.view.ours v.view.len v.view.before v.images.digest
    (fun j => ((amountWords mem v.view.cells v.view.ours).getD j (0#64,0#64)).1)
  after : Column H v.view.key (f.mark v.view.key) (acct (table f.tx f.final) v.view.i.toNat)
    v.view.ours' v.view.len' v.view.lam' v.images.digest'
    (fun j => ((amountWords mem v.view.cells v.view.ours).getD j (0#64,0#64)).2)

structure Reads (H : Comp) (mem : Heap) (f : Frame) (rs : List AccountRow) : Prop where
  positions : written rs = f.positions
  columns : ∀ v ∈ rs, v.view.program = false → Columns H mem f v

private theorem enumerate (rs : List AccountRow)
    (cols : ∀ v ∈ rs, v.view.program = false →
      v.view.key = f.key v.view.i.toNat ∧ v.item = f.write H v.view.i.toNat) :
    rs.flatMap AccountRow.keys = (written rs).map f.key ∧
    rs.flatMap AccountRow.items = (written rs).map (f.write H) := by
  induction rs with
  | nil => exact ⟨rfl,rfl⟩
  | cons v rs ih =>
    obtain ⟨ks, it⟩ := ih (fun x hx => cols x (List.mem_cons_of_mem _ hx))
    unfold written at ks it ⊢
    cases prog : v.view.program
    · obtain ⟨key, item⟩ := cols v List.mem_cons_self prog
      simp only [List.flatMap_cons, AccountRow.keys, AccountRow.items, prog, Bool.false_eq_true,
        ↓reduceIte, List.filter_cons, Bool.not_false, List.map_cons, List.cons_append,
        List.nil_append, ks, it, key, item, and_self]
    · simp [AccountRow.keys, AccountRow.items, prog, ks, it]

variable {n : Net H Q mem sponge f vault inst ptx claim p changes}

theorem Rows.enumerated (c : Rows n rows) (v : Reads H mem f rows) :
    rows.flatMap AccountRow.keys = f.keys ∧
    rows.flatMap AccountRow.items = f.positions.map (f.write H) := by
  unfold Frame.keys
  rw [← v.positions]
  apply enumerate
  intro row hr prog
  obtain ⟨_, _, _, _, _, data, _⟩ := c.accounts.valid row hr
  have col := v.columns row hr prog
  refine ⟨col.key.symm, ?_⟩
  unfold AccountRow.item AccountRow.before AccountRow.after Frame.write Frame.read
  rw [col.key, show table f.tx f.before = f.initial from rfl,
    col.before.account data.amounts, col.after.account data.amounts']

def Balanced (st : SvmStatement) : Prop :=
  net (st.before.flatMap fun w => heldBy w.2) native =
    net (st.after.flatMap fun w => w.2.holds) native + st.fee

/-- This is the projection consumed by a closing. The transaction
identifier, the net claim and the two machine roots are different values. -/
structure Projection (H : Comp) (Q : Asked) (f : Frame) (ptx claim : Dg) : Prop where
  transaction : ptx = f.txid H
  payloadAsked : Q (payload f.msg) Dg.zero
  names : ChainIn H Q Dg.zero (H (payload f.msg) Dg.zero :: f.keys)
  effects : Effects H Q (f.txid H) f.slot claim (f.items H)
  balance : Balanced (f.statement H)
  distinct : f.keys.Nodup

private theorem filtered (f : Frame) (H : Comp) :
    ((f.positions.map (f.write H)).filterMap EvItem.write?) =
      f.positions.map (fun i => (f.key i, some (f.read H i f.before), f.read H i f.final)) := by
  generalize f.positions = ps
  induction ps with
  | nil => rfl
  | cons i ps ih =>
    rw [List.map_cons, List.filterMap_cons, List.map_cons]
    exact congrArg (List.cons _) ih

theorem Rows.projection (c : Rows n rows) (v : Reads H mem f rows) :
    Projection H Q f ptx claim := by
  obtain ⟨keys, items⟩ := c.enumerated v
  have eq := c.tx
  rw [keys, n.salt] at eq
  have e : ptx = f.txid H := eq
  have asks := n.effects.txAsked
  have body := c.keys
  have salt := n.effects.saltAsked
  rw [n.salt] at asks salt
  rw [keys, n.salt] at body
  have eff := c.effects
  have bal := c.accounts.statement_balance (Nat.lt_trans (by decide : 0 < 1) n.lower) n.upper ptx f.slot
  have nd := c.distinct
  rw [items, e] at eff bal
  rw [items, filtered, List.map_map] at nd
  exact ⟨e, salt, ⟨asks.1, body⟩, eff, bal, nd⟩

theorem Frame.statement_eq (f : Frame) (H : Comp) :
    f.statement H = {
      tx := wide (f.txid H), slot := f.slot.toNat
      before := f.positions.map fun i => (wide (f.key i), some (f.read H i f.before))
      after := f.positions.map fun i => (wide (f.key i), f.read H i f.final)
      calls := [], exits := [], fee := 5000 } := by
  have none : ∀ ps : List Nat, (ps.map (f.write H)).filterMap EvItem.call? = [] ∧
      (ps.map (f.write H)).filterMap EvItem.exit? = [] := by
    intro ps
    induction ps with
    | nil => exact ⟨rfl, rfl⟩
    | cons i ps ih => exact ih
  simp only [Frame.statement, Frame.items, stOf, List.filterMap_cons, EvItem.write?, EvItem.call?, EvItem.exit?,
    filtered, List.map_map, (none f.positions).1, (none f.positions).2]
  <;> rfl

open PanZk.Zkvm.SolanaSquared (Exec applyAll statementOf putAll wrote flow solvent
  net_append net_neg Ledger Asset writable isVk)
open PanZk.Zkvm.SolanaSquared.Book (wide_inj Discharge)
open PanZk.Zkvm.SolanaSquared.Closing (EvidenceBatch)

variable {E : Type} {be : Backend E} {proof : E}

/-- Exactly one item on the public execution accumulator. An ordered
backend must accept precisely this statement, with no direct signature. -/
theorem Projection.batch (v : Projection H Q f ptx claim)
    (accepted : be.ordered (f.statement H) proof = true)
    (inst acc : Dg) (asked : Q acc claim) :
    EvidenceBatch H Q be inst acc (H acc claim) 1#64
      [.evidence (f.txid H) f.slot feeW (f.items H) (.ordered proof)] := by
  refine ⟨by decide, by decide, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    rw [List.mem_singleton.mp hd]
    exact ⟨_, _, _, _, _, rfl⟩
  · exact List.all_eq_true.mpr fun d hd => by
      rw [List.mem_singleton.mp hd]
      exact v.effects.ok be proof accepted
  · intro d hd
    rw [List.mem_singleton.mp hd]
    exact v.effects.hashed E inst _
  · rw [v.effects.eq] at asked
    exact ⟨asked, trivial⟩
  · rw [v.effects.eq]
    rfl

def Frame.writes (f : Frame) (H : Comp) :=
  f.positions.map fun i => (wide (f.key i), f.read H i f.final)

def Frame.exec (f : Frame) (H : Comp) (proof : E) : Exec E :=
  ⟨wide (f.txid H), f.writes H, .ordered proof, [], [], 5000⟩

/-- Only the credited ledger and the complete final table occur here.
In particular there is no ledger state for the first instruction. -/
def Frame.committed (f : Frame) (H : Comp) (m : L2State) : L2State :=
  { m with accounts := putAll m.accounts (f.writes H)
           fees := m.fees + 5000
           done := wide (f.txid H) :: m.done }

theorem Projection.salt (v : Projection H Q f ptx claim) (bc : BookCfg H Q cfg) :
    cfg.salt (wide (f.txid H)) = some (wide (payload f.msg)) ∧
    cfg.names (wide (f.txid H)) = some (f.keys.map wide) :=
  ⟨bc.salt _ _ _ v.payloadAsked v.names, bc.names _ _ v.names⟩

/-- Even when an alternative transaction has the very same digest,
its salt, exit commitment and ordered keys are pinned. The only
exception is a collision or a zero block among the queries made. -/
theorem Projection.unique (v : Projection H Q f ptx claim)
    {salt due : Dg} {ks : List Dg} (asked : Q salt due)
    (other : ChainIn H Q Dg.zero (H salt due :: ks))
    (same : chain H (H salt due :: ks) = ptx) :
    (salt = payload f.msg ∧ due = Dg.zero ∧ ks = f.keys) ∨ Broken H Q := by
  by_cases bad : Broken H Q
  · exact .inr bad
  have eq := chain_eq bad other v.names (same.trans v.transaction)
  obtain ⟨seed, keys⟩ := List.cons.inj eq
  obtain ⟨message, exits⟩ := block_inj bad asked v.payloadAsked seed
  exact .inl ⟨message, exits, keys⟩

theorem Queue.turn (q : Queue H Q cfg s prev tip ref r old)
    (bc : BookCfg H Q cfg) (v : Projection H Q f ptx claim) (digest : r.payload = payload f.msg)
    (proof : E) :
    inTurn cfg (credit cfg s r old) (wide (f.txid H)) (.ordered proof) = true := by
  simp only [inTurn, credit, Nat.add_sub_cancel, q.next, spanDepositOf, q.sol, q.kind, ite_true,
    (v.salt bc).1, digest, Option.bind_some, Option.isSome_some, beq_self_eq_true]
  <;> simp

theorem Frame.writeKeys (f : Frame) (H : Comp) :
    (f.writes H).map (·.1) = f.keys.map wide := by
  simp only [Frame.writes, Frame.keys, List.map_map, Function.comp_def]

theorem Projection.once (v : Projection H Q f ptx claim) :
    ((f.writes H).map (·.1)).Nodup := by
  rw [Frame.writeKeys]
  exact List.pairwise_map.mpr (v.distinct.imp fun ne e => ne (wide_inj e))

theorem Parsed.includesPayer (h : Parsed f life r) : 0 ∈ f.positions :=
  List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_trans h.program.1 h.program.2.1),
    bne_iff_ne.mpr (Nat.ne_of_lt h.program.1)⟩

theorem Projection.does (v : Projection H Q f ptx claim) (bc : BookCfg H Q cfg)
    (par : Parsed f life r) (proof : E) : (f.exec H proof).does cfg = true := by
  have keys : (f.exec H proof).touches = f.keys.map wide := by
    simp only [Exec.touches, Frame.exec, Frame.writeKeys, List.map_nil, List.append_nil]
  have nonempty : f.keys ≠ [] := by
    have m : f.key 0 ∈ f.keys := List.mem_map_of_mem par.includesPayer
    intro empty
    rw [empty] at m
    contradiction
  unfold Exec.does
  rw [keys, Bool.and_eq_true]
  refine ⟨by simp [nonempty], ?_⟩
  dsimp only [Frame.exec]
  rw [(v.salt bc).2]
  exact List.all_eq_true.mpr fun k hk => List.contains_iff_mem.mpr hk

/-- Local chain-program fragment. The authenticated account openings
supply the preimages at every other key and plain SOL-only readings.
The payer's preimage is proved from the deposit below. -/
structure LedgerInput (cfg : Config) (s : L2State) (r : InboxRecord) (old : Nat)
    (H : Comp) (f : Frame) : Prop where
  slot : s.slot = f.slot.toNat
  fresh : s.done.contains (wide (f.txid H)) = false
  backed : solvent (credit cfg s r old).vault = true
  others : ∀ i ∈ f.positions, i ≠ 0 →
    get (wide (f.key i)) s.accounts = some (f.read H i f.before)
  plain : ∀ i ∈ f.positions, ∀ t ∈ [f.before, f.final],
    ∃ l d, f.read H i t = .svm l none d

theorem TwoCalls.payerLeaf (w : TwoCalls f life r old a b) (bc : BookCfg H Q cfg) :
    f.read H 0 f.before = .svm (old + r.amount.toNat) none cfg.empty := by
  have atZero : acct (table f.tx f.before) 0 = f.payer := by
    change f.before[0]?.getD default = _
    simp only [w.wallet, Option.getD_some]
  have owner : dgOfPubkey f.payer.owner = Dg.zero := by
    rw [w.owner, show Pubkey.systemProgram = pubkeyOfDg Dg.zero from
      SbpfEvidence.pubkeyOfDg_zero.symm, SbpfEvidence.dgOfPubkey_pubkeyOfDg]
  have data : dataWords f.payer = [] := by
    rw [dataWords, w.empty]
    rfl
  rw [Frame.read, atZero, w.parsed.payer, w.unmarked,
    ordinary H r.recipient f.payer (by rw [owner]; decide) w.plain, w.credit, owner, data, w.empty,
    dataHash_empty, bc.empty]

variable {m : L2State}

def Opens (H : Comp) (m : L2State) (f : Frame) : Prop :=
  ∀ i ∈ f.positions, get (wide (f.key i)) m.accounts = some (f.read H i f.before)

theorem LedgerInput.opens (l : LedgerInput cfg s r old H f)
    (w : TwoCalls f life r old a b) (bc : BookCfg H Q cfg) : Opens H (credit cfg s r old) f := by
  intro i hi
  by_cases e : i = 0
  · subst i
    simp only [credit, get_put, w.parsed.payer, ite_true, w.payerLeaf bc]
  have ne : wide r.recipient ≠ wide (f.key i) := by
    intro eq
    have addr := wide_inj eq
    have atKey : i < f.tx.staticKeys.size := List.mem_range.mp (List.mem_filter.mp hi).1
    apply e
    apply w.parsed.distinct.eq_of_getElem?_eq (by simpa using atKey)
    simp only [Array.getElem?_toList, w.parsed.signerKey, w.parsed.addresses i atKey, addr]
  simp only [credit, get_put, ite_eq_right ne]
  exact l.others i hi e

theorem Frame.atLedger (v : Opens H m f) (slot : m.slot = f.slot.toNat) (proof : E) :
    statementOf m (f.exec H proof) = f.statement H := by
  rw [statement_eq]
  simp only [statementOf, Frame.exec, Frame.writes, List.map_map, slot, List.map_nil]
  congr 1
  exact List.map_congr_left fun i hi => by simp only [Function.comp_apply, v i hi]

private theorem difference (l : Ledger) (ws : List (PanZk.Zkvm.SolanaSquared.Key ×
    PanZk.Zkvm.SolanaSquared.Account)) (asset : Asset) :
    net (wrote l ws) asset = net (ws.flatMap fun w => w.2.holds) asset -
      net (ws.flatMap fun w => heldBy (get w.1 l)) asset := by
  induction ws with
  | nil => simp [wrote, net]
  | cons w ws ih =>
    unfold wrote at *
    simp only [List.flatMap_cons, net_append, net_neg, ih]
    omega

private theorem otherAssets (l : LedgerInput cfg s r old H f)
    {t : Array Account} (ht : t ∈ [f.before,f.final]) {asset : Asset} (ne : native ≠ asset) :
    net (f.positions.flatMap fun i => (f.read H i t).holds) asset = 0 := by
  suffices ∀ ps : List Nat, (∀ i ∈ ps, i ∈ f.positions) →
      net (ps.flatMap fun i => (f.read H i t).holds) asset = 0 from this _ (fun _ hi => hi)
  intro ps
  induction ps with
  | nil => exact fun _ => rfl
  | cons i ps ih =>
    intro sub
    obtain ⟨z, d, eq⟩ := l.plain i (sub _ List.mem_cons_self) t ht
    rw [List.flatMap_cons, net_append, ih (fun j hj => sub j (List.mem_cons_of_mem i hj)), eq]
    simp [PanZk.Zkvm.SolanaSquared.Account.holds, net, ne]

private theorem even (v : Projection H Q f ptx claim) (l : LedgerInput cfg s r old H f)
    (read : Opens H m f) (slot : m.slot = f.slot.toNat) (proof : E) (asset : Asset) :
    net (flow (f.exec H proof) (wrote m.accounts (f.writes H))) asset = 0 := by
  have diff : net (wrote m.accounts (f.writes H)) asset =
      net ((f.statement H).after.flatMap fun w => w.2.holds) asset -
      net ((f.statement H).before.flatMap fun w => heldBy w.2) asset := by
    rw [difference, ← Frame.atLedger read slot proof]
    simp only [statementOf, Frame.exec, List.flatMap_map]
  change net (wrote m.accounts (f.writes H) ++ [] ++ [] ++ [(native, (5000 : Int))]) asset = 0
  rw [List.append_nil, List.append_nil, net_append, diff]
  by_cases h : native = asset
  · subst asset
    have bal := v.balance
    unfold Balanced at bal
    rw [bal, show (f.statement H).fee = 5000 from rfl]
    simp only [net, ite_true]
    omega
  · rw [Frame.statement_eq]
    simp only [List.flatMap_map, heldBy, Option.map_some, Option.getD_some,
      otherAssets l (t := f.final) (by simp) h, otherAssets l (t := f.before) (by simp) h,
      net, ite_eq_right h]
    <;> omega

/-- The exact state obtained by applying the kernel to the deposit
and the one ordered transaction. The verifier's acceptance is local
to the projected statement. The state transition is a conclusion. -/
theorem applyPair (q : Queue H Q cfg s prev tip ref r old)
    (bc : BookCfg H Q cfg) (digest : r.payload = payload f.msg)
    (w : TwoCalls f life r old a b) (v : Projection H Q f ptx claim)
    (l : LedgerInput cfg s r old H f) (accepted : be.ordered (f.statement H) proof = true) :
    applyAll cfg be s [.deposit, .exec (f.exec H proof)] =
      some (f.committed H (credit cfg s r old)) := by
  let m := credit cfg s r old
  have read : Opens H m f := l.opens w bc
  have slot : m.slot = f.slot.toNat := l.slot
  have st := Frame.atLedger read slot proof
  have ok : ∀ z ∈ f.writes H, writable cfg z.1 z.2 = true ∧ isVk (get z.1 m.accounts) = false := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    obtain ⟨_, _, before⟩ := l.plain i hi f.before (by simp)
    obtain ⟨_, _, after⟩ := l.plain i hi f.final (by simp)
    simp only [read i hi, before, after, writable, isVk, and_self]
  have order : be.ordered (statementOf m (f.exec H proof)) proof = true := by rwa [st]
  have exe : apply cfg be m (.exec (f.exec H proof)) = some (f.committed H m) :=
    PanZk.Zkvm.SolanaSquared.exec_accepts_cfg (be := be) (s := m) (l := putAll m.accounts (f.writes H))
      (v.does bc w.parsed proof) l.fresh (.inr order) v.once ok rfl (even v l read slot proof)
      l.backed (.inr (q.turn bc v digest proof))
  rw [applyAll, (q.deposit bc be).1]
  change applyAll cfg be m [.exec (f.exec H proof)] = _
  rw [applyAll, exe]
  rfl

/-- Read the pointers in one of the two four-cell invocation headers.
`cursor` points to the program byte in the bare message. -/
structure AtCursor (mem : Heap) (p cursor : Word) (msg : Word)
    (o : Opened env H mem sponge directory) : Prop where
  base : (mem p).1 = o.receipt.base
  charge : (mem p).2 = o.call.cu
  accounts : (mem (p + 1#64)).2 = cursor + 10#64
  message : (mem (p + 2#64)).1 = msg

/-- The singleton form of the outer header and the directory entry
of the one program. This connects the abstract openings to the same
instance and the same two byte cursors as the net account check. -/
structure Header (n : Net H Q mem sponge f vault inst ptx claim p changes)
    (a b : Opened env H mem sponge directory) : Prop where
  single : mem 0#64 = (1#64, p)
  last : (mem p).2 = 0#64
  tx : headDgOf ((heapWords mem p 7).drop 8) = ptx
  first : AtCursor mem (mem p).1 (w64 f.start) (inputMsg mem p) a
  second : AtCursor mem (mem (p + 1#64)).2 (w64 f.cut) (inputMsg mem p) b
  installed : ∃ j : Word, j.toNat < (mem 12#64).1.toNat ∧
    headDgAt mem (imageAtSpec (mem 12#64).2 j) = a.program.key ∧
    directoryName mem j = a.program.name H ∧
    a.receipt.img = heapWords mem (imageAtSpec (mem 12#64).2 j) 9 ∧
    b.receipt.img = a.receipt.img

/-- A receiver for a local paid post. The externally authenticated
record and payload are distinct inputs from the candidate opening.
The last implication deliberately leaves admission to the caller. -/
structure Received (cfg : Config) (s : L2State) (r : InboxRecord) (old : Nat)
    (entry : InboxRecord) (raw : ByteArray) (signer : Dg) (lag ref : Word)
    (n : Net H Q mem sponge f vault inst ptx claim p changes)
    (a b : Opened env H mem sponge directory) : Prop where
  header : Header n a b
  record : entry = r
  next : s.inbox + 1 < 2^64
  message : raw = f.msg
  enabled : lag.getLsbD 63 = true
  authorized : f.tx.staticKeys[0]? = some (pubkeyOfDg signer)
  lifetime : f.tx.recentBlockhash.extract 0 24 = chainLife mem
  order : f.tx.instrs.toList = [f.x, f.y]
  stamp : s.slot = f.slot.toNat ∧ env.slot = f.slot.toNat
  queue : SpanTaken H ref (w64 s.inbox) [r] [spanCrossing H r] ∧
    NextDeposits H Q cfg s.inbox [spanCrossing H r] ∧ (spanCrossing H r).kind = kCall
  salt : cfg.salt (wide ptx) = some (wide r.payload)
  deposit : ∀ {E : Type} (be : Backend E), apply cfg be s .deposit = some (credit cfg s r old)
  credited : f.payer.lamports = old + r.amount.toNat
  charged : FeeCharged f.initial f.charged 0 5000 ∧
    f.charged.accounts[0]? = some { f.payer with lamports := old + r.amount.toNat - 5000 }
  runs : Ran f a b
  projection : Projection H Q f ptx claim
  ledger : ∀ {E : Type} (be : Backend E) (proof : E), be.ordered (f.statement H) proof = true →
    applyAll cfg be s [.deposit, .exec (f.exec H proof)] =
      some (f.committed H (credit cfg s r old))

theorem receive (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (bc : BookCfg H Q cfg) (auth : Enqueue vault prev tip signer lag entry raw)
    (q : Queue H Q cfg s prev tip ref r old) (digest : r.payload = payload f.msg)
    (w : TwoCalls f (chainLife mem) r old a b) (l : LedgerInput cfg s r old H f)
    (header : Header n a b) (read : ∀ rs, Rows n rs → Reads H mem f rs) :
    Received cfg s r old entry raw signer lag ref n a b ∨
      Clash prev entry r raw f.msg ∨ a.broken ∨ b.broken := by
  rcases auth.authenticates.1.bind q.link digest with ⟨record, bytes, payer, enabled⟩ | clash
  · rcases w.sound hs with ran | bad
    · obtain ⟨rs, c⟩ := n.project hs hp
      have v := c.projection (read rs c)
      refine .inl ⟨header, record, ?_, bytes, enabled, ?_, w.parsed.lifetime, w.parsed.order,
        ⟨l.slot, w.slot⟩, q.taken, ?_, fun be => (q.deposit bc be).1, w.credit,
        w.fee, ran, v, fun _ _ h => applyPair q bc digest w v l h⟩
      · rw [← q.index, ← record]
        exact auth.authenticates.2.2
      · rw [w.parsed.signerKey, payer]
      · rw [v.transaction, digest]
        exact (v.salt bc).1
    · exact .inr (.inr bad)
  · exact .inr (.inl clash)

theorem TwoCalls.failed (hs : IsComp H Q sponge) (w : TwoCalls f life r old a b)
    (ok : one f.tx 0 f.charged.accounts f.x a.program = some (f.mid, a.call.cu.toNat))
    (bad : one f.tx 1 f.mid f.y b.program = none) : a.broken ∨ b.broken := by
  rcases w.sound hs with ran | clash
  · have e := ran.all
    rw [failedSecond w.parsed ok bad] at e
    cases e
  · exact clash

theorem Parsed.notReversed (par : Parsed f life r) (ne : f.x.data ≠ f.y.data)
    (stop : Nat) :
    Svm.Wire.instr.dec ⟨f.msg, f.start⟩ ≠ some (f.y, ⟨f.msg, stop⟩) := by
  intro h
  exact ne (congrArg (fun x : CompiledInstr × Svm.Bincode.Rd => x.1.data) (Option.some.inj (par.first.symm.trans h)))

/-- Codec control for the 146-byte layout in the paid counter test.
The message includes the repeated writable position. This exercises
the bare parser and cursor checks only, with synthetic address bytes. -/
private def counterMessage : ByteArray := ⟨(#[1,0,1,3] ++ Array.replicate 32 0x61 ++
  Array.replicate 32 0xc1 ++ Array.replicate 32 0xc0 ++ Array.replicate 24 0x42 ++
  #[101,0,0,0,0,0,0,0,2, 2,2,1,0,1,0, 2,3,1,0,1,1,7])⟩

private def instructionAt (m : ByteArray) (i : Nat) :=
  (Svm.Wire.instr.dec ⟨m,i⟩).map fun x =>
    (x.1.programIdx, x.1.accounts.toList, x.1.data.data.toList, x.2.pos)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem counterCursors :
    counterMessage.size = 146 ∧
    (Svm.Wire.legacyMessage.dec ⟨counterMessage, 0⟩).map
      (fun t => (t.1.numSignatures, t.1.staticKeys.size, t.1.instrs.size, t.2.pos)) =
        some (1, 3, 2, 146) ∧
    instructionAt counterMessage 133 = some (2, [1,0], [0], 139) ∧
    instructionAt counterMessage 139 = some (2, [1,0,1], [7], 146) ∧
    (Svm.Wire.legacyMessage.dec ⟨counterMessage.extract 0 139, 0⟩).isSome = false := by
  decide +kernel

#assert_std_axioms Enqueue.authenticates Enqueued.bind Queue.taken Queue.deposit Parsed.payer Parsed.ordered Parsed.noPrefix
  TwoCalls.checks TwoCalls.fee TwoCalls.sound failedSecond openMachine Net.project Rows.enumerated Rows.projection
  Frame.statement_eq Projection.batch Projection.salt Projection.unique Projection.once Projection.does Queue.turn
  TwoCalls.payerLeaf LedgerInput.opens Frame.atLedger applyPair receive TwoCalls.failed Parsed.notReversed
  counterCursors

end SolanaLift.SolanaSquared.SbpfGeneral.Pair
