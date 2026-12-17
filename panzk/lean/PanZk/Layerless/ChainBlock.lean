import PanZk.Layerless.SpineTransition
import PanZk.Bushel.ClassKit

/-!
# `PanZk.Layerless.ChainBlock` — one block of the useful-work chain

The decision a node makes on one block, as the step of a cell class. The cell is the chain:
its state (`Chain`) is the ledger (`NecessityState`) together with what the difficulty rule and
the fork choice need from the blocks before (the last block's hash and time, the last eleven
times, the ASERT anchor, the trailing burn), and a block (`Block`) is one call of its one
operation. `blockStep` is `Kit.Arm.run` of `arm`, so it has the shape every class of the kit has:
checks in order, each with the reason it refuses for, and the next state of a block that passes
them all.

What a block carries:

* `body`, the ledger part: shielded turns, nullifier runs, the post nullifier root, mortal
  batches, ephemeral links and its work. `Spine.spineStep` decides it: every turn's proof
  (`SpineParams.verifyTurn`), its era-pinned fee, the nullifier insertion
  (`verifyBatchInsert`), fee excess telescoping, the era ring and the commitment tree.
* `ticket`, the public statement of the Dark-PoUW winning tile (`Ticket`). Its own relation
  (`TicketHolds`, a parameter here) is what a flat circuit proves: the strip opening at the
  template's sigma, eta and job root under the target, the registered weight's Merkle path and
  rank screens, the miner's Ed448 and ML-DSA-44 signatures and its bond at `era`. That check is
  products over small primes and TurboSHAKE256, so it enters the recursion as a verified leaf,
  as the turn proofs and the nullifier insertion do; the class step reads only its statement.

What the step checks: the ledger's era is the era of this height; the ticket names this chain,
this weight registry and this era; its time is not before the last block's, at most six
spacings after it, and after the median of the last eleven; it extends the last block's hash at
the next height; its target is the ASERT target of the chain (`required`, the integer cubic of
`dark_pouw::chain::asert_scale_target`); a useful ticket took its one pass (`eta = 0`); its
template's transaction root binds the block's content (turns root, post nullifier root, burned
fee), through the job's sigma for a useful ticket; the body's work is the governed checkpoint
work (`blockWork`); and the ledger step accepts. The next state adds that work to `cumWork`.

The comparison with the validator's own clock (`fromPast`) is not part of validity: a receipt
has no clock. A node applies it when a block arrives.

Main results:
* `accepts_iff`: `blockStep` accepts exactly when every condition above holds, with the next
  state `advance`.
* `Valid` (the block relation a per-block receipt proves) and `valid_iff`.
* `valid_cumWork`, `valid_cumWork_lt`: an accepted block adds `blockWork ≥ 1` to the
  cumulative work; `run_cumWork`: over a run of blocks, the sum of their work.
* `asertScale_mem`: the target stays in `[minTarget, maxTarget]`.
* `prefers_trichotomous`, `prefers_trans`, `prefers_irrefl`: the fork choice (more cumulative
  work, ties by the smaller spine tip read as a number) is a strict total order on chains with
  distinct tips, so the best tip of a set of chains does not depend on the order they arrived.

Hash functions are parameters (`Hashes`); each theorem holds for every choice of them.
Integers are `Nat`/`Int`: the Rust works in `u64`/`u128` with checked arithmetic, and every
value here stays inside those ranges for times below `2^63` and targets below `2^64`.

What it replaces, once the class's program is emitted and the host evaluates it: in
`hfhss/crates/dark-pouw/src/chain.rs`, `asert_scale_target`, `asert_next_target`,
`ChainState::required_target`, the parent-relative half of `timestamp_valid_at`, `target_work`,
`checkpoint_block_work`, the `BurnGovernor` arithmetic and `apply_verified_tip_with_work`, and the
parent, height, target, era, registry, one-pass and transaction-root checks of
`verify_dpwt_checkpoint_block_impl`; in `panzk/crates/panzk-zkvm/src/layerless_spine.rs`, steps 0
and 6a of `apply_block` and the post-state and tip assembly. The ledger checks stay where they
are: `spineStep` already decides them, and the Rust host follows it check for check.
-/

namespace PanZk.Layerless.ChainBlock

open PanZk.Layerless.Spine
open PanZk.Bushel

set_option autoImplicit false

/-- A 32-byte digest (`dark_pouw::xof::Digest`). -/
abbrev D32 := BitVec 256

/-- A 50-byte digest (`Dsig.Digest50`). -/
abbrev Dg50 := PanZk.Layerless.Spine.Digest50

/-! ## Difficulty: `dark_pouw::chain::asert_scale_target` -/

/-- `2^(frac / 2^16) · 2^16 − 2^16`, the cubic of `asert_scale_target`, for `frac < 2^16`. -/
def asertPoly (frac : Nat) : Nat :=
  (195766423245049 * frac + 971821376 * frac * frac + 5127 * frac * frac * frac + 2 ^ 47) / 2 ^ 48

/-- `x` clamped to `[lo, hi]` (`u128::clamp`). -/
def clampN (x lo hi : Nat) : Nat := max lo (min x hi)

/-- `base · 2^(delta / halflife)` in 16-bit fixed point, clamped to `[lo, hi]`: the exponent is
floored (`div_euclid`), its fraction goes through `asertPoly`, its integer part shifts. -/
def asertScale (base : Nat) (delta : Int) (halflife lo hi : Nat) : Nat :=
  let e : Int := delta * 65536 / (halflife : Int)
  let shifts : Int := e / 65536
  let frac : Nat := (e % 65536).toNat
  let scaled : Nat := base * (65536 + asertPoly frac) / 65536
  let shifted : Nat :=
    if 0 ≤ shifts then
      if 64 ≤ shifts then hi else min (scaled * 2 ^ shifts.toNat) hi
    else if 128 ≤ -shifts then lo else scaled / 2 ^ (-shifts).toNat
  clampN shifted lo hi

/-- Division of `Int` by a positive divisor floors, as `div_euclid` does. -/
example : ((-7 : Int) / 2, (-7 : Int) % 2) = (-4, 1) := by decide

/-- A halflife of drift doubles the target, minus a halflife halves it (the `asert_integer_exact_doubles_halves` cases of `chain.rs`). -/
example : asertScale 1000 1000 1000 1 (2 ^ 64) = 2000 && asertScale 1000 (-1000) 1000 1 (2 ^ 64) = 500 := by decide

theorem clampN_mem (x lo hi : Nat) (h : lo ≤ hi) : lo ≤ clampN x lo hi ∧ clampN x lo hi ≤ hi := by
  unfold clampN
  omega

theorem asertScale_mem (base : Nat) (delta : Int) (halflife lo hi : Nat) (h : lo ≤ hi) :
    lo ≤ asertScale base delta halflife lo hi ∧ asertScale base delta halflife lo hi ≤ hi :=
  clampN_mem _ _ _ h

/-! ## Parameters, hashes, state and calls -/

structure Params where
  /-- The ledger's parameters: turn verifier, fees, nullifier tree, era length. -/
  spine : SpineParams
  chainId : D32
  /-- `AsertParams`: target spacing and halflife in milliseconds, target bounds. -/
  spacing : Nat
  halflife : Nat
  minTarget : Nat
  maxTarget : Nat
  /-- Idle weight `γ = gammaNum / gammaDen`. -/
  gammaNum : Nat
  gammaDen : Nat
  /-- `BurnGovernor`: trailing window, reference floor, safety share in basis points. -/
  emaWindow : Nat
  minBurnRef : Nat
  safetyBps : Nat
  /-- `BondedWorkerSet`: era of height `0` and blocks per era. -/
  genesisEra : Nat
  eraLength : Nat

/-- The hash functions a block's bindings use (TurboSHAKE256 in the Rust). -/
structure Hashes where
  /-- `canonical_spine_turns_root`. -/
  turnsRoot : List TurnEnvelope → List EphemeralLink → Dg50
  /-- `spine_block_content_commitment(turns_root, nft_root, fee_burned)`. -/
  content : Dg50 → Dg50 → Nat → D32
  /-- `derive_job_miner_sigma(prev, height, target, job_id, payload, miner_id)`. -/
  jobSigma : D32 → Nat → Nat → Nat → D32 → D32 → D32
  /-- `bind_job_sigma_to_content`. -/
  bindContent : D32 → D32 → D32
  /-- `decode_weight_registry_root`: the 32-byte registry root a ticket is checked against. -/
  registry : Dg50 → D32
  /-- `tip_digest_from(block_hash, post_state)`. -/
  tip : D32 → NecessityState → Dg50

/-- The state of the chain's cell. -/
structure Chain where
  ledger : NecessityState
  /-- The last block's hash (`ChainState::tip_hash`), zero before block `0`. -/
  tip : D32
  /-- Blocks applied so far: the next block's height. -/
  count : Nat
  tipTime : Nat
  /-- Times of the last blocks, newest first, at most eleven. -/
  recent : List Nat
  anchorTarget : Nat
  anchorTime : Nat
  /-- Trailing burn per block, in 16-bit fixed point. -/
  burnEma : Nat
  /-- `tip_digest_from` of the last block: what the fork choice compares. -/
  spineTip : Dg50

/-- What a ticket was mined for: an idle audit, or one pass over a paid job. -/
inductive Kind where
  | idle
  | useful (jobId : Nat) (payload : D32)

def Kind.isIdle : Kind → Bool
  | .idle => true
  | .useful _ _ => false

/-- The public statement of a block's Dark-PoUW ticket: the template it was mined at
(`prev`, `height`, `target`, `coinbase`, `txRoot`), the nonce, the time, the kind, the block hash,
and the chain, registry root and era its leaf checked the weight and the miner's bond against. -/
structure Ticket where
  chainId : D32
  prev : D32
  height : Nat
  target : Nat
  coinbase : D32
  txRoot : D32
  eta : Nat
  time : Nat
  kind : Kind
  hash : D32
  registry : D32
  era : Nat

structure Block where
  ticket : Ticket
  body : SpineBlock

/-- Why a block is refused. -/
inductive Why where
  | eraDesync | otherChain | otherRegistry | otherEra | badTime | otherParent | otherHeight
  | otherTarget | secondPass | unbound | otherWork | ledger
  deriving DecidableEq

/-- The result of a step: the state after, and the reason when the block was refused. -/
structure Outcome where
  chain : Chain
  why : Option Why

def refuse (c : Chain) (y : Why) : Outcome := ⟨c, some y⟩

/-! ## The rules -/

variable (P : Params) (H : Hashes)

/-- `BondedWorkerSet::era_for_height`. -/
def eraOf (h : Nat) : Nat := P.genesisEra + h / P.eraLength

/-- The target the next block must carry (`ChainState::required_target`, anchor at height `0`). -/
def required (c : Chain) : Nat :=
  if c.count = 0 then c.anchorTarget
  else asertScale c.anchorTarget
    ((c.tipTime : Int) - (c.anchorTime : Int) - ((P.spacing * (c.count - 1) : Nat) : Int))
    P.halflife P.minTarget P.maxTarget

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

def sortN : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (sortN xs)

/-- The median of the last times as `timestamp_valid_at` takes it: entry `len / 2` of the
ascending order. -/
def median (l : List Nat) : Nat := (sortN l).getD (l.length / 2) 0

/-- The parent-relative half of `timestamp_valid_at`. -/
def timeOk (c : Chain) (t : Nat) : Bool :=
  decide (c.tipTime ≤ t) && decide (t ≤ c.tipTime + 6 * P.spacing) &&
    (c.recent.isEmpty || decide (median c.recent < t))

/-- The clock half of `timestamp_valid_at`, which a node applies on arrival. -/
def fromPast (now t : Nat) : Bool := decide (t ≤ now + 6 * P.spacing)

/-- `target_work`: `max(2^96 / max(t, 1), 1)`. -/
def targetWork (t : Nat) : Nat := max (2 ^ 96 / max t 1) 1

/-- `idle_block_work`: `max(γ · W, 1)`. -/
def idleWork (req : Nat) : Nat := max (targetWork req * P.gammaNum / P.gammaDen) 1

/-- `BurnGovernor::burn_ref_fp`. -/
def burnRef (ema : Nat) : Nat := max ema (P.minBurnRef * 65536)

/-- `ChainState::work_per_burned_unit`. -/
def perBurn (req ema : Nat) : Nat :=
  idleWork P req * P.safetyBps * 65536 / (burnRef P ema * 10000)

/-- `checkpoint_block_work` at the governed rate: the idle base, plus for a useful ticket the
bonus its burned fee buys, capped at the rest of `W`. -/
def blockWork (req ema : Nat) (idle : Bool) (fee : Nat) : Nat :=
  if idle then idleWork P req
  else idleWork P req + min (fee * perBurn P req ema) (targetWork req - idleWork P req)

/-- `BurnGovernor::next_burn_ema_fp`. -/
def emaStep (ema fee : Nat) : Nat := (ema * (P.emaWindow - 1) + fee * 65536) / P.emaWindow

/-- The fee a block's turns burn (`fee_burned`): one era-pinned fee per turn. -/
def fee (c : Chain) (b : SpineBlock) : Nat := (b.turns.map (envelopeFee P.spine c.ledger)).sum

/-- `spine_block_content_commitment` of the block. -/
def contentOf (c : Chain) (b : Block) : D32 :=
  H.content (H.turnsRoot b.body.turns b.body.ephemeralLinks) b.body.postNftRoot (fee P c b.body)

/-- The transaction root the ticket's template must carry: the content, bound through the job's
sigma for a useful ticket. -/
def boundTx (c : Chain) (b : Block) : D32 :=
  match b.ticket.kind with
  | .idle => contentOf P H c b
  | .useful job pay =>
    H.bindContent (H.jobSigma c.tip c.count (required P c) job pay b.ticket.coinbase) (contentOf P H c b)

/-- A useful ticket is one pass. -/
def onePass (t : Ticket) : Bool :=
  match t.kind with
  | .idle => true
  | .useful _ _ => t.eta == 0

/-- The work the block adds. -/
def work (c : Chain) (b : Block) : Nat :=
  blockWork P (required P c) c.burnEma b.ticket.kind.isIdle (fee P c b.body)

/-- The checks, in order, each with its reason. -/
def checks (b : Block) (c : Chain) : List (Bool × Why) :=
  [ (decide (eraOf P c.count = c.ledger.eraRing.era.toNat), .eraDesync),
    (b.ticket.chainId == P.chainId, .otherChain),
    (b.ticket.registry == H.registry c.ledger.weightRegistryRoot, .otherRegistry),
    (decide (b.ticket.era = eraOf P c.count), .otherEra),
    (timeOk P c b.ticket.time, .badTime),
    (b.ticket.prev == c.tip, .otherParent),
    (decide (b.ticket.height = c.count), .otherHeight),
    (decide (b.ticket.target = required P c), .otherTarget),
    (onePass b.ticket, .secondPass),
    (b.ticket.txRoot == boundTx P H c b, .unbound),
    (decide (b.body.work = work P c b), .otherWork),
    ((spineStep P.spine c.ledger b.body).isSome, .ledger) ]

/-- The state after an accepted block. -/
def advance (b : Block) (c : Chain) : Chain :=
  match spineStep P.spine c.ledger b.body with
  | none => c
  | some l =>
    { ledger := l
      tip := b.ticket.hash
      count := c.count + 1
      tipTime := b.ticket.time
      recent := (b.ticket.time :: c.recent).take 11
      anchorTarget := c.anchorTarget
      anchorTime := if c.count = 0 then b.ticket.time else c.anchorTime
      burnEma := emaStep P c.burnEma (if b.ticket.kind.isIdle then 0 else fee P c b.body)
      spineTip := H.tip b.ticket.hash l }

/-- The chain's one operation, as an arm of the kit. -/
def arm : Kit.Arm Block Chain Outcome Why where
  checks := checks P H
  ok := fun b c => ⟨advance P H b c, none⟩

/-- **One block's decision.** -/
def blockStep (b : Block) (c : Chain) : Outcome := (arm P H).run refuse b c

/-! ## What an accepted block satisfies -/

theorem gate_of_all {Y α : Type} (f : Y → α) :
    ∀ (chs : List (Bool × Y)) (ok : α), (∀ ch ∈ chs, ch.1 = true) → Kit.gate f chs ok = ok
  | [], _, _ => rfl
  | ch :: rest, ok, h => by
    have h1 : ch.1 = true := h ch (List.mem_cons_self ..)
    simp only [Kit.gate, h1, ↓reduceIte]
    exact gate_of_all f rest ok fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- **`blockStep` accepts exactly when every check passes**, and then the state after is
`advance`. -/
theorem accepts_iff_checks (b : Block) (c c' : Chain) :
    blockStep P H b c = ⟨c', none⟩ ↔
      (∀ ch ∈ checks P H b c, ch.1 = true) ∧ c' = advance P H b c := by
  unfold blockStep
  rcases Kit.Arm.run_cases refuse (arm P H) b c with ⟨e, all⟩ | ⟨y, e⟩
  · rw [e]
    constructor
    · intro h
      exact ⟨all, (congrArg Outcome.chain h).symm⟩
    · rintro ⟨-, rfl⟩
      rfl
  · rw [e]
    constructor
    · intro h
      cases congrArg Outcome.why h
    · rintro ⟨all, -⟩
      have g : (arm P H).run refuse b c = ⟨advance P H b c, none⟩ :=
        gate_of_all _ _ _ all
      rw [e] at g
      cases congrArg Outcome.why g

/-- **The block relation, unfolded**: `blockStep` accepts `b` at `c` with state `c'` after
exactly when the ledger is in the era of this height, the ticket names this chain, registry and
era, its time is in the window, it extends the tip at the next height with the ASERT target, a
useful ticket took one pass, the template binds the block's content, the body carries the
governed work, the ledger step accepts, and `c'` is `advance`. -/
theorem accepts_iff (b : Block) (c c' : Chain) :
    blockStep P H b c = ⟨c', none⟩ ↔
      eraOf P c.count = c.ledger.eraRing.era.toNat ∧
      b.ticket.chainId = P.chainId ∧
      b.ticket.registry = H.registry c.ledger.weightRegistryRoot ∧
      b.ticket.era = eraOf P c.count ∧
      timeOk P c b.ticket.time = true ∧
      b.ticket.prev = c.tip ∧
      b.ticket.height = c.count ∧
      b.ticket.target = required P c ∧
      onePass b.ticket = true ∧
      b.ticket.txRoot = boundTx P H c b ∧
      b.body.work = work P c b ∧
      (spineStep P.spine c.ledger b.body).isSome = true ∧
      c' = advance P H b c := by
  rw [accepts_iff_checks]
  simp only [checks, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, decide_eq_true_eq, beq_iff_eq, and_assoc]

/-- **A valid block** for a leaf relation `TicketHolds` of tickets: its ticket's statement holds
(the flat proof the receipt joins as a leaf) and the chain's step accepts it with `c'` after. -/
def Valid (TicketHolds : Ticket → Prop) (c : Chain) (b : Block) (c' : Chain) : Prop :=
  TicketHolds b.ticket ∧ blockStep P H b c = ⟨c', none⟩

theorem valid_iff (TicketHolds : Ticket → Prop) (c : Chain) (b : Block) (c' : Chain) :
    Valid P H TicketHolds c b c' ↔ TicketHolds b.ticket ∧
      eraOf P c.count = c.ledger.eraRing.era.toNat ∧
      b.ticket.chainId = P.chainId ∧
      b.ticket.registry = H.registry c.ledger.weightRegistryRoot ∧
      b.ticket.era = eraOf P c.count ∧
      timeOk P c b.ticket.time = true ∧
      b.ticket.prev = c.tip ∧
      b.ticket.height = c.count ∧
      b.ticket.target = required P c ∧
      onePass b.ticket = true ∧
      b.ticket.txRoot = boundTx P H c b ∧
      b.body.work = work P c b ∧
      (spineStep P.spine c.ledger b.body).isSome = true ∧
      c' = advance P H b c := by
  unfold Valid
  rw [accepts_iff]

/-! ## Work and the fork choice -/

theorem idleWork_pos (req : Nat) : 1 ≤ idleWork P req := Nat.le_max_right _ _

theorem blockWork_pos (req ema : Nat) (idle : Bool) (f : Nat) : 1 ≤ blockWork P req ema idle f := by
  unfold blockWork
  have := idleWork_pos P req
  split <;> omega

/-- The ledger and the counters of an accepted block. -/
theorem accepted_advance {b : Block} {c c' : Chain} (h : blockStep P H b c = ⟨c', none⟩) :
    ∃ l, spineStep P.spine c.ledger b.body = some l ∧ c'.ledger = l ∧ c'.count = c.count + 1 ∧
      c'.tip = b.ticket.hash ∧ c'.spineTip = H.tip b.ticket.hash l ∧ b.body.work = work P c b := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hw, hs, rfl⟩ := (accepts_iff P H b c c').mp h
  cases e : spineStep P.spine c.ledger b.body with
  | none => rw [e] at hs; cases hs
  | some l => exact ⟨l, rfl, by simp [advance, e], by simp [advance, e], by simp [advance, e],
      by simp [advance, e], hw⟩

/-- **An accepted block adds its governed work to the cumulative work.** -/
theorem valid_cumWork {b : Block} {c c' : Chain} (h : blockStep P H b c = ⟨c', none⟩) :
    c'.ledger.cumWork.toNat = c.ledger.cumWork.toNat + work P c b := by
  obtain ⟨l, hs, hl, -, -, -, hw⟩ := accepted_advance P H h
  rw [hl, spineStep_cumWork hs, hw]

theorem valid_cumWork_lt {b : Block} {c c' : Chain} (h : blockStep P H b c = ⟨c', none⟩) :
    c.ledger.cumWork.toNat < c'.ledger.cumWork.toNat := by
  rw [valid_cumWork P H h]
  have := blockWork_pos P (required P c) c.burnEma b.ticket.kind.isIdle (fee P c b.body)
  unfold work
  omega

/-- Blocks applied in order, each accepted. -/
inductive Run : Chain → List Block → Chain → Prop
  | nil (c : Chain) : Run c [] c
  | cons {c c' c'' : Chain} {b : Block} {bs : List Block} :
      blockStep P H b c = ⟨c', none⟩ → Run c' bs c'' → Run c (b :: bs) c''

/-- **Over a run, the cumulative work grows by at least one per block.** -/
theorem run_cumWork {c c' : Chain} {bs : List Block} (h : Run P H c bs c') :
    c.ledger.cumWork.toNat + bs.length ≤ c'.ledger.cumWork.toNat ∧ c'.count = c.count + bs.length := by
  induction h with
  | nil => simp
  | @cons c c' c'' b bs hb _ ih =>
    have lt := valid_cumWork_lt P H hb
    obtain ⟨_, _, _, hc, _⟩ := accepted_advance P H hb
    simp only [List.length_cons]
    omega

/-- The fork choice (`prefers_fork`): more cumulative work, ties by the smaller spine tip. -/
def prefers (a b : Chain) : Prop :=
  b.ledger.cumWork.toNat < a.ledger.cumWork.toNat ∨
    (a.ledger.cumWork.toNat = b.ledger.cumWork.toNat ∧ a.spineTip.toNat < b.spineTip.toNat)

theorem prefers_irrefl (a : Chain) : ¬ prefers a a := by
  unfold prefers
  omega

theorem prefers_trans {a b c : Chain} (h₁ : prefers a b) (h₂ : prefers b c) : prefers a c := by
  unfold prefers at *
  omega

/-- **Any two chains with distinct tips are ordered**, so the preferred chain of a set is the
same whatever order its blocks arrived in. -/
theorem prefers_trichotomous (a b : Chain) (h : a.spineTip ≠ b.spineTip) :
    prefers a b ∨ prefers b a := by
  have : a.spineTip.toNat ≠ b.spineTip.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
  unfold prefers
  omega

#assert_std_axioms asertScale_mem accepts_iff valid_iff valid_cumWork valid_cumWork_lt run_cumWork prefers_trans prefers_trichotomous

end PanZk.Layerless.ChainBlock
