-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.D12Room

/-!
# The ordered local D12 ledger

`State` is the part of dreggfi_router's `ChainShieldedPool` on which value,
nullifiers and checkpoint room depend: the commitment tree's positions
(`leaf_commitments`), the nullifier set (`spent_nullifiers`), the per-asset
vault (`vault_balances`), the number of delivery frames (`published_memos`),
the channels with a PayWord record (`payword_refunds`) and the retained exit
tickets (`retained_exits`). Each position also carries its opening: asset,
amount and nullifier. Rust stores only the commitment; the opening is what a
verified spend proof attests about it.

`step` is one ordered append of `LocalMarket`: its admission, the pool
transition, then the checkpoint check that `export_ledger` makes before the
append is committed.

* `credit` is `deposit_note` (one note) and `settle_shielded_proceeds`.
* `spend` is `apply_spend_transition` with the frames the payment publishes
  and the optional release of a retained ticket: an ordinary private
  payment, a purchase or onward purchase (`commit_circulation` releases the
  ticket), and a withdrawal (`commit_verified_reserved_exit`, `debit > 0`).
* `collect` is `settle_payword` after its proof check, with `keep` the
  ticket that `commit_retained` installs in the same append.
* `auction` is `settle_funded_auction`: the notes of a cleared funded book,
  each of one of two distinct assets and possibly worth zero, crediting
  each asset what its notes are worth and consuming the book's locks
  (`locks`, the pool's `consumed_auction_locks`).

The admission of each append is `D12Room.admit` on `facts`, what the
host computes from its sets and the appended notes. The Rust links it as
`step64` (`D12Room.step64_eq`) and asks it before `deposit_note`,
`settle_shielded_proceeds`, a spend (with the ticket it releases), a PayWord
collection and a coreceipt debit change anything; the room is
`D12Room.room`, linked as `room64`. dreggference-sdk/build.rs builds the
Lake executable `d12-ledger-vectors`, which prints the transitions of
`step` on a scenario, and the test `d12_ledger_replays_lean_vectors`
replays them on `ChainShieldedPool`.

What a proof states about a spend is the premise `Exact` (and its weaker
part `Proved`). `D12LedgerCircuit.spend_exact` derives it for a spend from
`PanZk.Pool.Pool5Spend.pool5SpendCircuit_sound`, and
`D12LedgerCircuit.collect_exact` for a PayWord collection from
`PanZk.Pool.Pool5PayWord.pool5PayWordSettleCircuit_sound`, for a ledger whose
positions are the openings the wallets hold, unless a hash collision, a
repeated node digest on every authenticated path, or an all-zero commitment
occurred. A dummy input of the spend circuit burns the nullifier of a leaf
index with bit 63 set, which no position has. `D12LedgerCircuit.step_fresh`
derives `Fresh` the same way, and `D12LedgerCircuit.conserved_of_verified`
is `conserved` for every sequence of appends whose proofs satisfy the
circuits.
-/
namespace Dreggference.D12Ledger
open D12Room
set_option autoImplicit false

/-- One position of the commitment tree and its opening. -/
structure Note where
  cm : Nat
  asset : Nat
  amount : Nat
  nf : Nat
  deriving DecidableEq, Repr

structure State where
  leaves : List Note
  spent : List Nat
  vault : Nat → Nat
  memos : Nat
  refunds : List Nat
  tickets : List Nat
  /-- The consumed auction locks (`consumed_auction_locks`). -/
  locks : List Nat

def init : State := ⟨[], [], fun _ => 0, 0, [], [], []⟩

/-- A depth-12 tree, `1 << (2 * 12)` positions. -/
def capacity : Nat := 16777216

inductive Op where
  | credit (asset : Nat) (outs : List Note)
  | spend (scope root : Bool) (burn : List Nat) (asset debit : Nat) (outs : List Note)
      (frames : Nat) (release : Option Nat)
  | collect (scope root : Bool) (channel : Nat) (outs : List Note) (keep : Bool)
  | auction (goods quote : Nat) (locks : List Nat) (outs : List Note)
  deriving Repr

def Op.burn : Op → List Nat
  | .credit .. => []
  | .spend _ _ burn .. => burn
  | .collect _ _ channel .. => [channel]
  | .auction .. => []

def total (notes : List Note) : Nat := (notes.map Note.amount).sum

def credited (v : Nat → Nat) (asset k : Nat) : Nat → Nat :=
  fun b => if b = asset then v b + k else v b

def debited (v : Nat → Nat) (asset k : Nat) : Nat → Nat :=
  fun b => if b = asset then v b - k else v b

/-- What `export_ledger` requires before the append is committed (12). -/
def settle (t : State) : Except Nat State :=
  if room t.leaves.length t.spent.length t.memos t.tickets.length ∧
      ∀ c ∈ t.tickets, c ∈ t.refunds then .ok t
  else .error 12

def admitSpend (s : State) (scope root : Bool) (burn : List Nat) (asset debit : Nat)
    (outs : List Note) : Nat :=
  debitCode scope root (decide (0 ∉ burn)) (decide burn.Nodup)
    (decide (∀ n ∈ burn, n ∉ s.spent)) (decide (∀ o ∈ outs, o.cm ≠ 0))
    s.leaves.length capacity outs.length (s.vault asset) debit


/-- The tickets after an append that may release one, or none when the
released ticket is not held. -/
def held (tickets : List Nat) : Option Nat → Option (List Nat)
  | none => some tickets
  | some c => if c ∈ tickets then some (tickets.erase c) else none

/-- What the host computes about one append before admitting it: the
facts that need its sets and lists, and the counts and amounts that
`D12Room.admit` decides on. -/
def facts (s : State) : Op → Facts
  | .credit asset outs =>
    { kind := 0, scope := true, root := true, nonzero := true, distinct := true,
      unspent := true, cms := decide (∀ o ∈ outs, o.cm ≠ 0),
      same := decide (∀ o ∈ outs, o.asset = asset), positive := decide (∀ o ∈ outs, 0 < o.amount),
      held := true, leaves := s.leaves.length, cap := capacity, n := outs.length,
      bal := s.vault asset, amount := total outs }
  | .spend scope root burn asset debit outs _ release =>
    { kind := 1, scope, root, nonzero := decide (0 ∉ burn), distinct := decide burn.Nodup,
      unspent := decide (∀ n ∈ burn, n ∉ s.spent), cms := decide (∀ o ∈ outs, o.cm ≠ 0),
      same := true, positive := true, held := (held s.tickets release).isSome,
      leaves := s.leaves.length, cap := capacity, n := outs.length,
      bal := s.vault asset, amount := debit }
  | .collect scope root channel outs _ =>
    { kind := 2, scope, root, nonzero := decide (0 ∉ [channel]),
      distinct := decide [channel].Nodup, unspent := decide (∀ n ∈ [channel], n ∉ s.spent),
      cms := decide (∀ o ∈ outs, o.cm ≠ 0), same := true, positive := true, held := true,
      leaves := s.leaves.length, cap := capacity, n := outs.length, bal := s.vault 0, amount := 0 }
  | .auction .. =>
    { kind := 3, scope := true, root := true, nonzero := true, distinct := true, unspent := true,
      cms := true, same := true, positive := true, held := true, leaves := s.leaves.length,
      cap := capacity, n := 0, bal := 0, amount := 0 }

/-- What notes of `asset` among `l` are worth. -/
def sumAsset (asset : Nat) (l : List Note) : Nat :=
  (l.map fun o => if o.asset = asset then o.amount else 0).sum

/-- The vaults after an auction credits each of its two assets what its
notes of that asset are worth. -/
def auctionVault (v : Nat → Nat) (goods quote : Nat) (outs : List Note) : Nat → Nat :=
  credited (credited v goods (sumAsset goods outs)) quote (sumAsset quote outs)

/-- The admission decision of an append: `D12Room.auctionCode` for an
auction (linked as `auction64`, `D12Room.auction64_eq`), `D12Room.admit` on
`facts` otherwise (linked as `step64`, `D12Room.step64_eq`). -/
def verdict (s : State) : Op → Nat
  | .auction goods quote locks outs =>
    auctionCode (decide (goods ≠ quote)) (decide (0 ∉ locks)) (decide locks.Nodup)
      (decide (∀ l ∈ locks, l ∉ s.locks)) (decide (∀ o ∈ outs, o.cm ≠ 0))
      (decide (∀ o ∈ outs, o.asset = goods ∨ o.asset = quote)) s.leaves.length capacity
      outs.length (s.vault goods) (sumAsset goods outs) (s.vault quote) (sumAsset quote outs)
  | op => admit (facts s op)

/-- The ledger after an admitted append, before the checkpoint check. -/
def post (s : State) : Op → State
  | .credit asset outs => { s with leaves := s.leaves ++ outs, vault := credited s.vault asset (total outs) }
  | .spend _ _ burn asset debit outs frames release =>
    { leaves := s.leaves ++ outs, spent := burn ++ s.spent, vault := debited s.vault asset debit,
      memos := s.memos + frames, refunds := s.refunds,
      tickets := (held s.tickets release).getD s.tickets, locks := s.locks }
  | .collect _ _ channel outs keep =>
    { leaves := s.leaves ++ outs, spent := channel :: s.spent, vault := s.vault,
      memos := s.memos + outs.length, refunds := channel :: s.refunds,
      tickets := if keep then channel :: s.tickets else s.tickets, locks := s.locks }
  | .auction goods quote locks outs =>
    { s with leaves := s.leaves ++ outs, vault := auctionVault s.vault goods quote outs,
             memos := s.memos + outs.length, locks := locks ++ s.locks }

/-- One ordered append: its `verdict` on what the host computes, which the
Rust runs as the linked `step64` or `auction64`, then the checkpoint check.
An error leaves the ledger as it was. -/
def step (s : State) (op : Op) : Except Nat State :=
  let c := verdict s op
  if c ≠ 0 then .error c else settle (post s op)

/-- A refused append changes nothing, as a failed commit leaves the head. -/
def run (s : State) : List Op → State
  | [] => s
  | op :: ops => match step s op with
    | .ok t => run t ops
    | .error _ => run s ops

/-- The appends of `ops` the ledger admits, in order. -/
def admitted (s : State) : List Op → List Op
  | [] => []
  | op :: ops => match step s op with
    | .ok t => op :: admitted t ops
    | .error _ => admitted s ops

/-! ## What an admitted append did -/

theorem settle_ok {t u : State} (h : settle t = .ok u) :
    u = t ∧ room t.leaves.length t.spent.length t.memos t.tickets.length ∧
      ∀ c ∈ t.tickets, c ∈ t.refunds := by
  unfold settle at h
  split at h
  · rename_i ok
    cases h
    exact ⟨rfl, ok⟩
  · cases h

theorem admitSpend_ok {s : State} {scope root : Bool} {burn : List Nat}
    {asset debit : Nat} {outs : List Note} (h : admitSpend s scope root burn asset debit outs = 0) :
    scope ∧ root ∧ 0 ∉ burn ∧ burn.Nodup ∧ (∀ n ∈ burn, n ∉ s.spent) ∧
      debit ≤ s.vault asset ∧ s.leaves.length + outs.length ≤ capacity ∧
      ∀ o ∈ outs, o.cm ≠ 0 := by
  have := debitCode_eq_zero.mp h
  simp only [decide_eq_true_eq] at this
  exact this

theorem step_admit {s t : State} {op : Op} (h : step s op = .ok t) :
    verdict s op = 0 ∧ settle (post s op) = .ok t := by
  unfold step at h
  by_cases c : verdict s op = 0
  · simp only [c, ne_eq, not_true_eq_false, ↓reduceIte] at h
    exact ⟨c, h⟩
  · simp [c] at h

/-- A spend's admission: its ticket, then the debit decision. -/
theorem admit_spend (s : State) (scope root : Bool) (burn : List Nat) (asset debit : Nat)
    (outs : List Note) (frames : Nat) (release : Option Nat) :
    verdict s (.spend scope root burn asset debit outs frames release) =
      if (held s.tickets release).isSome then admitSpend s scope root burn asset debit outs
      else 13 := by
  cases h : (held s.tickets release).isSome <;> simp [verdict, admit, facts, admitSpend, h]

theorem credit_ok {s t : State} {asset : Nat} {outs : List Note}
    (h : step s (.credit asset outs) = .ok t) :
    (∀ o ∈ outs, o.asset = asset ∧ 0 < o.amount) ∧
      creditCode s.leaves.length capacity outs.length (s.vault asset) (total outs) = 0 ∧
      t = { s with leaves := s.leaves ++ outs, vault := credited s.vault asset (total outs) } ∧
      room t.leaves.length t.spent.length t.memos t.tickets.length ∧
      ∀ c ∈ t.tickets, c ∈ t.refunds := by
  obtain ⟨a, st⟩ := step_admit h
  obtain ⟨rfl, r, tk⟩ := settle_ok st
  simp only [verdict, admit, facts, ↓reduceIte] at a
  by_cases same : ∀ o ∈ outs, o.asset = asset
  · by_cases pos : ∀ o ∈ outs, 0 < o.amount
    · simp only [decide_eq_true same, decide_eq_true pos, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] at a
      by_cases cm : ∀ o ∈ outs, o.cm ≠ 0
      · simp only [decide_eq_true cm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at a
        exact ⟨fun o m => ⟨same o m, pos o m⟩, a, rfl, r, tk⟩
      · simp only [decide_eq_false cm, Bool.not_false, ↓reduceIte] at a
        cases a
    · simp only [decide_eq_true same, decide_eq_false pos, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte] at a
      cases a
  · simp only [decide_eq_false same, Bool.not_false, ↓reduceIte] at a
    cases a

theorem spend_ok {s t : State} {scope root : Bool} {burn : List Nat} {asset debit frames : Nat}
    {outs : List Note} {release : Option Nat}
    (h : step s (.spend scope root burn asset debit outs frames release) = .ok t) :
    ∃ tickets, held s.tickets release = some tickets ∧
      admitSpend s scope root burn asset debit outs = 0 ∧
      t = { leaves := s.leaves ++ outs, spent := burn ++ s.spent,
            vault := debited s.vault asset debit, memos := s.memos + frames,
            refunds := s.refunds, tickets := tickets, locks := s.locks } ∧
      room t.leaves.length t.spent.length t.memos t.tickets.length ∧
      ∀ c ∈ t.tickets, c ∈ t.refunds := by
  obtain ⟨a, st⟩ := step_admit h
  obtain ⟨rfl, r, tk⟩ := settle_ok st
  cases e : held s.tickets release with
  | none => simp [verdict, admit, facts, e] at a
  | some tickets =>
    simp only [verdict, admit, facts, e, Option.isSome_some, Bool.not_true, Bool.false_eq_true,
      and_false, ↓reduceIte, true_or] at a
    simp only [post, e, Option.getD_some] at r tk ⊢
    exact ⟨tickets, rfl, a, rfl, r, tk⟩

theorem collect_ok {s t : State} {scope root : Bool} {channel : Nat} {outs : List Note}
    {keep : Bool} (h : step s (.collect scope root channel outs keep) = .ok t) :
    0 < outs.length ∧ outs.length ≤ 2 ∧
      admitSpend s scope root [channel] 0 0 outs = 0 ∧
      t = { leaves := s.leaves ++ outs, spent := channel :: s.spent, vault := s.vault,
            memos := s.memos + outs.length, refunds := channel :: s.refunds,
            tickets := if keep then channel :: s.tickets else s.tickets, locks := s.locks } ∧
      room t.leaves.length t.spent.length t.memos t.tickets.length ∧
      ∀ c ∈ t.tickets, c ∈ t.refunds := by
  obtain ⟨a, st⟩ := step_admit h
  obtain ⟨rfl, r, tk⟩ := settle_ok st
  simp only [verdict, admit, facts] at a
  by_cases n : outs.length = 0 ∨ 2 < outs.length
  · simp only [n, and_self, ↓reduceIte, or_true] at a
    cases a
  · simp only [n, and_false, ↓reduceIte, or_true] at a
    exact ⟨by omega, by omega, a, rfl, r, tk⟩

theorem auction_ok {s t : State} {goods quote : Nat} {locks : List Nat} {outs : List Note}
    (h : step s (.auction goods quote locks outs) = .ok t) :
    goods ≠ quote ∧ (∀ o ∈ outs, o.asset = goods ∨ o.asset = quote) ∧ 0 ∉ locks ∧
      locks.Nodup ∧ (∀ l ∈ locks, l ∉ s.locks) ∧
      t = { s with leaves := s.leaves ++ outs, vault := auctionVault s.vault goods quote outs,
                   memos := s.memos + outs.length, locks := locks ++ s.locks } ∧
      room t.leaves.length t.spent.length t.memos t.tickets.length ∧
      ∀ c ∈ t.tickets, c ∈ t.refunds := by
  obtain ⟨a, st⟩ := step_admit h
  obtain ⟨rfl, r, tk⟩ := settle_ok st
  have := auctionCode_eq_zero.mp a
  simp only [decide_eq_true_eq] at this
  obtain ⟨gq, z, nd, un, same, -⟩ := this
  exact ⟨gq, same, z, nd, un, rfl, r, tk⟩

/-! ## Nullifiers -/

/-- The nullifier set grows by exactly the burned nullifiers, which are
nonzero, distinct and new, and the checkpoint keeps its room. -/
theorem step_ok {s t : State} {op : Op} (h : step s op = .ok t) :
    t.spent = op.burn ++ s.spent ∧ op.burn.Nodup ∧ 0 ∉ op.burn ∧
      (∀ n ∈ op.burn, n ∉ s.spent) ∧
      room t.leaves.length t.spent.length t.memos t.tickets.length ∧
      (∀ c ∈ t.tickets, c ∈ t.refunds) := by
  cases op with
  | credit asset outs =>
    obtain ⟨_, _, rfl, r, tk⟩ := credit_ok h
    exact ⟨by simp [Op.burn], List.nodup_nil, by simp [Op.burn], by simp [Op.burn], r, tk⟩
  | spend scope root burn asset debit outs frames release =>
    obtain ⟨_, _, d, rfl, r, tk⟩ := spend_ok h
    obtain ⟨_, _, z, nd, un, _⟩ := admitSpend_ok d
    exact ⟨rfl, nd, z, un, r, tk⟩
  | collect scope root channel outs keep =>
    obtain ⟨_, _, d, rfl, r, tk⟩ := collect_ok h
    obtain ⟨_, _, z, nd, un, _⟩ := admitSpend_ok d
    exact ⟨rfl, nd, z, un, r, tk⟩
  | auction goods quote locks outs =>
    obtain ⟨_, _, _, _, _, rfl, r, tk⟩ := auction_ok h
    exact ⟨by simp [Op.burn], List.nodup_nil, by simp [Op.burn], by simp [Op.burn], r, tk⟩

/-- Along any sequence of appends, the burned nullifiers of the admitted
appends and the starting set are all distinct. -/
theorem burns_distinct (s : State) (ops : List Op) (nodup : s.spent.Nodup) :
    ((admitted s ops).flatMap Op.burn ++ s.spent).Nodup := by
  induction ops generalizing s with
  | nil => simpa [admitted] using nodup
  | cons op ops ih =>
    simp only [admitted]
    split
    · rename_i t h
      obtain ⟨sp, nd, _, fresh, _⟩ := step_ok h
      have tnd : t.spent.Nodup := by
        rw [sp, List.nodup_append]
        exact ⟨nd, nodup, fun a x b y e => fresh a x (e ▸ y)⟩
      have later := ih t tnd
      rw [sp] at later
      have perm : (((admitted t ops).flatMap Op.burn ++ op.burn) ++ s.spent).Perm
          ((op.burn ++ (admitted t ops).flatMap Op.burn) ++ s.spent) :=
        List.perm_append_comm.append_right s.spent
      simp only [List.flatMap_cons, List.append_assoc] at perm ⊢
      exact (perm.nodup_iff).mp (by simpa [List.append_assoc] using later)
    · exact ih s nodup

/-- From the empty ledger, every nullifier is burned by at most one
admitted append, whatever the appends and their order. -/
theorem burned_once (ops : List Op) : ((admitted init ops).flatMap Op.burn).Nodup := by
  have h := burns_distinct init ops (by simp [init])
  simpa [init] using h

/-- In particular a PayWord channel is collected at most once. -/
theorem collected_once (ops : List Op) (channel : Nat) :
    ((admitted init ops).filter fun op =>
      match op with | .collect _ _ c .. => c = channel | _ => false).length ≤ 1 := by
  have nd := burned_once ops
  generalize admitted init ops = xs at nd
  induction xs with
  | nil => simp
  | cons op xs ih =>
    simp only [List.flatMap_cons, List.nodup_append] at nd
    have rest := ih nd.2.1
    cases op with
    | collect scope root c outs keep =>
      by_cases e : c = channel
      · subst e
        simp only [List.filter_cons, decide_true, ↓reduceIte, List.length_cons]
        have none : (xs.filter fun op =>
            match op with | .collect _ _ c' .. => c' = c | _ => false) = [] := by
          rw [List.filter_eq_nil_iff]
          intro op m
          cases op with
          | collect _ _ c' _ _ =>
            simp only [decide_eq_true_eq]
            intro same
            subst same
            exact nd.2.2 c' (by simp [Op.burn]) c' (List.mem_flatMap.mpr ⟨_, m, by simp [Op.burn]⟩) rfl
          | _ => simp
        rw [none]
        simp
      · simp only [List.filter_cons, e, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact rest
    | _ =>
      simp only [List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      exact rest

/-! ## Value -/

/-- What a position is worth to holders of `asset` while its nullifier
is unspent. -/
def worth (spent : List Nat) (asset : Nat) (n : Note) : Nat :=
  if n.asset = asset ∧ n.nf ∉ spent then n.amount else 0

/-- The amount of `asset` that unspent notes can claim. -/
def live (s : State) (asset : Nat) : Nat := (s.leaves.map (worth s.spent asset)).sum

/-- What the proof verified with an append states. For a spend: the
real inputs are distinct positions of the tree (`ins`, in tree order),
each burning its own nullifier, inputs and outputs share one asset `tx`,
and the inputs' sum is the outputs' sum plus the public debit, which is
of `tx` when nonzero. For a collection: the channel is a position of the
tree whose nullifier is burned, and the outputs share its asset and sum
to its deposit. Credits carry no proof: the host receives the funds.
`D12LedgerCircuit.spend_exact` and `collect_exact` derive these facts (and
`Exact`) from the spend and PayWord circuits' soundness for the proof the
host verified. -/
def Proved (s : State) : Op → Prop
  | .credit .. => True
  | .spend _ _ burn asset debit outs _ _ =>
    ∃ (ins : List Note) (tx : Nat), ins.Sublist s.leaves ∧
      (∀ n ∈ ins, n.nf ∈ burn ∧ n.asset = tx) ∧ (∀ o ∈ outs, o.asset = tx) ∧
      total ins = total outs + debit ∧ (debit ≠ 0 → asset = tx)
  | .collect _ _ channel outs _ =>
    ∃ c ∈ s.leaves, c.nf = channel ∧ (∀ o ∈ outs, o.asset = c.asset) ∧ total outs = c.amount
  | .auction .. => True

/-- No asset's vault is below what its unspent notes can claim. -/
def Backed (s : State) : Prop := ∀ asset, live s asset ≤ s.vault asset

theorem total_cons (x : Note) (xs : List Note) : total (x :: xs) = x.amount + total xs := by
  simp [total]

/-- Removing the inputs from the claims removes at least their worth. -/
private theorem sublist_sum {ins l : List Note} (sub : ins.Sublist l) {f g : Note → Nat}
    (le : ∀ x ∈ l, g x ≤ f x) (gone : ∀ x ∈ ins, g x = 0) :
    (l.map g).sum + (ins.map f).sum ≤ (l.map f).sum := by
  induction sub with
  | slnil => simp
  | cons x _ ih =>
    simp only [List.map_cons, List.sum_cons]
    have := le x (by simp)
    have := ih (fun y m => le y (by simp [m])) gone
    omega
  | cons_cons x _ ih =>
    simp only [List.map_cons, List.sum_cons]
    have := le x (by simp)
    have z := gone x (by simp)
    have := ih (fun y m => le y (by simp [m])) (fun y m => gone y (by simp [m]))
    omega

private theorem worth_le (spent extra : List Nat) (asset : Nat) (n : Note) :
    worth (extra ++ spent) asset n ≤ worth spent asset n := by
  unfold worth
  by_cases a : n.asset = asset <;> by_cases b : n.nf ∈ spent <;> by_cases c : n.nf ∈ extra <;>
    simp [a, b, c]

private theorem worth_one {spent : List Nat} {asset tx : Nat} {x : Note} (hx : x.asset = tx) :
    worth spent asset x ≤ if asset = tx then x.amount else 0 := by
  unfold worth
  by_cases e : asset = tx
  · subst e; simp only [↓reduceIte]; split <;> omega
  · have : x.asset ≠ asset := fun h => e (h ▸ hx)
    simp [this, e]

private theorem worth_of_asset {spent : List Nat} {asset tx : Nat} {l : List Note}
    (same : ∀ o ∈ l, o.asset = tx) :
    (l.map (worth spent asset)).sum ≤ if asset = tx then total l else 0 := by
  induction l with
  | nil => simp [total]
  | cons x xs ih =>
    have one := worth_one (spent := spent) (asset := asset) (same x (by simp))
    have rest := ih (fun y m => same y (by simp [m]))
    simp only [List.map_cons, List.sum_cons, total_cons]
    by_cases e : asset = tx <;> simp only [e, ↓reduceIte] at one rest ⊢ <;> omega

private theorem worth_input {spent : List Nat} {asset tx : Nat} {x : Note}
    (hx : x.asset = tx) (live : x.nf ∉ spent) :
    worth spent asset x = if asset = tx then x.amount else 0 := by
  unfold worth
  by_cases e : asset = tx
  · subst e; simp [hx, live]
  · have : x.asset ≠ asset := fun h => e (h ▸ hx)
    simp [this, e]

private theorem worth_inputs {spent burn : List Nat} {asset tx : Nat} {ins : List Note}
    (each : ∀ n ∈ ins, n.nf ∈ burn ∧ n.asset = tx) (fresh : ∀ n ∈ burn, n ∉ spent) :
    (ins.map (worth spent asset)).sum = if asset = tx then total ins else 0 := by
  induction ins with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨b, a⟩ := each x (by simp)
    have one := worth_input (spent := spent) (asset := asset) a (fresh _ b)
    have rest := ih (fun y m => each y (by simp [m]))
    simp only [List.map_cons, List.sum_cons, total_cons, one, rest]
    by_cases e : asset = tx <;> simp [e]

private theorem worth_burned {spent burn : List Nat} {asset : Nat} {n : Note}
    (b : n.nf ∈ burn) : worth (burn ++ spent) asset n = 0 := by
  unfold worth
  simp [b]

private theorem worth_le_sumAsset (spent : List Nat) (asset : Nat) (l : List Note) :
    (l.map (worth spent asset)).sum ≤ sumAsset asset l := by
  induction l with
  | nil => simp [sumAsset]
  | cons x xs ih =>
    simp only [sumAsset, List.map_cons, List.sum_cons] at ih ⊢
    have : worth spent asset x ≤ if x.asset = asset then x.amount else 0 := by
      unfold worth; split <;> split <;> simp_all
    omega

private theorem worth_eq_sumAsset {spent : List Nat} (asset : Nat) {l : List Note}
    (fresh : ∀ o ∈ l, o.nf ∉ spent) : (l.map (worth spent asset)).sum = sumAsset asset l := by
  induction l with
  | nil => simp [sumAsset]
  | cons x xs ih =>
    have := ih (fun o m => fresh o (by simp [m]))
    simp only [sumAsset, List.map_cons, List.sum_cons] at this ⊢
    have one : worth spent asset x = if x.asset = asset then x.amount else 0 := by
      unfold worth; have := fresh x (by simp); split <;> simp_all
    omega

private theorem sumAsset_none {asset : Nat} {l : List Note} (none : ∀ o ∈ l, o.asset ≠ asset) :
    sumAsset asset l = 0 := by
  induction l with
  | nil => simp [sumAsset]
  | cons x xs ih =>
    have := ih (fun o m => none o (by simp [m]))
    simp only [sumAsset, List.map_cons, List.sum_cons] at this ⊢
    simp [none x (by simp), this]

/-- An auction whose notes are all of its two distinct assets credits each
asset exactly what its notes are worth. -/
theorem auctionVault_apply {v : Nat → Nat} {goods quote : Nat} {outs : List Note}
    (gq : goods ≠ quote) (two : ∀ o ∈ outs, o.asset = goods ∨ o.asset = quote) (a : Nat) :
    auctionVault v goods quote outs a = v a + sumAsset a outs := by
  unfold auctionVault credited
  by_cases g : a = goods
  · subst g
    simp [gq]
  · by_cases q : a = quote
    · subst q
      simp [g]
    · have zero : sumAsset a outs = 0 := sumAsset_none fun o m e => by
        rcases two o m with h | h
        · exact g (e ▸ h)
        · exact q (e ▸ h)
      simp [g, q, zero]

private theorem spend_backed {s : State} {burn : List Nat} {asset debit frames : Nat}
    {outs : List Note} {tickets refunds : List Nat}
    (backed : Backed s) (fresh : ∀ n ∈ burn, n ∉ s.spent) (covered : debit ≤ s.vault asset)
    (proved : ∃ (ins : List Note) (tx : Nat), ins.Sublist s.leaves ∧
      (∀ n ∈ ins, n.nf ∈ burn ∧ n.asset = tx) ∧ (∀ o ∈ outs, o.asset = tx) ∧
      total ins = total outs + debit ∧ (debit ≠ 0 → asset = tx)) :
    Backed ⟨s.leaves ++ outs, burn ++ s.spent, debited s.vault asset debit,
      s.memos + frames, refunds, tickets, s.locks⟩ := by
  obtain ⟨ins, tx, sub, each, outsAsset, balance, which⟩ := proved
  intro a
  have before := backed a
  have kept := sublist_sum sub (f := worth s.spent a) (g := worth (burn ++ s.spent) a)
    (fun x _ => worth_le s.spent burn a x) (fun x m => worth_burned (each x m).1)
  have spentIns := worth_inputs (spent := s.spent) (asset := a) each fresh
  have added := worth_of_asset (spent := burn ++ s.spent) (asset := a) outsAsset
  unfold live at before ⊢
  simp only [List.map_append, List.sum_append, debited]
  rw [spentIns] at kept
  by_cases e : a = tx
  · subst e
    simp only [↓reduceIte] at kept added
    by_cases d : debit = 0
    · split <;> omega
    · have := which d
      subst this
      simp only [↓reduceIte]
      omega
  · simp only [e, ↓reduceIte] at kept added
    by_cases d : debit = 0
    · split <;> omega
    · have same := which d
      have : a ≠ asset := same ▸ e
      simp only [this, ↓reduceIte]
      omega

/-- Every admitted append whose verified proof states what `Proved` says
keeps every asset's vault at or above what unspent notes can claim. -/
theorem step_backed {s t : State} {op : Op} (backed : Backed s) (proved : Proved s op)
    (h : step s op = .ok t) : Backed t := by
  cases op with
  | credit asset outs =>
    obtain ⟨notes, _, rfl, _⟩ := credit_ok h
    intro a
    have before := backed a
    have added := worth_of_asset (spent := s.spent) (asset := a) (tx := asset) (l := outs)
      (fun o m => (notes o m).1)
    unfold live at before ⊢
    simp only [List.map_append, List.sum_append, credited]
    by_cases e : a = asset
    · subst e
      simp only [↓reduceIte] at added ⊢
      omega
    · simp only [e, ↓reduceIte] at added ⊢
      omega
  | spend scope root burn asset debit outs frames release =>
    obtain ⟨_, _, d, rfl, _⟩ := spend_ok h
    obtain ⟨_, _, _, _, fresh, covered, _⟩ := admitSpend_ok d
    exact spend_backed backed fresh covered proved
  | collect scope root channel outs keep =>
    obtain ⟨_, _, d, rfl, _⟩ := collect_ok h
    obtain ⟨_, _, _, _, fresh, _⟩ := admitSpend_ok d
    obtain ⟨c, mem, nf, same, sum⟩ := proved
    have spend := spend_backed (s := s) (burn := [channel]) (asset := 0) (debit := 0)
      (frames := outs.length) (outs := outs) (refunds := channel :: s.refunds)
      (tickets := if keep then channel :: s.tickets else s.tickets) backed fresh (by omega)
      ⟨[c], c.asset, List.singleton_sublist.mpr mem, by simp [nf], same,
        by show total [c] = total outs + 0; rw [sum]; simp [total], by simp⟩
    have v : debited s.vault 0 0 = s.vault := by funext b; simp [debited]
    simp only [List.singleton_append, v] at spend
    exact spend
  | auction goods quote locks outs =>
    obtain ⟨gq, two, _, _, _, rfl, _⟩ := auction_ok h
    intro a
    have before := backed a
    have le := worth_le_sumAsset s.spent a outs
    unfold live at before ⊢
    simp only [List.map_append, List.sum_append, auctionVault_apply gq two]
    omega

/-- A sequence of appends, each admitted one with what its verified proof
states. -/
def AllProved (s : State) : List Op → Prop
  | [] => True
  | op :: ops => match step s op with
    | .ok t => Proved s op ∧ AllProved t ops
    | .error _ => AllProved s ops

theorem run_backed (s : State) (ops : List Op) (backed : Backed s) (proofs : AllProved s ops) :
    Backed (run s ops) := by
  induction ops generalizing s with
  | nil => exact backed
  | cons op ops ih =>
    simp only [AllProved] at proofs
    simp only [run]
    split
    · rename_i t h
      rw [h] at proofs
      exact ih t (step_backed backed proofs.1 h) proofs.2
    · rename_i e h
      rw [h] at proofs
      exact ih s backed proofs

/-- From the empty ledger, for any sequence of appends with their proofs,
no asset's vault falls below what unspent notes can claim. -/
theorem solvent (ops : List Op) (proofs : AllProved init ops) (asset : Nat) :
    live (run init ops) asset ≤ (run init ops).vault asset :=
  run_backed init ops (fun a => by simp [live, init]) proofs asset

/-! ## Exact value

`Proved` does not say that the nullifiers a spend burns belong only to its
inputs: were one a live note's that is not an input, the append would burn
it without counting its value, the vault would keep that value and no note
would claim it, and only `solvent` would hold. When every live note whose
nullifier an append burns is one of its inputs (`Exact`), and the new
positions bring nullifiers of their own (`Fresh`), the vault holds exactly
what the unspent notes claim. The spend circuit states `Exact`: a dummy
input has amount zero and burns the nullifier of a leaf index with bit 63
set, which no position has (`D12LedgerCircuit.spend_exact`). -/

def Op.outs : Op → List Note
  | .credit _ outs => outs
  | .spend _ _ _ _ _ outs _ _ => outs
  | .collect _ _ _ outs _ => outs
  | .auction _ _ _ outs => outs

/-- The new positions' nullifiers are distinct from every position's, and
neither spent nor burned by the append. The nullifier of a position is
`note5Nullifier` of its key, commitment, index and the pool's scope, so two
positions share one only through a collision of that hash
(`D12LedgerCircuit.step_fresh` derives it). -/
def Fresh (s : State) (op : Op) : Prop :=
  ((s.leaves ++ op.outs).map Note.nf).Nodup ∧ ∀ o ∈ op.outs, o.nf ∉ op.burn ++ s.spent

/-- `Proved`, and every position whose nullifier a spend burns is one of its
inputs. -/
def Exact (s : State) : Op → Prop
  | .credit .. => True
  | .spend _ _ burn asset debit outs _ _ =>
    ∃ (ins : List Note) (tx : Nat), ins.Sublist s.leaves ∧
      (∀ n ∈ ins, n.nf ∈ burn ∧ n.asset = tx) ∧ (∀ o ∈ outs, o.asset = tx) ∧
      total ins = total outs + debit ∧ (debit ≠ 0 → asset = tx) ∧
      ∀ n ∈ s.leaves, n.nf ∈ burn → n ∈ ins
  | .collect _ _ channel outs _ =>
    ∃ c ∈ s.leaves, c.nf = channel ∧ (∀ o ∈ outs, o.asset = c.asset) ∧ total outs = c.amount
  | .auction .. => True

theorem Exact.proved {s : State} {op : Op} (h : Exact s op) : Proved s op := by
  cases op with
  | credit => trivial
  | spend =>
    obtain ⟨ins, tx, sub, each, outs, bal, which, _⟩ := h
    exact ⟨ins, tx, sub, each, outs, bal, which⟩
  | collect => exact h
  | auction => trivial

/-- Each position's nullifier is its own. -/
def Distinct (s : State) : Prop := (s.leaves.map Note.nf).Nodup

/-- The vault of every asset is exactly what its unspent notes claim. -/
def Balanced (s : State) : Prop := ∀ asset, live s asset = s.vault asset

private theorem nf_inj {l : List Note} (nd : (l.map Note.nf).Nodup) {a b : Note} (ha : a ∈ l)
    (hb : b ∈ l) (e : a.nf = b.nf) : a = b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at nd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd e.symm (nd.1 b hb')
    · exact absurd e (nd.1 a ha')
    · exact ih nd.2 ha' hb'

/-- Burning exactly the inputs' nullifiers removes exactly their worth. -/
private theorem sum_exact {ins l : List Note} (sub : ins.Sublist l) {burn spent : List Nat}
    {asset : Nat} (nd : (l.map Note.nf).Nodup) (inBurn : ∀ n ∈ ins, n.nf ∈ burn)
    (only : ∀ n ∈ l, n.nf ∈ burn → n ∈ ins) :
    (l.map (worth (burn ++ spent) asset)).sum + (ins.map (worth spent asset)).sum =
      (l.map (worth spent asset)).sum := by
  induction sub with
  | slnil => simp
  | @cons xs ins' x sub ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at nd
    have out : x.nf ∉ burn := fun b => by
      have := only x (by simp) b
      exact nd.1 x (sub.subset this) rfl
    have same : worth (burn ++ spent) asset x = worth spent asset x := by
      unfold worth; simp [out]
    have := ih nd.2 inBurn (fun n m b => only n (by simp [m]) b)
    simp only [List.map_cons, List.sum_cons, same]
    omega
  | @cons_cons xs ins' x sub ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at nd
    have gone := worth_burned (spent := spent) (asset := asset) (inBurn x (by simp))
    have := ih nd.2 (fun n m => inBurn n (by simp [m])) (fun n m b => by
      rcases List.mem_cons.mp (only n (by simp [m]) b) with rfl | h
      · exact absurd rfl (nd.1 n m)
      · exact h)
    simp only [List.map_cons, List.sum_cons, gone]
    omega

/-- Notes of one asset whose nullifiers are live are worth their total. -/
private theorem worth_live {spent : List Nat} {asset tx : Nat} {l : List Note}
    (each : ∀ n ∈ l, n.asset = tx ∧ n.nf ∉ spent) :
    (l.map (worth spent asset)).sum = if asset = tx then total l else 0 := by
  induction l with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨a, live⟩ := each x (by simp)
    have one := worth_input (spent := spent) (asset := asset) a live
    have rest := ih (fun y m => each y (by simp [m]))
    simp only [List.map_cons, List.sum_cons, total_cons, one, rest]
    by_cases e : asset = tx <;> simp [e]

private theorem spend_exact {s : State} {burn : List Nat} {asset debit frames : Nat}
    {outs : List Note} {tickets refunds : List Nat} (bal : Balanced s) (nd : Distinct s)
    (fresh : ∀ n ∈ burn, n ∉ s.spent) (covered : debit ≤ s.vault asset)
    (born : ∀ o ∈ outs, o.nf ∉ burn ++ s.spent)
    (exact : ∃ (ins : List Note) (tx : Nat), ins.Sublist s.leaves ∧
      (∀ n ∈ ins, n.nf ∈ burn ∧ n.asset = tx) ∧ (∀ o ∈ outs, o.asset = tx) ∧
      total ins = total outs + debit ∧ (debit ≠ 0 → asset = tx) ∧
      ∀ n ∈ s.leaves, n.nf ∈ burn → n ∈ ins) :
    Balanced ⟨s.leaves ++ outs, burn ++ s.spent, debited s.vault asset debit,
      s.memos + frames, refunds, tickets, s.locks⟩ := by
  obtain ⟨ins, tx, sub, each, outsAsset, total_eq, which, only⟩ := exact
  intro a
  have before := bal a
  have kept := sum_exact sub (asset := a) (spent := s.spent) nd (fun n m => (each n m).1) only
  have spentIns := worth_inputs (spent := s.spent) (asset := a) each fresh
  have added := worth_live (spent := burn ++ s.spent) (asset := a) (tx := tx) (l := outs)
    (fun o m => ⟨outsAsset o m, born o m⟩)
  unfold live at before ⊢
  simp only [List.map_append, List.sum_append, debited]
  rw [spentIns] at kept
  by_cases e : a = tx
  · subst e
    simp only [↓reduceIte] at kept added
    by_cases d : debit = 0
    · split <;> omega
    · have := which d
      subst this
      simp only [↓reduceIte]
      omega
  · simp only [e, ↓reduceIte] at kept added
    by_cases d : debit = 0
    · split <;> omega
    · have same := which d
      have : a ≠ asset := same ▸ e
      simp only [this, ↓reduceIte]
      omega

/-- An admitted append whose proof states `Exact` and whose new positions are
`Fresh` keeps every vault exactly equal to what the unspent notes claim. -/
theorem step_exact {s t : State} {op : Op} (bal : Balanced s) (nd : Distinct s)
    (exact : Exact s op) (fresh : Fresh s op) (h : step s op = .ok t) :
    Balanced t ∧ Distinct t := by
  obtain ⟨tnd, born⟩ := fresh
  cases op with
  | credit asset outs =>
    obtain ⟨notes, _, rfl, _⟩ := credit_ok h
    refine ⟨fun a => ?_, tnd⟩
    have before := bal a
    have added := worth_live (spent := s.spent) (asset := a) (tx := asset) (l := outs)
      (fun o m => ⟨(notes o m).1, by simpa [Op.burn] using born o m⟩)
    unfold live at before ⊢
    simp only [List.map_append, List.sum_append, credited]
    by_cases e : a = asset
    · subst e
      simp only [↓reduceIte] at added ⊢
      omega
    · simp only [e, ↓reduceIte] at added ⊢
      omega
  | spend scope root burn asset debit outs frames release =>
    obtain ⟨_, _, d, rfl, _⟩ := spend_ok h
    obtain ⟨_, _, _, _, unspent, covered, _⟩ := admitSpend_ok d
    exact ⟨spend_exact bal nd unspent covered born exact, tnd⟩
  | collect scope root channel outs keep =>
    obtain ⟨_, _, d, rfl, _⟩ := collect_ok h
    obtain ⟨_, _, _, _, unspent, _⟩ := admitSpend_ok d
    obtain ⟨c, mem, nf, same, sum⟩ := exact
    have only : ∀ n ∈ s.leaves, n.nf ∈ [channel] → n ∈ [c] := fun n m b => by
      have e : n.nf = c.nf := by simpa [nf] using b
      simp [nf_inj nd m mem e]
    have spend := spend_exact (s := s) (burn := [channel]) (asset := 0) (debit := 0)
      (frames := outs.length) (outs := outs) (refunds := channel :: s.refunds)
      (tickets := if keep then channel :: s.tickets else s.tickets) bal nd unspent (by omega) born
      ⟨[c], c.asset, List.singleton_sublist.mpr mem, by simp [nf], same,
        by show total [c] = total outs + 0; rw [sum]; simp [total], by simp, only⟩
    have v : debited s.vault 0 0 = s.vault := by funext b; simp [debited]
    simp only [List.singleton_append, v] at spend
    exact ⟨spend, tnd⟩
  | auction goods quote locks outs =>
    obtain ⟨gq, two, _, _, _, rfl, _⟩ := auction_ok h
    refine ⟨fun a => ?_, tnd⟩
    have before := bal a
    have eq := worth_eq_sumAsset (spent := s.spent) a (l := outs)
      (fun o m => by simpa [Op.burn, Op.outs] using born o m)
    unfold live at before ⊢
    simp only [List.map_append, List.sum_append, auctionVault_apply gq two]
    omega

/-- A sequence of appends, each admitted one with an exact proof and fresh
new positions. -/
def AllExact (s : State) : List Op → Prop
  | [] => True
  | op :: ops => match step s op with
    | .ok t => (Exact s op ∧ Fresh s op) ∧ AllExact t ops
    | .error _ => AllExact s ops

/-- The first append of a sequence with exact proofs, when admitted, has an exact proof and fresh
new positions. -/
theorem AllExact.head {s t : State} {op : Op} {ops : List Op} (h : AllExact s (op :: ops))
    (ok : step s op = .ok t) : Exact s op ∧ Fresh s op := by
  simp only [AllExact, ok] at h
  exact h.1

/-- The rest of a sequence with exact proofs has exact proofs from the state the first append
leaves. -/
theorem AllExact.tail {s : State} {op : Op} {ops : List Op} (h : AllExact s (op :: ops)) :
    AllExact (match step s op with | .ok t => t | .error _ => s) ops := by
  cases e : step s op with
  | ok t =>
    simp only [AllExact, e] at h ⊢
    exact h.2
  | error c =>
    simp only [AllExact, e] at h ⊢
    exact h

/-- Exact proofs state what `Proved` asks, so `solvent` holds wherever `conserved` does. -/
theorem AllExact.proved : ∀ {s : State} {ops : List Op}, AllExact s ops → AllProved s ops
  | _, [], _ => trivial
  | s, op :: ops, h => by
    have rest := h.tail
    simp only [AllProved]
    split
    · rename_i t ok
      simp only [ok] at rest
      exact ⟨(h.head ok).1.proved, rest.proved⟩
    · rename_i e ok
      simp only [ok] at rest
      exact rest.proved

/-- The ledger after one more append. -/
theorem run_snoc (s : State) (ops : List Op) (op : Op) :
    run s (ops ++ [op]) = match step (run s ops) op with
      | .ok t => t
      | .error _ => run s ops := by
  induction ops generalizing s with
  | nil => cases e : step s op <;> simp [run, e]
  | cons o ops ih => cases e : step s o <;> simp [run, e, ih]

/-- Exact proofs of a sequence and of one more append are exact proofs of the longer sequence. -/
theorem AllExact.snoc {s : State} {ops : List Op} {op : Op} (h : AllExact s ops)
    (last : ∀ t, step (run s ops) op = .ok t → Exact (run s ops) op ∧ Fresh (run s ops) op) :
    AllExact s (ops ++ [op]) := by
  induction ops generalizing s with
  | nil =>
    simp only [List.nil_append, AllExact]
    split
    · rename_i t ok
      exact ⟨last t ok, trivial⟩
    · trivial
  | cons o ops ih =>
    simp only [List.cons_append, AllExact] at h ⊢
    simp only [run] at last
    cases e : step s o with
    | ok t =>
      simp only [e] at h last ⊢
      exact ⟨h.1, ih h.2 last⟩
    | error c =>
      simp only [e] at h last ⊢
      exact ih h last

theorem run_balanced (s : State) (ops : List Op) (bal : Balanced s) (nd : Distinct s)
    (proofs : AllExact s ops) : Balanced (run s ops) := by
  induction ops generalizing s with
  | nil => exact bal
  | cons op ops ih =>
    have rest := proofs.tail
    simp only [run]
    split
    · rename_i t h
      simp only [h] at rest
      obtain ⟨ex, fresh⟩ := proofs.head h
      obtain ⟨bt, ndt⟩ := step_exact bal nd ex fresh h
      exact ih t bt ndt rest
    · rename_i e h
      simp only [h] at rest
      exact ih s bal nd rest

/-- From the empty ledger, for any sequence of appends whose proofs are exact
and whose new positions are fresh, every asset's vault is exactly what its
unspent notes claim. -/
theorem conserved (ops : List Op) (proofs : AllExact init ops) (asset : Nat) :
    live (run init ops) asset = (run init ops).vault asset :=
  run_balanced init ops (fun a => by simp [live, init]) (by simp [Distinct, init]) proofs asset

/-! ## Public value per asset -/

def Op.inflow (asset : Nat) : Op → Nat
  | .credit a outs => if a = asset then total outs else 0
  | .auction _ _ _ outs => sumAsset asset outs
  | _ => 0

def Op.outflow (asset : Nat) : Op → Nat
  | .spend _ _ _ a debit .. => if a = asset then debit else 0
  | _ => 0

/-- An admitted append moves each vault by exactly its credit and its
public debit, and the vault covered the debit. -/
theorem step_vault {s t : State} {op : Op} (h : step s op = .ok t) (asset : Nat) :
    t.vault asset + op.outflow asset = s.vault asset + op.inflow asset ∧
      op.outflow asset ≤ s.vault asset := by
  cases op with
  | credit a outs =>
    obtain ⟨_, _, rfl, _⟩ := credit_ok h
    simp only [credited, Op.outflow, Op.inflow]
    by_cases e : asset = a
    · subst e; simp
    · simp [e, Ne.symm e]
  | spend scope root burn a debit outs frames release =>
    obtain ⟨_, _, d, rfl, _⟩ := spend_ok h
    obtain ⟨_, _, _, _, _, covered, _⟩ := admitSpend_ok d
    simp only [debited, Op.outflow, Op.inflow]
    by_cases e : asset = a
    · subst e; simp only [↓reduceIte]; omega
    · simp [e, Ne.symm e]
  | collect scope root channel outs keep =>
    obtain ⟨_, _, _, rfl, _⟩ := collect_ok h
    simp [Op.outflow, Op.inflow]
  | auction goods quote locks outs =>
    obtain ⟨gq, two, _, _, _, rfl, _⟩ := auction_ok h
    simp only [auctionVault_apply gq two, Op.outflow, Op.inflow]
    omega

/-! ## Tickets -/

/-- An admitted append that releases a ticket held it and no longer
holds it afterwards. -/
theorem release_once {s t : State} {scope root : Bool} {burn : List Nat}
    {asset debit frames c : Nat} {outs : List Note} (nodup : s.tickets.Nodup)
    (h : step s (.spend scope root burn asset debit outs frames (some c)) = .ok t) :
    c ∈ s.tickets ∧ c ∉ t.tickets := by
  obtain ⟨tickets, e, _, rfl, _⟩ := spend_ok h
  simp only [held] at e
  by_cases m : c ∈ s.tickets
  · simp only [m, ↓reduceIte, Option.some.injEq] at e
    subst e
    exact ⟨m, fun x => ((List.Nodup.mem_erase_iff nodup).mp x).1 rfl⟩
  · simp [m] at e

end Dreggference.D12Ledger
