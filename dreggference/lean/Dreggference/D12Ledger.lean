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

`step` is one ordered append of `LocalMarket`: the pool transition, then the
checkpoint check that `export_ledger` makes before the append is committed.

* `credit` is `deposit_note` (one note) and `settle_shielded_proceeds`.
* `spend` is `apply_spend_transition` with the frames the payment publishes
  and the optional release of a retained ticket: an ordinary private
  payment, a purchase or onward purchase (`commit_circulation` releases the
  ticket), and a withdrawal (`commit_verified_reserved_exit`, `debit > 0`).
* `collect` is `settle_payword` after its proof check, with `keep` the
  ticket that `commit_retained` installs in the same append.

The admission of each append is `D12Room.creditCode` or
`D12Room.debitCode`, which the Rust links as `credit64` and `debit64`
(`credit64_eq`, `debit64_eq`); the room is `D12Room.room`, linked as
`room64`. dreggference-sdk/build.rs compiles this file, prints the
transitions of `D12LedgerVectors.lean` into its OUT_DIR, and the test
`d12_ledger_replays_lean_vectors` replays them on `ChainShieldedPool`.

What a proof states about a spend is the premise `Proved`. It is
discharged for a spend by `PanZk.Authmesh.Pool5Spend.pool5SpendCircuit_sound`
(two inputs, each a slot of the pool or a dummy worth zero; three outputs of
one asset; `in0 + in1 = out0 + out1 + out2 + pub_out`) and for a PayWord
collection by `pool5PayWordSettleCircuit_host_sound` (`paid + refund` is the
channel's deposit), each for the proof the host verified before the append,
up to the collisions those theorems name.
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

def init : State := ⟨[], [], fun _ => 0, 0, [], []⟩

/-- A depth-12 tree, `1 << (2 * 12)` positions. -/
def capacity : Nat := 16777216

inductive Op where
  | credit (asset : Nat) (outs : List Note)
  | spend (scope root : Bool) (burn : List Nat) (asset debit : Nat) (outs : List Note)
      (frames : Nat) (release : Option Nat)
  | collect (scope root : Bool) (channel : Nat) (outs : List Note) (keep : Bool)
  deriving Repr

def Op.burn : Op → List Nat
  | .credit .. => []
  | .spend _ _ burn .. => burn
  | .collect _ _ channel .. => [channel]

def total (notes : List Note) : Nat := (notes.map Note.amount).sum

/-- The first note of another asset (11), of zero amount (1), or past
which the running total `acc` would leave a `u64` (10), as the loop of
`settle_shielded_proceeds` refuses them. -/
def notesCode (asset : Nat) : Nat → List Note → Nat
  | _, [] => 0
  | acc, o :: os =>
    if o.asset ≠ asset then 11 else if o.amount = 0 then 1
    else if 2 ^ 64 ≤ acc + o.amount then 10 else notesCode asset (acc + o.amount) os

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

/-- One ordered append. An error leaves the ledger as it was. A missing
ticket (13) and a PayWord collection without one or two outputs (14) are
refused before the admission check, as the Rust does. -/
def step (s : State) : Op → Except Nat State
  | .credit asset outs =>
    if notesCode asset 0 outs ≠ 0 then .error (notesCode asset 0 outs) else
    let d := creditCode s.leaves.length capacity outs.length (s.vault asset) (total outs)
    if d ≠ 0 then .error d else
    settle { s with leaves := s.leaves ++ outs, vault := credited s.vault asset (total outs) }
  | .spend scope root burn asset debit outs frames release =>
    match held s.tickets release with
    | none => .error 13
    | some tickets =>
      let d := admitSpend s scope root burn asset debit outs
      if d ≠ 0 then .error d else
      settle { leaves := s.leaves ++ outs, spent := burn ++ s.spent,
               vault := debited s.vault asset debit, memos := s.memos + frames,
               refunds := s.refunds, tickets := tickets }
  | .collect scope root channel outs keep =>
    if outs.length = 0 ∨ 2 < outs.length then .error 14 else
    let d := admitSpend s scope root [channel] 0 0 outs
    if d ≠ 0 then .error d else
    settle { leaves := s.leaves ++ outs, spent := channel :: s.spent, vault := s.vault,
             memos := s.memos + outs.length, refunds := channel :: s.refunds,
             tickets := if keep then channel :: s.tickets else s.tickets }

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

theorem notesCode_ok {asset acc : Nat} {outs : List Note} (h : notesCode asset acc outs = 0) :
    ∀ o ∈ outs, o.asset = asset ∧ 0 < o.amount := by
  induction outs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    unfold notesCode at h
    by_cases a : x.asset ≠ asset
    · simp [a] at h
    · by_cases z : x.amount = 0
      · simp [a, z] at h
      · by_cases w : 2 ^ 64 ≤ acc + x.amount
        · simp [a, z, w] at h
        · simp only [a, z, w, ↓reduceIte] at h
          intro o m
          rcases List.mem_cons.mp m with rfl | m
          · exact ⟨by simpa using a, by omega⟩
          · exact ih h o m

theorem credit_ok {s t : State} {asset : Nat} {outs : List Note}
    (h : step s (.credit asset outs) = .ok t) :
    (∀ o ∈ outs, o.asset = asset ∧ 0 < o.amount) ∧
      creditCode s.leaves.length capacity outs.length (s.vault asset) (total outs) = 0 ∧
      t = { s with leaves := s.leaves ++ outs, vault := credited s.vault asset (total outs) } ∧
      room t.leaves.length t.spent.length t.memos t.tickets.length ∧
      ∀ c ∈ t.tickets, c ∈ t.refunds := by
  simp only [step] at h
  by_cases n : notesCode asset 0 outs ≠ 0
  · simp [n] at h
  · simp only [n, ↓reduceIte] at h
    by_cases d : creditCode s.leaves.length capacity outs.length (s.vault asset) (total outs) ≠ 0
    · simp [d] at h
    · simp only [d, ↓reduceIte] at h
      obtain ⟨rfl, r, tk⟩ := settle_ok h
      exact ⟨notesCode_ok (by simpa using n), by simpa using d, rfl, r, tk⟩

theorem spend_ok {s t : State} {scope root : Bool} {burn : List Nat} {asset debit frames : Nat}
    {outs : List Note} {release : Option Nat}
    (h : step s (.spend scope root burn asset debit outs frames release) = .ok t) :
    ∃ tickets, held s.tickets release = some tickets ∧
      admitSpend s scope root burn asset debit outs = 0 ∧
      t = { leaves := s.leaves ++ outs, spent := burn ++ s.spent,
            vault := debited s.vault asset debit, memos := s.memos + frames,
            refunds := s.refunds, tickets := tickets } ∧
      room t.leaves.length t.spent.length t.memos t.tickets.length ∧
      ∀ c ∈ t.tickets, c ∈ t.refunds := by
  simp only [step] at h
  cases e : held s.tickets release with
  | none => simp [e] at h
  | some tickets =>
    simp only [e] at h
    by_cases d : admitSpend s scope root burn asset debit outs ≠ 0
    · simp [d] at h
    · simp only [d, ↓reduceIte] at h
      obtain ⟨rfl, r, tk⟩ := settle_ok h
      exact ⟨tickets, rfl, by simpa using d, rfl, r, tk⟩

theorem collect_ok {s t : State} {scope root : Bool} {channel : Nat} {outs : List Note}
    {keep : Bool} (h : step s (.collect scope root channel outs keep) = .ok t) :
    0 < outs.length ∧ outs.length ≤ 2 ∧
      admitSpend s scope root [channel] 0 0 outs = 0 ∧
      t = { leaves := s.leaves ++ outs, spent := channel :: s.spent, vault := s.vault,
            memos := s.memos + outs.length, refunds := channel :: s.refunds,
            tickets := if keep then channel :: s.tickets else s.tickets } ∧
      room t.leaves.length t.spent.length t.memos t.tickets.length ∧
      ∀ c ∈ t.tickets, c ∈ t.refunds := by
  simp only [step] at h
  split at h
  · cases h
  · rename_i n
    have : 0 < outs.length := by
      cases outs with
      | nil => simp at n
      | cons => simp
    have : outs.length ≤ 2 := by
      have := mt Or.inr n
      omega
    by_cases d : admitSpend s scope root [channel] 0 0 outs ≠ 0
    · simp [d] at h
    · simp only [d, ↓reduceIte] at h
      obtain ⟨rfl, r, tk⟩ := settle_ok h
      exact ⟨by omega, by omega, by simpa using d, rfl, r, tk⟩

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
The spend and PayWord circuit soundness theorems named in the module
docstring state these facts about the proof the host verified. -/
def Proved (s : State) : Op → Prop
  | .credit .. => True
  | .spend _ _ burn asset debit outs _ _ =>
    ∃ (ins : List Note) (tx : Nat), ins.Sublist s.leaves ∧
      (∀ n ∈ ins, n.nf ∈ burn ∧ n.asset = tx) ∧ (∀ o ∈ outs, o.asset = tx) ∧
      total ins = total outs + debit ∧ (debit ≠ 0 → asset = tx)
  | .collect _ _ channel outs _ =>
    ∃ c ∈ s.leaves, c.nf = channel ∧ (∀ o ∈ outs, o.asset = c.asset) ∧ total outs = c.amount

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

private theorem spend_backed {s : State} {burn : List Nat} {asset debit frames : Nat}
    {outs : List Note} {tickets refunds : List Nat}
    (backed : Backed s) (fresh : ∀ n ∈ burn, n ∉ s.spent) (covered : debit ≤ s.vault asset)
    (proved : ∃ (ins : List Note) (tx : Nat), ins.Sublist s.leaves ∧
      (∀ n ∈ ins, n.nf ∈ burn ∧ n.asset = tx) ∧ (∀ o ∈ outs, o.asset = tx) ∧
      total ins = total outs + debit ∧ (debit ≠ 0 → asset = tx)) :
    Backed ⟨s.leaves ++ outs, burn ++ s.spent, debited s.vault asset debit,
      s.memos + frames, refunds, tickets⟩ := by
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

/-! ## Public value per asset -/

def Op.inflow (asset : Nat) : Op → Nat
  | .credit a outs => if a = asset then total outs else 0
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
