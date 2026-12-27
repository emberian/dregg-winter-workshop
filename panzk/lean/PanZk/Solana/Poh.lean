import PanZk.Passkey.Sha256Words
import Dsig.Prelude.CollisionIn

/-!
# Solana proof of history: entries, ticks, and what a slot's entries give its bank

Read from Agave 4.5.0 (crates `solana-entry`, `solana-poh`, `solana-merkle-tree`,
`solana-ledger`, `solana-runtime`, all 4.5.0, from crates.io).

## The hash chain

* `poh.rs` (`solana-entry`): `Poh::hash` and `Poh::tick` replace the hash `h` by `hash(h)`
  (`hashStep`); `Poh::record(mixin)` replaces it by `hashv(&[h, mixin])`, SHA-256 of the 64
  bytes `h ‖ mixin` (`mixStep`).
* `entry.rs`: an `Entry { num_hashes, hash, transactions }` is a tick when it has no
  transactions (`Entry::is_tick`). `next_hash_with_signatures(start, num_hashes, ..)` is `start`
  when `num_hashes = 0` and there are no transactions; otherwise it runs `Poh::new(start, None)`
  (low-power mode, so `hash` never stops early), `poh.hash(num_hashes.saturating_sub(1))`, and
  then `tick()` for a tick or `record(hash_signatures(signatures))` for transactions (`nextHash`).
  A tick of `n` hashes is `n` hash steps (`nextHash_tick`); an entry with transactions is
  `n - 1` hash steps and one mixin step, so `num_hashes = 0` and `num_hashes = 1` hash alike.
  `EntryVerificationData::verify` compares the entry's hash with `next_hash`; `verify_cpu` and the
  replay's `PohVerificationJob::run` chain the entries from a start hash (`verify`).
* `hash_signatures`: the root of `solana-merkle-tree`'s `MerkleTree::new` over every signature of
  every transaction of the entry in order (`hash_transactions` flattens `tx.signatures`), and
  `Hash::default()` (32 zero bytes) when there are none (`hashTransactions`). The tree
  (`merkle_tree.rs`): a leaf is `hashv(&[[0], item])`, an inner node `hashv(&[[1], l, r])`; a
  level of odd length pairs its last node with itself; a level of one node is the root
  (`merkleRoot`). Because of the odd-node rule the root does not determine the number of leaves
  (`[a, b, c]` and `[a, b, c, c]` have one root), so the hash chain binds each entry's mixin, not
  its signature count.

## The slot rules replay checks (`solana-ledger` `blockstore_processor.rs`)

* Start hash. `confirm_slot_entries` verifies the slot's entries from `progress.last_entry`,
  which for a new slot is the parent bank's `last_blockhash()` (`process_next_slots` queues
  `bank.last_blockhash()` with each child). Under Alpenglow fast leader handover a slot with an
  `UpdateParent` marker is replayed from the marker on, against the updated parent: the entries
  here are the entries replay executes.
* Tower BFT regime (`verify_ticks`): the slot holds exactly `max_tick_height - tick_height`
  ticks, where a child bank starts at its parent's tick height `(parent + 1) · ticks_per_slot`
  and ends at `(slot + 1) · ticks_per_slot` (`Bank::new_from_parent`), so
  `(slot - parent) · ticks_per_slot` ticks (64 per slot on mainnet; `TooFewTicks`,
  `TooManyTicks`); the last entry is a tick (`TrailingEntry`); and, unless `hashes_per_tick` is
  zero, `verify_tick_hash_count`: the hashes since the previous tick (the `num_hashes` of the
  transaction entries before it and its own) are exactly `hashes_per_tick` at each tick, a tick
  has `num_hashes ≥ 1`, and fewer than `hashes_per_tick` trail the last tick (`tickHashesOk`;
  62,500 per tick at 400 ms slots, `solana-clock` 4.0.0, so 4,000,000 hash steps a slot).
* Alpenglow regime (`MigrationStatus::should_have_alpenglow_ticks`): `set_alpenglow_ticks` starts
  the bank at `max_tick_height - 1`, so the slot holds exactly one tick, and that tick is its last
  entry; `verify_ticks` requires `num_hashes = 1` for every entry and skips the hashes-per-tick
  count. The hash chain is still verified (`spawn_poh_verification` does not depend on the regime):
  an Alpenglow block is a chain of mixin steps, one per transaction entry, closed by one hash step.
  Its block markers (header, footer, `UpdateParent`) are not entries and do not enter the chain.

## What the bank takes from the entries (`solana-runtime` `bank.rs`)

* `last_blockhash`: `register_tick` records a recent blockhash only when the tick reaches
  `max_tick_height` (`is_block_boundary`), and `confirm_slot_entries` registers the final tick's
  hash (`schedule_entries` returns it); so the bank's last blockhash is the hash of the slot's
  last tick, its last entry (`slot_last`).
* `signature_count`: a child bank starts at 0 and `commit_transactions` adds, for every processed
  transaction, `num_transaction_signatures`, the length of its signature list (the header's
  `num_required_signatures`, checked equal at sanitize). Precompile instruction signatures are
  counted separately (`signature_details`) and do not enter it; vote transactions do. A
  transaction replay cannot process fails the block (`InvalidTransaction`), so in a replayed slot
  every transaction of every entry counts (`signatureCount`). `hash_internal_state` hashes this
  count and the last blockhash into the bank hash (`PanZk.Solana.BankSlab.bankHash`).

A transaction is represented by its signature list, all that proof of history and the count
read. `numHashes` is a `u64` on the wire; with natural numbers the saturating additions of
`verify_tick_hash_count` agree with Agave below `2^64 - 1`.

## Results

* `chain_binds`: two entry lists that verify from 32-byte start hashes, with the same structure
  (number of entries, `num_hashes`, which are ticks) and the same final hash, start from the same
  hash and agree on every entry's hash and mixin, or two SHA-256 inputs hashed along the two
  chains collide (`chainInputs`).
* `slot_binds`: so two slots verified from one parent blockhash under the slot rules, of the same
  structure and with the same last blockhash, agree on every entry's hash and mixin, or two
  SHA-256 inputs hashed along them collide.
* `slot_last`, `bank_gives`: a verified slot ends with a tick whose hash is the final hash, holds
  the regime's tick count, and determines the last blockhash and signature count its bank records.
* `merkleRoot_inj`: equal roots of equally many items are the same items, or two SHA-256 inputs
  hashed in the two trees collide (`merkleRootInputs`); `merkleRoot_three_four`: the root alone
  does not fix the count. `slot_binds_signatures`: two slots as in `slot_binds` with the same
  number of signatures in each entry agree on every entry's signatures, or two SHA-256 inputs
  hashed in the two slots collide (`slotSigInputs`).

`PanZk.Solana.PohSlab` is the circuit and its soundness against `nextHash` and `verify`.
-/

namespace PanZk.Solana.Poh

open PanZk.Passkey (sha256)

set_option autoImplicit false

abbrev Bytes := List UInt8

/-- `Hash::default()`. -/
def zeroHash : Bytes := List.replicate 32 0

/-! ## Hash steps -/

/-- `Poh::hash`, `Poh::tick`: `hash(h)`. -/
def hashStep (h : Bytes) : Bytes := sha256 h

/-- `Poh::record`: `hashv(&[h, mixin])`. -/
def mixStep (h m : Bytes) : Bytes := sha256 (h ++ m)

/-- `k` hash steps. -/
def hashes : Nat → Bytes → Bytes
  | 0, h => h
  | k + 1, h => hashStep (hashes k h)

theorem hashes_add (a b : Nat) (h : Bytes) : hashes (a + b) h = hashes b (hashes a h) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, hashes, ih, hashes]

/-! ## `solana-merkle-tree` -/

/-- `hash_leaf!`: `hashv(&[[0], item])`. -/
def leafHash (x : Bytes) : Bytes := sha256 (0 :: x)

/-- `hash_intermediate!`: `hashv(&[[1], l, r])`. -/
def nodeHash (l r : Bytes) : Bytes := sha256 (1 :: (l ++ r))

/-- The next level: pairs, the last node of an odd level paired with itself. -/
def level : List Bytes → List Bytes
  | [] => []
  | [a] => [nodeHash a a]
  | a :: b :: rest => nodeHash a b :: level rest

theorem level_length : ∀ l : List Bytes, (level l).length = (l.length + 1) / 2
  | [] => rfl
  | [_] => by simp [level]
  | _ :: _ :: rest => by
    simp only [level, List.length_cons, level_length rest]
    omega

/-- Levels until one node is left; `Hash::default()` for none. -/
def root (l : List Bytes) : Bytes :=
  if _h : l.length ≤ 1 then l.headD zeroHash else root (level l)
termination_by l.length
decreasing_by rw [level_length]; omega

/-- `MerkleTree::new(items).get_root()`, with `Hash::default()` for no items. -/
def merkleRoot (items : List Bytes) : Bytes := root (items.map leafHash)

/-! ## Entries -/

/-- An entry; each transaction is its signature list. -/
structure Entry where
  numHashes : Nat
  hash : Bytes
  transactions : List (List Bytes)

/-- `Entry::is_tick`. -/
def Entry.isTick (e : Entry) : Bool := e.transactions.isEmpty

/-- `hash_transactions`: the Merkle root of every signature, in order. -/
def hashTransactions (txs : List (List Bytes)) : Bytes := merkleRoot txs.flatten

/-- `next_hash`. -/
def nextHash (start : Bytes) (n : Nat) (txs : List (List Bytes)) : Bytes :=
  if n = 0 ∧ txs = [] then start
  else
    let h := hashes (n - 1) start
    if txs = [] then hashStep h else mixStep h (hashTransactions txs)

/-- The mixin an entry's last step records: none for a tick. -/
def mixinOf (txs : List (List Bytes)) : Option Bytes :=
  if txs = [] then none else some (hashTransactions txs)

def Entry.mixin (e : Entry) : Option Bytes := mixinOf e.transactions

/-- The entries chained from `s`: each entry's hash is `next_hash` of the previous one's. -/
def verify : Bytes → List Entry → Bool
  | _, [] => true
  | s, e :: es => e.hash == nextHash s e.numHashes e.transactions && verify e.hash es

/-- The hash after the entries: the last entry's, or the start's for none. -/
def final : Bytes → List Entry → Bytes
  | s, [] => s
  | _, e :: es => final e.hash es

theorem nextHash_tick (s : Bytes) (n : Nat) : nextHash s n [] = hashes n s := by
  unfold nextHash
  cases n with
  | zero => simp [hashes]
  | succ n => simp [hashes]

theorem nextHash_txs (s : Bytes) (n : Nat) {txs : List (List Bytes)} (h : txs ≠ []) :
    nextHash s n txs = mixStep (hashes (n - 1) s) (hashTransactions txs) := by
  simp [nextHash, h]

/-! ## The slot rules -/

/-- `verify_tick_hash_count` from a hash count of `c` since the last tick. -/
def tickHashCount (hpt : Nat) : Nat → List Entry → Bool
  | c, [] => decide (c < hpt)
  | c, e :: es =>
    if e.isTick then e.numHashes != 0 && c + e.numHashes == hpt && tickHashCount hpt 0 es
    else tickHashCount hpt (c + e.numHashes) es

/-- The hashes-per-tick rule; `hashes_per_tick = 0` turns it off. -/
def tickHashesOk (hpt : Nat) (es : List Entry) : Bool := hpt == 0 || tickHashCount hpt 0 es

def tickCount (es : List Entry) : Nat := (es.filter (·.isTick)).length

def lastIsTick (es : List Entry) : Bool :=
  match es.getLast? with
  | some e => e.isTick
  | none => false

/-- The consensus regime of a slot. `tower ticks hpt`: `ticks = (slot - parent) · ticks_per_slot`
and `hashes_per_tick = hpt`. -/
inductive Regime
  | tower (ticks hpt : Nat)
  | alpenglow

def Regime.ticks : Regime → Nat
  | .tower t _ => t
  | .alpenglow => 1

/-- `verify_ticks` over a full slot. -/
def ticksOk : Regime → List Entry → Bool
  | .tower t hpt, es => tickCount es == t && lastIsTick es && tickHashesOk hpt es
  | .alpenglow, es => tickCount es == 1 && lastIsTick es && es.all (·.numHashes == 1)

/-- A slot's entries pass replay's checks from the parent's last blockhash. The counts are read before anything is hashed: an entry's `num_hashes` is eight bytes of whoever sent it, and `verify` hashes as
often as it says (`alpenglow_work`). -/
def SlotOk (r : Regime) (parentLast : Bytes) (es : List Entry) : Bool :=
  ticksOk r es && verify parentLast es

/-! ## What the bank takes -/

/-- Every transaction signature of the slot. -/
def signatureCount (es : List Entry) : Nat :=
  (es.map fun e => (e.transactions.map List.length).sum).sum

/-- A slot's entries give its bank: they pass replay from the parent's last blockhash, the bank's
last blockhash is the hash they end at, and its signature count is theirs. -/
def Gives (r : Regime) (parentLast : Bytes) (es : List Entry) (last : Bytes) (signatures : UInt64) :
    Prop :=
  SlotOk r parentLast es = true ∧ last = final parentLast es ∧ signatures.toNat = signatureCount es

/-! ## Binding -/

/-- Every SHA-256 input hashed by `hashes k h`. -/
def hashesInputs : Nat → Bytes → List Bytes
  | 0, _ => []
  | k + 1, h => hashes k h :: hashesInputs k h

/-- Every SHA-256 input hashed by `nextHash start n txs` along the PoH chain. -/
def nextHashInputs (start : Bytes) (n : Nat) (txs : List (List Bytes)) : List Bytes :=
  if n = 0 ∧ txs = [] then []
  else
    let h := hashes (n - 1) start
    (if txs = [] then h else h ++ hashTransactions txs) :: hashesInputs (n - 1) start

theorem nextHashInputs_tick (s : Bytes) (n : Nat) : nextHashInputs s n [] = hashesInputs n s := by
  unfold nextHashInputs
  cases n with
  | zero => simp [hashesInputs]
  | succ n => simp [hashesInputs]

theorem nextHashInputs_txs (s : Bytes) (n : Nat) {txs : List (List Bytes)} (h : txs ≠ []) :
    nextHashInputs s n txs = (hashes (n - 1) s ++ hashTransactions txs) :: hashesInputs (n - 1) s := by
  simp [nextHashInputs, h]

/-- Every SHA-256 input hashed along the PoH chain of `es` starting from `s`. -/
def chainInputs : Bytes → List Entry → List Bytes
  | _, [] => []
  | s, e :: es => nextHashInputs s e.numHashes e.transactions ++ chainInputs e.hash es

/-- **What a receiver hashes along a slot is one input an entry**, whatever the entries say: `SlotOk` comes to `verify` only when the counts are the regime's. -/
theorem alpenglow_work {es : List Entry} (h : ticksOk .alpenglow es = true) (s : Bytes) : (chainInputs s es).length = es.length := by
  simp only [ticksOk, Bool.and_eq_true] at h
  have all := h.2
  clear h
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at all
    simp [chainInputs, nextHashInputs, hashesInputs, all.1, ih e.hash all.2]

theorem sha256_length (m : Bytes) : (sha256 m).length = 32 :=
  PanZk.Passkey.Sha256Words.length_digestBytes _

theorem hashes_length {x : Bytes} (hx : x.length = 32) : ∀ k, (hashes k x).length = 32
  | 0 => hx
  | _ + 1 => sha256_length _

theorem nextHash_length {s : Bytes} (hs : s.length = 32) (n : Nat) (txs : List (List Bytes)) :
    (nextHash s n txs).length = 32 := by
  unfold nextHash
  split
  · exact hs
  · split
    · exact sha256_length _
    · exact sha256_length _

theorem sha256_inj {x y : Bytes} (h : sha256 x = sha256 y) :
    x = y ∨ Dsig.CollisionIn sha256 [x, y] :=
  Dsig.eq_or_collisionIn_pair h

theorem hashes_inj {x y : Bytes} : ∀ k, hashes k x = hashes k y →
    x = y ∨ Dsig.CollisionIn sha256 (hashesInputs k x ++ hashesInputs k y)
  | 0, h => .inl h
  | k + 1, h => by
    rcases sha256_inj h with e | c
    · rcases hashes_inj k e with e | c
      · exact .inl e
      · refine .inr (c.mono fun q hq => ?_)
        rcases List.mem_append.1 hq with hq | hq
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ hq)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)
    · refine .inr (c.mono fun q hq => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact List.mem_append_left _ List.mem_cons_self
      · exact List.mem_append_right _ List.mem_cons_self

/-- **One entry.** Equal hashes of the same number of steps from 32-byte starts, both ticks or
both not: the same start and mixin, or two SHA-256 inputs hashed for them collide. -/
theorem nextHash_inj {s s' : Bytes} {n : Nat} {t t' : List (List Bytes)} (hs : s.length = 32)
    (hs' : s'.length = 32) (tick : t.isEmpty = t'.isEmpty)
    (eq : nextHash s n t = nextHash s' n t') :
    (s = s' ∧ mixinOf t = mixinOf t') ∨
      Dsig.CollisionIn sha256 (nextHashInputs s n t ++ nextHashInputs s' n t') := by
  by_cases ht : t = []
  · have ht' : t' = [] := by subst ht; exact List.isEmpty_iff.1 tick.symm
    subst ht ht'
    rw [nextHash_tick, nextHash_tick] at eq
    rw [nextHashInputs_tick, nextHashInputs_tick]
    exact (hashes_inj n eq).elim (fun e => .inl ⟨e, rfl⟩) .inr
  · have ht' : t' ≠ [] := fun e => ht (List.isEmpty_iff.1 (by rw [tick, e]; rfl))
    rw [nextHash_txs s n ht, nextHash_txs s' n ht'] at eq
    rw [nextHashInputs_txs s n ht, nextHashInputs_txs s' n ht']
    rcases sha256_inj eq with e | c
    · obtain ⟨a, m⟩ := List.append_inj e (by rw [hashes_length hs, hashes_length hs'])
      rcases hashes_inj (n - 1) a with e | c
      · exact .inl ⟨e, by simp [mixinOf, ht, ht', m]⟩
      · refine .inr (c.mono fun q hq => ?_)
        rcases List.mem_append.1 hq with hq | hq
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ hq)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)
    · refine .inr (c.mono fun q hq => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact List.mem_append_left _ List.mem_cons_self
      · exact List.mem_append_right _ List.mem_cons_self

/-- `R` holds of the entries at each position of two lists of one length. -/
inductive Pointwise (R : Entry → Entry → Prop) : List Entry → List Entry → Prop
  | nil : Pointwise R [] []
  | cons {e e' : Entry} {es es' : List Entry} : R e e' → Pointwise R es es' →
      Pointwise R (e :: es) (e' :: es')

/-- Same structure: the same `num_hashes` and the same tick or not. -/
def SameShape (e e' : Entry) : Prop := e.numHashes = e'.numHashes ∧ e.isTick = e'.isTick

/-- The same hash and the same mixin. -/
def Agree (e e' : Entry) : Prop := e.hash = e'.hash ∧ e.mixin = e'.mixin

/-- At one step of a verified chain the end hashes come from the following
step (or the slot boundary). The two replay equations then bind the mixin. -/
theorem agree_of_replay {s s' : Bytes} {e e' : Entry} (hs : s.length = 32) (hs' : s'.length = 32)
    (v : e.hash = nextHash s e.numHashes e.transactions)
    (v' : e'.hash = nextHash s' e'.numHashes e'.transactions)
    (sh : SameShape e e') (he : e.hash = e'.hash) :
    (s = s' ∧ Agree e e') ∨ Dsig.CollisionIn sha256
      (nextHashInputs s e.numHashes e.transactions ++ nextHashInputs s' e'.numHashes e'.transactions) := by
  have step : nextHash s e.numHashes e.transactions = nextHash s' e.numHashes e'.transactions := by
    rw [← v, he, v', sh.1]
  rcases nextHash_inj hs hs' sh.2 step with ⟨st, m⟩ | c
  · exact .inl ⟨st, he, m⟩
  · rw [← sh.1]
    exact .inr c

/-- **The entries bind their mixins.** Two entry lists that verify from 32-byte start hashes, of
the same structure, ending at the same hash: the same start, and the same hash and mixin at every
entry, or two SHA-256 inputs hashed along the two chains collide. -/
theorem chain_binds : ∀ {s s' : Bytes} {es es' : List Entry}, s.length = 32 → s'.length = 32 →
    verify s es = true → verify s' es' = true → Pointwise SameShape es es' →
    final s es = final s' es' →
    (s = s' ∧ Pointwise Agree es es') ∨
      Dsig.CollisionIn sha256 (chainInputs s es ++ chainInputs s' es')
  | _, _, [], [], _, _, _, _, .nil, eq => .inl ⟨eq, .nil⟩
  | s, s', e :: es, e' :: es', hs, hs', v, v', .cons sh rest, eq => by
    simp only [verify, Bool.and_eq_true, beq_iff_eq] at v v'
    have le := v.1 ▸ nextHash_length hs e.numHashes e.transactions
    have le' := v'.1 ▸ nextHash_length hs' e'.numHashes e'.transactions
    rcases chain_binds le le' v.2 v'.2 rest eq with ⟨he, all⟩ | c
    · rcases agree_of_replay hs hs' v.1 v'.1 sh he with ⟨st, a⟩ | c
      · exact .inl ⟨st, .cons a all⟩
      · refine .inr (c.mono fun q hq => ?_)
        simp only [chainInputs]
        rcases List.mem_append.1 hq with hq | hq
        · exact List.mem_append_left _ (List.mem_append_left _ hq)
        · exact List.mem_append_right _ (List.mem_append_left _ hq)
    · refine .inr (c.mono fun q hq => ?_)
      simp only [chainInputs]
      rcases List.mem_append.1 hq with hq | hq
      · exact List.mem_append_left _ (List.mem_append_right _ hq)
      · exact List.mem_append_right _ (List.mem_append_right _ hq)

theorem final_getLast : ∀ (s : Bytes) (es : List Entry) (e : Entry), es.getLast? = some e →
    final s es = e.hash
  | _, [], _, h => by simp at h
  | _, [x], e, h => by simp at h; subst h; rfl
  | s, x :: y :: ys, e, h => by
    rw [final]
    exact final_getLast x.hash (y :: ys) e (by simpa using h)

/-- **A verified slot ends with a tick.** Its last entry is a tick whose hash is the hash the
entries end at, and it holds the regime's number of ticks. -/
theorem slot_last {r : Regime} {p : Bytes} {es : List Entry} (h : SlotOk r p es = true) :
    (∃ e, es.getLast? = some e ∧ e.isTick = true ∧ e.hash = final p es) ∧ tickCount es = r.ticks := by
  have lastTick : lastIsTick es = true → ∃ e, es.getLast? = some e ∧ e.isTick = true ∧
      e.hash = final p es := by
    unfold lastIsTick
    split
    · rename_i e he
      exact fun t => ⟨e, he, t, (final_getLast p es e he).symm⟩
    · exact fun f => nomatch f
  unfold SlotOk at h
  rw [Bool.and_eq_true] at h
  cases r with
  | tower t hpt =>
    simp only [ticksOk, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨lastTick h.1.1.2, h.1.1.1⟩
  | alpenglow =>
    simp only [ticksOk, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨lastTick h.1.1.2, h.1.1.1⟩

/-- **The entries determine the bank's fields.** The last blockhash and signature count a
slot's entries give are unique, and the last blockhash is the hash of its last entry, a tick. -/
theorem bank_gives {r : Regime} {p : Bytes} {es : List Entry} {l l' : Bytes} {n n' : UInt64}
    (g : Gives r p es l n) (g' : Gives r p es l' n') :
    l = l' ∧ n = n' ∧ ∃ e, es.getLast? = some e ∧ e.isTick = true ∧ e.hash = l := by
  obtain ⟨⟨e, he, t, hh⟩, _⟩ := slot_last g.1
  exact ⟨g.2.1.trans g'.2.1.symm, UInt64.toNat_inj.1 (g.2.2.trans g'.2.2.symm), e, he, t,
    hh.trans g.2.1.symm⟩

/-- **The last blockhash binds the slot's mixins.** Two slots given from one 32-byte parent
blockhash, of the same structure, with the same last blockhash: the same hash and mixin at every
entry, or two SHA-256 inputs hashed along them collide. -/
theorem slot_binds {r r' : Regime} {p l : Bytes} {es es' : List Entry} {n n' : UInt64}
    (hp : p.length = 32) (g : Gives r p es l n) (g' : Gives r' p es' l n')
    (shape : Pointwise SameShape es es') :
    Pointwise Agree es es' ∨ Dsig.CollisionIn sha256 (chainInputs p es ++ chainInputs p es') := by
  have v : verify p es = true := by have := g.1; unfold SlotOk at this; simp_all
  have v' : verify p es' = true := by have := g'.1; unfold SlotOk at this; simp_all
  rcases chain_binds hp hp v v' shape (g.2.1.symm.trans g'.2.1) with ⟨_, a⟩ | c
  · exact .inl a
  · exact .inr c

/-! ## The signature tree -/

/-- Every SHA-256 input hashed while computing `level l`. -/
def levelInputs : List Bytes → List Bytes
  | [] => []
  | [a] => [1 :: (a ++ a)]
  | a :: b :: rest => (1 :: (a ++ b)) :: levelInputs rest

/-- Every SHA-256 input hashed while computing `root l`. -/
def rootInputs (l : List Bytes) : List Bytes :=
  if _h : l.length ≤ 1 then [] else levelInputs l ++ rootInputs (level l)
termination_by l.length
decreasing_by rw [level_length]; omega

/-- Every SHA-256 leaf input hashed by `items.map leafHash`. -/
def leafInputs (items : List Bytes) : List Bytes := items.map (0 :: ·)

/-- Every SHA-256 input hashed by `merkleRoot items`. -/
def merkleRootInputs (items : List Bytes) : List Bytes :=
  leafInputs items ++ rootInputs (items.map leafHash)

/-- **The root does not fix the number of leaves.** An odd level's last node is paired with
itself, so appending a copy of the last of three items keeps the root. -/
theorem merkleRoot_three_four (a b c : Bytes) : merkleRoot [a, b, c] = merkleRoot [a, b, c, c] := by
  have r3 : ∀ x y z : Bytes, root [x, y, z] = root (level [x, y, z]) := fun _ _ _ => by
    rw [root]; simp
  have r4 : ∀ x y z t : Bytes, root [x, y, z, t] = root (level [x, y, z, t]) := fun _ _ _ _ => by
    rw [root]; simp
  simp only [merkleRoot, List.map, r3, r4, level]

theorem level_mem_length {l : List Bytes} {x : Bytes} (h : x ∈ level l) : x.length = 32 := by
  induction l using level.induct with
  | case1 => simp [level] at h
  | case2 a => simp only [level, List.mem_singleton] at h; subst h; exact sha256_length _
  | case3 a b rest ih =>
    simp only [level, List.mem_cons] at h
    rcases h with rfl | h
    · exact sha256_length _
    · exact ih h

theorem nodeHash_inj {a b a' b' : Bytes} (ha : a.length = 32) (ha' : a'.length = 32)
    (h : nodeHash a b = nodeHash a' b') :
    (a = a' ∧ b = b') ∨ Dsig.CollisionIn sha256 [1 :: (a ++ b), 1 :: (a' ++ b')] :=
  (sha256_inj h).elim (fun e => .inl (List.append_inj (List.cons.inj e).2 (by rw [ha, ha'])))
    .inr

/-- One level of 32-byte nodes of equal length: the same nodes, or two SHA-256 inputs hashed for
the two levels collide. -/
theorem level_inj : ∀ {xs ys : List Bytes}, xs.length = ys.length → (∀ x ∈ xs, x.length = 32) →
    (∀ y ∈ ys, y.length = 32) → level xs = level ys →
    xs = ys ∨ Dsig.CollisionIn sha256 (levelInputs xs ++ levelInputs ys)
  | [], [], _, _, _, _ => .inl rfl
  | [a], [b], _, hx, hy, h => by
    simp only [level, List.cons.injEq, and_true] at h
    rcases nodeHash_inj (hx a (by simp)) (hy b (by simp)) h with ⟨e, _⟩ | c
    · exact .inl (by rw [e])
    · exact .inr c
  | a :: a' :: xs, b :: b' :: ys, len, hx, hy, h => by
    simp only [level, List.cons.injEq] at h
    rcases nodeHash_inj (hx a (by simp)) (hy b (by simp)) h.1 with ⟨e, e'⟩ | c
    · rcases level_inj (by simpa using len) (fun x m => hx x (by simp [m]))
          (fun y m => hy y (by simp [m])) h.2 with r | c
      · exact .inl (by rw [e, e', r])
      · refine .inr (c.mono fun q hq => ?_)
        simp only [levelInputs]
        rcases List.mem_append.1 hq with hq | hq
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ hq)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)
    · refine .inr (c.mono fun q hq => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      simp only [levelInputs]
      rcases hq with rfl | rfl
      · exact List.mem_append_left _ List.mem_cons_self
      · exact List.mem_append_right _ List.mem_cons_self
  | [], _ :: _, len, _, _, _ => by simp at len
  | _ :: _, [], len, _, _, _ => by simp at len
  | [_], _ :: _ :: _, len, _, _, _ => by simp at len
  | _ :: _ :: _, [_], len, _, _, _ => by simp at len

/-- Roots of two levels of 32-byte nodes of one length: the same nodes, or two SHA-256 inputs
hashed while computing the two roots collide. -/
theorem root_inj : ∀ (n : Nat) {xs ys : List Bytes}, xs.length = n → ys.length = n →
    (∀ x ∈ xs, x.length = 32) → (∀ y ∈ ys, y.length = 32) → root xs = root ys →
    xs = ys ∨ Dsig.CollisionIn sha256 (rootInputs xs ++ rootInputs ys)
  | n, xs, ys, lx, ly, hx, hy, h => by
    rw [root.eq_1 xs, root.eq_1 ys] at h
    by_cases small : n ≤ 1
    · simp only [lx, ly, small, ↓reduceDIte] at h
      match xs, ys, lx, ly with
      | [], [], _, _ => exact .inl rfl
      | [a], [b], _, _ => exact .inl (by simp only [List.headD_cons] at h; rw [h])
      | [], _ :: _, l, l' => simp at l l'; omega
      | _ :: _, [], l, l' => simp at l l'; omega
      | _ :: _ :: _, _, l, _ => simp at l; omega
      | _, _ :: _ :: _, _, l => simp at l; omega
    · simp only [lx, ly, small, ↓reduceDIte] at h
      have lt : (n + 1) / 2 < n := by omega
      have rx : rootInputs xs = levelInputs xs ++ rootInputs (level xs) := by
        rw [rootInputs.eq_1]; simp [lx, small]
      have ry : rootInputs ys = levelInputs ys ++ rootInputs (level ys) := by
        rw [rootInputs.eq_1]; simp [ly, small]
      rw [rx, ry]
      rcases root_inj ((n + 1) / 2) (by rw [level_length, lx]) (by rw [level_length, ly])
          (fun _ m => level_mem_length m) (fun _ m => level_mem_length m) h with e | c
      · rcases level_inj (lx.trans ly.symm) hx hy e with r | c
        · exact .inl r
        · refine .inr (c.mono fun q hq => ?_)
          rcases List.mem_append.1 hq with hq | hq
          · exact List.mem_append_left _ (List.mem_append_left _ hq)
          · exact List.mem_append_right _ (List.mem_append_left _ hq)
      · refine .inr (c.mono fun q hq => ?_)
        rcases List.mem_append.1 hq with hq | hq
        · exact List.mem_append_left _ (List.mem_append_right _ hq)
        · exact List.mem_append_right _ (List.mem_append_right _ hq)
termination_by n => n

theorem leaves_inj : ∀ {xs ys : List Bytes}, xs.map leafHash = ys.map leafHash →
    xs = ys ∨ Dsig.CollisionIn sha256 (leafInputs xs ++ leafInputs ys)
  | [], [], _ => .inl rfl
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases sha256_inj h.1 with e | c
    · rcases leaves_inj h.2 with r | c
      · exact .inl (by rw [(List.cons.inj e).2, r])
      · refine .inr (c.mono fun q hq => ?_)
        simp only [leafInputs, List.map_cons] at *
        rcases List.mem_append.1 hq with hq | hq
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ hq)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)
    · refine .inr (c.mono fun q hq => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      simp only [leafInputs, List.map_cons]
      rcases hq with rfl | rfl
      · exact List.mem_append_left _ List.mem_cons_self
      · exact List.mem_append_right _ List.mem_cons_self
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **Equal roots of equally many items.** The same items, or two SHA-256 inputs hashed in the
two signature trees collide. -/
theorem merkleRoot_inj {xs ys : List Bytes} (len : xs.length = ys.length)
    (h : merkleRoot xs = merkleRoot ys) :
    xs = ys ∨ Dsig.CollisionIn sha256 (merkleRootInputs xs ++ merkleRootInputs ys) := by
  have leaf : ∀ z ∈ List.map leafHash xs ++ List.map leafHash ys, z.length = 32 := by
    intro z m
    simp only [List.mem_append, List.mem_map] at m
    rcases m with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact sha256_length _
  rcases root_inj xs.length (List.length_map _) (by rw [List.length_map, len])
      (fun z m => leaf z (List.mem_append_left _ m)) (fun z m => leaf z (List.mem_append_right _ m))
      h with e | c
  · rcases leaves_inj e with r | c
    · exact .inl r
    · refine .inr (c.mono fun q hq => ?_)
      simp only [merkleRootInputs]
      rcases List.mem_append.1 hq with hq | hq
      · exact List.mem_append_left _ (List.mem_append_left _ hq)
      · exact List.mem_append_right _ (List.mem_append_left _ hq)
  · refine .inr (c.mono fun q hq => ?_)
    simp only [merkleRootInputs]
    rcases List.mem_append.1 hq with hq | hq
    · exact List.mem_append_left _ (List.mem_append_right _ hq)
    · exact List.mem_append_right _ (List.mem_append_right _ hq)

/-- Same structure, and the same number of signatures in each entry. -/
def SameCounts (e e' : Entry) : Prop :=
  SameShape e e' ∧ e.transactions.flatten.length = e'.transactions.flatten.length

/-- Keep each count with its entry. A slot total would miss a change of
Merkle tree shape at two compensating positions. -/
def Entry.counts (e : Entry) : Nat × Bool × Nat :=
  (e.numHashes, e.isTick, e.transactions.flatten.length)

theorem sameCounts_of_counts {e e' : Entry} (h : e.counts = e'.counts) : SameCounts e e' := by
  simp only [Entry.counts, Prod.mk.injEq] at h
  exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

theorem counts_of_check : ∀ {es es' : List Entry},
    (es.map Entry.counts == es'.map Entry.counts) = true → Pointwise SameCounts es es'
  | [], [], _ => .nil
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | e :: es, e' :: es', h => by
    simp only [beq_iff_eq, List.map_cons, List.cons.injEq] at h
    exact .cons (sameCounts_of_counts h.1) (counts_of_check (beq_iff_eq.mpr h.2))

/-- The same hash and the same signatures, in order. -/
def AgreeSigs (e e' : Entry) : Prop := e.hash = e'.hash ∧ e.transactions.flatten = e'.transactions.flatten

/-- Every SHA-256 input hashed by an entry's signature Merkle tree. -/
def entrySigInputs (e : Entry) : List Bytes :=
  if e.transactions = [] then [] else merkleRootInputs e.transactions.flatten

/-- Every SHA-256 input hashed across a slot's PoH chain and signature trees. -/
def slotSigInputs (p : Bytes) (es : List Entry) : List Bytes :=
  chainInputs p es ++ es.flatMap entrySigInputs

theorem agree_sigs {e e' : Entry} (sc : SameCounts e e') (a : Agree e e') :
    AgreeSigs e e' ∨ Dsig.CollisionIn sha256 (entrySigInputs e ++ entrySigInputs e') := by
  refine (?_ : e.transactions.flatten = e'.transactions.flatten ∨
      Dsig.CollisionIn sha256 (entrySigInputs e ++ entrySigInputs e')).elim
    (fun f => .inl ⟨a.1, f⟩) .inr
  have tick := sc.1.2
  have m := a.2
  simp only [Entry.mixin, mixinOf] at m
  by_cases t : e.transactions = []
  · have t' : e'.transactions = [] := by
      simpa [Entry.isTick, t] using tick.symm
    exact .inl (by rw [t, t'])
  · have t' : e'.transactions ≠ [] := fun t' => t (by simpa [Entry.isTick, t'] using tick)
    simp only [t, t', ↓reduceIte, Option.some.injEq, hashTransactions] at m
    simp only [entrySigInputs, t, t', ↓reduceIte]
    exact merkleRoot_inj sc.2 m

theorem pointwise_sigs : ∀ {es es' : List Entry}, Pointwise SameCounts es es' → Pointwise Agree es es' →
    Pointwise AgreeSigs es es' ∨
      Dsig.CollisionIn sha256 (es.flatMap entrySigInputs ++ es'.flatMap entrySigInputs)
  | [], [], .nil, .nil => .inl .nil
  | _ :: _, _ :: _, .cons sc scs, .cons a as => by
    rcases agree_sigs sc a with h | c
    · rcases pointwise_sigs scs as with r | c
      · exact .inl (.cons h r)
      · refine .inr (c.mono fun q hq => ?_)
        simp only [List.flatMap_cons]
        rcases List.mem_append.1 hq with hq | hq
        · exact List.mem_append_left _ (List.mem_append_right _ hq)
        · exact List.mem_append_right _ (List.mem_append_right _ hq)
    · refine .inr (c.mono fun q hq => ?_)
      simp only [List.flatMap_cons]
      rcases List.mem_append.1 hq with hq | hq
      · exact List.mem_append_left _ (List.mem_append_left _ hq)
      · exact List.mem_append_right _ (List.mem_append_left _ hq)

theorem pointwise_shape : ∀ {es es' : List Entry}, Pointwise SameCounts es es' → Pointwise SameShape es es'
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons sc scs => .cons sc.1 (pointwise_shape scs)

/-- **The last blockhash binds the slot's signatures.** Two slots given from one 32-byte parent
blockhash, of the same structure and the same number of signatures in each entry, with the same
last blockhash: the same hash and the same signatures at every entry, or two SHA-256 inputs
hashed in the two slots collide. The count per entry is part of the hypothesis because the root
does not fix it (`merkleRoot_three_four`). -/
theorem slot_binds_signatures {r r' : Regime} {p l : Bytes} {es es' : List Entry} {n n' : UInt64}
    (hp : p.length = 32) (g : Gives r p es l n) (g' : Gives r' p es' l n')
    (counts : Pointwise SameCounts es es') :
    Pointwise AgreeSigs es es' ∨ Dsig.CollisionIn sha256 (slotSigInputs p es ++ slotSigInputs p es') := by
  rcases slot_binds hp g g' (pointwise_shape counts) with a | c
  · rcases pointwise_sigs counts a with r | c
    · exact .inl r
    · refine .inr (c.mono fun q hq => ?_)
      simp only [slotSigInputs]
      rcases List.mem_append.1 hq with hq | hq
      · exact List.mem_append_left _ (List.mem_append_right _ hq)
      · exact List.mem_append_right _ (List.mem_append_right _ hq)
  · refine .inr (c.mono fun q hq => ?_)
    simp only [slotSigInputs]
    rcases List.mem_append.1 hq with hq | hq
    · exact List.mem_append_left _ (List.mem_append_left _ hq)
    · exact List.mem_append_right _ (List.mem_append_left _ hq)

/-! ## Known answers

`solana-merkle-tree` 4.5.0 `test_tree_from_many` (golden root over eleven words), and
`solana-entry` 4.5.0 `test_verify_tick_hash_count` (hashes per tick 10). -/

private def ascii (s : String) : Bytes := s.toUTF8.toList

#guard merkleRoot (["my", "very", "eager", "mother", "just", "served", "us", "nine", "pizzas",
    "make", "prime"].map ascii) ==
  PanZk.Passkey.beBytes 32 0xb40c847546fdceea166f927fc46c5ca33c3638236a36275c1346d3dffb84e1bc
#guard merkleRoot [ascii "test"] == leafHash (ascii "test")
#guard merkleRoot [] == zeroHash

private def tx (n : Nat) : Entry := ⟨n, [], [[]]⟩
private def tk (n : Nat) : Entry := ⟨n, [], []⟩

#guard tickHashCount 10 0 []
#guard !tickHashCount 10 10 []
#guard tickHashesOk 0 [tx (2 ^ 64 - 1)]
#guard !tickHashCount 10 0 [tk 9]
#guard tickHashCount 10 0 [tx 0, tk 10]
#guard !tickHashCount 9 0 [tx 0, tk 10]
#guard tickHashCount 10 0 [tx 9]
#guard !tickHashCount 10 0 [tk 0]
#guard !tickHashCount 10 0 [tx 10, tk 0]
#guard !tickHashCount 10 0 [tx 10, tk 1]
#guard !tickHashCount 10 0 [tx 10]
#guard tickHashCount 10 0 [tx 1, tk 9]

-- `next_hash` with `num_hashes` 0 and 1 for transactions, and ticks of 0 and 2 hashes
#guard nextHash zeroHash 0 [[]] == nextHash zeroHash 1 [[]]
#guard nextHash zeroHash 0 [] == zeroHash
#guard nextHash zeroHash 2 [] == sha256 (sha256 zeroHash)

end PanZk.Solana.Poh
