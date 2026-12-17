-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.StateHolds
import Dreggference.Evm.TxPlain

/-!
# A block's access log: every operation of a block body between two states, as words

A block body is Jaune's fold of `Body.step` over the pre-execution system calls, the
transactions, the withdrawals, the request calls and the access-list steps
(`Body.operations`, run by `Block.runBody`). This module states what it takes for that fold to be
one statement between the state before the block and the state after it, with every touched
account and storage slot read once before the block and written once after it.

**Views.** What a state trie holds of a state, key by key (`view`): at `.acct a` the account's
nonce, balance and code hash (`AcctW`; the storage root is a function of the slots), at
`.slot a x` the word of slot `x` of `a` (zero when absent). `holds_congr`: two states with one
view are held by the same tries, unless Keccak-256 has a collision.

**What an operation's statement exposes** (`OpStmt`): its reads and writes as `(key, word)` lists,
and a predicate on the block output before and after it (gas counters and the other non-state
parts of Jaune's `Body.Prefix`). Its one field `run`: for every prefix whose state has the read
words at the read keys and whose block output meets `pre`, `Body.step` succeeds, the output meets
`post`, and the view after is the view before updated by the writes (`upd`). This is a frame
condition: the operation changes nothing outside its writes, and what it writes depends on the
state only through its reads. `TxStmt` is the same for one transaction, stated on
`Transaction.run`; `TxStmt.op` makes it an `OpStmt`.

**The log.** `look cur k` is the last entry for `k` in a list of entries; a block's log is its
`before` entries (each touched key's word before the block) followed by every operation's writes
in order. `Stmts.Fits`: each operation's reads are what the log says at its position (the last
write before it, or the `before` entry), and each `post` gives the next `pre`.

* `fold_view`: such statements make Jaune's fold succeed, and the view after it is the view
  before updated by all writes in order.
* `runBody_view`: the same for `Block.runBody`, the whole body of a block.
* `upd_after`: the writes in order and the `after` entries (one per key, the last write) update a
  view the same way when the `after` entries are the log's last entries.

The trie side (openings of the touched keys once before the block, one write per touched key
after it) is `BlockTrie`.
-/

namespace Dreggference.Evm.BlockLog
open Jaune
open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.StateHolds
set_option autoImplicit false

/-! ## Views -/

/-- What the state trie holds of an account besides its storage: nonce, balance, code hash. -/
structure AcctW where
  nonce : Nat
  balance : Nat
  code : Raw
  deriving DecidableEq, Repr, Inhabited

def acctW (acc : Account) : AcctW := ⟨acc.nonce.toNat, acc.balance.toNat, kec acc.code.data.toList⟩

/-- The words of an empty account: no nonce, no balance, the hash of no code. -/
def emptyW : AcctW := ⟨0, 0, kec []⟩

/-- A key a block touches: an account's nonce, balance and code, or one storage slot. -/
inductive Key where
  | acct (a : Address)
  | slot (a : Address) (x : U256)
  deriving DecidableEq

/-- The account a key belongs to. -/
def Key.addr : Key → Address
  | .acct a => a
  | .slot a _ => a

/-- A key's word. -/
inductive Val where
  | acct (w : AcctW)
  | word (v : Nat)
  deriving DecidableEq

/-- What a state holds at every key. -/
def view (st : State) : Key → Val
  | .acct a => .acct (acctW (st.get a))
  | .slot a x => .word ((st.get a).storage.get x).toNat

/-- The last entry for `k`. -/
def look : List (Key × Val) → Key → Option Val
  | [], _ => none
  | e :: es, k => (look es k).or (if e.1 = k then some e.2 else none)

/-- A view updated by entries in order. -/
def upd (f : Key → Val) (ws : List (Key × Val)) : Key → Val := fun k => (look ws k).getD (f k)

theorem look_append (xs ys : List (Key × Val)) (k : Key) :
    look (xs ++ ys) k = (look ys k).or (look xs k) := by
  induction xs with
  | nil => simp [look]
  | cons x xs ih => simp only [List.cons_append, look, ih, Option.or_assoc]

theorem upd_append (f : Key → Val) (xs ys : List (Key × Val)) : upd f (xs ++ ys) = upd (upd f xs) ys := by
  funext k
  simp only [upd, look_append]
  cases look ys k <;> rfl

theorem upd_nil (f : Key → Val) : upd f [] = f := rfl

theorem look_none_of {ws : List (Key × Val)} {k : Key} (h : ∀ e ∈ ws, e.1 ≠ k) : look ws k = none := by
  induction ws with
  | nil => rfl
  | cons e es ih =>
    simp only [look, ih fun e' he' => h e' (List.mem_cons_of_mem _ he'), Option.none_or]
    simp [h e (List.mem_cons_self ..)]

theorem look_mem {ws : List (Key × Val)} {k : Key} {v : Val} (h : look ws k = some v) : (k, v) ∈ ws := by
  induction ws with
  | nil => cases h
  | cons e es ih =>
    simp only [look] at h
    cases hl : look es k with
    | some w => rw [hl] at h; cases h; exact List.mem_cons_of_mem _ (ih hl)
    | none =>
      rw [hl, Option.none_or] at h
      split at h
      · next he => cases h; rw [← he]; exact List.mem_cons_self ..
      · cases h

/-- When a view agrees with the log's entries, it agrees after both are updated by the same
writes. -/
theorem agree_append {f : Key → Val} {cur ws : List (Key × Val)}
    (h : ∀ k v, look cur k = some v → f k = v) :
    ∀ k v, look (cur ++ ws) k = some v → upd f ws k = v := by
  intro k v hk
  rw [look_append] at hk
  unfold upd
  cases hw : look ws k with
  | some w => rw [hw] at hk; cases hk; rfl
  | none => rw [hw, Option.none_or] at hk; exact h k v hk

/-- The writes in order and the `after` entries update a view the same way when `after` has the
log's last entry at every key, and the view agrees with `before`. -/
theorem upd_after {f : Key → Val} {before ws after : List (Key × Val)}
    (hb : ∀ k v, look before k = some v → f k = v)
    (ha : ∀ k, look (before ++ ws) k = look after k) : upd f ws = upd f after := by
  funext k
  have := ha k
  rw [look_append] at this
  unfold upd
  cases hw : look ws k with
  | some w => rw [hw] at this; rw [← this]; rfl
  | none =>
    rw [hw, Option.none_or] at this
    rw [← this]
    cases hbk : look before k with
    | none => rfl
    | some v => exact hb k v hbk

/-! ## Two states with one view -/

theorem code_eq_of_kec {c c' : ByteArray} (h : kec c.data.toList = kec c'.data.toList) (hc : ¬ Collision) :
    c = c' := by
  by_cases he : c.data.toList = c'.data.toList
  · rcases c with ⟨d⟩; rcases c' with ⟨d'⟩
    simp only at he
    rw [Array.toList_inj.mp he]
  · exact absurd ⟨_, _, he, h⟩ hc

theorem isEmpty_congr {x y : Account} (h : acctW x = acctW y) (hc : ¬ Collision) : x.isEmpty ↔ y.isEmpty := by
  simp only [acctW, AcctW.mk.injEq] at h
  obtain ⟨hn, hb, hk⟩ := h
  exact TxEnvelope.isEmpty_iff_fields (U256.toNat_inj _ _ hb) (UInt64.toNat_inj.mp hn) (code_eq_of_kec hk hc)

theorem acctW_empty_iff {x : Account} (hc : ¬ Collision) : x.isEmpty ↔ acctW x = emptyW := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hd : x.code.data.toList = [] := by
      rcases x with ⟨_, _, _, ⟨d⟩⟩
      apply List.eq_nil_of_length_eq_zero
      rw [Array.length_toList]; exact h1
    simp [acctW, emptyW, h2, h3, hd]; rfl
  · intro h
    simp only [acctW, emptyW, AcctW.mk.injEq] at h
    obtain ⟨hn, hb, hk⟩ := h
    have hcode : x.code = ByteArray.empty := code_eq_of_kec (c' := .empty) hk hc
    refine ⟨by rw [hcode]; rfl, UInt64.toNat_inj.mp hn, U256.toNat_inj _ _ (by rw [hb]; rfl)⟩

theorem storageTrie_congr {S : Node} {s s' : Storage} (h : ∀ x, (s.get x).toNat = (s'.get x).toNat)
    (hS : StorageTrie S s) : StorageTrie S s' :=
  ⟨hS.1, fun x => by rw [hS.2.1 x, h x], hS.2.2⟩

theorem storageRootOf_congr {s s' : Storage} {r : Raw} (h : ∀ x, (s.get x).toNat = (s'.get x).toNat)
    (hS : StorageRootOf s r) : StorageRootOf s' r := by
  obtain ⟨S, hS, rfl⟩ := hS
  exact ⟨S, storageTrie_congr h hS, rfl⟩

theorem acctHeld_congr {x y : Account} {v : Raw} (h : acctW x = acctW y)
    (hs : ∀ k, (x.storage.get k).toNat = (y.storage.get k).toNat) (hx : AcctHeld x v) : AcctHeld y v := by
  obtain ⟨r, hr, rfl⟩ := hx
  simp only [acctW, AcctW.mk.injEq] at h
  obtain ⟨hn, hb, hk⟩ := h
  exact ⟨r, storageRootOf_congr hs hr, by rw [hn, hb, hk]⟩

/-- **Two states with one view are held by the same tries**, unless Keccak-256 has a
collision. -/
theorem holds_congr {st st' : State} (h : view st = view st') (hc : ¬ Collision) {T : Node}
    (hT : Holds T st) : Holds T st' := by
  have ha : ∀ a, acctW (st.get a) = acctW (st'.get a) := fun a => by
    have := congrFun h (.acct a); simpa [view] using this
  have hs : ∀ a x, ((st.get a).storage.get x).toNat = ((st'.get a).storage.get x).toNat := fun a x => by
    have := congrFun h (.slot a x); simpa [view] using this
  refine ⟨hT.1, fun a he => ?_, fun a hne => ?_, hT.2.2.2⟩
  · have he' := (isEmpty_congr (ha a) hc).mpr he
    exact ⟨(hT.2.1 a he').1, storageTrie_congr (hs a) (hT.2.1 a he').2⟩
  · have hne' : ¬ (st.get a).isEmpty := fun h' => hne ((isEmpty_congr (ha a) hc).mp h')
    obtain ⟨v, hv, hav⟩ := hT.2.2.1 a hne'
    exact ⟨v, hv, acctHeld_congr (ha a) (hs a) hav⟩

#assert_std_axioms look_append upd_append upd_after holds_congr

/-! ## What an operation's statement exposes -/

/-- **An operation's statement**, as the block needs it: the words it reads and writes, and what
it needs of the block output before it (`pre`) and gives after it (`post`). `run`: unless
Keccak-256 has a collision, for every prefix whose state has the read words at the read keys and
whose block output meets `pre`, `Body.step` succeeds, the output after meets `post`, and the view
after is the view before updated by the writes. -/
structure OpStmt (block : BlockContext) (op : BodyOperation) where
  reads : List (Key × Val)
  writes : List (Key × Val)
  pre : BlockOutput → Prop
  post : BlockOutput → Prop
  run : ¬ Collision → ∀ p : Body.Prefix, (∀ e ∈ reads, view p.state e.1 = e.2) → pre p.toBlockOutput →
    ∃ p', Body.step block p op = .ok p' ∧ post p'.toBlockOutput ∧ view p'.state = upd (view p.state) writes

/-- **A transaction's statement**: as `OpStmt`, on Jaune's `Transaction.run`. This is what a
per-transaction circuit's theorem must give the block: the words it reads (its read set), the
words it writes (its write set), the block output it needs (the gas the block has used so far,
for admission) and the one it leaves, and the frame condition: nothing else of the state changes,
and what it writes depends on the state only through what it reads. -/
structure TxStmt (block : BlockContext) (tx : Jaune.Transaction) (index : Nat) where
  reads : List (Key × Val)
  writes : List (Key × Val)
  pre : BlockOutput → Prop
  post : BlockOutput → Prop
  run : ¬ Collision → ∀ (st : State) (bout : BlockOutput), (∀ e ∈ reads, view st e.1 = e.2) → pre bout →
    ∃ r out', Transaction.run block st bout tx index = .ok (r, out') ∧ post out' ∧
      view r.state = upd (view st) writes

/-- A transaction's statement is its operation's. -/
def TxStmt.op {block : BlockContext} {tx : Jaune.Transaction} {index : Nat} (s : TxStmt block tx index) :
    OpStmt block (.transaction tx index) where
  reads := s.reads
  writes := s.writes
  pre := s.pre
  post := s.post
  run := fun hc p hr hp => by
    obtain ⟨r, out', hrun, hpost, hv⟩ := s.run hc p.state p.toBlockOutput hr hp
    refine ⟨Body.Prefix.ofBlockOutput r.state out', ?_, hpost, hv⟩
    simp only [Body.step, Body.stepWith, hrun, bind, Except.bind, pure, Except.pure]

/-- Statements for a list of operations. -/
inductive Stmts (block : BlockContext) : List BodyOperation → Type
  | nil : Stmts block []
  | cons {op : BodyOperation} {ops : List BodyOperation} : OpStmt block op → Stmts block ops →
      Stmts block (op :: ops)

/-- Every write, in order. -/
def Stmts.writes {block : BlockContext} : {ops : List BodyOperation} → Stmts block ops → List (Key × Val)
  | _, .nil => []
  | _, .cons s ss => s.writes ++ ss.writes

/-- **The log fits the statements**: from the entries `cur` (the `before` entries, then the
writes so far) and a block output meeting `P`, each statement's `pre` holds, its reads are the
log's last entries at their keys, and the rest fit the log extended by its writes from its
`post`. -/
def Stmts.Fits {block : BlockContext} : {ops : List BodyOperation} → Stmts block ops →
    List (Key × Val) → (BlockOutput → Prop) → Prop
  | _, .nil, _, _ => True
  | _, .cons s ss, cur, P =>
    (∀ o, P o → s.pre o) ∧ (∀ e ∈ s.reads, look cur e.1 = some e.2) ∧ ss.Fits (cur ++ s.writes) s.post

/-! ## The fold -/

/-- **Operations with statements that fit the log run as one statement.** Unless Keccak-256 has
a collision: if the statements fit the log `cur` from `P`, and the prefix's output meets `P` and
its state agrees with `cur`'s entries, Jaune's fold of `Body.step` over the operations succeeds,
and the view after it is the view before updated by every write in order.

Who discharges the hypotheses: `hfit` is the block statement's consistency between operations
(each read is the last write before it, or the block's `before` entry; each `post` gives the next
`pre`); `hP` is the block output the fold starts from; `hcur` is the block's openings before it
(`BlockTrie`). -/
theorem fold_view {block : BlockContext} (hc : ¬ Collision) :
    ∀ {ops : List BodyOperation} (ss : Stmts block ops) (cur : List (Key × Val)) (P : BlockOutput → Prop)
      (p : Body.Prefix), ss.Fits cur P → P p.toBlockOutput →
      (∀ k v, look cur k = some v → view p.state k = v) →
      ∃ q, ops.foldlM (Body.step block) p = .ok q ∧ view q.state = upd (view p.state) ss.writes
  | _, .nil, _, _, p, _, _, _ => ⟨p, rfl, rfl⟩
  | _, .cons s ss, cur, P, p, hfit, hP, hcur => by
    obtain ⟨hpre, hreads, hrest⟩ := hfit
    obtain ⟨p', hstep, hpost, hv⟩ := s.run hc p (fun e he => hcur e.1 e.2 (hreads e he)) (hpre _ hP)
    have hcur' : ∀ k v, look (cur ++ s.writes) k = some v → view p'.state k = v := by
      rw [hv]; exact agree_append hcur
    obtain ⟨q, hq, hqv⟩ := fold_view hc ss (cur ++ s.writes) s.post p' hrest hpost hcur'
    refine ⟨q, ?_, ?_⟩
    · simp only [List.foldlM_cons, hstep, bind, Except.bind, hq]
    · rw [hqv, hv, Stmts.writes, upd_append]

/-- **A block body as one statement.** Unless Keccak-256 has a collision: for a block whose
transactions decode to `txs` under its fork's rules, statements for every operation of its body
(`Body.operations`: the pre-execution system calls, the transactions, the withdrawals, the
request calls, the access-list steps) that fit the log from its `before` entries, starting from
the empty block output, over a parent whose state agrees with the `before` entries: Jaune's
`Block.runBody` succeeds, and the view of the state after is the parent's updated by every write
in order.

Who discharges the hypotheses: `hdec` is the block's decoding (Jaune's own, run on the block);
`ss` are the operations' statements (`TxStmt.op` for transactions; `withdrawalsStmt` for
withdrawals; the system and request calls run the system contracts' code, whose statements are
the lifted contracts' like any transaction's); `hfit` and `hP` the block statement's
consistency; `hbefore` the openings before the block (`BlockTrie`). -/
theorem runBody_view {fork : Fork} {parent : BlockChain} {blk : Block} {txs : List Jaune.Transaction}
    (hdec : blk.transactions.mapM (decodeTransaction (initBlockContext fork parent blk.header).rules) = .ok txs)
    (ss : Stmts (initBlockContext fork parent blk.header)
      (Body.operations (initBlockContext fork parent blk.header) txs blk.ommers blk.withdrawals))
    (before : List (Key × Val)) (P : BlockOutput → Prop) (hfit : ss.Fits before P) (hP : P BlockOutput.init)
    (hbefore : ∀ k v, look before k = some v → view parent.state k = v) (hc : ¬ Collision) :
    ∃ q, Block.runBody fork parent blk = .ok q ∧ view q.state = upd (view parent.state) ss.writes := by
  obtain ⟨q, hq, hv⟩ := fold_view hc ss before P (Body.Prefix.init parent.state) hfit hP hbefore
  refine ⟨q, ?_, hv⟩
  rw [Block.runBody_eq_runStreaming]
  simp only [Body.runStreaming, hdec, bind, Except.bind, hq]

#assert_std_axioms fold_view runBody_view

/-! ## Consistency between operations, two ways

`Stmts.Fits` asks every read to be the log's last entry at its key. A block circuit can establish
that in two ways.

**(i) Wiring** (`Weth9BlockCircuit`'s way): the block's plan names, for each read, the log entry
it reads (`Source`): an entry with the read's key and no later entry with that key. The plan is
computed per block, outside the circuit, and fixes the circuit's shape; in the circuit the read
word *is* the source entry's word. `look_of_source`: a read wired to its source reads the log's
last entry.

**(ii) A read/write table**: every statement is a fixed template that publishes its accesses;
one block-level argument checks the trace of accesses as memory (`MemValid`: each read is the
current word, each write updates it). `fits_iff`: the statements fit the log exactly when their
access trace is valid memory and each `post` gives the next `pre`. `memValid_iff_keys`: the trace
is valid memory exactly when, for every key separately, its accesses in position order form a
chain from its `before` entry (`KeyChain`: each read is the word the previous access of that key
left). That per-key chain is what a table sorted by key and then position checks between
consecutive rows, and what a memory-checking argument (Twist, `Dsig.Piop.Twist`) guarantees per
address; which accesses form a key's rows is that argument's permutation, not the statements'. -/

/-- A read's source in the log: an entry with its key and word, and no later entry with that
key. -/
def Source (cur : List (Key × Val)) (e : Key × Val) (i : Nat) : Prop :=
  cur[i]? = some e ∧ ∀ j, i < j → ∀ f, cur[j]? = some f → f.1 ≠ e.1

theorem look_of_source : ∀ {cur : List (Key × Val)} {e : Key × Val} {i : Nat}, Source cur e i →
    look cur e.1 = some e.2
  | [], _, _, ⟨h, _⟩ => by simp at h
  | c :: cs, e, 0, ⟨h, hlast⟩ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [look, look_none_of fun f hf e' => by
      obtain ⟨j, hjf⟩ := List.mem_iff_getElem?.mp hf
      exact hlast (j + 1) (by omega) f (by simpa using hjf) e']
    simp
  | c :: cs, e, i + 1, ⟨h, hlast⟩ => by
    have := look_of_source (cur := cs) ⟨by simpa using h, fun j hj f hf => hlast (j + 1) (by omega) f (by simpa using hf)⟩
    rw [look, this]; rfl

/-- **(i) A wired block fits the log**: when every read of every statement has a source in the
log at its position (the block plan), and the statements' `pre`/`post` chain, the statements fit
the log. -/
def Stmts.Wired {block : BlockContext} : {ops : List BodyOperation} → Stmts block ops →
    List (Key × Val) → (BlockOutput → Prop) → Prop
  | _, .nil, _, _ => True
  | _, .cons s ss, cur, P =>
    (∀ o, P o → s.pre o) ∧ (∀ e ∈ s.reads, ∃ i, Source cur e i) ∧ ss.Wired (cur ++ s.writes) s.post

theorem Stmts.fits_of_wired {block : BlockContext} : ∀ {ops : List BodyOperation} (ss : Stmts block ops)
    (cur : List (Key × Val)) (P : BlockOutput → Prop), ss.Wired cur P → ss.Fits cur P
  | _, .nil, _, _, _ => trivial
  | _, .cons s ss, cur, P, h =>
    ⟨h.1, fun e he => by obtain ⟨i, hi⟩ := h.2.1 e he; exact look_of_source hi, ss.fits_of_wired _ _ h.2.2⟩

/-- The statements' accesses in order: each statement's reads and writes. -/
def Stmts.trace {block : BlockContext} : {ops : List BodyOperation} → Stmts block ops →
    List (List (Key × Val) × List (Key × Val))
  | _, .nil => []
  | _, .cons s ss => (s.reads, s.writes) :: ss.trace

/-- Each `post` gives the next `pre`, from `P`. -/
def Stmts.Chained {block : BlockContext} : {ops : List BodyOperation} → Stmts block ops →
    (BlockOutput → Prop) → Prop
  | _, .nil, _ => True
  | _, .cons s ss, P => (∀ o, P o → s.pre o) ∧ ss.Chained s.post

/-- **(ii) An access trace that is valid memory** over the entries `cur`: each read is the
current word at its key, each write updates it. -/
def MemValid (cur : List (Key × Val)) : List (List (Key × Val) × List (Key × Val)) → Prop
  | [] => True
  | (rs, ws) :: t => (∀ e ∈ rs, look cur e.1 = some e.2) ∧ MemValid (cur ++ ws) t

theorem Stmts.fits_iff {block : BlockContext} : ∀ {ops : List BodyOperation} (ss : Stmts block ops)
    (cur : List (Key × Val)) (P : BlockOutput → Prop), ss.Fits cur P ↔ MemValid cur ss.trace ∧ ss.Chained P
  | _, .nil, _, _ => by simp [Stmts.Fits, Stmts.trace, MemValid, Stmts.Chained]
  | _, .cons s ss, cur, P => by
    simp only [Stmts.Fits, Stmts.trace, MemValid, Stmts.Chained, ss.fits_iff]
    constructor
    · rintro ⟨hp, hr, hm, hc⟩; exact ⟨⟨hr, hm⟩, hp, hc⟩
    · rintro ⟨⟨hr, hm⟩, hp, hc⟩; exact ⟨hp, hr, hm, hc⟩

/-- One key's accesses, in position order: the words read, and the last word written. -/
def keyTrace (k : Key) (t : List (List (Key × Val) × List (Key × Val))) : List (List Val × Option Val) :=
  t.map fun (rs, ws) => ((rs.filter (·.1 = k)).map (·.2), look ws k)

theorem keyTrace_cons (k : Key) (rs ws : List (Key × Val)) (t : List (List (Key × Val) × List (Key × Val))) :
    keyTrace k ((rs, ws) :: t) = ((rs.filter (·.1 = k)).map (·.2), look ws k) :: keyTrace k t := rfl

/-- **One key's chain**: from its current word `c`, each access reads `c`, and its write (if any)
becomes the current word. -/
def KeyChain (c : Option Val) : List (List Val × Option Val) → Prop
  | [] => True
  | (rds, wr) :: t => (∀ v ∈ rds, c = some v) ∧ KeyChain (wr.or c) t

/-- **Valid memory is a chain per key.** -/
theorem memValid_iff_keys : ∀ (t : List (List (Key × Val) × List (Key × Val))) (cur : List (Key × Val)),
    MemValid cur t ↔ ∀ k, KeyChain (look cur k) (keyTrace k t)
  | [], _ => by simp [MemValid, keyTrace, KeyChain]
  | (rs, ws) :: t, cur => by
    rw [show MemValid cur ((rs, ws) :: t) ↔ (∀ e ∈ rs, look cur e.1 = some e.2) ∧ MemValid (cur ++ ws) t from
      Iff.rfl, memValid_iff_keys t (cur ++ ws)]
    simp only [keyTrace_cons, KeyChain, look_append]
    constructor
    · rintro ⟨hr, hm⟩ k
      refine ⟨fun v hv => ?_, hm k⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
      have hk := (List.mem_filter.mp he).2
      simp only [decide_eq_true_eq] at hk
      rw [← hk]; exact hr e (List.mem_filter.mp he).1
    · intro h
      refine ⟨fun e he => (h e.1).1 e.2 (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simp⟩, rfl⟩), fun k => (h k).2⟩

#assert_std_axioms look_of_source Stmts.fits_of_wired Stmts.fits_iff memValid_iff_keys

/-! ## A plain transfer's statement

`plainStmt`: the statement `TxPlain.plain_transfer` gives an EIP-1559 transfer with no call data
and no access list, as a `TxStmt`. It reads three accounts (the sender with no code, the
recipient with no code, the coinbase) and writes the same three; it needs the block's gas used so
far to be `G` and leaves `G + 21000`. The words it is built from are the plain-transfer circuit's
(`TxPlainCircuit`): the conditions below are that circuit's checks on them. -/

/-- The effective price of an EIP-1559 transaction. -/
def price (block : BlockContext) (prio maxFee : Nat) : Nat := min prio (maxFee - block.baseFeePerGas) + block.baseFeePerGas

theorem code_size_of_kec {acc : Account} (h : kec acc.code.data.toList = kec []) (hc : ¬ Collision) :
    acc.code.size = 0 := by
  rw [code_eq_of_kec (c' := .empty) h hc]; rfl

theorem kec_code_of_size {c : ByteArray} (h : c.size = 0) : kec c.data.toList = kec [] := by
  rcases c with ⟨d⟩
  have : d.toList = [] := List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; exact h)
  simp [this]

/-- **A plain transfer inhabits `TxStmt`.** Who discharges the hypotheses: `hrec` is the
signature (the `sidecar` lane's secp256k1 circuit); `htype`, `hdata` the block's decoding of the
transaction; the rest are the plain-transfer circuit's checks on the published words (admission,
fee caps, balances that fit, the recipient and coinbase left nonempty) and on the fork. -/
def plainStmt {block : BlockContext} {tx : Jaune.Transaction} {index : Nat} {prio maxFee : Nat}
    {snd t : Address} (G bs nt bt nc bc : Nat) (cc : Raw)
    (hfork : block.fork ≠ .amsterdam)
    (htype : tx.type = .eip1559 block.chainId prio maxFee (some t) [])
    (hdata : tx.data = []) (hrec : recoverSender block.chainId tx = .ok snd)
    (hblock : tx.gasLimit ≤ block.gasLimit - G)
    (hts : t ≠ snd) (hsc : snd ≠ block.coinbase) (htc : t ≠ block.coinbase)
    (hpre : ¬ block.rules.isPrecompile t)
    (hgas : 21000 ≤ tx.gasLimit) (hcap : ∀ m, block.rules.tx.maxGas = some m → tx.gasLimit ≤ m)
    (hnmax : tx.nonce ≠ UInt64.max) (hprio : prio ≤ maxFee) (hbase : block.baseFeePerGas ≤ maxFee)
    (hover : tx.gasLimit * maxFee ≤ U256.max.toNat) (hbal : tx.gasLimit * maxFee + tx.value ≤ bs)
    (htfit : bt + tx.value < 2 ^ 256)
    (hcfit : bc + 21000 * (price block prio maxFee - block.baseFeePerGas) < 2 ^ 256)
    (htne : ¬ (nt = 0 ∧ bt + tx.value = 0))
    (hcne : ¬ (nc = 0 ∧ bc + 21000 * (price block prio maxFee - block.baseFeePerGas) = 0 ∧ cc = kec [])) :
    TxStmt block tx index where
  reads := [(.acct snd, .acct ⟨tx.nonce.toNat, bs, kec []⟩), (.acct t, .acct ⟨nt, bt, kec []⟩),
    (.acct block.coinbase, .acct ⟨nc, bc, cc⟩)]
  writes := [(.acct snd, .acct ⟨tx.nonce.toNat + 1, bs - 21000 * price block prio maxFee - tx.value, kec []⟩),
    (.acct t, .acct ⟨nt, bt + tx.value, kec []⟩),
    (.acct block.coinbase, .acct ⟨nc, bc + 21000 * (price block prio maxFee - block.baseFeePerGas), cc⟩)]
  pre := fun o => o.blockGasUsed = G
  post := fun o => o.blockGasUsed = G + 21000
  run := fun hc st bout hr hG => by
    have rS : acctW (st.get snd) = ⟨tx.nonce.toNat, bs, kec []⟩ := by
      have := hr _ (List.mem_cons_self ..); simpa [view] using this
    have rT : acctW (st.get t) = ⟨nt, bt, kec []⟩ := by
      have := hr _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)); simpa [view] using this
    have rC : acctW (st.get block.coinbase) = ⟨nc, bc, cc⟩ := by
      have := hr _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))); simpa [view] using this
    simp only [acctW, AcctW.mk.injEq] at rS rT rC
    have hsg : block.rules.stateGas = none := TxEnvelope.stateGas_none block.fork hfork
    have hto : tx.type.to? = some t := by rw [htype]; rfl
    have hal : tx.accessList = [] := by unfold Transaction.accessList; rw [htype]; rfl
    have hauth : tx.authorizationList = [] := by unfold Transaction.authorizationList; rw [htype]
    have hbare := TxPlain.intrinsicGas_bare hsg hto hdata hal hauth
    have hbase21 : block.rules.gas.txBase = 21000 := TxPlain.txBase block.fork hfork
    have hadm := TxEnvelope.admit_eip1559 (index := index) (bout := bout) hsg htype rfl hrec
      (by rw [hG]; exact hblock) (by rw [hbare, hbase21]; exact hgas)
      (by rw [hbare, hbase21]; split <;> omega) hcap hnmax hprio hbase hover
      (UInt64.toNat_inj.mp rS.1) (by rw [rS.2.1]; exact hbal) (code_size_of_kec rS.2.2 hc)
    have hgu := TxPlain.plain_gasUsed (index := index) hfork hto hdata hal hauth hadm
    obtain ⟨r, out', hrun, hgs, hn', hb', hcode', _, htb', htn', htc', hcb', hcn', hcc', hoth, hstorage,
      _, _, hblk, _⟩ :=
      TxPlain.plain_transfer hsg hto hauth hpre hadm (code_size_of_kec rT.2.2 hc) hts hsc htc
    simp only at hgu hgs hn' hb' hcode' hcb' hblk hoth hstorage
    rw [hgu] at hb' hcb' hblk
    have hblob : TxEnvelope.blobFee block tx = 0 := by
      unfold TxEnvelope.blobFee; simp [Transaction.isEip4844, htype]
    rw [hblob] at hb'
    refine ⟨r, out', hrun, by rw [hblk, hG], ?_⟩
    have hnonce' : (r.state.get snd).nonce.toNat = tx.nonce.toNat + 1 := by
      rw [hn', UInt64.toNat_add]
      have := tx.nonce.toNat_lt_size
      have hne : tx.nonce.toNat ≠ 2 ^ 64 - 1 := fun h => hnmax (UInt64.toNat_inj.mp (by rw [h]; rfl))
      show (tx.nonce.toNat + 1) % 2 ^ 64 = _
      rw [Nat.mod_eq_of_lt (by have : UInt64.size = 2 ^ 64 := rfl; omega)]
    have htbal : (r.state.get t).balance.toNat = bt + tx.value := by
      rw [htb', ← rT.2.1]; exact U256.toNat_add_toU256_of_lt (by rw [rT.2.1]; exact htfit)
    have hcbal : (r.state.get block.coinbase).balance.toNat =
        bc + 21000 * (price block prio maxFee - block.baseFeePerGas) := by
      rw [hcb', ← rC.2.1, show (min prio (maxFee - block.baseFeePerGas) + block.baseFeePerGas) =
        price block prio maxFee from rfl]
      exact U256.toNat_add_toU256_of_lt (by rw [rC.2.1]; exact hcfit)
    have hsbal : (r.state.get snd).balance.toNat = bs - 21000 * price block prio maxFee - tx.value := by
      rw [hb', rS.2.1]; rfl
    -- the three accounts are left nonempty, so they keep their storage
    have hsE : ¬ (r.state.get snd).isEmpty := fun h => TxEnvelope.nonce_succ_ne_zero hnmax (hn' ▸ h.2.1)
    have htE : ¬ (r.state.get t).isEmpty := fun h => htne ⟨by rw [← rT.1, ← htn', h.2.1]; rfl,
      by rw [← htbal, h.2.2]; rfl⟩
    have hcE : ¬ (r.state.get block.coinbase).isEmpty := fun h => hcne ⟨by rw [← rC.1, ← hcn', h.2.1]; rfl,
      by rw [← hcbal, h.2.2]; rfl, by rw [← rC.2.2, ← hcc']; exact kec_code_of_size h.1⟩
    have hne := And.intro hts (And.intro hsc (And.intro htc (And.intro (Ne.symm hts) (And.intro (Ne.symm hsc)
      (Ne.symm htc)))))
    funext k
    cases k with
    | acct a =>
      by_cases hac : a = block.coinbase
      · subst hac
        simp [view, upd, look, acctW, hne, hcn', hcbal, hcc', rC.2.2, rC.1]
      by_cases hat : a = t
      · subst hat
        simp [view, upd, look, acctW, hne, hac, htn', htbal, htc', rT.2.2, rT.1]
      by_cases has : a = snd
      · subst has
        simp [view, upd, look, acctW, hne, hac, hat, hnonce', hsbal, hcode', rS.2.2]
      · simp [view, upd, look, Ne.symm hac, Ne.symm hat, Ne.symm has, hoth a has hat hac]
    | slot a x =>
      have hst : (r.state.get a).storage = (st.get a).storage := by
        by_cases hac : a = block.coinbase
        · subst hac; exact hstorage _ hcE
        by_cases hat : a = t
        · subst hat; exact hstorage _ htE
        by_cases has : a = snd
        · subst has; exact hstorage _ hsE
        · rw [hoth a has hat hac]
      simp [view, upd, look, hst]

/-! ### A recorded plain transfer meets `plainStmt`'s conditions

Transaction 24 of mainnet block 26651203 (`consensus/ethcap/mainnet/26651203`; its words as
`evm-block-access` prints them): an EIP-1559 transfer of 0.0477 ether with no call data, on BPO2.
Its signature recovers to the recorded sender, every condition of `plainStmt` holds on the
words of the three accounts before it and the block gas used before it, and Jaune's run on a
state with those words writes `plainStmt`'s words. -/

def recBlock : BlockContext :=
  { fork := .bpo2, chainId := 1, gasLimit := 60000000, blockHashes := []
    coinbase := 0x396343362be2a4da1ce0c1c210945346fb82aa49, number := 26651203
    baseFeePerGas := 376532539, timestamp := 0, prevRandao := 0, excessBlobGas := 0
    parentBeaconBlockRoot := 0 }

def recRaw : Bytes := TxEnvelope.hexBytes
  "02f874018302d7fb849502f90084b5920ce982520894f5edc0c3d663e3e8248ed2c43bcb38700164704087010f88d56cd07580c001a09a45c197e43db8bfcd18afd484e775b86e5357500b0f9729dd6c3ede74663ef2a01c8a0d6d2165efedf2b0934260f9eaaf29a79f2f0b840eb19ae26ca821c24e59"

def recSender : Address := 0x6928f3e126dbac9923d52300fdef714b280b305c
def recRecipient : Address := 0xf5edc0c3d663e3e8248ed2c43bcb387001647040

/-- The three accounts with the recorded words before the transaction (their storage is empty
in the recording: all three have no code). -/
def recState : State :=
  (((∅ : State).set recSender ⟨186363, (43190284150614418033 : Nat).toU256, .empty, .empty⟩).set recRecipient
    ⟨162, (301778168070679 : Nat).toU256, .empty, .empty⟩).set recBlock.coinbase
    ⟨1142103, (4965055333388592231 : Nat).toU256, .empty, .empty⟩

-- plainStmt's conditions on transaction 24's words: G = 2643048 is the block gas used before it,
-- bs, nt, bt, nc, bc the recorded words, the coinbase's code hash that of no code.
#guard match Bytes.toExceptTransaction recRaw with
  | .ok tx =>
    match tx.type with
    | .eip1559 cid prio maxFee (some t) al =>
      let G := 2643048
      let bs := 43190284150614418033
      let nt := 162
      let bt := 301778168070679
      let nc := 1142103
      let bc := 4965055333388592231
      let p := price recBlock prio maxFee
      cid == recBlock.chainId && al.isEmpty && tx.data.isEmpty && t == recRecipient &&
      (match recoverSender recBlock.chainId tx with | .ok s => s == recSender | .error _ => false) &&
      decide (tx.gasLimit ≤ recBlock.gasLimit - G) && t != recSender && recSender != recBlock.coinbase &&
      t != recBlock.coinbase && !(decide (recBlock.rules.isPrecompile t)) && decide (21000 ≤ tx.gasLimit) &&
      (match recBlock.rules.tx.maxGas with | some m => decide (tx.gasLimit ≤ m) | none => true) &&
      tx.nonce != UInt64.max && tx.nonce.toNat == 186363 && decide (prio ≤ maxFee) &&
      decide (recBlock.baseFeePerGas ≤ maxFee) && decide (tx.gasLimit * maxFee ≤ U256.max.toNat) &&
      decide (tx.gasLimit * maxFee + tx.value ≤ bs) && decide (bt + tx.value < 2 ^ 256) &&
      decide (bc + 21000 * (p - recBlock.baseFeePerGas) < 2 ^ 256) &&
      !(nt == 0 && bt + tx.value == 0) && nc != 0
    | _ => false
  | .error _ => false

-- Jaune's run on the recorded words gives plainStmt's writes: the sender's nonce and balance,
-- the recipient's balance, the coinbase's balance.
#guard match Bytes.toExceptTransaction recRaw with
  | .ok tx =>
    match tx.type, Transaction.run recBlock recState BlockOutput.init tx 0 with
    | .eip1559 _ prio maxFee _ _, .ok (r, out) =>
      let p := price recBlock prio maxFee
      (r.state.get recSender).nonce.toNat == 186364 &&
      (r.state.get recSender).balance.toNat == 43190284150614418033 - 21000 * p - tx.value &&
      (r.state.get recRecipient).balance.toNat == 301778168070679 + tx.value &&
      (r.state.get recBlock.coinbase).balance.toNat ==
        4965055333388592231 + 21000 * (p - recBlock.baseFeePerGas) &&
      out.blockGasUsed == 21000
    | _, _ => false
  | .error _ => false

/-! ## Withdrawals

`withdrawalsStmt`: Jaune's withdrawals step (`processWithdrawalsState`: each withdrawal's amount
in gwei credited to its address, in order) as an `OpStmt`. It reads each withdrawal's account
and writes its balance after each credit; it needs nothing of the block output and keeps any
predicate the withdrawals step does not disturb. -/

theorem acctW_withBalance (x : Account) (v : U256) :
    acctW (x.withBalance v) = { acctW x with balance := v.toNat } := by
  simp only [acctW, Account.withBalance]

/-- An account's balance after one withdrawal's credit, as Jaune computes it. -/
def wdBal (x : AcctW) (w : Withdrawal) : Nat := (Nat.toU256 x.balance + w.amount * (10 ^ 9).toU256).toNat

/-- The accounts' words after each withdrawal, in order. -/
def wdWrites (cur : Address → AcctW) : List Withdrawal → List (Key × Val)
  | [] => []
  | w :: ws =>
    (.acct w.address, .acct { cur w.address with balance := wdBal (cur w.address) w }) ::
      wdWrites (fun a => if a = w.address then { cur w.address with balance := wdBal (cur w.address) w }
        else cur a) ws

/-- Every credit leaves a nonzero balance (so no credited account is left empty). -/
def WdOk (cur : Address → AcctW) : List Withdrawal → Prop
  | [] => True
  | w :: ws => wdBal (cur w.address) w ≠ 0 ∧
      WdOk (fun a => if a = w.address then { cur w.address with balance := wdBal (cur w.address) w } else cur a) ws

theorem view_processWithdrawals : ∀ (ws : List Withdrawal) (cur : Address → AcctW) (st : State),
    WdOk cur ws → (∀ w ∈ ws, acctW (st.get w.address) = cur w.address) →
    view (processWithdrawalsState st ws) = upd (view st) (wdWrites cur ws)
  | [], _, _, _, _ => rfl
  | w :: ws, cur, st, ⟨hne, hok⟩, hr => by
    have hw := hr w (List.mem_cons_self ..)
    let x' : AcctW := { cur w.address with balance := wdBal (cur w.address) w }
    have hacc : ¬ ((st.get w.address).withBalance ((st.get w.address).balance + w.amount * (10 ^ 9).toU256)).isEmpty :=
      fun h => hne (by
        have h3 : (st.get w.address).balance + w.amount * (10 ^ 9).toU256 = 0 := h.2.2
        rw [← hw]; simp only [wdBal, acctW, toU256_toNat]; rw [h3]; rfl)
    let st1 := st.addBalance w.address (w.amount * (10 ^ 9).toU256)
    have hget : ∀ b, st1.get b = if b = w.address then
        (st.get w.address).withBalance ((st.get w.address).balance + w.amount * (10 ^ 9).toU256) else st.get b := by
      intro b; rw [TxEnvelope.get_addBalance]; split
      · exact TxEnvelope.clearIfEmpty_of_not_isEmpty hacc
      · rfl
    have hx : acctW (st1.get w.address) = x' := by
      have hb : wdBal (cur w.address) w = ((st.get w.address).balance + w.amount * (10 ^ 9).toU256).toNat := by
        unfold wdBal; rw [← hw]; unfold acctW; dsimp only; rw [toU256_toNat]
      show acctW (st1.get w.address) = { cur w.address with balance := wdBal (cur w.address) w }
      rw [hget, if_pos rfl, acctW_withBalance, hw, hb]
    have h1 : view st1 = upd (view st) [(.acct w.address, .acct x')] := by
      funext k
      cases k with
      | acct a =>
        by_cases ha : a = w.address
        · subst ha; simp [view, upd, look, hx]
        · simp [view, upd, look, hget, ha, Ne.symm ha]
      | slot a x =>
        by_cases ha : a = w.address
        · subst ha; simp [view, upd, look, hget, Account.withBalance]
        · simp [view, upd, look, hget, ha]
    have hr1 : ∀ w' ∈ ws, acctW (st1.get w'.address) =
        (fun a => if a = w.address then x' else cur a) w'.address := by
      intro w' hw'
      show acctW (st1.get w'.address) = if w'.address = w.address then x' else cur w'.address
      by_cases ha : w'.address = w.address
      · rw [if_pos ha, ha, hx]
      · rw [if_neg ha, hget, if_neg ha]; exact hr w' (List.mem_cons_of_mem _ hw')
    show view (processWithdrawalsState st1 ws) = _
    rw [view_processWithdrawals ws _ st1 hok hr1, h1, wdWrites, ← upd_append]
    rfl

/-- **The withdrawals step inhabits `OpStmt`.** For any predicate `Q` on the block output that
the withdrawals step does not disturb (it changes only the withdrawals trie and the access-list
builder). Who discharges `hok`: the block statement's check that every credit leaves a nonzero
balance (every mainnet withdrawal credits a positive amount below the supply). -/
def withdrawalsStmt (block : BlockContext) (ws : List Withdrawal) (index : Nat) (cur : Address → AcctW)
    (hok : WdOk cur ws) (Q : BlockOutput → Prop)
    (hQ : ∀ o tr bal, Q o → Q { o with withdrawalsTrie := tr, blockAccessListBuilder := bal }) :
    OpStmt block (.withdrawals ws index) where
  reads := ws.map fun w => (.acct w.address, .acct (cur w.address))
  writes := wdWrites cur ws
  pre := Q
  post := Q
  run := fun _ p hr hQp => by
    refine ⟨_, rfl, hQ _ _ _ hQp, ?_⟩
    refine view_processWithdrawals ws cur p.state hok fun w hw => ?_
    have := hr _ (List.mem_map_of_mem (f := fun w => (Key.acct w.address, Val.acct (cur w.address))) hw)
    simpa [view] using this

#assert_std_axioms plainStmt view_processWithdrawals withdrawalsStmt

end Dreggference.Evm.BlockLog
