-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.WhirOrderGate
import Dreggference.Evm.Erc8551Meaning
import Dreggference.Finality.MarketBridge
import PanZk.Zkvm.SolanaSquaredBook.Boundary
import PanZk.Zkvm.SolanaSquaredBook.Mempool

/-!
# A queue on an EVM chain that a Solana vault has to take from

A holder whom nobody on Solana serves, neither the nodes of the ledger nor the validators, sends what it wants done to a contract on Ethereum, Base or Robinhood Chain.
The vault's rule is that no batch settles unless it opens that contract's storage in a recent final block and takes every entry there that is over its time.

1. **The contract** (`inbox`). `force(kind, recipient, payload)`: anybody, for nothing but gas. An entry is a trade or a pocket's exit, the hash of the payload, an address on
   this chain and a time. The payload is in the call data, so whoever has the chain can carry the entry out. Entry `i` is in the words `8 (i + 1) + 0 … 3`, and the first of them is
   `keccak256(chain before ‖ i ‖ kind, recipient ‖ hash ‖ time)`; word 4 has how many there are. No slot is the hash of a key.
   The time is the later of the block time and `gap` seconds after the previous entry (after zero for the first entry).
   Without a gap whoever sends more than a batch takes stops the vault
   (`tooth_many_entries_stop_a_vault_without_gaps`).
   * `forcedInbox_refines`: a finishing call of the compiled bytes appends one entry, or changes nothing. `later_grows`: no entry is ever changed or removed.
2. **The rule** in `Settles` uses the vault as the step book instance. The batch opens its records root as the commitment
   of the account fixed at enrollment. It shows the length and the chain's hash at its cursor in block `b`
   (`MarketAccount.Evidence`). That block is at or before the settlement time and no older than `lag`. The first omitted entry is no older than `window`.
   * `no_batch_leaves_it_behind`: from `max lag window` after an entry's time every batch that settles has taken it.
   * Apart from a hash clash, `any_l1_forces_inclusion_or_crosschain_exit` gives an indexed answer from the settling batch or
     a freeze once the lease and wind-out delay are over. Escape requires a backed ledger and authorization for an amount still there.
   * `exit_pays_the_recipient` applies when the funded order's escrow call succeeds with the record of the indexed answer.
     The ether the escrow sends to the entry's recipient comes from the maker's deposit. The answer alone cannot fund a payout.
   * `tooth_a_silent_chain_stops_the_vault`: the price. Without a recent final block of the chain nothing settles. For a rollup `lag` has to be longer than it takes the rollup to have
     a block final on Ethereum, which is days.
3. **Who carries an entry** (`relay`). An entry that its signers signed whole goes in by whoever sends it, through whichever program, with one result
   (`caller_agnostic_forwarder_relay_sound`), and a carrier changes nothing of it (`relayer_cannot_divert_or_tamper`).
   The local `seal` model checks signer presence. Changing the refund address and sealed data preserves that check and changes the resulting port and mempool transitions (`tooth_a_forwarder_with_a_signers_word_sends_what_it_likes`).
-/

namespace Dreggference.Evm.ForcedInclusionInbox

open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551 Dreggference.Evm.Erc8551.Gate
open Dreggference.Evm.OrderEscrow (at_)
open Dreggference.Evm.WhirOrderGate (at_lt wp_ite_set slot_congr climbs)
open Dreggference.Evm.P3WideTimes (word word_length toNat_word)
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked Dg Broken Native Port Vault Acts Since Moves Takes Under DoneUnder port_reached no_permanent_lock_under_dead_committee)
open Solana.MarketAccount (Followed Evidence evmKeccak)
set_option autoImplicit false

/-! ## 1. The contract -/

/-- What an inbox is deployed with: the seconds between the times of two entries, at least. -/
structure Params where
  gap : Nat
  small : gap < 2 ^ 64

namespace Sel
/-- `force(uint256,address,bytes)`. -/
def force : Nat := 0xb3c34f3d
/-- `head()`. -/
def head : Nat := 0x8f7dcfa3
end Sel

/-- `Forced(uint256,address,uint256,bytes32,uint256,bytes32)`: number, recipient; kind, hash of the payload, time, chain. -/
def topic : Nat := 0xc3d51b2182c6a353c4dbfe207a39fac6433300032d9c88d8f489f317377c43dc

/-- The word `j` of the row after `n` entries. -/
def cell (n : Exp) (j : Nat) : Exp := shl n 3 + .lit j

/-- Write the entry whose number is in `v 1`: its chain in `v 5`, time in `v 3`, kind and recipient in `v 6`, payload's hash in `v 2`, at the row in `v 7`. -/
def storesC : Cmd := .block [
  .sstore (v 7) (v 5),
  .sstore (v 7 + 1) (v 3),
  .sstore (v 7 + 2) (v 6),
  .sstore (v 7 + 3) (v 2),
  .sstore 4 (v 1 + 1),
  .log (.ofList [.lit topic, v 1, .cd 36]) (.ofList [.cd 4, v 2, v 3, v 5]),
  .ret (.ofList [v 1, v 5, v 3])]

def forceC (p : Params) : Cmd := .block [
  .require (.isz (.env .value)) 6,
  .require (eq (.cd 68) 96) 1,
  .require (.cd 4) 2,
  .require (lt (.cd 4) 3) 2,
  .require (.cd 36) 3,
  .require (lt (.cd 36) (.lit (2 ^ 160))) 3,
  .set 4 (.cd 100),
  .require (v 4) 4,
  .require (lt (v 4) (.lit (2 ^ 16))) 4,
  .require (le (132 + v 4) (.env .cdsize)) 1,
  .set 1 (.sload 4),
  .require (lt (v 1) (.lit (2 ^ 64))) 5,
  .set 2 (.hashCd 132 (v 4)),
  .set 3 (.sload (cell (v 1) 1) + .lit p.gap),
  .ite (lt (v 3) now) (.set 3 now) (.set 3 (v 3)),
  .require (lt (v 3) (.lit (2 ^ 64))) 5,
  .set 6 (shl (.cd 4) 160 + .cd 36),
  .set 5 (.hash 160 (.ofList [.sload (cell (v 1) 0), v 1, v 6, v 2, v 3])),
  .set 7 (cell (v 1 + 1) 0),
  storesC]

def headC : Cmd := .block [
  .require (.isz (.env .value)) 6,
  .set 1 (.sload 4),
  .ret (.ofList [v 1, .sload (cell (v 1) 0)])]

def inbox (p : Params) : Cmd := .seq (.set 0 (shr (.cd 0) 224)) (dispatch [(Sel.force, forceC p), (Sel.head, headC)])

theorem inbox_ok (p : Params) : (inbox p).ok = true := rfl

/-- The inbox with a gap of twelve seconds has bytes. -/
theorem inbox_compiles : (inbox ⟨12, by decide⟩).prog.compile.isOk = true := by decide +kernel

/-- What compiles is no longer than a contract may be. -/
theorem inbox_fits {p : Params} {code : ByteArray} (h : (inbox p).prog.compile = .ok code) : code.size ≤ maxCodeSize := by
  unfold EvmProg.compile at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i le
        cases h
        have := Nat.le_of_not_lt le
        simp only [ByteArray.size, List.size_toArray, List.length_append, List.length_cons] at this ⊢
        omega

/-! ### Entries -/

inductive Kind where
  | trade
  | pocketExit
  deriving DecidableEq, Repr

def Kind.code : Kind → Nat
  | .trade => 1
  | .pocketExit => 2

/-- An entry: what is to be done, an address on the inbox's chain, the hash of the payload, and the time from which it waits. -/
structure Entry where
  kind : Kind
  recipient : Nat
  digest : Nat
  time : Nat
  deriving DecidableEq, Repr

/-- The word that has the kind and the recipient. -/
def Entry.who (e : Entry) : Nat := e.kind.code * 2 ^ 160 + e.recipient

/-- A payload of a length accepted by the contract, hashing to the stored digest. -/
def Entry.Payload (e : Entry) (b : Bytes) : Prop :=
  0 < b.length ∧ b.length < 2 ^ 16 ∧ keccakNat b = e.digest

structure Entry.Fits (e : Entry) : Prop where
  someone : e.recipient ≠ 0
  recipient : e.recipient < 2 ^ 160
  digest : e.digest < 2 ^ 256
  time : e.time < 2 ^ 64
  payload : ∃ b, e.Payload b

theorem Entry.who_lt {e : Entry} (f : e.Fits) : e.who < 2 ^ 256 := by
  have := f.recipient
  unfold Entry.who
  cases e.kind <;> simp only [Kind.code] <;> omega

theorem Entry.who_inj {e f : Entry} (he : e.Fits) (hf : f.Fits) (h : e.who = f.who) : e.kind = f.kind ∧ e.recipient = f.recipient := by
  obtain ⟨k, r, d, t⟩ := e
  obtain ⟨k', r', d', t'⟩ := f
  have a : r < 2 ^ 160 := he.recipient
  have b : r' < 2 ^ 160 := hf.recipient
  have h : k.code * 2 ^ 160 + r = k'.code * 2 ^ 160 + r' := h
  cases k <;> cases k' <;> simp only [Kind.code] at h
  · exact ⟨rfl, by show r = r'; omega⟩
  · omega
  · omega
  · exact ⟨rfl, by show r = r'; omega⟩

/-- What is hashed for the entry with the number `n`, after the chain `prev`. -/
def link (prev n : Nat) (e : Entry) : Bytes := abi [prev, n, e.who, e.digest, e.time]

/-- The chain after some entries, from the chain `c` after `n`. -/
def chainFrom (c n : Nat) : List Entry → Nat
  | [] => c
  | e :: l => chainFrom (keccakNat (link c n e)) (n + 1) l

/-- What was hashed for them. -/
def linksFrom (c n : Nat) : List Entry → List Bytes
  | [] => []
  | e :: l => link c n e :: linksFrom (keccakNat (link c n e)) (n + 1) l

def chainOf (es : List Entry) : Nat := chainFrom 0 0 es
def linksOf (es : List Entry) : List Bytes := linksFrom 0 0 es

theorem keccak_lt (b : Bytes) : keccakNat b < 2 ^ 256 := U256.toNat_lt _

theorem chainFrom_append (m : List Entry) : ∀ (l : List Entry) (c n : Nat), chainFrom c n (l ++ m) = chainFrom (chainFrom c n l) (n + l.length) m
  | [], _, _ => rfl
  | e :: l, c, n => by
    simp only [List.cons_append, chainFrom, List.length_cons]
    rw [chainFrom_append m l, show n + 1 + l.length = n + (l.length + 1) by omega]

theorem linksFrom_append (m : List Entry) : ∀ (l : List Entry) (c n : Nat), linksFrom c n (l ++ m) = linksFrom c n l ++ linksFrom (chainFrom c n l) (n + l.length) m
  | [], _, _ => rfl
  | e :: l, c, n => by
    simp only [List.cons_append, chainFrom, linksFrom, List.length_cons]
    rw [linksFrom_append m l, show n + 1 + l.length = n + (l.length + 1) by omega]

theorem chainOf_snoc (es : List Entry) (e : Entry) : chainOf (es ++ [e]) = keccakNat (link (chainOf es) es.length e) := by
  unfold chainOf
  rw [chainFrom_append, Nat.zero_add]; rfl

theorem linksOf_snoc (es : List Entry) (e : Entry) : linksOf (es ++ [e]) = linksOf es ++ [link (chainOf es) es.length e] := by
  unfold linksOf chainOf
  rw [linksFrom_append, Nat.zero_add]; rfl

theorem snoc {α : Type} : ∀ l : List α, l = [] ∨ ∃ L b, l = L ++ [b]
  | [] => .inl rfl
  | a :: l => .inr (by
    rcases snoc l with rfl | ⟨L, b, rfl⟩
    · exact ⟨[], a, rfl⟩
    · exact ⟨a :: L, b, rfl⟩)

theorem chainOf_lt (es : List Entry) : chainOf es < 2 ^ 256 := by
  rcases snoc es with rfl | ⟨l, e, rfl⟩
  · exact Nat.two_pow_pos 256
  · rw [chainOf_snoc]; exact keccak_lt _

/-- Two byte strings, one that was hashed for `l` and one for `m`, with one hash. -/
def LinkClash (l m : List Entry) : Prop := ∃ x ∈ linksOf l, ∃ y ∈ linksOf m, x ≠ y ∧ keccakNat x = keccakNat y

theorem LinkClash.mono {l m : List Entry} (h : LinkClash l m) (l' m' : List Entry) : LinkClash (l ++ l') (m ++ m') := by
  obtain ⟨x, hx, y, hy, r⟩ := h
  refine ⟨x, ?_, y, ?_, r⟩
  · unfold linksOf; rw [linksFrom_append]; exact List.mem_append_left _ hx
  · unfold linksOf; rw [linksFrom_append]; exact List.mem_append_left _ hy

/-- **A chain of a length is of one list of entries**, or two of the byte strings hashed for the two have one hash. -/
theorem chain_binds : ∀ (n : Nat) (l m : List Entry), l.length = n → m.length = n → (∀ e ∈ l, e.Fits) → (∀ e ∈ m, e.Fits) → n < 2 ^ 256 →
    chainOf l = chainOf m → l = m ∨ LinkClash l m
  | 0, l, m, hl, hm, _, _, _, _ => .inl ((List.length_eq_zero_iff.1 hl).trans (List.length_eq_zero_iff.1 hm).symm)
  | n + 1, l, m, hl, hm, fl, fm, small, h => by
    rcases snoc l with rfl | ⟨l, e, rfl⟩
    · simp at hl
    rcases snoc m with rfl | ⟨m, f, rfl⟩
    · simp at hm
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl hm
    have he := fl e (by simp)
    have hf := fm f (by simp)
    rw [chainOf_snoc, chainOf_snoc] at h
    by_cases q : link (chainOf l) l.length e = link (chainOf m) m.length f
    · have eqs := Verifier.abi_inj
        (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            exact ⟨chainOf_lt l, by omega, e.who_lt he, he.digest, Nat.lt_trans he.time (by decide)⟩)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            exact ⟨chainOf_lt m, by omega, f.who_lt hf, hf.digest, Nat.lt_trans hf.time (by decide)⟩) q
      simp only [List.cons.injEq, and_true] at eqs
      obtain ⟨c, _, w, d, t⟩ := eqs
      obtain ⟨k, r⟩ := Entry.who_inj he hf w
      have same : e = f := by cases e; cases f; simp_all
      subst same
      rcases chain_binds n l m hl hm (fun x hx => fl x (by simp [hx])) (fun x hx => fm x (by simp [hx])) (by omega) c with rfl | clash
      · exact .inl rfl
      · exact .inr (clash.mono [e] [e])
    · exact .inr ⟨_, by rw [linksOf_snoc]; simp, _, by rw [linksOf_snoc]; simp, q, h⟩

/-! ### What a call does -/

variable {ctx : CallContext} {p : Params}

/-- The storage `w'` is `w` with the entry `n` written. -/
structure Put (ctx : CallContext) (w w' : World) (n c t who d : Nat) : Prop where
  chain : slot ctx w' (8 * (n + 1)) = c
  time : slot ctx w' (8 * (n + 1) + 1) = t
  who : slot ctx w' (8 * (n + 1) + 2) = who
  digest : slot ctx w' (8 * (n + 1) + 3) = d
  len : slot ctx w' 4 = n + 1
  rest : ∀ k, k < 2 ^ 256 → k ≠ 4 → k < 8 * (n + 1) ∨ 8 * (n + 1) + 4 ≤ k → slot ctx w' k = slot ctx w k

/-- What a finished call of the inbox did. -/
inductive Outcome (p : Params) (ctx : CallContext) (w : World) : List Nat → World → Prop where
  /-- It wrote one entry, with the number that the word 4 had: of the kind, the recipient and the payload in the call data. -/
  | forced (w' : World) (n : Nat) (e : Entry) (was : slot ctx w 4 = n) (small : n < 2 ^ 64) (fits : e.Fits) (kind : e.kind.code = at_ ctx 4)
      (recipient : e.recipient = at_ ctx 36) (payload : e.digest = keccakNat (cdRange ctx 132 (at_ ctx 100))) (shown : 132 + at_ ctx 100 ≤ ctx.calldata.length)
      (time : e.time = max ctx.block.timestamp.toNat ((slot ctx w (8 * n + 1) + p.gap) % 2 ^ 256))
      (put : Put ctx w w' n (keccakNat (link (slot ctx w (8 * n)) n e)) e.time e.who e.digest) :
      Outcome p ctx w [n, keccakNat (link (slot ctx w (8 * n)) n e), e.time] w'
  | said : Outcome p ctx w [slot ctx w 4, slot ctx w (8 * slot ctx w 4 % 2 ^ 256)] w

theorem cell_ev {n : Exp} {N j : Nat} {σ : St} (h : n.ev ctx σ = N) (hN : N < 2 ^ 65) (hj : j < 8) : (cell n j).ev ctx σ = 8 * N + j := by
  unfold cell
  rw [ev_add, ev_shl _ _ (by decide), h, ev_lit]
  omega

variable {Z : List Nat → World → Prop}

theorem stores_wp {Q : St → Prop} {τ : St} {n c t who d : Nat} (hn : n < 2 ^ 64) (h1 : τ.v 1 = n) (h5 : τ.v 5 = c) (h3 : τ.v 3 = t) (h6 : τ.v 6 = who) (h2 : τ.v 2 = d)
    (h7 : τ.v 7 = 8 * (n + 1)) (hc : c < 2 ^ 256) (ht : t < 2 ^ 256) (hw : who < 2 ^ 256) (hd : d < 2 ^ 256) (h : ∀ w', Put ctx τ.w w' n c t who d → Z [n, c, t] w') :
    wp ctx Z True storesC Q τ := by
  simp only [storesC, Cmd.block]
  refine wp_sstore fun a b ha hb => ?_
  rw [show a = 8 * (n + 1) from ha.trans h7, show b = c from hb.trans h5]
  refine wp_sstore fun a b ha hb => ?_
  have ha : a = (τ.v 7 + 1 % 2 ^ 256) % 2 ^ 256 := ha
  rw [show a = 8 * (n + 1) + 1 by rw [ha, h7]; omega, show b = t from hb.trans h3]
  refine wp_sstore fun a b ha hb => ?_
  have ha : a = (τ.v 7 + 2 % 2 ^ 256) % 2 ^ 256 := ha
  rw [show a = 8 * (n + 1) + 2 by rw [ha, h7]; omega, show b = who from hb.trans h6]
  refine wp_sstore fun a b ha hb => ?_
  have ha : a = (τ.v 7 + 3 % 2 ^ 256) % 2 ^ 256 := ha
  rw [show a = 8 * (n + 1) + 3 by rw [ha, h7]; omega, show b = d from hb.trans h2]
  refine wp_sstore fun a b ha hb => ?_
  have hb : b = (τ.v 1 + 1 % 2 ^ 256) % 2 ^ 256 := hb
  rw [show a = 4 from ha, show b = n + 1 by rw [hb, h1]; omega]
  show Z [τ.v 1, τ.v 5, τ.v 3] _
  rw [h1, h5, h3]
  refine h _ ⟨?_, ?_, ?_, ?_, ?_, fun k hk k4 far => ?_⟩
  · rw [slot_write_ne (by omega) (by omega) (by omega), slot_write_ne (by omega) (by omega) (by omega), slot_write_ne (by omega) (by omega) (by omega),
      slot_write_ne (by omega) (by omega) (by omega), slot_write_self hc]
  · rw [slot_write_ne (by omega) (by omega) (by omega), slot_write_ne (by omega) (by omega) (by omega), slot_write_ne (by omega) (by omega) (by omega), slot_write_self ht]
  · rw [slot_write_ne (by omega) (by omega) (by omega), slot_write_ne (by omega) (by omega) (by omega), slot_write_self hw]
  · rw [slot_write_ne (by omega) (by omega) (by omega), slot_write_self hd]
  · rw [slot_write_self (by omega)]
  · rw [slot_write_ne (by omega) hk (by omega), slot_write_ne (by omega) hk (by omega), slot_write_ne (by omega) hk (by omega), slot_write_ne (by omega) hk (by omega),
      slot_write_ne (by omega) hk (by omega)]

theorem force_wp {σ : St} {Q : St → Prop} : wp ctx (fun l w' => Outcome p ctx σ.w l w') True (forceC p) Q σ := by
  simp only [forceC, Cmd.block]
  need h0; need h1; need h2; need h3; need h4; need h5
  have h3 : at_ ctx 4 < 3 := h3
  have h5 : at_ ctx 36 < 2 ^ 160 := h5
  refine wp_set fun len hlen => ?_
  obtain rfl : len = at_ ctx 100 := hlen
  need h6; need h7
  have h7 : at_ ctx 100 < 2 ^ 16 := h7
  refine wp_req (fun _ => trivial) fun h8 => ?_
  rw [ev_le] at h8
  have h8 : (132 % 2 ^ 256 + at_ ctx 100) % 2 ^ 256 ≤ (Nat.toU256 ctx.calldata.length).toNat := bit_ne.mp h8
  have shown : 132 + at_ ctx 100 ≤ ctx.calldata.length := by
    rw [U256.toNat_toU256, Nat.lowBits_eq] at h8
    have := Nat.mod_le ctx.calldata.length (2 ^ 256)
    omega
  refine wp_set fun n hn => ?_
  have hn : n = slot ctx σ.w 4 := hn
  need h9
  have h9 : n < 2 ^ 64 := h9
  refine wp_set fun d hd => ?_
  have hd : d = keccakNat (cdRange ctx 132 (at_ ctx 100)) := hd
  refine wp_set fun u hu => ?_
  have gap := p.small
  have hu : u = (slot ctx σ.w (8 * n + 1) + p.gap) % 2 ^ 256 := by
    rw [hu, ev_add, ev_sload, cell_ev (N := n) (by simp [ev_v, St.set]) (by omega) (by decide), ev_lit, Nat.mod_eq_of_lt (Nat.lt_trans gap (by decide))]
    rfl
  refine wp_ite_set fun t ht => ?_
  have ht : t = max ctx.block.timestamp.toNat u := by
    rw [ht, ev_lt, ev_now]
    have e : ∀ τ : St, (v 3).ev ctx (τ.set 3 u) = u := fun τ => by simp [ev_v, St.set]
    rw [e]
    by_cases q : u < ctx.block.timestamp.toNat
    · rw [ite_eq_left (bit_ne.mpr q)]; omega
    · rw [ite_eq_right (fun x => q (bit_ne.mp x))]; omega
  need h10
  have h10 : t < 2 ^ 64 := h10
  have dlt : d < 2 ^ 256 := by rw [hd]; exact keccak_lt _
  -- The entry.
  obtain ⟨e, ek, er, ed, et⟩ : ∃ e : Entry, e.kind.code = at_ ctx 4 ∧ e.recipient = at_ ctx 36 ∧ e.digest = d ∧ e.time = t := by
    have h2 : at_ ctx 4 ≠ 0 := h2
    rcases (show at_ ctx 4 = 1 ∨ at_ ctx 4 = 2 by omega) with k | k
    · exact ⟨⟨.trade, at_ ctx 36, d, t⟩, k.symm, rfl, rfl, rfl⟩
    · exact ⟨⟨.pocketExit, at_ ctx 36, d, t⟩, k.symm, rfl, rfl, rfl⟩
  have h6 : at_ ctx 100 ≠ 0 := h6
  have fits : e.Fits := ⟨by rw [er]; exact h4, by rw [er]; exact h5, by rw [ed]; exact dlt, by rw [et]; exact h10,
    cdRange ctx 132 (at_ ctx 100), by
      unfold Entry.Payload cdRange List.sliceD
      rw [List.length_takeD]
      exact ⟨Nat.pos_of_ne_zero h6, h7, (ed.trans hd).symm⟩⟩
  refine wp_set fun who hwho => ?_
  have hwho : who = e.who := by
    rw [hwho, ev_add, ev_shl _ _ (by decide)]
    show (at_ ctx 4 * 2 ^ 160 % 2 ^ 256 + at_ ctx 36) % 2 ^ 256 = e.kind.code * 2 ^ 160 + e.recipient
    rw [ek, er]; omega
  refine wp_set fun c hc => ?_
  have hc : c = keccakNat (link (slot ctx σ.w (8 * n)) n e) := by
    rw [hc, ev_hash]
    simp only [Args.ofList, Args.ev, ev_sload]
    rw [cell_ev (N := n) (by simp [ev_v, St.set]) (by omega) (by decide), abi_take (by simp)]
    simp [ev_v, St.set, link, hwho, ed, et]
  refine wp_set fun a ha => ?_
  have ha : a = 8 * (n + 1) := by
    rw [ha, cell_ev (N := n + 1) ?_ (by omega) (by decide), Nat.add_zero]
    rw [ev_add]
    have : ∀ τ : St, τ.v 1 = n → ((v 1).ev ctx τ + (1 : Exp).ev ctx τ) % 2 ^ 256 = n + 1 := fun τ h => by
      show (τ.v 1 + 1 % 2 ^ 256) % 2 ^ 256 = _
      rw [h]; omega
    exact this _ (by simp [St.set])
  refine stores_wp (n := n) (c := c) (t := t) (who := who) (d := d) h9 (by simp [St.set]) (by simp [St.set]) (by simp [St.set]) (by simp [St.set]) (by simp [St.set])
    (by simp [St.set, ha]) (by rw [hc]; exact keccak_lt _) (by omega) (by rw [hwho]; exact e.who_lt fits) dlt fun w' put => ?_
  rw [hc, hwho, ← ed, ← et] at put
  rw [hc, ← et]
  exact .forced w' n e hn.symm h9 fits ek er (ed.trans hd) shown (by rw [et, ht, hu]) put

theorem head_wp {σ : St} {Q : St → Prop} : wp ctx (fun l w' => Outcome p ctx σ.w l w') True headC Q σ := by
  simp only [headC, Cmd.block]
  need h0
  refine wp_set fun n hn => ?_
  obtain rfl : n = slot ctx σ.w 4 := hn
  have e : (cell (v 1) 0).ev ctx (σ.set 1 (slot ctx σ.w 4)) = 8 * slot ctx σ.w 4 % 2 ^ 256 := by
    unfold cell
    rw [ev_add, ev_shl _ _ (by decide), ev_lit]
    show (slot ctx σ.w 4 * 2 ^ 3 % 2 ^ 256 + 0 % 2 ^ 256) % 2 ^ 256 = _
    omega
  show Outcome p ctx σ.w [slot ctx σ.w 4, slot ctx σ.w ((cell (v 1) 0).ev ctx (σ.set 1 (slot ctx σ.w 4)))] σ.w
  rw [e]; exact .said

/-- **Every finishing call of the inbox's bytes** wrote one entry, or changed nothing. -/
theorem inbox_outcome {s t : Frame.State} {o : Bytes} (r : OrderEscrow.Runs (inbox p) ctx s) (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) :
    ∃ l, o = abi l ∧ Outcome p ctx s.world l t.world := by
  have g := Cmd.run_sound (Z := fun l w' => Outcome p ctx s.world l w') (Rv := True) (inbox_ok p) r.code rfl r.stack r.memory
    (wp_dispatch trivial _ fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact force_wp (σ := St.set ⟨fun _ => 0, s.world⟩ 0 _)
      · exact head_wp (σ := St.set ⟨fun _ => 0, s.world⟩ 0 _))
  rw [h] at g
  obtain ⟨l, h1, -, hz⟩ := g
  exact ⟨l, h1, hz⟩

/-! ### The list that the storage holds -/

/-- The time of the last entry, zero if there is none. -/
def lastTime (es : List Entry) : Nat := (es.getLast?.map Entry.time).getD 0

theorem lastTime_snoc (es : List Entry) (e : Entry) : lastTime (es ++ [e]) = e.time := by simp [lastTime]

/-- The storage has the entries `es`. -/
structure Holds (p : Params) (ctx : CallContext) (w : World) (es : List Entry) : Prop where
  len : slot ctx w 4 = es.length
  room : es.length ≤ 2 ^ 64
  chain : ∀ n, n ≤ es.length → slot ctx w (8 * n) = chainOf (es.take n)
  last : slot ctx w (8 * es.length + 1) = lastTime es
  rows : ∀ i e, es[i]? = some e → e.Fits ∧ slot ctx w (8 * (i + 1) + 1) = e.time ∧ slot ctx w (8 * (i + 1) + 2) = e.who ∧ slot ctx w (8 * (i + 1) + 3) = e.digest
  /-- The times are `gap` apart, at least. -/
  apart : ∀ i e f, es[i]? = some e → es[i + 1]? = some f → e.time + p.gap ≤ f.time

theorem holds_new {w : World} (h : ∀ k, slot ctx w k = 0) : Holds p ctx w [] :=
  ⟨h 4, Nat.zero_le _, fun n hn => by obtain rfl : n = 0 := by simpa using hn
                                      exact h _, h _, by simp, by simp⟩

/-- Later entries have no earlier times. -/
theorem Holds.mono {w : World} {es : List Entry} (h : Holds p ctx w es) : ∀ (n i : Nat) (e f : Entry), es[i]? = some e → es[i + n]? = some f → e.time ≤ f.time
  | 0, i, e, f, he, hf => by rw [Nat.add_zero, he] at hf; cases hf; exact Nat.le_refl _
  | n + 1, i, e, f, he, hf => by
    obtain ⟨g, hg⟩ : ∃ g, es[i + n]? = some g := ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.1 hf).1; omega)⟩
    have := h.mono n i e g he hg
    have := h.apart (i + n) g f hg hf
    omega

/-- What a call of `force` makes, on a queue that has `es`. -/
structure Made (p : Params) (ctx : CallContext) (es : List Entry) (e : Entry) : Prop where
  fits : e.Fits
  kind : e.kind.code = at_ ctx 4
  recipient : e.recipient = at_ ctx 36
  /-- The payload is in the call data, whole. -/
  payload : e.digest = keccakNat (cdRange ctx 132 (at_ ctx 100)) ∧ 132 + at_ ctx 100 ≤ ctx.calldata.length
  time : e.time = max ctx.block.timestamp.toNat (lastTime es + p.gap)

theorem Holds.step {w w' : World} {es : List Entry} {l : List Nat} (h : Holds p ctx w es) (o : Outcome p ctx w l w') :
    (w' = w ∧ l = [es.length, chainOf es]) ∨ ∃ e, Made p ctx es e ∧ Holds p ctx w' (es ++ [e]) ∧ l = [es.length, chainOf (es ++ [e]), e.time] := by
  have room := h.room
  cases o with
  | said =>
    refine .inl ⟨rfl, ?_⟩
    rw [h.len, Nat.mod_eq_of_lt (by omega), h.chain _ (Nat.le_refl _), List.take_length]
  | forced _ n e was small fits kind recipient payload shown time put =>
    obtain rfl : es.length = n := h.len.symm.trans was
    have gap := p.small
    have lt : lastTime es < 2 ^ 64 := by
      rcases snoc es with rfl | ⟨es, f, rfl⟩
      · exact Nat.two_pow_pos 64
      · rw [lastTime_snoc]
        exact (h.rows es.length f (by simp)).1.time
    rw [h.last, Nat.mod_eq_of_lt (by omega)] at time
    have c : keccakNat (link (slot ctx w (8 * es.length)) es.length e) = chainOf (es ++ [e]) := by
      rw [h.chain _ (Nat.le_refl _), List.take_length, chainOf_snoc]
    rw [c] at put ⊢
    refine .inr ⟨e, ⟨fits, kind, recipient, ⟨payload, shown⟩, time⟩, ⟨?_, ?_, fun n hn => ?_, ?_, fun i f hf => ?_, fun i f g hf hg => ?_⟩, rfl⟩
    · rw [put.len, List.length_append]; rfl
    · simp only [List.length_append, List.length_singleton]; omega
    · simp only [List.length_append, List.length_singleton] at hn
      by_cases q : n ≤ es.length
      · rw [put.rest _ (by omega) (by omega) (by omega), h.chain n q, List.take_append_of_le_length q]
      · obtain rfl : n = es.length + 1 := by omega
        rw [put.chain, List.take_of_length_le (by simp)]
    · rw [List.length_append, List.length_singleton, put.time, lastTime_snoc]
    · by_cases q : i < es.length
      · rw [List.getElem?_append_left q] at hf
        obtain ⟨a, b, c, d⟩ := h.rows i f hf
        exact ⟨a, (put.rest _ (by omega) (by omega) (by omega)).trans b, (put.rest _ (by omega) (by omega) (by omega)).trans c, (put.rest _ (by omega) (by omega) (by omega)).trans d⟩
      · have lt := (List.getElem?_eq_some_iff.1 hf).1
        simp only [List.length_append, List.length_singleton] at lt
        obtain rfl : i = es.length := by omega
        obtain rfl : e = f := by simpa using hf
        exact ⟨fits, put.time, put.who, put.digest⟩
    · have lt := (List.getElem?_eq_some_iff.1 hg).1
      simp only [List.length_append, List.length_singleton] at lt
      rw [List.getElem?_append_left (by omega)] at hf
      by_cases q : i + 1 < es.length
      · rw [List.getElem?_append_left q] at hg; exact h.apart i f g hf hg
      · obtain rfl : e = g := by
          rw [List.getElem?_append_right (by omega), show i + 1 - es.length = 0 by omega] at hg
          simpa using hg
        have : lastTime es = f.time := by
          unfold lastTime
          rw [List.getLast?_eq_getElem?, show es.length - 1 = i by omega, hf]; rfl
        omega

/-- **The compiled bytes are the queue.** From a storage that has the entries `es`, a call that finishes appended the one entry that its call data says, with the time `Port.counts` gives it, or changed nothing;
and it answers with the number of entries before it and the chain. -/
theorem forcedInbox_refines {s t : Frame.State} {o : Bytes} {es : List Entry} (r : OrderEscrow.Runs (inbox p) ctx s) (holds : Holds p ctx s.world es)
    (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) :
    (t.world = s.world ∧ o = abi [es.length, chainOf es]) ∨
      ∃ e, Made p ctx es e ∧ Holds p ctx t.world (es ++ [e]) ∧ o = abi [es.length, chainOf (es ++ [e]), e.time] := by
  obtain ⟨l, rfl, out⟩ := inbox_outcome r h
  rcases holds.step out with ⟨a, rfl⟩ | ⟨e, a, b, rfl⟩
  · exact .inl ⟨a, rfl⟩
  · exact .inr ⟨e, a, b, rfl⟩

/-- **An entry's time is no earlier than the block it was made in.** -/
theorem Made.waits_from {es : List Entry} {e : Entry} (m : Made p ctx es e) : ctx.block.timestamp.toNat ≤ e.time := by rw [m.time]; exact Nat.le_max_left _ _

theorem Holds.of_slots {c c' : CallContext} {w w' : World} {es : List Entry} (same : ∀ k, slot c' w' k = slot c w k) (h : Holds p c w es) : Holds p c' w' es :=
  ⟨(same _).trans h.len, h.room, fun n hn => (same _).trans (h.chain n hn), (same _).trans h.last,
    fun i e he => let ⟨a, b, c, d⟩ := h.rows i e he; ⟨a, (same _).trans b, (same _).trans c, (same _).trans d⟩, h.apart⟩

/-- **A storage has one list of entries.** -/
theorem holds_unique {w : World} {es es' : List Entry} (h : Holds p ctx w es) (h' : Holds p ctx w es') : es = es' := by
  have len : es.length = es'.length := h.len.symm.trans h'.len
  refine List.ext_getElem? fun i => ?_
  by_cases q : i < es.length
  · have a := List.getElem?_eq_getElem q
    have b := List.getElem?_eq_getElem (len ▸ q : i < es'.length)
    obtain ⟨f, t, w', d⟩ := h.rows i _ a
    obtain ⟨f', t', w'', d'⟩ := h'.rows i _ b
    rw [a, b]
    obtain ⟨k, r⟩ := Entry.who_inj f f' (w'.symm.trans w'')
    have d := d.symm.trans d'
    have t := t.symm.trans t'
    congr 1
    revert k r d t
    generalize es[i] = x
    generalize es'[i] = y
    intro k r d t
    cases x; cases y; simp_all
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- The worlds after `w`: by finishing calls of the inbox at the account of `c`, and by whatever leaves that account's storage as it is. -/
inductive Later (p : Params) (c : CallContext) (w : World) : World → Prop where
  | start : Later p c w w
  | call {w1 w2 : World} {l : List Nat} (ctx : CallContext) (h : Later p c w w1) (here : ctx.recipient = c.recipient) (o : Outcome p ctx w1 l w2) : Later p c w w2
  | other {w1 w2 : World} (h : Later p c w w1) (same : ∀ k, slot c w2 k = slot c w1 k) : Later p c w w2

theorem Later.trans {c : CallContext} {w w1 w2 : World} (a : Later p c w w1) (b : Later p c w1 w2) : Later p c w w2 := by
  induction b with
  | start => exact a
  | call ctx _ here o ih => exact .call ctx ih here o
  | other _ same ih => exact .other ih same

/-- **No entry is changed or removed, whatever is called.** -/
theorem later_grows {c : CallContext} {w w' : World} {es : List Entry} (h : Holds p c w es) (l : Later p c w w') : ∃ more, Holds p c w' (es ++ more) := by
  induction l with
  | start => exact ⟨[], by simpa using h⟩
  | call ctx _ here o ih =>
    obtain ⟨more, ih⟩ := ih
    have to : ∀ w k, slot ctx w k = slot c w k := fun w k => slot_congr here w k
    rcases (ih.of_slots (c' := ctx) (fun k => to _ k)).step o with ⟨rfl, _⟩ | ⟨e, _, b, _⟩
    · exact ⟨more, ih⟩
    · exact ⟨more ++ [e], by rw [← List.append_assoc]; exact b.of_slots fun k => (to _ k).symm⟩
  | other _ same ih =>
    obtain ⟨more, ih⟩ := ih
    exact ⟨more, ih.of_slots same⟩

/-- The inbox's chain as its blocks have it: the world after each, its time, and the entries. -/
structure Remote (p : Params) (c : CallContext) where
  world : Nat → World
  stamp : Nat → Nat
  es : Nat → List Entry
  holds : ∀ b, Holds p c (world b) (es b)
  grows : ∀ b d, b ≤ d → es b <+: es d
  ordered : ∀ b d, b ≤ d → stamp b ≤ stamp d

/-- **A chain that runs the inbox's bytes is one**: each block's world comes from the one before by calls of the inbox and by what leaves its storage alone. -/
theorem remote_of_blocks {c : CallContext} (world : Nat → World) (stamp : Nat → Nat) (new : ∀ k, slot c (world 0) k = 0) (next : ∀ b, Later p c (world b) (world (b + 1)))
    (ordered : ∀ b d, b ≤ d → stamp b ≤ stamp d) : ∃ r : Remote p c, r.world = world ∧ r.stamp = stamp := by
  have go : ∀ b n, Later p c (world b) (world (b + n)) := fun b n => by
    induction n with
    | zero => exact .start
    | succ n ih => exact ih.trans (next _)
  have all : ∀ b, ∃ es, Holds p c (world b) es := fun b => by
    obtain ⟨more, h⟩ := later_grows (holds_new new) (go 0 b)
    rw [Nat.zero_add] at h; exact ⟨_, h⟩
  refine ⟨⟨world, stamp, fun b => Classical.choose (all b), fun b => Classical.choose_spec (all b), fun b d le => ?_, ordered⟩, rfl, rfl⟩
  obtain ⟨more, h⟩ := later_grows (Classical.choose_spec (all b)) (go b (d - b))
  rw [show b + (d - b) = d by omega] at h
  exact ⟨more, holds_unique h (Classical.choose_spec (all d))⟩

/-! ## 2. The rule on batches -/

variable {c : CallContext}

open PanZk.Zkvm.SolanaSquared (L2State Backend Config Exec exec applyAll)
open PanZk.Zkvm.SolanaSquared.Book (BookStep BookCfg TakesSigs Held Crossing Left NextDeposits amt carried wide rootOf Pays ran_true step_refines)
open PanZk.Zkvm.SolanaSquared.Book.MarketEvidence (Reading reading_unique)

/-- An inbox that a vault takes from, and what the vault's receivers hold of its chain. -/
structure Tie (p : Params) (c : CallContext) where
  /-- The chain and the contract: Ethereum's id is 1, Base's 8453 and Robinhood Chain's 4663. -/
  chain : Nat
  address : Nat
  /-- How old the block may be that a batch opens, and how long an entry may wait, in seconds. -/
  lag : Nat
  window : Nat
  /-- The time of a slot, as Solana's clock says it. -/
  time : Nat → Nat
  forward : ∀ s t, s ≤ t → time s ≤ time t
  remote : Remote p c
  /-- What a receiver follows, the byte strings of tries it was shown, and the account images. -/
  F : Followed
  N : List UInt8 → Prop
  I : List UInt8 → Prop
  /-- The state roots that a receiver has of the chain are of its worlds: whoever has the state shows each word of the inbox under them. -/
  shows : ∀ b, F.evm chain b ≠ none → ∀ k, k < 2 ^ 256 → Evidence I N F (.evm chain address k) b (slot c (remote.world b) k)
  /-- The program and the cluster in the records of orders. -/
  program : Nat
  genesis : Nat
  recordWords : program < 2 ^ 256 ∧ genesis < 2 ^ 256
  /-- The account whose commitment (block 4 of `enc`) is the root of the order records. -/
  recordsKey : Dg
  Proof : Type
  canProve : Nonempty Proof
  /-- Enrollment fixes the decoder. The payload supplies the entire attempt including
  the write evidence and every leg proof. There is no search for a replacement proof. -/
  decode : Kind → Nat → Bytes → Option (Exec Proof)
  cfg : Config
  backend : Backend Proof

open PanZk.Zkvm.SolanaSquared (header clear_some exec_clears no_replay)
open PanZk.Zkvm.SolanaSquared.Book (Kept commit header_of_root HeaderIn court_step narrow_wide nar_wide wide_inj)

/-- The bounded bytes that were hashed for the entry and the full call they give. -/
def Tie.request (T : Tie p c) (e : Entry) (call : Exec T.Proof) : Prop :=
  ∃ payload, e.Payload payload ∧ T.decode e.kind e.recipient payload = some call

def Tie.names (T : Tie p c) (e : Entry) (tx : Dg) : Prop :=
  ∃ call, T.request e call ∧ call.tx = wide tx

/-- Two exhibited, distinct payloads under this entry's digest. -/
def Entry.PayloadClash (e : Entry) : Prop :=
  ∃ a b, a ≠ b ∧ e.Payload a ∧ e.Payload b

theorem Tie.request_agree {T : Tie p c} {e : Entry} {x y : Exec T.Proof}
    (hx : T.request e x) (hy : T.request e y) : x = y ∨ e.PayloadClash := by
  obtain ⟨a, ha, da⟩ := hx
  obtain ⟨b, hb, db⟩ := hy
  by_cases same : a = b
  · subst b
    exact .inl (Option.some.inj (da.symm.trans db))
  · exact .inr ⟨a, b, same, ha, hb⟩

theorem Tie.names_agree {T : Tie p c} {e : Entry} {x y : Dg} (hx : T.names e x) (hy : T.names e y) :
    x = y ∨ e.PayloadClash := by
  obtain ⟨a, ha, da⟩ := hx
  obtain ⟨b, hb, db⟩ := hy
  rcases Tie.request_agree ha hb with rfl | clash
  · exact .inl (wide_inj (da.symm.trans db))
  · exact .inr clash

/-- Only executions of the decoded call on a book state count. `Kept` includes
`Good`, `StateIn` and `RootIn` for the very same set of compression queries. -/
def Tie.CanRun (T : Tie p c) (H : Comp) (Q : Asked) (root : Dg) (e : Entry) : Prop :=
  ∃ s s' call, Kept H Q s ∧ rootOf H s = root ∧ T.request e call ∧ exec T.cfg T.backend s call = some s'

/-- A refusal is witnessed by running the exact posted call on a concrete opened ledger.
`Tie.refused` transports the result to every book state under this root, modulo a book clash. -/
def Tie.stuck (T : Tie p c) (H : Comp) (Q : Asked) (root : Dg) (call : Exec T.Proof) : Prop :=
  ∃ s, Kept H Q s ∧ rootOf H s = root ∧ exec T.cfg T.backend s call = none

theorem Tie.refused {H : Comp} {Q : Asked} {T : Tie p c} {root : Dg} {call : Exec T.Proof}
    (h : T.stuck H Q root call) {s : L2State} (hs : Kept H Q s) (r : rootOf H s = root) :
    Broken H Q ∨ exec T.cfg T.backend s call = none := by
  by_cases nb : Broken H Q
  · exact .inl nb
  obtain ⟨t, ht, rt, rejected⟩ := h
  have hh : HeaderIn H Q (header (commit H) s) :=
    ⟨narrow_wide _, narrow_wide _, hs.good.vault, hs.good.slot, hs.good.bond,
      by simpa only [header, commit, nar_wide] using hs.root.2⟩
  have same := header_of_root nb ht.good ht.root hh (rt.trans r.symm)
  have step := court_step (cfg := T.cfg) (be := T.backend) nb ht hs same (.exec call)
  change (exec T.cfg T.backend t call).map _ = (exec T.cfg T.backend s call).map _ at step
  rw [rejected] at step
  right
  cases run : exec T.cfg T.backend s call with
  | none => rfl
  | some => rw [run] at step; cases step

/-- Check the receipt's length and digest before consulting the enrolled decoder. -/
def Entry.checkPayload (e : Entry) (b : Bytes) : Bool :=
  decide (0 < b.length ∧ b.length < 2 ^ 16 ∧ keccakNat b = e.digest)

theorem Entry.payload_of_check {e : Entry} {b : Bytes} (ok : e.checkPayload b = true) :
    e.Payload b := by
  unfold Entry.checkPayload at ok
  unfold Entry.Payload
  exact of_decide_eq_true ok

def Tie.decodePosted (T : Tie p c) (e : Entry) (b : Bytes) : Option (Exec T.Proof) :=
  if e.checkPayload b then T.decode e.kind e.recipient b else none

theorem Tie.request_of_decodePosted {T : Tie p c} {e : Entry} {b : Bytes} {call : Exec T.Proof}
    (read : T.decodePosted e b = some call) : T.request e call := by
  unfold Tie.decodePosted at read
  split at read
  · rename_i ok
    exact ⟨b, Entry.payload_of_check ok, read⟩
  · contradiction

/-- Evaluate only the attempt encoded in the entry. Failure to open or decode
the payload is distinguished from the kernel refusing a well-formed call. -/
def Tie.tryPosted (T : Tie p c) (e : Entry) (b : Bytes) (s : L2State) : Option (Option L2State) :=
  (T.decodePosted e b).map (exec T.cfg T.backend s)

theorem Tie.canRun_of_tryPosted {H : Comp} {Q : Asked} {T : Tie p c} {e : Entry} {v : Vault}
    {b : Bytes} {s t : L2State} (u : Under H Q v s) (ok : T.tryPosted e b s = some (some t)) :
    T.CanRun H Q v.root e := by
  unfold Tie.tryPosted at ok
  cases h : T.decodePosted e b with
  | none => rw [h] at ok; cases ok
  | some call =>
    rw [h] at ok
    exact ⟨s, t, call, ⟨u.good, u.within, u.asked⟩, u.root.symm,
      Tie.request_of_decodePosted h, Option.some.inj ok⟩

theorem Tie.stuck_of_refusal {H : Comp} {Q : Asked} {T : Tie p c} {e : Entry} {v : Vault}
    {b : Bytes} {s : L2State} {call : Exec T.Proof} (u : Under H Q v s)
    (read : T.decodePosted e b = some call) (failed : T.tryPosted e b s = some none) :
    T.stuck H Q v.root call := by
  unfold Tie.tryPosted at failed
  rw [read] at failed
  exact ⟨s, ⟨u.good, u.within, u.asked⟩, u.root.symm, Option.some.inj failed⟩

/-- A malformed payload cannot be counted as an executed refusal. -/
#tooth malformed_is_no_refusal :
    ∀ (T : Tie p c) (e : Entry) (b : Bytes) (s : L2State),
      T.decode e.kind e.recipient b = none → T.tryPosted e b s ≠ some none := by
  intro T e b s malformed
  simp [Tie.tryPosted, Tie.decodePosted, malformed]

#assert_std_axioms Entry.payload_of_check Tie.request_of_decodePosted Tie.canRun_of_tryPosted
  Tie.stuck_of_refusal malformed_is_no_refusal

theorem Tie.canRun_of_exec {H : Comp} {Q : Asked} {T : Tie p c} {e : Entry} {v : Vault} {s s' : L2State}
    (u : Under H Q v s) {call : Exec T.Proof} {payload : Bytes} (posted : e.Payload payload)
    (decoded : T.decode e.kind e.recipient payload = some call) (ran : exec T.cfg T.backend s call = some s') :
    T.CanRun H Q v.root e :=
  ⟨s, s', call, ⟨u.good, u.within, u.asked⟩, u.root.symm, ⟨payload, posted, decoded⟩, ran⟩

/-- `n` as `len` bytes, the highest first. -/
def be (len n : Nat) : Bytes := (word n).drop (32 - len)

/-- The record of an order filled for `payee`, as `OrderEscrow.settle` has it in its call data from byte 394. -/
def record (program genesis address order time payer payee : Nat) : Bytes :=
  be 19 OrderEscrow.accountTag ++ (word program ++ (word genesis ++ (word address ++ (be 8 OrderEscrow.recordTag ++ (word order ++ (be 1 1 ++ (be 8 time ++ (word payer ++ be 20 payee))))))))

/-- What was done with an entry, under the state root and the root of records of the batch that took it. -/
inductive Answer where
  | ran (tx : Dg)
  | paid (address time payer index : Nat) (sibs : List Nat)
  | back
  | malformed
structure Done where
  root : Dg
  records : Nat
  answer : Answer

/-- What a batch has to show of an entry. An exit's payload is the terms of an order on the inbox's chain, so its hash is that order's id. -/
inductive Answers (H : Comp) (Q : Asked) (T : Tie p c) (e : Entry) : Done → Prop where
  | ran (root : Dg) (records : Nat) (tx : Dg) (kind : e.kind = .trade) (names : T.names e tx)
      (hashed : ∃ xs, Pays H Q tx xs) (done : DoneUnder H Q root tx) : Answers H Q T e ⟨root, records, .ran tx⟩
  | paid (root : Dg) (records address time payer index : Nat) (sibs : List Nat) (kind : e.kind = .pocketExit) (deep : sibs.length = WhirOrderGate.depth) (at_ : index < 2 ^ WhirOrderGate.depth)
      (canonical : address < 2 ^ 256 ∧ time < 2 ^ 64 ∧ payer < 2 ^ 256)
      (path : climbs (keccakNat (record T.program T.genesis address e.digest time payer e.recipient)) index sibs = records) : Answers H Q T e ⟨root, records, .paid address time payer index sibs⟩
  | back (root : Dg) (records : Nat) (call : Exec T.Proof) (posted : T.request e call)
      (stuck : T.stuck H Q root call) : Answers H Q T e ⟨root, records, .back⟩
  | malformed (root : Dg) (records : Nat) (payload : Bytes) (posted : e.Payload payload)
      (invalid : T.decode e.kind e.recipient payload = none) : Answers H Q T e ⟨root, records, .malformed⟩

/-- A refusal of an executable entry would exhibit either a book failure among the
asked blocks or two different payloads hashing to the posted digest. -/
#tooth tooth_no_back_for_a_runnable_entry : ∀ {H : Comp} {Q : Asked} {T : Tie p c} {e : Entry} {root : Dg} {records : Nat},
    T.CanRun H Q root e → Answers H Q T e ⟨root, records, .back⟩ → Broken H Q ∨ e.PayloadClash := by
  intro H Q T e root records run h
  obtain ⟨s, s', call, hs, r, posted, ran⟩ := run
  cases h with
  | back _ _ other submitted stuck =>
    rcases Tie.request_agree posted submitted with rfl | clash
    · rcases Tie.refused stuck hs r with bad | refused
      · exact .inl bad
      · rw [ran] at refused; cases refused
    · exact .inr clash

/-- A decodable request cannot be dismissed as malformed using the same bytes. -/
#tooth tooth_malformed_needs_other_bytes : ∀ {H : Comp} {Q : Asked} {T : Tie p c} {e : Entry}
    {root : Dg} {records : Nat} {call : Exec T.Proof},
    T.request e call → Answers H Q T e ⟨root, records, .malformed⟩ → e.PayloadClash := by
  intro H Q T e root records call posted h
  obtain ⟨a, ha, da⟩ := posted
  cases h with
  | malformed _ _ b hb db =>
    refine ⟨a, b, ?_, ha, hb⟩
    intro eq
    subst b; rw [db] at da; cases da

/-- Even a perfectly signed call can be answered by a refusal once already executed.
The kernel checks the done set before inspecting any proofs. -/
#tooth tooth_replay_has_a_back_answer : ∀ {H : Comp} {Q : Asked} {T : Tie p c} {e : Entry}
    {v : Vault} {s : L2State} {tx : Dg} (records : Nat),
    Under H Q v s → T.names e tx → wide tx ∈ s.done → Answers H Q T e ⟨v.root, records, .back⟩ := by
  intro H Q T e v s tx records u named done
  obtain ⟨call, posted, eq⟩ := named
  exact .back _ _ call posted ⟨s, ⟨u.good, u.within, u.asked⟩, u.root.symm,
    no_replay (e := call) (by rw [eq]; exact done)⟩

/-- A run answer locates the named transaction in the underlying ledger's done set. -/
theorem Answers.ran_in_ledger {H : Comp} {Q : Asked} {T : Tie p c} {e : Entry} {v : Vault} {records : Nat} {tx : Dg}
    (a : Answers H Q T e ⟨v.root, records, .ran tx⟩) {s : L2State} (u : Under H Q v s) (nb : ¬ Broken H Q) :
    T.names e tx ∧ wide tx ∈ s.done := by
  cases a with
  | ran _ _ _ _ names hashed done =>
    obtain ⟨xs, m, ks, eq, asked, _⟩ := hashed
    exact ⟨names, (ran_true u.good u.within u.asked u.root eq asked done).resolve_left nb⟩

open PanZk.Zkvm.SolanaSquared.Book (ChainIn chain whole_found chain_ne_zero regNum_wide regL_wide elemL
  setLeaf slotOf mapRoot accLeaf vaultW w64 setLeaf_cons headerRoot)

/-- The executed transaction is at the head of the successor's done set. Read its
two-block record and its full-key path out of the successor's commitment queries. -/
theorem done_after_exec {H : Comp} {Q : Asked} {T : Tie p c} {s t : L2State} {call : Exec T.Proof} {tx : Dg}
    (ran : exec T.cfg T.backend s call = some t) (named : call.tx = wide tx) (post : Kept H Q t) (nb : ¬ Broken H Q) :
    DoneUnder H Q (rootOf H t) tx := by
  obtain ⟨_, _, _, _, _, _, _, _, _, result⟩ := clear_some (exec_clears ran).2
  have done : t.done = wide tx :: s.done := by rw [result]; simp only [named]
  have asked : ChainIn H Q Dg.zero [tx, Dg.zero] := by
    have q := post.within.done.records (wide tx) (by rw [done]; exact List.mem_cons_self)
    rwa [regL_wide, elemL] at q
  have leaf : setLeaf H t.done (slotOf tx) = chain H [tx, Dg.zero] := by
    rw [done, setLeaf_cons, regNum_wide, regL_wide]
    exact ite_eq_left rfl
  have path := whole_found nb post.within.done.tree (i := slotOf tx)
    (by rw [leaf]; exact chain_ne_zero nb asked (by simp))
  rw [leaf] at path
  refine ⟨mapRoot H (accLeaf H t.accounts), mapRoot H (setLeaf H t.done), mapRoot H (setLeaf H t.registry),
    ⟨w64 t.fees, w64 t.inbox, 0#64, 0#64⟩, ⟨vaultW t.vault, w64 t.slot, w64 t.bondPool, 0#64⟩,
    ⟨asked, _, path.put⟩, post.root.1, ?_, ?_⟩
  · simpa only [header, commit, nar_wide] using post.root.2
  · simp only [rootOf, headerRoot, header, commit, nar_wide]

/-- Every fitting trade can be processed. Malformed bytes and refused calls both
have answers at the current root. Otherwise the *posted* call succeeds, and puts
its transaction in the done set. For a book execution the resulting state and
transaction queries suffice to construct the run answer at the successor root. -/
theorem process_trade {H : Comp} {Q : Asked} {T : Tie p c} {v : Vault} {s : L2State} {e : Entry}
    (u : Under H Q v s) (fit : e.Fits) (kind : e.kind = .trade) (records : Nat) :
    Answers H Q T e ⟨v.root, records, .malformed⟩ ∨ Answers H Q T e ⟨v.root, records, .back⟩ ∨
    ∃ call t, T.request e call ∧ exec T.cfg T.backend s call = some t ∧ t.done = call.tx :: s.done ∧
      ∀ (tx : Dg) (xs : List Crossing), call.tx = wide tx → Pays H Q tx xs → Kept H Q t → ¬ Broken H Q →
        Answers H Q T e ⟨rootOf H t, records, .ran tx⟩ := by
  obtain ⟨payload, opened⟩ := fit.payload
  cases decoded : T.decode e.kind e.recipient payload with
  | none => exact .inl (.malformed _ _ payload opened decoded)
  | some call =>
    have posted : T.request e call := ⟨payload, opened, decoded⟩
    cases ran : exec T.cfg T.backend s call with
    | none => exact .inr (.inl (.back _ _ call posted ⟨s, ⟨u.good, u.within, u.asked⟩, u.root.symm, ran⟩))
    | some t =>
      obtain ⟨_, _, _, _, _, _, _, _, _, result⟩ := clear_some (exec_clears ran).2
      exact .inr (.inr ⟨call, t, posted, ran, by rw [result], fun tx xs named hashed post nb =>
        .ran _ _ tx kind ⟨call, posted, named⟩ ⟨xs, hashed⟩ (done_after_exec (T := T) ran named post nb)⟩)

/-- Totality for trades on the ledger the book keeps. The raw kernel also accepts
states outside the book's word bounds. Only successful calls need the successor
and transaction queries, since no done-set opening is needed for the other answers. -/
theorem trade_answer_total {H : Comp} {Q : Asked} {T : Tie p c} {v : Vault} {s : L2State} {e : Entry}
    (u : Under H Q v s) (fit : e.Fits) (kind : e.kind = .trade) (records : Nat)
    (nb : ¬ Broken H Q) (book : ∀ call t, T.request e call → exec T.cfg T.backend s call = some t →
      Kept H Q t ∧ ∃ tx xs, call.tx = wide tx ∧ Pays H Q tx xs) :
    ∃ t answer, (t = s ∨ ∃ call, T.request e call ∧ exec T.cfg T.backend s call = some t) ∧
      Answers H Q T e ⟨rootOf H t, records, answer⟩ := by
  rcases process_trade (T := T) u fit kind records with malformed | refused | ⟨call, t, posted, ran, _, certify⟩
  · exact ⟨s, .malformed, .inl rfl, by rw [← u.root]; exact malformed⟩
  · exact ⟨s, .back, .inl rfl, by rw [← u.root]; exact refused⟩
  · obtain ⟨post, tx, xs, named, hashed⟩ := book call t posted ran
    exact ⟨t, .ran tx, .inr ⟨call, posted, ran⟩, certify tx xs named hashed post nb⟩

/-! A one-byte test decoder. Both messages name transaction 1 writing the same
zero-balance account on an empty ledger. The verifier accepts just the second
evidence byte. All other aspects of execution use the ordinary kernel. -/

namespace EvidenceTest

open PanZk.Zkvm.SolanaSquared (native)
open PanZk.Zkvm.SolanaSquared.Book (WholeIn RootIn backed_opened)

def ledger : L2State := ⟨[], [], [(native, 0)], 0, 0, [], 0, 0⟩

def attempt (proof : Bool) : Exec Bool :=
  ⟨1#400, [(1#400, .svm 0 none 0#400)], .builtin proof, [], [], 0⟩

def backend : Backend Bool where
  builtin := fun _ b => b
  bytecode := fun _ _ => false
  leg := fun _ _ _ => false
  handover := fun _ _ _ _ _ _ => false
  floor := fun _ _ _ => false

def config : Config where
  bridged := fun a => a == native
  assetOf := fun _ => native
  deposits := []
  empty := 0#400
  names := fun tx => if tx = 1#400 then some [1#400] else none
  handoverTx := fun _ _ _ => 0#400
  home := fun _ _ _ _ => 0#400

def parse (_ : Kind) (_ : Nat) (b : Bytes) : Option (Exec Bool) :=
  match b with
  | [x] => some (attempt (x == 1))
  | _ => none

def tie (T : Tie p c) : Tie p c :=
  { T with Proof := Bool, canProve := inferInstance, cfg := config, backend := backend, decode := parse }

def entry : Entry := ⟨.trade, 1, keccakNat [0], 0⟩

/-- At any enrollment of this test verifier the input is a fitting trade on a
backed empty ledger. Changing only the evidence makes the transaction executable,
yet the unmodified post has an actual refusal answer. -/
#tooth tooth_cannot_supply_a_missing_proof : ∀ (T : Tie p c) {H : Comp} {Q : Asked},
    WholeIn H Q (setLeaf H []) → RootIn H Q ledger →
    entry.Fits ∧ (∃ v, Under H Q v ledger) ∧
      (tie T).request entry (attempt false) ∧
      (tie T).decode .trade 1 [1] = some { attempt false with evidence := .builtin true } ∧
      (exec (tie T).cfg (tie T).backend ledger (attempt true)).isSome = true ∧
      Answers H Q (tie T) entry ⟨rootOf H ledger, 0, .back⟩ := by
  intro T H Q tree asked
  have kept : Kept H Q ledger :=
    ⟨⟨⟨by simp [ledger], by simp [ledger], by simp [ledger]⟩,
      ⟨by simp [ledger], by simp [ledger]⟩, ⟨by simp [ledger], by simp [ledger]⟩,
      ⟨0, by decide, rfl⟩, by decide, by decide, by decide, by decide⟩,
     ⟨⟨tree, by simp [ledger]⟩, ⟨tree, by simp [ledger]⟩, ⟨tree, by simp [ledger]⟩, by simp [PanZk.Zkvm.SolanaSquared.Book.MintsIn, ledger]⟩, asked⟩
  have payload : entry.Payload [0] := ⟨by decide, by decide, rfl⟩
  have posted : (tie T).request entry (attempt false) := ⟨[0], payload, rfl⟩
  have yes : (exec config backend ledger (attempt true)).isSome = true := by decide
  have no : exec config backend ledger (attempt false) = none := by decide
  refine ⟨⟨by decide, by decide, keccak_lt _, by decide, [0], payload⟩,
    ⟨⟨[], 0, [], rootOf H ledger, 0, 1, 1, false, [], [], [], [], 0, []⟩,
      kept.good, kept.within, asked, rfl, backed_opened rfl rfl rfl, ?_⟩,
    posted, rfl, yes, .back _ _ _ posted ⟨ledger, kept, rfl, no⟩⟩
  rfl

end EvidenceTest

/-- A vault, and what it took from the inbox, with what became of it. The program keeps the number of those entries and their chain. -/
structure CrossPort where
  p : Port
  did : List (Entry × Done)

def CrossPort.took (q : CrossPort) : List Entry := q.did.map (·.1)

variable {M : Type}

/-- A checked deposit names the refund address retained by the vault and the same amount. -/
def DepositAt (H : Comp) (Q : Asked) (d : Crossing) (saved : Dg × Nat) : Prop :=
  saved.2 = d.n.toNat ∧ ∃ what, Q saved.1 what ∧ d.data = carried H saved.1 what

/-- The only port update admitted for a batch is `Acts.settle`. Its step book certificate uses
the vault as its instance, advances the deposit cursor by the certified count and appends
precisely the certified exits. The records root opens under this very post-state. -/
inductive Batch (H : Comp) (Q : Asked) (vault : Dg) (T : Tie p c) (now : Nat) : Port → Port → Nat → Prop where
  | settle (a : Port) (x : Left) (root records : Dg)
      (step : BookStep H Q a.v.root vault root x)
      (held : ∀ y ∈ x.claims, Held H Q T.backend vault y)
      (cfg : BookCfg H Q T.cfg) (sigs : TakesSigs H Q T.backend vault)
      (next : NextDeposits H Q T.cfg a.v.inbox x.deposits)
      (opened : Reading H Q root T.recordsKey 4 [] records)
      (live : a.v.frozen = false)
      (recorded : a.v.inbox + x.deposits.length ≤ a.v.deposits.length)
      (matchQueue : ∀ i (hi : i < x.deposits.length), ∃ saved, a.v.deposits[a.v.inbox + i]? = some saved ∧ DepositAt H Q x.deposits[i] saved)
      (covered : amt (a.v.exits ++ x.exits.map (fun e => (e.to, e.n.toNat))) ≤ amt (a.v.deposits.take (a.v.inbox + x.deposits.length)))
      (timely : ∀ t, a.sent[a.v.inbox + x.deposits.length]? = some t → now ≤ t + a.window) :
      Batch H Q vault T now a
        ⟨{ a.v with inbox := a.v.inbox + x.deposits.length, exits := a.v.exits ++ x.exits.map (fun e => (e.to, e.n.toNat)), root := root, settledAt := now },
          a.sent, a.window, a.gap⟩ records.nat

theorem Batch.acts {H : Comp} {Q : Asked} {vault : Dg} {T : Tie p c} {now records : Nat} {a b : Port}
    (h : Batch H Q vault T now a b records) (N : Native M) : Acts H Q N vault now a [] b := by
  cases h with
  | settle x root records step held cfg sigs next opened live recorded matchQueue covered timely =>
    exact .settle _ _ _ root live (Nat.le_add_right _ _) recorded covered timely

theorem Batch.certified {H : Comp} {Q : Asked} {vault : Dg} {T : Tie p c} {now records : Nat} {a b : Port}
    (h : Batch H Q vault T now a b records) :
    b.v.settledAt = now ∧ (∃ x, BookStep H Q a.v.root vault b.v.root x ∧ ∀ y ∈ x.claims, Held H Q T.backend vault y) ∧
      ∃ y, Reading H Q b.v.root T.recordsKey 4 [] y ∧ y.nat = records := by
  cases h with
  | settle x root records step held cfg sigs next opened => exact ⟨rfl, ⟨x, step, held⟩, records, opened, rfl⟩

/-- Both the refusal test and the actual settling run use the same enrolled kernel.
Starting from a backed ledger at the old cursor, the kernel reaches the new root. -/
theorem Batch.runs {H : Comp} {Q : Asked} {vault : Dg} {T : Tie p c} {now records : Nat} {a b : Port}
    (h : Batch H Q vault T now a b records) {s : L2State} (u : Under H Q a.v s) (cursor : s.inbox = a.v.inbox)
    (nb : ¬ Broken H Q) : ∃ acts s', applyAll T.cfg T.backend s acts = some s' ∧
      PanZk.Zkvm.SolanaSquared.Book.Good s' ∧ rootOf H s' = b.v.root := by
  haveI : Nonempty T.Proof := T.canProve
  cases h with
  | settle x root records step held cfg sigs next =>
    obtain ⟨acts, s', run, good, _, _, post, _⟩ :=
      (step_refines cfg sigs step held u.good u.within u.asked u.root.symm (by rw [cursor]; exact next)).resolve_left nb
    exact ⟨acts, s', run, good, post⟩

open PanZk.Zkvm.SolanaSquared.Book (Cx ChainIn accBlocks topBlocks chain account_opens enc slotOf slot_wide nar_wide)

/-- A tick already supplies a batch. The local deposit queue is caught up, and the record
account opens under the root after the tick. No claim, deposit or exit needs to be invented. -/
theorem tick_batch {H : Comp} {Q : Asked} {T : Tie p c} {now : Nat} {a : Port} {r : Dg}
    (nb : ¬ Broken H Q) (state : Cx) (idle : state.op = 0#64) (room : state.slot + 1#64 ≠ 0#64)
    (cfg : BookCfg H Q T.cfg) (sigs : TakesSigs H Q T.backend state.inst)
    (old : chain H (topBlocks H state) = a.v.root) (acc : ChainIn H Q Dg.zero (accBlocks state))
    (pre : ChainIn H Q Dg.zero (topBlocks H state))
    (post : ChainIn H Q Dg.zero (topBlocks H { state with slot := state.slot + 1#64 }))
    {s : L2State} {v : Vault} (backed : Under H Q v s)
    (after : v.root = chain H (topBlocks H { state with slot := state.slot + 1#64 }))
    {account : PanZk.Zkvm.SolanaSquared.VkAccount}
    (stored : (wide T.recordsKey, .vk account) ∈ s.accounts) (commitment : account.commitment = wide r)
    (live : a.v.frozen = false) (caught : a.v.inbox = a.v.deposits.length)
    (sent : a.sent.length = a.v.inbox) (covered : amt a.v.exits ≤ amt a.v.deposits) :
    Batch H Q state.inst T now a
      ⟨{ a.v with root := chain H (topBlocks H { state with slot := state.slot + 1#64 }), settledAt := now },
        a.sent, a.window, a.gap⟩ r.nat := by
  have step : BookStep H Q a.v.root state.inst (chain H (topBlocks H { state with slot := state.slot + 1#64 })) { acts := 1 } :=
    ⟨4, state, idle, rfl, acc, pre, old, .more (.tick state idle room) (.halt _ idle acc post)⟩
  have path := account_opens nb backed stored
  change PanZk.Zkvm.SolanaSquared.Book.Opens H Q v.root (PanZk.Zkvm.SolanaSquared.Book.slot (wide T.recordsKey))
    (enc (wide T.recordsKey) (.vk account)) at path
  rw [slot_wide, after] at path
  have opened : Reading H Q (chain H (topBlocks H { state with slot := state.slot + 1#64 })) T.recordsKey 4 [] r :=
    ⟨enc (wide T.recordsKey) (.vk account), r, [], by simp [enc, nar_wide], path, by simp [enc, commitment, nar_wide], rfl, rfl⟩
  have batch := Batch.settle (T := T) (now := now) a { acts := 1 } _ r step (by simp) cfg sigs
    (by intro i hi; simp at hi) opened live (by simpa using caught.le) (by intro i hi; simp at hi)
    (by simpa [caught] using covered) (by intro t ht; simp [List.getElem?_eq_none (Nat.le_of_eq sent)] at ht)
  simpa using batch

/-- The send instruction has the same empty payout list but it extends the queue. -/
#tooth tooth_send_is_no_batch : ∀ {H : Comp} {Q : Asked} {vault : Dg} {T : Tie p c} {now records : Nat} {a b : Port},
    b.sent = a.sent ++ [a.counts now] → ¬ Batch H Q vault T now a b records := by
  intro H Q vault T now records a b grows batch
  have same : b.sent = a.sent := by cases batch; rfl
  have := congrArg List.length (same.symm.trans grows)
  simp at this

/-- Substituting a different records root for a particular settlement would break its opening. -/
#tooth tooth_no_substitute_records_root : ∀ {H : Comp} {Q : Asked} {vault : Dg} {T : Tie p c} {now r r' : Nat} {a b : Port},
    ¬ Broken H Q → Batch H Q vault T now a b r → r ≠ r' → ¬ Batch H Q vault T now a b r' := by
  intro H Q vault T now r r' a b nb first ne second
  obtain ⟨x, hx, rfl⟩ := first.certified.2.2
  obtain ⟨y, hy, rfl⟩ := second.certified.2.2
  exact ne (congrArg Dg.nat (reading_unique nb hx hy))

/-- **A batch settles** in slot `now`: as `Port` has it, and it opened the inbox in the block `b`. -/
structure Settles (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (T : Tie p c) (now : Nat) (q q' : CrossPort) (b : Nat) (new : List (Entry × Done)) (L : Nat) : Prop where
  batch : ∃ records, Batch H Q vault T now q.p q'.p records ∧
    ∀ x ∈ new, x.2.root = q'.p.v.root ∧ x.2.records = records
  did : q'.did = q.did ++ new
  /-- The block is recent and its timestamp has passed. -/
  fresh : T.remote.stamp b ≤ T.time now ∧ T.time now ≤ T.remote.stamp b + T.lag
  len : Evidence T.I T.N T.F (.evm T.chain T.address 4) b L
  within : q'.took.length ≤ L
  /-- The entries taken are the ones there: the chain after them is the contract's. -/
  chain : Evidence T.I T.N T.F (.evm T.chain T.address (8 * q'.took.length)) b (chainOf q'.took)
  fits : ∀ e ∈ q'.took, e.Fits
  /-- The first one left behind is not over its time. -/
  timely : q'.took.length < L → ∃ t, Evidence T.I T.N T.F (.evm T.chain T.address (8 * (q'.took.length + 1) + 1)) b t ∧ T.time now ≤ t + T.window
  answered : ∀ x ∈ new, Answers H Q T x.1 x.2

theorem Settles.acts {H : Comp} {Q : Asked} {N : Native M} {vault : Dg} {T : Tie p c} {now b L : Nat}
    {q q' : CrossPort} {new : List (Entry × Done)} (s : Settles H Q N vault T now q q' b new L) :
    Acts H Q N vault now q.p [] q'.p := by
  obtain ⟨_, batch, _⟩ := s.batch
  exact batch.acts N

/-- A block dated after the settlement cannot satisfy freshness even with a generous lag. -/
#tooth tooth_no_future_inbox : ∀ {H : Comp} {Q : Asked} {N : Native M} {vault : Dg} {T : Tie p c}
    {now b L : Nat} {q q' : CrossPort} {new : List (Entry × Done)}, T.time now < T.remote.stamp b →
    ¬ Settles H Q N vault T now q q' b new L := by
  intro H Q N vault T now b L q q' new future s
  exact Nat.not_lt_of_ge s.fresh.1 future

/-- One instruction in slot `now`: a batch, or one that settles nothing. -/
inductive CrossActs (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (T : Tie p c) (now : Nat) : CrossPort → List (Dg × Nat) → CrossPort → Prop where
  | settle (q q' : CrossPort) (b L : Nat) (new : List (Entry × Done)) (s : Settles H Q N vault T now q q' b new L) : CrossActs H Q N vault T now q [] q'
  | other (q : CrossPort) (ps : List (Dg × Nat)) (p' : Port) (m : Acts H Q N vault now q.p ps p')
      (quiet : p'.v.settledAt = q.p.v.settledAt ∧ p'.v.root = q.p.v.root ∧ p'.v.inbox = q.p.v.inbox ∧ p'.v.exits = q.p.v.exits) : CrossActs H Q N vault T now q ps ⟨p', q.did⟩

/-- An instruction is one of the two. -/
theorem CrossActs.cases_ {H : Comp} {Q : Asked} {N : Native M} {vault : Dg} {T : Tie p c} {now : Nat} {q q' : CrossPort} {ps : List (Dg × Nat)} (m : CrossActs H Q N vault T now q ps q') :
    (∃ b new L, Settles H Q N vault T now q q' b new L) ∨
      (q'.did = q.did ∧ q'.p.v.settledAt = q.p.v.settledAt ∧ Acts H Q N vault now q.p ps q'.p) := by
  cases m with
  | settle => exact .inl ⟨_, _, _, by assumption⟩
  | other _ _ m quiet => exact .inr ⟨rfl, quiet.1, m⟩

/-- A vault with the rule that some instructions led to, the last in slot `clock`. Its lease counted from `start` at first. -/
inductive CrossSince (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (T : Tie p c) (start : Nat) : Nat → CrossPort → Prop where
  | opened {clock : Nat} {p' : Port} (h : Since H Q N vault clock p') (at_ : p'.v.settledAt ≤ start) : CrossSince H Q N vault T start clock ⟨p', []⟩
  | then_ {clock : Nat} {q q' : CrossPort} {ps : List (Dg × Nat)} (now : Nat) (on : clock ≤ now) (h : CrossSince H Q N vault T start clock q)
      (m : CrossActs H Q N vault T now q ps q') : CrossSince H Q N vault T start now q'

/-- Two byte strings with one Keccak-256 hash are at hand: two nodes of tries that were shown, or what was hashed for an entry taken and for one in the contract. -/
def Bad (T : Tie p c) (q : CrossPort) : Prop :=
  (∃ a b, T.N a ∧ T.N b ∧ a ≠ b ∧ evmKeccak a = evmKeccak b) ∨ ∃ b, LinkClash q.took (T.remote.es b)

variable {H : Comp} {Q : Asked} {N : Native M} {vault : Dg} {T : Tie p c}

theorem Bad.grows {q q' : CrossPort} {new : List (Entry × Done)} (h : Bad T q) (did : q'.did = q.did ++ new) : Bad T q' := by
  rcases h with h | ⟨b, h⟩
  · exact .inl h
  · refine .inr ⟨b, ?_⟩
    have := h.mono (new.map (·.1)) []
    unfold CrossPort.took at this ⊢
    rw [did, List.map_append]
    simpa using this

open Dreggference.Finality.MarketBridge (marketEvidence_evm_iff)

/-- Check one pair of link inputs against the two exhibited lists. -/
def checkLinkPair (l m : List Entry) (x y : Bytes) : Bool :=
  x != y && (linksOf l).contains x && (linksOf m).contains y && keccakNat x == keccakNat y

theorem linkClash_of_check {l m : List Entry} {x y : Bytes}
    (ok : checkLinkPair l m x y = true) : LinkClash l m := by
  simp only [checkLinkPair, Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem, beq_iff_eq] at ok
  exact ⟨x, ok.1.1.2, y, ok.1.2, ok.1.1.1, ok.2⟩

/-- Only the entries before the cursor in this settlement are needed to
exhibit a link conflict. A node conflict names two actual nodes shown. -/
inductive BadAt (T : Tie p c) (q : CrossPort) (b : Nat) : Prop where
  | nodes (x y : Bytes) (hx : T.N x) (hy : T.N y)
      (failed : MarketEvidence.checkApart [x, y] = false)
  | links (x y : Bytes)
      (checked : checkLinkPair q.took ((T.remote.es b).take q.took.length) x y = true)

theorem BadAt.bad {q : CrossPort} {b : Nat} (h : BadAt T q b) : Bad T q := by
  cases h with
  | nodes x y hx hy failed =>
    have sep : ¬ MarketEvidence.Apart (· ∈ [x, y]) := fun a =>
      Bool.false_ne_true (failed.symm.trans ((MarketEvidence.checkApart_iff _).mpr a))
    simp only [MarketEvidence.Apart, Classical.not_forall] at sep
    obtain ⟨a, d, ha, hd, eq, ne⟩ := sep
    have seen : ∀ n ∈ [x, y], T.N n := by simp [hx, hy]
    exact .inl ⟨a, d, seen _ ha, seen _ hd, ne, eq⟩
  | links x y checked =>
    refine .inr ⟨b, ?_⟩
    have clash := (linkClash_of_check checked).mono [] ((T.remote.es b).drop q.took.length)
    rwa [List.append_nil, List.take_append_drop] at clash

theorem BadAt.of_nodes {q : CrossPort} {b : Nat}
    (h : ∃ x y, T.N x ∧ T.N y ∧ x ≠ y ∧ evmKeccak x = evmKeccak y) : BadAt T q b := by
  obtain ⟨x, y, hx, hy, ne, eq⟩ := h
  refine .nodes x y hx hy (Bool.eq_false_iff.mpr fun ok => ?_)
  exact ne ((MarketEvidence.checkApart_iff _).mp ok x y (by simp) (by simp) eq)

/-- Even a genuine link repeated on both sides is not a conflict. An
empty prefix cannot supply the other link. -/
theorem same_link_ok (e : Entry) :
    let x := link 0 0 e
    x ∈ linksOf [e] ∧ checkLinkPair [e] [e] x x = false ∧
      ∀ y, checkLinkPair [e] [] x y = false := by
  intro x
  refine ⟨List.mem_cons_self, ?_, fun y => ?_⟩
  · simp [checkLinkPair]
  · simp [checkLinkPair, linksOf, linksFrom]

/-- Compare the two actual trie openings through the EVM market bridge.
Only their nodes enter the digest comparison. -/
theorem evidence_is_storage {b k x : Nat} (hk : k < 2 ^ 256) (h : Evidence T.I T.N T.F (.evm T.chain T.address k) b x) :
    (∃ a b, T.N a ∧ T.N b ∧ a ≠ b ∧ evmKeccak a = evmKeccak b) ∨ x = slot c (T.remote.world b) k := by
  obtain ⟨root, ap, sp, hr, ha, hs, hw⟩ := marketEvidence_evm_iff.mpr h
  obtain ⟨root', ap', sp', hr', ha', hs', hw'⟩ := marketEvidence_evm_iff.mpr
    (T.shows b (by rw [hr]; exact Option.some_ne_none _) k hk)
  obtain rfl := Option.some.inj (hr.symm.trans hr')
  let nodes := ap ++ sp ++ ap' ++ sp'
  by_cases ok : MarketEvidence.checkApart nodes = true
  · exact .inr (MarketEvidence.word_unique ((MarketEvidence.checkApart_iff _).mp ok)
      (by intro n hn; simp [nodes, hn]) (by intro n hn; simp [nodes, hn])
      (by intro n hn; simp [nodes, hn]) (by intro n hn; simp [nodes, hn]) hw hw')
  · rw [MarketEvidence.checkApart_iff] at ok
    simp only [MarketEvidence.Apart, Classical.not_forall] at ok
    obtain ⟨a, d, h₁, h₂, eq, ne⟩ := ok
    have seen : ∀ n ∈ nodes, T.N n := by
      intro n hn
      simp only [nodes, List.mem_append] at hn
      rcases hn with ((h | h) | h) | h
      · exact ha _ h
      · exact hs _ h
      · exact ha' _ h
      · exact hs' _ h
    exact .inl ⟨a, d, seen _ h₁, seen _ h₂, ne, eq⟩

/-- **What a batch has taken is the beginning of the contract's list.** -/
theorem Settles.took_at {now : Nat} {q q' : CrossPort} {b L : Nat} {new : List (Entry × Done)} (s : Settles H Q N vault T now q q' b new L) :
    BadAt T q' b ∨ (L = (T.remote.es b).length ∧ q'.took = (T.remote.es b).take q'.took.length) := by
  have holds := T.remote.holds b
  have room := holds.room
  rcases evidence_is_storage (by decide) s.len with bad | len
  · exact .inl (.of_nodes bad)
  rw [holds.len] at len
  have within := s.within
  rcases evidence_is_storage (by omega) s.chain with bad | chain
  · exact .inl (.of_nodes bad)
  rw [holds.chain _ (by omega)] at chain
  rcases chain_binds _ _ _ rfl (by rw [List.length_take]; omega) s.fits
      (fun e he => by
        obtain ⟨i, hi⟩ := List.getElem?_of_mem (List.mem_of_mem_take he)
        exact (holds.rows i e hi).1) (by omega) chain with same | clash
  · exact .inr ⟨len, same⟩
  · obtain ⟨x, hx, y, hy, ne, eq⟩ := clash
    exact .inl (.links x y (by simp [checkLinkPair, hx, hy, ne, eq]))

theorem Settles.took_is {now : Nat} {q q' : CrossPort} {b L : Nat} {new : List (Entry × Done)} (s : Settles H Q N vault T now q q' b new L) :
    Bad T q' ∨ (L = (T.remote.es b).length ∧ q'.took = (T.remote.es b).take q'.took.length) :=
  s.took_at.imp BadAt.bad id

/-- **No batch leaves an entry behind that is over its time.** The entry `i` was there after block `b₀`, whose time is no later than the entry's. A batch that settles when `lag` and `window` are both over,
counted from the entry's time, has taken it. -/
theorem no_batch_leaves_it_behind_at {now : Nat} {q q' : CrossPort} {b L : Nat} {new : List (Entry × Done)} (s : Settles H Q N vault T now q q' b new L) {b₀ i : Nat} {e : Entry}
    (at_ : (T.remote.es b₀)[i]? = some e) (early : T.remote.stamp b₀ ≤ e.time) (late : e.time + max T.lag T.window < T.time now) : BadAt T q' b ∨ q'.took[i]? = some e := by
  rcases s.took_at with bad | ⟨len, took⟩
  · exact .inl bad
  have fresh := s.fresh.2
  -- The block is not before the entry's.
  have le : b₀ ≤ b := by
    by_cases q : b₀ ≤ b
    · exact q
    · have := T.remote.ordered b b₀ (by omega)
      omega
  obtain ⟨more, grown⟩ := T.remote.grows b₀ b le
  have here : (T.remote.es b)[i]? = some e := by rw [← grown, List.getElem?_append_left (List.getElem?_eq_some_iff.1 at_).1]; exact at_
  by_cases taken : i < q'.took.length
  · right
    rw [took, List.getElem?_take, ite_eq_left taken]; exact here
  -- Else the first left behind is no later than it.
  have li := (List.getElem?_eq_some_iff.1 here).1
  obtain ⟨t, ht, wait⟩ := s.timely (by omega)
  have holds := T.remote.holds b
  have room := holds.room
  rcases evidence_is_storage (by omega) ht with bad | is
  · exact .inl (.of_nodes bad)
  have first := List.getElem?_eq_getElem (show q'.took.length < (T.remote.es b).length by omega)
  rw [(holds.rows _ _ first).2.1] at is
  have := holds.mono (i - q'.took.length) _ _ e first (by rw [show q'.took.length + (i - q'.took.length) = i by omega]; exact here)
  omega

theorem no_batch_leaves_it_behind {now : Nat} {q q' : CrossPort} {b L : Nat} {new : List (Entry × Done)} (s : Settles H Q N vault T now q q' b new L) {b₀ i : Nat} {e : Entry}
    (at_ : (T.remote.es b₀)[i]? = some e) (early : T.remote.stamp b₀ ≤ e.time) (late : e.time + max T.lag T.window < T.time now) : Bad T q' ∨ q'.took[i]? = some e :=
  (no_batch_leaves_it_behind_at s at_ early late).imp BadAt.bad id

theorem cross_port {start clock : Nat} {q : CrossPort} (h : CrossSince H Q N vault T start clock q) : Since H Q N vault clock q.p := by
  induction h with
  | opened h => exact h
  | then_ now on _ m ih =>
    rcases m.cases_ with ⟨_, _, _, s⟩ | ⟨_, _, m⟩
    · exact .then_ now on ih s.acts
    · exact .then_ now on ih m

/-- A suffix of the actual instruction history, including instructions that settle nothing. -/
inductive Continues (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (T : Tie p c) (fromSlot : Nat) (z : CrossPort) :
    Nat → CrossPort → Prop where
  | here : Continues H Q N vault T fromSlot z fromSlot z
  | step {clock now : Nat} {a b : CrossPort} {ps : List (Dg × Nat)}
      (h : Continues H Q N vault T fromSlot z clock a) (on : clock ≤ now) (m : CrossActs H Q N vault T now a ps b) :
      Continues H Q N vault T fromSlot z now b

/-- The batch that appended this position, with the roots it certified. Later batches may
change the vault root, so retain the original prefix through the end of that settlement. -/
structure AnsweredAt (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (T : Tie p c)
    (start clock : Nat) (q : CrossPort) (i : Nat) (e : Entry) (d : Done) : Prop where
  fits : e.Fits
  answer : Answers H Q T e d
  settled : ∃ now a z b new L, Settles H Q N vault T now a z b new L ∧
    a.did.length ≤ i ∧ z.did[i]? = some (e, d) ∧ z.did <+: q.did ∧
    Batch H Q vault T now a.p z.p d.records ∧ d.root = z.p.v.root ∧
    (∃ t, CrossSince H Q N vault T start t a ∧ t ≤ now) ∧ Continues H Q N vault T now z clock q

theorem AnsweredAt.opened {start clock : Nat} {q : CrossPort} {i : Nat} {e : Entry} {d : Done}
    (h : AnsweredAt H Q N vault T start clock q i e d) :
    ∃ y, Reading H Q d.root T.recordsKey 4 [] y ∧ y.nat = d.records := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, batch, root, _⟩ := h.settled
  rw [root]; exact batch.certified.2.2

/-- If the settling ledger is available and backed, the pinned account really has this
records commitment in the ledger, even if a later batch changed the account. -/
theorem AnsweredAt.in_ledger {start clock : Nat} {q : CrossPort} {i : Nat} {e : Entry} {d : Done}
    (h : AnsweredAt H Q N vault T start clock q i e d) {s : L2State} {v : Vault} (u : Under H Q v s)
    (root : d.root = v.root) (nb : ¬ Broken H Q) :
    ∃ a ∈ s.accounts, (PanZk.Zkvm.SolanaSquared.Book.enc a.1 a.2).head? = some T.recordsKey ∧
      ∃ y : Dg, (PanZk.Zkvm.SolanaSquared.Book.enc a.1 a.2)[4]? = some y ∧ y.nat = d.records := by
  obtain ⟨y, read, num⟩ := h.opened
  obtain ⟨a, ha, _, key, x, way, hx, hw, down⟩ :=
    (PanZk.Zkvm.SolanaSquared.Book.MarketEvidence.reading_is_the_ledgers u.good u.within u.asked
      (root.trans u.root) u.backed read).resolve_left nb
  have empty : way = [] := List.map_eq_nil_iff.mp hw
  subst way
  have eq : x = y := down
  exact ⟨a, ha, key, x, hx, by rw [eq, num]⟩

/-- Keep the index, since two occurrences may even have identical entry and answer bytes. -/
theorem cross_answered {start clock : Nat} {q : CrossPort} (h : CrossSince H Q N vault T start clock q) :
    ∀ i e d, q.did[i]? = some (e, d) → AnsweredAt H Q N vault T start clock q i e d := by
  induction h with
  | opened => simp
  | @then_ clock q q' ps now on prior m ih =>
    intro i e d at_
    have keep (more : List (Entry × Done)) (did : q'.did = q.did ++ more) (old : i < q.did.length) :
        AnsweredAt H Q N vault T start now q' i e d := by
      rw [did, List.getElem?_append_left old] at at_
      obtain ⟨fit, answer, when_, a, z, b, new, L, s, le, pos, ⟨tail, pre⟩, batch, root, before, after⟩ := ih i e d at_
      exact ⟨fit, answer, when_, a, z, b, new, L, s, le, pos, ⟨tail ++ more, by rw [← List.append_assoc, pre, did]⟩, batch, root, before, .step after on m⟩
    rcases m.cases_ with ⟨b, new, L, s⟩ | ⟨did, _⟩
    · by_cases old : i < q.did.length
      · exact keep new s.did old
      have mem := List.mem_of_getElem? at_
      have here : (e, d) ∈ new := by
        rw [s.did, List.getElem?_append_right (by omega)] at at_
        exact List.mem_of_getElem? at_
      obtain ⟨records, batch, pins⟩ := s.batch
      obtain ⟨root, recs⟩ := pins _ here
      refine ⟨s.fits e (List.mem_map_of_mem (f := Prod.fst) mem), s.answered _ here, now, q, q', b, new, L, s,
        by omega, at_, ⟨[], List.append_nil _⟩, ?_, root, ⟨clock, prior, on⟩, .here⟩
      change d.records = records at recs
      rw [recs]; exact batch
    · have lt := (List.getElem?_eq_some_iff.1 at_).1
      rw [did] at lt
      exact keep [] (by rw [did, List.append_nil]) lt

/-- While an entry is not taken, the last batch settled in its time. -/
theorem last_batch_in_time {start clock : Nat} {q : CrossPort} (h : CrossSince H Q N vault T start clock q) {b₀ i : Nat} {e : Entry} (at_ : (T.remote.es b₀)[i]? = some e)
    (early : T.remote.stamp b₀ ≤ e.time) : Bad T q ∨ q.took[i]? = some e ∨ q.p.v.settledAt ≤ start ∨ T.time q.p.v.settledAt ≤ e.time + max T.lag T.window := by
  induction h with
  | opened _ le => exact .inr (.inr (.inl le))
  | @then_ clock q q' ps now on _ m ih =>
    rcases m.cases_ with ⟨b, new, L, s⟩ | ⟨did, settled, _⟩
    · have grown : ∀ x, q.took[i]? = some x → q'.took[i]? = some x := fun x hx => by
        have : q'.took = q.took ++ new.map (·.1) := by unfold CrossPort.took; rw [s.did, List.map_append]
        rw [this, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1]; exact hx
      rcases ih with bad | took | old
      · exact .inl (bad.grows s.did)
      · exact .inr (.inl (grown _ took))
      by_cases late : e.time + max T.lag T.window < T.time now
      · rcases no_batch_leaves_it_behind s at_ early late with bad | took
        · exact .inl bad
        · exact .inr (.inl took)
      · obtain ⟨_, batch, _⟩ := s.batch
        exact .inr (.inr (.inr (by rw [batch.certified.1]; omega)))
    · have same : q'.took = q.took := by unfold CrossPort.took; rw [did]
      unfold Bad at ih ⊢
      rw [same, settled]; exact ih

/-- **Any chain forces an entry in, or opens the way out.** The entry `i` was in the inbox after block `b₀` of its chain, at a time no later than its own; no node of the ledger helps, and nobody takes what
the holder sends on Solana. Slot `S` is one when `lag` and `window` are over, counted from the entry's time. Once the lease and the slots past it are over, counted from `S`, one of these is so, unless the opened storage or inbox chain exhibits a hash clash:

* a batch took the entry and answered it: its transaction was done, a record that names its recipient is under the root of the batch's records, the posted call with its proofs was refused by the kernel, or the exhibited payload did not decode;
* no batch settles from slot `S` on but one that has taken it, and anybody freezes the vault, if it is not frozen: given a backed ledger under that root and no broken book hash, each authorized positive amount within the remaining account balance can then be paid without the committee. -/
theorem any_l1_forces_inclusion_or_crosschain_exit {start clock : Nat} {q : CrossPort} (h : CrossSince H Q N vault T start clock q) {b₀ i : Nat} {e : Entry}
    (at_ : (T.remote.es b₀)[i]? = some e) (early : T.remote.stamp b₀ ≤ e.time) {S now : Nat} (deadline : e.time + max T.lag T.window < T.time S)
    (over : max start S + q.p.v.lease + q.p.v.wind < now) :
    Bad T q ∨ (∃ d, q.did[i]? = some (e, d) ∧ AnsweredAt H Q N vault T start clock q i e d) ∨
      ((∀ slot q' b new L, S ≤ slot → Settles H Q N vault T slot q q' b new L → Bad T q' ∨ q'.took[i]? = some e) ∧
        ∃ v, (q.p.v.frozen = true ∧ v = q.p.v ∨ Moves H Q N vault now q.p.v [] v) ∧ v.frozen = true ∧ v.root = q.p.v.root ∧
          (¬ Broken H Q → ∀ s, Under H Q v s → ∀ a ∈ s.accounts, ∀ sig to n,
            Takes H Q N vault (PanZk.Zkvm.SolanaSquared.Book.enc a.1 a.2) (PanZk.Zkvm.SolanaSquared.Book.out v.escaped (PanZk.Zkvm.SolanaSquared.Book.slot a.1)) sig to n → 0 < n →
            PanZk.Zkvm.SolanaSquared.Book.out v.escaped (PanZk.Zkvm.SolanaSquared.Book.slot a.1) + n ≤ PanZk.Zkvm.SolanaSquared.Book.lam a.2 →
            ∃ v', Moves H Q N vault now v [(to, n)] v')) := by
  rcases last_batch_in_time h at_ early with bad | took | last
  · exact .inl bad
  · refine .inr (.inl ?_)
    unfold CrossPort.took at took
    rw [List.getElem?_map] at took
    obtain ⟨⟨e', d⟩, hd, rfl⟩ := Option.map_eq_some_iff.1 took
    exact ⟨d, hd, cross_answered h i _ d hd⟩
  refine .inr (.inr ⟨fun slot q' b new L le s => no_batch_leaves_it_behind s at_ early (Nat.lt_of_lt_of_le deadline (T.forward _ _ le)), ?_⟩)
  have before : q.p.v.settledAt ≤ max start S := by
    rcases last with l | l
    · omega
    · by_cases le : S ≤ q.p.v.settledAt
      · have := T.forward _ _ le
        omega
      · omega
  have reached := port_reached (cross_port h)
  by_cases f : q.p.v.frozen = true
  · exact ⟨q.p.v, .inl ⟨f, rfl⟩, f, rfl, fun nb s u => ((no_permanent_lock_under_dead_committee nb reached now).2 f u).2.2.1⟩
  · have m : Moves H Q N vault now q.p.v [] { q.p.v with frozen := true } := .windOut _ (by simpa using f) (by omega)
    exact ⟨_, .inr m, rfl, rfl, fun nb s u => ((no_permanent_lock_under_dead_committee nb (.then_ now reached m) now).2 rfl u).2.2.1⟩

/-- A certified port settlement that answers the full inbox at a recent known block lifts to a cross-chain settlement. -/
theorem whoever_takes_all_settles {now b : Nat} {q : CrossPort} {p' : Port} {records : Nat} (m : Batch H Q vault T now q.p p' records) (known : T.F.evm T.chain b ≠ none)
    (fresh : T.remote.stamp b ≤ T.time now ∧ T.time now ≤ T.remote.stamp b + T.lag) {new : List (Entry × Done)} (all : q.took ++ new.map (·.1) = T.remote.es b)
    (pins : ∀ x ∈ new, x.2.root = p'.v.root ∧ x.2.records = records) (answered : ∀ x ∈ new, Answers H Q T x.1 x.2) :
    CrossActs H Q N vault T now q [] ⟨p', q.did ++ new⟩ := by
  have holds := T.remote.holds b
  have room := holds.room
  have took : (⟨p', q.did ++ new⟩ : CrossPort).took = T.remote.es b := by rw [← all]; simp [CrossPort.took]
  refine .settle _ _ b (T.remote.es b).length new ⟨⟨records, m, pins⟩, rfl, fresh, ?_, by rw [took], ?_, fun e he => ?_, fun lt => ?_, answered⟩
  · rw [← holds.len]; exact T.shows b known 4 (by decide)
  · rw [took]
    have := T.shows b known (8 * (T.remote.es b).length) (by omega)
    rwa [holds.chain _ (Nat.le_refl _), List.take_length] at this
  · rw [took] at he
    obtain ⟨i, hi⟩ := List.getElem?_of_mem he
    exact (holds.rows i e hi).1
  · rw [took] at lt; exact absurd lt (Nat.lt_irrefl _)

/-- **What the rule costs.** While no block of the inbox's chain that a receiver has is recent, no batch settles, whatever is in it: a freeze is a separate move once the lease and wind-out delay are over. -/
theorem tooth_a_silent_chain_stops_the_vault {now : Nat} (silent : ∀ b, T.F.evm T.chain b ≠ none → T.remote.stamp b + T.lag < T.time now) (q q' : CrossPort) (b L : Nat)
    (new : List (Entry × Done)) : ¬ Settles H Q N vault T now q q' b new L := fun s => by
  obtain ⟨root, _, _, hr, _⟩ := s.len
  have := silent b (by rw [hr]; exact Option.some_ne_none _)
  have := s.fresh.2
  omega

/-! ### A forced exit is paid on the inbox's chain -/

theorem be_length {len n : Nat} (h : len ≤ 32) : (be len n).length = len := by unfold be; rw [List.length_drop, word_length]; omega

theorem toNat_be {len n : Nat} (h : len ≤ 32) (hn : n < 256 ^ len) : Bytes.toNat (be len n) = n := by
  have hl := be_length (n := n) h
  have lt := Bytes.toNat_lt (be len n)
  have s := P3OrdinaryRun.toNat_append ((word n).take (32 - len)) (be len n)
  have small : n < 2 ^ 256 := Nat.lt_of_lt_of_le hn (by
    rw [show (2 : Nat) ^ 256 = 256 ^ 32 by decide]; exact Nat.pow_le_pow_right (by decide) h)
  rw [show (word n).take (32 - len) ++ be len n = word n from List.take_append_drop _ _, toNat_word small, hl] at s
  rw [hl] at lt
  generalize Bytes.toNat ((word n).take (32 - len)) = a at s
  cases a with
  | zero => omega
  | succ a => rw [Nat.succ_mul] at s; omega

/-- The number that begins at byte `o` of the call data, when `a` is there. -/
theorem field_at {pre a post : Bytes} {o : Nat} (h : ctx.calldata = pre ++ (a ++ post)) (ho : pre.length = o) (ha : a.length ≤ 32) :
    at_ ctx o / 256 ^ (32 - a.length) = Bytes.toNat a := by
  have r : cdRange ctx o 32 = a ++ List.takeD (32 - a.length) post 0 := by
    unfold cdRange List.sliceD
    rw [h, List.drop_left' ho]
    apply List.ext_getElem
    · simp only [List.length_append, List.length_takeD]; omega
    · intro i h1 h2
      rw [takeD_get, List.getElem_append]
      split
      · next lt => rw [List.getD_eq_getElem?_getD, List.getElem?_append_left lt, List.getElem?_eq_getElem lt]; rfl
      · next ge => rw [takeD_get, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD]
  unfold at_
  have lt := Bytes.toNat_lt (List.takeD (32 - a.length) post 0)
  rw [List.length_takeD] at lt
  rw [r, P3OrdinaryRun.toNat_append, List.length_takeD, Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt lt, Nat.add_zero]

/-- Parse the escrow call and recover the exact order and recipient from the record bytes. -/
private theorem escrow_record_pays {pe : OrderEscrow.Params} {w w' : World} (o : OrderEscrow.Outcome pe ctx w w') (funded : slot ctx w (OrderEscrow.orderId ctx) = 1)
    {pre : Bytes} {program genesis address order time payer payee : Nat} (hp : payee < 2 ^ 160) (ho : order < 2 ^ 256) (len : pre.length = 394)
    (shown : ctx.calldata = pre ++ record program genesis address order time payer payee) :
    order = OrderEscrow.orderId ctx ∧ ∃ w0 w1, Ran ctx true w w0 pe.gate 0 (callInput OrderEscrow.Sel.known [keccakNat (record program genesis address order time payer payee)] []) [1] ∧
      slot ctx w1 (OrderEscrow.orderId ctx) = 2 ∧ Ran ctx false w1 w' payee (OrderEscrow.amount ctx) [] [] := by
  have l19 : (be 19 OrderEscrow.accountTag).length = 19 := be_length (by decide)
  have l8 : ∀ n, (be 8 n).length = 8 := fun n => be_length (by decide)
  have l1 : (be 1 1).length = 1 := be_length (by decide)
  have l20 : (be 20 payee).length = 20 := be_length (by decide)
  have wl := word_length
  have leaf : OrderEscrow.leaf ctx = keccakNat (record program genesis address order time payer payee) := by
    unfold OrderEscrow.leaf cdRange List.sliceD
    rw [shown, List.drop_left' len, List.takeD_eq_take _ (by simp only [record, List.length_append, l19, l8, l1, l20, wl]; decide),
      List.take_of_length_le (by simp only [record, List.length_append, l19, l8, l1, l20, wl]; decide)]
  have hrecord : OrderEscrow.recordOf ctx = order := by
    have := field_at (ctx := ctx) (o := 517)
      (pre := pre ++ be 19 OrderEscrow.accountTag ++ word program ++ word genesis ++ word address ++ be 8 OrderEscrow.recordTag) (a := word order)
      (post := be 1 1 ++ (be 8 time ++ (word payer ++ be 20 payee))) (by rw [shown, record]; simp only [List.append_assoc])
      (by simp only [List.length_append, len, l19, l8, wl]) (Nat.le_of_eq (wl _))
    rw [toNat_word ho, wl] at this
    simpa [OrderEscrow.recordOf] using this
  have hkind : OrderEscrow.kind ctx = 1 := by
    have := field_at (ctx := ctx) (o := 549)
      (pre := pre ++ be 19 OrderEscrow.accountTag ++ word program ++ word genesis ++ word address ++ be 8 OrderEscrow.recordTag ++ word order) (a := be 1 1)
      (post := be 8 time ++ (word payer ++ be 20 payee)) (by rw [shown, record]; simp only [List.append_assoc])
      (by simp only [List.length_append, len, l19, l8, wl]) (by rw [l1]; decide)
    rw [toNat_be (by decide) (by decide), l1] at this
    rw [← this]
    show _ / 2 ^ 248 = _ / 256 ^ 31
    rw [show (2 : Nat) ^ 248 = 256 ^ 31 by decide]
  have hpayee : OrderEscrow.payee ctx = payee := by
    have := field_at (ctx := ctx) (o := 590)
      (pre := pre ++ be 19 OrderEscrow.accountTag ++ word program ++ word genesis ++ word address ++ be 8 OrderEscrow.recordTag ++ word order ++ be 1 1 ++ be 8 time ++ word payer)
      (a := be 20 payee) (post := []) (by rw [shown, record]; simp only [List.append_assoc, List.append_nil])
      (by simp only [List.length_append, len, l19, l8, l1, wl]) (by rw [l20]; decide)
    rw [toNat_be (by decide) (by rw [show (256 : Nat) ^ 20 = 2 ^ 160 by decide]; exact hp), l20] at this
    rw [← this]
    show _ / 2 ^ 96 = _ / 256 ^ 12
    rw [show (2 : Nat) ^ 96 = 256 ^ 12 by decide]
  cases o with
  | funded _ new => rw [new] at funded; exact absurd funded (by decide)
  | settled w0 w1 _ to _ known own who closed _ paid =>
    refine ⟨hrecord.symm.trans own.2.2, w0, w1, by rw [← leaf]; exact known, closed, ?_⟩
    rcases who with ⟨_, _, is, _⟩ | ⟨k, _⟩
    · rw [is, hpayee] at paid; exact paid
    · rw [hkind] at k; exact absurd k (by decide)

/-- Given a successful `OrderEscrow.Outcome` on an already funded order, with the record
of this indexed paid answer, the escrow closes the order before calling the entry's recipient. The gate is asked about the very same hash whose
path opens under the records commitment of the settlement that took the entry. -/
theorem exit_pays_the_recipient {start clock i : Nat} {q : CrossPort}
    (history : CrossSince H Q N vault T start clock q) {e : Entry} {root : Dg}
    {records address time payer index : Nat} {sibs : List Nat}
    (paid : q.did[i]? = some (e, ⟨root, records, .paid address time payer index sibs⟩))
    {pe : OrderEscrow.Params} {w w' : World} (o : OrderEscrow.Outcome pe ctx w w')
    (funded : slot ctx w (OrderEscrow.orderId ctx) = 1) {pre : Bytes} (len : pre.length = 394)
    (shown : ctx.calldata = pre ++ record T.program T.genesis address e.digest time payer e.recipient) :
    e.kind = .pocketExit ∧ e.digest = OrderEscrow.orderId ctx ∧
      (∃ y, Reading H Q root T.recordsKey 4 [] y ∧ y.nat = records) ∧
      sibs.length = WhirOrderGate.depth ∧ index < 2 ^ WhirOrderGate.depth ∧
      climbs (keccakNat (record T.program T.genesis address e.digest time payer e.recipient)) index sibs = records ∧
      ∃ w0 w1, Ran ctx true w w0 pe.gate 0 (callInput OrderEscrow.Sel.known
        [keccakNat (record T.program T.genesis address e.digest time payer e.recipient)] []) [1] ∧
        slot ctx w1 (OrderEscrow.orderId ctx) = 2 ∧ Ran ctx false w1 w' e.recipient (OrderEscrow.amount ctx) [] [] := by
  have h := cross_answered history i _ _ paid
  obtain ⟨order, result⟩ := escrow_record_pays o funded h.fits.recipient h.fits.digest len shown
  cases h.answer with
  | paid _ _ _ _ _ _ _ kind deep bound _ path => exact ⟨kind, order, h.opened, deep, bound, path, result⟩

/-! ## 3. Who carries an entry to Solana -/

/-- What an entry says when it is posted: lamports, who has them back, the commitment and the digest of the envelope, and who signs the message. Each is a word. -/
structure Sealed where
  amount : Nat
  back : Nat
  commitment : Nat
  envelope : Nat
  signers : List Nat
  deriving DecidableEq

structure Sealed.Fits (x : Sealed) : Prop where
  amount : x.amount < 2 ^ 64
  back : x.back < 2 ^ 256
  commitment : x.commitment < 2 ^ 256
  envelope : x.envelope < 2 ^ 256
  signers : ∀ s ∈ x.signers, s < 2 ^ 256

/-- How it comes: who pays the transaction and the entry's rent, the programs that call one another down to the vault's, and whose word the call has. -/
structure Carrier where
  payer : Nat
  through : List Nat
  signed : List Nat

/-- What a vault has of its queue, and who paid the rent of each entry's record. -/
structure Entries where
  posted : List (Sealed × Nat)
  rent : List Nat

/-- The signer check in the local queue model of `SEAL`. The carrier brings signer authority with the call. -/
def «seal» (st : Entries) (now : Nat) (by_ : Carrier) (x : Sealed) : Option Entries :=
  if x.signers ≠ [] ∧ ∀ s ∈ x.signers, s ∈ by_.signed then some ⟨st.posted ++ [(x, now)], st.rent ++ [by_.payer]⟩ else none

/-- `SSQRELAY/v1`, on the left of a word. -/
def relayTag : Nat := 0x53535152454c41592f7631 * 2 ^ 168

/-- What the signers of an entry sign, for the vault `vault`. -/
def orderBytes (vault : Nat) (x : Sealed) : Bytes := abi ([relayTag, vault, x.amount, x.back, x.commitment, x.envelope] ++ x.signers)
def orderOf (vault : Nat) (x : Sealed) : Nat := keccakNat (orderBytes vault x)

theorem orderBytes_inj {vault : Nat} (hv : vault < 2 ^ 256) {x y : Sealed} (hx : x.Fits) (hy : y.Fits) (h : orderBytes vault x = orderBytes vault y) : x = y := by
  have bound : ∀ z : Sealed, z.Fits → ∀ n ∈ [relayTag, vault, z.amount, z.back, z.commitment, z.envelope] ++ z.signers, n < 2 ^ 256 := fun z hz n hn => by
    rcases List.mem_append.1 hn with hn | hn
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
      · decide
      · exact hv
      · exact Nat.lt_trans hz.amount (by decide)
      · exact hz.back
      · exact hz.commitment
      · exact hz.envelope
    · exact hz.signers n hn
  have e := Verifier.abi_inj (bound x hx) (bound y hy) h
  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at e
  obtain ⟨a, b, c, d, s⟩ := e
  cases x; cases y; simp_all

/-- Compare two messages under one carrier in the local queue model. The signer check
permits every substitution. The port and mempool transitions record the new refund
address and sealed data at the very same index. This is a statement about these
instruction semantics, without a claim of executing the Solana bytecode. -/
#tooth tooth_a_forwarder_with_a_signers_word_sends_what_it_likes :
    ∀ {K X : Type} (S : PanZk.Zkvm.SolanaSquared.Mempool.Sealing K X Nat Nat) (n t keys : Nat)
      (says : Nat → PanZk.Zkvm.SolanaSquared.Mempool.Word_ K X → Prop) [∀ i w, Decidable (says i w)]
      (port : Port) (queue : PanZk.Zkvm.SolanaSquared.Mempool.Queue Nat Nat) (st st' : Entries)
      (now : Nat) (by_ : Carrier) (x : Sealed) (first back : Dg) (commitment envelope : Nat),
      port.v.frozen = false → «seal» st now by_ x = some st' → x.signers.head? = some first.nat →
      st.posted.length = port.v.deposits.length → st.posted.length = port.sent.length →
      st.posted.length = queue.posts.length →
      let y := { x with back := back.nat, commitment := commitment, envelope := envelope }
      let i := st.posted.length
      «seal» st now by_ y = some ⟨st.posted ++ [(y, now)], st.rent ++ [by_.payer]⟩ ∧
      (st'.posted = st.posted ++ [(y, now)] ↔
        x.back = back.nat ∧ x.commitment = commitment ∧ x.envelope = envelope) ∧
      first.nat ∈ by_.signed ∧
      ∃ port' queue', Acts H Q N vault now port [] port' ∧
        PanZk.Zkvm.SolanaSquared.Mempool.Turn S n t keys says now queue queue' ∧
        port'.v.lamports = port.v.lamports + y.amount ∧
        port'.v.deposits[i]? = some (back, y.amount) ∧ port'.sent[i]? = some (port.counts now) ∧
        queue'.posts[i]? = some (port.counts now, .sealed (wide first) y.amount y.commitment y.envelope) := by
  intro K X S n t keys says dec port queue st st' now by_ x first back commitment envelope live sent head ds ts qs y i
  unfold «seal» at sent ⊢
  split at sent
  · rename_i ok
    cases sent
    have signed := ok.2 first.nat (List.mem_of_mem_head? head)
    refine ⟨ite_eq_left ok, ?_, signed, _, _, .send _ back y.amount live,
      .post _ (.sealed (wide first) y.amount y.commitment y.envelope) _ (port.counts_from now), rfl, ?_, ?_, ?_⟩
    · change st.posted ++ [(x, now)] = st.posted ++ [(y, now)] ↔ _
      constructor
      · intro same
        have eq : x = y := (Prod.mk.inj (List.cons.inj (List.append_cancel_left same)).1).1
        exact ⟨congrArg Sealed.back eq, congrArg Sealed.commitment eq, congrArg Sealed.envelope eq⟩
      · rintro ⟨hb, hc, he⟩
        have eq : x = y := by unfold y; rw [← hb, ← hc, ← he]
        rw [eq]
    · unfold i; rw [ds]; exact List.getElem?_concat_length
    · unfold i; rw [ts]; exact List.getElem?_concat_length
    · unfold i; rw [qs]; exact List.getElem?_concat_length
  · cases sent

variable {S : Type}

/-- **An entry whose signers signed it whole**: a signature of each, in their order, on the entry's order. `verify` is Ed25519. Nothing is asked of who sends it. -/
def relay (verify : Nat → Nat → S → Bool) (vault : Nat) (st : Entries) (now : Nat) (by_ : Carrier) (x : Sealed) (sigs : List S) : Option Entries :=
  if x.signers ≠ [] ∧ sigs.length = x.signers.length ∧ (x.signers.zip sigs).all (fun s => verify s.1 (orderOf vault x) s.2) = true then
    some ⟨st.posted ++ [(x, now)], st.rent ++ [by_.payer]⟩ else none

/-- **Any carrier will do.** Whoever pays, and whichever programs it goes through, the vault takes an entry or refuses it alike, and has the same queue after. The rent list records which payer submitted it. -/
theorem caller_agnostic_forwarder_relay_sound (verify : Nat → Nat → S → Bool) (vault : Nat) (st : Entries) (now : Nat) (a b : Carrier) (x : Sealed) (sigs : List S) :
    (relay verify vault st now a x sigs).map (·.posted) = (relay verify vault st now b x sigs).map (·.posted) ∧
      ∀ st', relay verify vault st now a x sigs = some st' → st'.posted = st.posted ++ [(x, now)] ∧ st'.rent = st.rent ++ [a.payer] := by
  unfold relay
  constructor
  · split <;> rfl
  · intro st' h
    split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h

/-- A signature that verifies under `s` on something that is the order of none of `own`. -/
def Forged (verify : Nat → Nat → S → Bool) (vault s : Nat) (own : List Sealed) : Prop := ∃ m sig, verify s m sig = true ∧ ∀ y ∈ own, orderOf vault y ≠ m

/-- **A carrier changes nothing.** An entry that names the signer `s` was taken, and `own` are the ones that `s` signed. Then it is one of those, with its lamports, who has them back, its commitment and its envelope;
or a signature of `s` was forged, or the bytes of the entry and those of one that `s` signed have one hash. -/
theorem relayer_cannot_divert_or_tamper {verify : Nat → Nat → S → Bool} {vault : Nat} (hv : vault < 2 ^ 256) {st st' : Entries} {now : Nat} {by_ : Carrier} {x : Sealed} {sigs : List S}
    (taken : relay verify vault st now by_ x sigs = some st') (fits : x.Fits) {s : Nat} (named : s ∈ x.signers) {own : List Sealed} (all : ∀ y ∈ own, y.Fits) :
    x ∈ own ∨ Forged verify vault s own ∨ ∃ y ∈ own, orderBytes vault x ≠ orderBytes vault y ∧ keccakNat (orderBytes vault x) = keccakNat (orderBytes vault y) := by
  unfold relay at taken
  split at taken
  · rename_i ok
    obtain ⟨_, len, good⟩ := ok
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem named
    have member : (x.signers[i], sigs[i]'(by omega)) ∈ x.signers.zip sigs := by
      have lt : i < (x.signers.zip sigs).length := by rw [List.length_zip]; omega
      have := List.getElem_mem lt
      rwa [List.getElem_zip] at this
    have signed := List.all_eq_true.1 good _ member
    by_cases mine : ∃ y ∈ own, orderOf vault y = orderOf vault x
    · obtain ⟨y, hy, e⟩ := mine
      by_cases same : orderBytes vault x = orderBytes vault y
      · left; rw [orderBytes_inj hv fits (all y hy) same]; exact hy
      · exact .inr (.inr ⟨y, hy, same, e.symm⟩)
    · exact .inr (.inl ⟨_, _, signed, fun y hy e => mine ⟨y, hy, e⟩⟩)
  · cases taken

#assert_std_axioms inbox_ok inbox_compiles inbox_fits Entry.who_lt Entry.who_inj keccak_lt chainFrom_append linksFrom_append chainOf_snoc linksOf_snoc snoc chainOf_lt LinkClash.mono chain_binds
  cell_ev stores_wp force_wp head_wp inbox_outcome lastTime_snoc holds_new Holds.mono Holds.step forcedInbox_refines Made.waits_from Holds.of_slots holds_unique Later.trans later_grows remote_of_blocks
  Tie.request_agree Tie.names_agree Tie.refused Tie.canRun_of_exec tooth_no_back_for_a_runnable_entry
  tooth_malformed_needs_other_bytes tooth_replay_has_a_back_answer Answers.ran_in_ledger done_after_exec process_trade trade_answer_total
  EvidenceTest.tooth_cannot_supply_a_missing_proof Batch.acts Batch.certified Batch.runs tick_batch
  tooth_send_is_no_batch tooth_no_substitute_records_root Settles.acts tooth_no_future_inbox AnsweredAt.opened AnsweredAt.in_ledger
  linkClash_of_check BadAt.bad BadAt.of_nodes same_link_ok Settles.took_at no_batch_leaves_it_behind_at
  Bad.grows evidence_is_storage CrossActs.cases_ Settles.took_is no_batch_leaves_it_behind cross_port cross_answered last_batch_in_time any_l1_forces_inclusion_or_crosschain_exit whoever_takes_all_settles
  tooth_a_silent_chain_stops_the_vault be_length toNat_be field_at escrow_record_pays exit_pays_the_recipient tooth_a_forwarder_with_a_signers_word_sends_what_it_likes orderBytes_inj
  caller_agnostic_forwarder_relay_sound relayer_cannot_divert_or_tamper

end Dreggference.Evm.ForcedInclusionInbox
