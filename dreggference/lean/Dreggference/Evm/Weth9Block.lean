-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Weth9Tx

/-!
# A block of WETH9 transfers as one statement: what it says

`Weth9Tx.tx_root` is one transfer between two state roots. A sequence of transfers proved one
by one opens the token's account once per transfer and each balance's storage path twice per
transfer. A block of them can be proved with one opening per distinct balance and one of the
account: the balances between transfers are words of the witness, never of a trie. This module
is the statement of that rewriting, apart from any circuit: what such a proof establishes, in
the terms of the per-transaction statement.

* `TxAt AU r r' call` is `Weth9Tx.TxRoot` with the two state roots as bytes and the twenty
  call words apart (`txRoot_iff`): the sixteen words of the call value, caller, amount and
  recipient, then the four of the gas the call starts with (`pubNat call 4`). It states the gas
  the call uses: the run returns `1` with exactly `transferGas` less gas and the refund counter
  it found, for calls under priced rules with net-metered `SSTORE`, not static, whose token
  storage is as at the transaction's start with none of its slots warm.
* `Chain AU r calls r'`: state roots exist between `r` and `r'`, one per call, each link a
  `TxAt`. This is what a receipt of the recursive cycle over transfers proved one per step
  (`Weth9Cycle.transfers`) states.
* A block is `slots` (the distinct storage slots it touches, each with its word before the
  block and after) and `steps` (each transfer: which two slots, its call and gas words, the two
  words it writes). `StepsRun`: each step's execution relation (`Runs`, the conclusion of
  `Weth9.transfer_of_gas` for one step) holds on the words the steps before it left. `Writes`: one storage write
  per slot from its first word to its last, in order, between storage roots. `AcctAt`: one
  update of the token's account between the two state roots.
* `chain_of_block`: those facts give a `Chain` from the block's first state root to its last,
  one `TxAt` per step. The state roots between are those of the tries holding the words each
  step leaves; `eq_of_root` (two tries in Ethereum's shape with one root are one trie, or
  Keccak-256 has a collision) puts every trie a link quantifies over at the one constructed.
-/

namespace Dreggference.Evm.Weth9Block
open Jaune Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.Sym Dreggference.Evm.Weth9 Dreggference.Evm.StateTrie Dreggference.Evm.TrieCircuit
open Dreggference.Evm.Weth9Tx
set_option autoImplicit false

/-- The per-transaction statement without gas between state roots `r` and `r'` for the call
words `call`. -/
def TxAt (AU : AcctUpdate) (r r' : Raw) (call : List (BitVec 64)) : Prop :=
  ∀ T : Node, CanonRoot 64 T → Vals T → rootOf T = r →
    Collision ∨ ∃ S0 : Raw, T.get AU.key = some (some (acctRLP AU.acct S0)) ∧
      ∀ ST : Node, CanonRoot 64 ST → Vals ST → rootOf ST = S0 →
      ∀ ctx : CallContext, ctx.code = code → ∀ args : Bytes, args.length = 64 →
        ctx.calldata = [0xa9, 0x05, 0x9c, 0xbb] ++ args →
      Priced ctx.block.rules → ctx.block.rules.sstore.netMetering = true →
        ctx.block.rules.sstore.stipendSentry = true → ctx.isStatic = false →
      ∀ s : Frame.State, s.machine.stack = [] → s.machine.memory = .empty →
      StorageOf ST (storeOf ctx s) →
      (∀ k, origOf ctx s k = storeOf ctx s k) → (∀ k, (gaugeOf ctx s).warm k = false) →
      s.machine.gasLeft = pubNat call 4 →
      pubNat call 0 = ctx.value.toNat → pubNat call 1 = ctx.caller.toU256.toNat →
      pubNat call 2 = (Bytes.toU256 (ctx.calldata.sliceD 36 32 0)).toNat →
      pubNat call 3 = (Bytes.toU256 (ctx.calldata.sliceD 4 32 0)).toNat →
        ∃ e' ka a kb b, Res.of (Frame.run ⟨0, ctx, s⟩) = .finished (Nat.toU256 1).toBytes e' ∧
          storeOf ctx e' = applyPairs [(ka, a), (kb, b)] (storeOf ctx s) ∧
          e'.machine.gasLeft = pubNat call 4 - transferGas ∧
          e'.substate.refund = s.substate.refund ∧
          ∀ ST' : Node, CanonRoot 64 ST' →
            (∀ k, k.length = 64 → ST'.get k =
              readAfter [(slotKey ka.toNat, a.toNat), (slotKey kb.toNat, b.toNat)] ST.get k) →
          ∀ T' : Node, CanonRoot 64 T' →
            (∀ k, k.length = 64 → T'.get k =
              if k = AU.key then some (some (acctRLP AU.acct (rootOf ST'))) else T.get k) →
          rootOf T' = r'

theorem pubNat_drop8 (vs : List (BitVec 64)) (j : Nat) : pubNat (vs.drop 8) j = pubNat vs (j + 2) := by
  unfold pubNat
  rw [List.drop_drop]
  congr 3
  omega

theorem txRoot_iff (AU : AcctUpdate) (pubIo : List (BitVec 64)) :
    TxRoot AU pubIo ↔ TxAt AU (pubBytes pubIo 0) (pubBytes pubIo 1) (pubIo.drop 8) := by
  unfold TxRoot TxAt
  simp only [pubNat_drop8]

/-- State roots exist between `r` and `r'`, one per call, each link a transfer. -/
inductive Chain (AU : AcctUpdate) : Raw → List (List (BitVec 64)) → Raw → Prop
  | nil (r : Raw) : Chain AU r [] r
  | cons {r mid r' : Raw} {call : List (BitVec 64)} {rest : List (List (BitVec 64))} :
      TxAt AU r mid call → Chain AU mid rest r' → Chain AU r (call :: rest) r'

/-- A distinct storage slot a block touches: the slot, its word before the block, its word
after. -/
structure Slot where
  slot : Nat
  first : Nat
  last : Nat
  deriving Inhabited

/-- One transfer of a block: the indices of the two slots it reads and writes, its sixteen call
words and four gas words, and the two words it writes. -/
structure Step where
  a : Nat
  b : Nat
  call : List (BitVec 64)
  outA : Nat
  outB : Nat

/-- The slots' words after one step. -/
def Step.apply (t : Step) (cur : Nat → Nat) : Nat → Nat :=
  fun j => if j = t.b then t.outB else if j = t.a then t.outA else cur j

/-- The slots' words after the steps. -/
def after (cur : Nat → Nat) : List Step → Nat → Nat
  | [] => cur
  | t :: ts => after (t.apply cur) ts

/-- What the transfer path's rows establish for one step (the conclusion of
`Weth9.transfer_of_gas`): every frame running the deployed WETH9 bytes on `transfer` call data
with these call words, under priced rules with net-metered `SSTORE` and the stipend sentry, not
static, with gas `pubNat call 4`, over storage holding `inA` and `inB` at the two slots, both
unchanged since the transaction started and neither warm, returns `1` having written `outA` and
`outB` there, with exactly `transferGas` less gas and the refund counter it found. -/
def Runs (slotA slotB inA inB outA outB : Nat) (call : List (BitVec 64)) : Prop :=
  ∀ ctx : CallContext, ctx.code = code → ∀ args : Bytes, args.length = 64 →
    ctx.calldata = [0xa9, 0x05, 0x9c, 0xbb] ++ args →
  Priced ctx.block.rules → ctx.block.rules.sstore.netMetering = true →
    ctx.block.rules.sstore.stipendSentry = true → ctx.isStatic = false →
  ∀ s : Frame.State, s.machine.stack = [] → s.machine.memory = .empty →
  pubNat call 0 = ctx.value.toNat → pubNat call 1 = ctx.caller.toU256.toNat →
  pubNat call 2 = (Bytes.toU256 (ctx.calldata.sliceD 36 32 0)).toNat →
  pubNat call 3 = (Bytes.toU256 (ctx.calldata.sliceD 4 32 0)).toNat →
  s.machine.gasLeft = pubNat call 4 →
  (storeOf ctx s (Nat.toU256 slotA)).toNat = inA → (storeOf ctx s (Nat.toU256 slotB)).toNat = inB →
  origOf ctx s (Nat.toU256 slotA) = storeOf ctx s (Nat.toU256 slotA) →
  origOf ctx s (Nat.toU256 slotB) = storeOf ctx s (Nat.toU256 slotB) →
  (gaugeOf ctx s).warm (Nat.toU256 slotA) = false → (gaugeOf ctx s).warm (Nat.toU256 slotB) = false →
  ∃ e', Res.of (Frame.run ⟨0, ctx, s⟩) = .finished (Nat.toU256 1).toBytes e' ∧
    storeOf ctx e' = applyPairs [(Nat.toU256 slotA, Nat.toU256 outA), (Nat.toU256 slotB, Nat.toU256 outB)]
      (storeOf ctx s) ∧
    e'.machine.gasLeft = pubNat call 4 - transferGas ∧ e'.substate.refund = s.substate.refund

/-- The storage slot of slot index `j`. -/
def slotAt (slots : List Slot) (j : Nat) : Nat := (slots.getD j default).slot

/-- Every step runs on the words the steps before it left, between two distinct slots of the
block, and writes words below `2 ^ 256`. -/
def StepsRun (slots : List Slot) : (Nat → Nat) → List Step → Prop
  | _, [] => True
  | cur, t :: ts =>
    t.a < slots.length ∧ t.b < slots.length ∧ t.a ≠ t.b ∧ t.outA < 2 ^ 256 ∧ t.outB < 2 ^ 256 ∧
      Runs (slotAt slots t.a) (slotAt slots t.b) (cur t.a) (cur t.b) t.outA t.outB t.call ∧
      StepsRun slots (t.apply cur) ts

/-- What one opened storage path establishes (the conclusion of `TrieCircuit.write_root`): every
storage trie in Ethereum's shape with root `S` holds `v` at `key`, and `S'` is the root of every
such trie holding its contents with `v'` at `key`; or Keccak-256 has a collision. -/
def WriteAt (S S' : Raw) (key : List Nat) (v v' : Nat) : Prop :=
  ∀ ST : Node, CanonRoot 64 ST → Vals ST → rootOf ST = S →
    Collision ∨ (ST.get key = some (some (rlpBytes (beBytes v))) ∧
      ∀ V, CanonRoot 64 V → (∀ k, k.length = 64 → V.get k = readAfter [(key, v')] ST.get k) →
        rootOf V = S')

/-- One write per slot, in order, from storage root `S` to `S'`. -/
def Writes : Raw → List Slot → Raw → Prop
  | S, [], S' => S = S'
  | S, s :: ss, S' => ∃ mid, WriteAt S mid (slotKey s.slot) s.first s.last ∧ Writes mid ss S'

/-- What the opened account path establishes (the conclusion of `TrieCircuit.put_root`): every
state trie in Ethereum's shape with root `r` holds at `AU.key` the account with storage root
`S`, and `r'` is the root of every such trie holding its accounts with that account's storage
root `S'`; or Keccak-256 has a collision. -/
def AcctAt (AU : AcctUpdate) (r r' S S' : Raw) : Prop :=
  ∀ T : Node, CanonRoot 64 T → Vals T → rootOf T = r →
    Collision ∨ (T.get AU.key = some (some (acctRLP AU.acct S)) ∧
      ∀ V, CanonRoot 64 V →
        (∀ k, k.length = 64 → V.get k = if k = AU.key then some (some (acctRLP AU.acct S')) else T.get k) →
        rootOf V = r')

/-! ## Tries with one root -/

theorem slotKey_shape (x : Nat) : (slotKey x).length = 64 ∧ Nibs (slotKey x) := by
  rw [slotKey, TrieKey.nibbles_toNat]
  exact ⟨by rw [TrieKey.keyNibs_length, kec_length], TrieKey.keyNibs_nibs _⟩

theorem cell_inj {x y : Nat} (h : cell x = cell y) (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) : x = y := by
  unfold cell at h
  split at h <;> split at h
  · omega
  · simp at h
  · simp at h
  · exact beBytes_inj (Option.some.inj h) hx hy

/-- A storage trie holding `cell x` at a slot's key reads `x` there, zero included. -/
theorem read_of_cell {ST : Node} {st : U256 → U256} (hST : StorageOf ST st) (hc : ¬ Collision) (slot : U256)
    {x : Nat} (hx : x < 2 ^ 256) (hg : ST.get (slotKey slot.toNat) = some (cell x)) : (st slot).toNat = x := by
  have h := storageOf_get hST hc slot
  rw [hg] at h
  exact cell_inj (Option.some.inj h).symm (U256.toNat_lt _) hx

theorem canonRoot_not_stub {n : Nat} {t : Node} (h : CanonRoot n t) : t.isStub = false := by
  rcases h with rfl | h
  · rfl
  · cases h <;> rfl

/-- A trie without stubs answers every read. -/
theorem shaped_get_some {n : Nat} {t : Node} (h : Shaped n t) : ∀ k, ∃ r, t.get k = some r := by
  induction h with
  | empty n => intro k; exact ⟨none, get_empty k⟩
  | leaf => intro k; exact ⟨_, get_leaf _ _ _⟩
  | @ext n p c _ _ _ _ ih =>
    intro k
    rw [get_ext]
    split
    · exact ih _
    · exact ⟨none, rfl⟩
  | @branch n cs _ _ ih =>
    intro k
    cases k with
    | nil => exact ⟨none, get_branch_nil cs⟩
    | cons j k =>
      rw [get_branch_cons]
      by_cases hj : j < cs.length
      · have hm : cs.getD j .empty ∈ cs := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
        exact ih _ hm k
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        exact ⟨none, get_empty k⟩

/-- Two tries in Ethereum's shape with values shorter than `2 ^ 32` bytes and one root are one
trie, or Keccak-256 has a collision. -/
theorem eq_of_root {A B : Node} (hA : CanonRoot 64 A) (hAv : Vals A) (hB : CanonRoot 64 B)
    (hBv : Vals B) (h : rootOf A = rootOf B) : Collision ∨ A = B := by
  by_cases nb : Clash (A.nodes ++ B.nodes)
  · exact .inl nb.collision
  have hAs := canonRoot_not_stub hA
  have hBs := canonRoot_not_stub hB
  have he : A.enc = B.enc := kec_inj_in nb (List.mem_append_left _ (enc_mem_nodes hAs))
    (List.mem_append_right _ (enc_mem_nodes hBs)) h
  have hr := (bind_aux nb (canonRoot_wf hA (by decide) hAv) (fun _ => List.mem_append_left _)
    (canonRoot_wf hB (by decide) hBv) (fun _ => List.mem_append_right _)).1 hAs he
  refine .inr (canonRoot_unique hA hB fun k _ => ?_)
  obtain ⟨r, hr'⟩ := shaped_get_some (canonRoot_shaped hA) k
  rw [hr', refines_get hr k r hr']

/-! ## Reads after writes -/

theorem readAfter_cell (k : List Nat) (v : Nat) (g : List Nat → Option (Option Raw)) (k' : List Nat) :
    readAfter [(k, v)] g k' = if k' = k then some (cell v) else g k' := by
  rw [readAfter_one]; unfold cell; by_cases hv : v = 0 <;> simp [hv]

theorem readAfter_cons (w : List Nat × Nat) (ws : List (List Nat × Nat))
    (g : List Nat → Option (Option Raw)) : readAfter (w :: ws) g = readAfter ws (readAfter [w] g) := rfl

theorem readAfter_skip : ∀ (ws : List (List Nat × Nat)) (g : List Nat → Option (Option Raw))
    (k : List Nat), (∀ w ∈ ws, w.1 ≠ k) → readAfter ws g k = g k
  | [], _, _, _ => rfl
  | (k0, v0) :: ws, g, k, h => by
    rw [readAfter_cons, readAfter_skip ws _ k fun w hw => h w (List.mem_cons_of_mem _ hw),
      readAfter_cell, ite_eq_right fun e => h _ (List.mem_cons_self ..) e.symm]

/-- What a key reads after writes depends on what it read before, not on other keys. -/
theorem readAfter_congr : ∀ (ws : List (List Nat × Nat)) (g g' : List Nat → Option (Option Raw))
    (k : List Nat), g k = g' k → readAfter ws g k = readAfter ws g' k
  | [], _, _, _, h => h
  | (k0, v0) :: ws, g, g', k, h => by
    rw [readAfter_cons _ ws g, readAfter_cons _ ws g']
    refine readAfter_congr ws _ _ k ?_
    rw [readAfter_cell, readAfter_cell, h]

/-! ## The block's slots -/

theorem slotAt_mem {slots : List Slot} {j : Nat} (hj : j < slots.length) :
    slots.getD j default ∈ slots := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj

theorem mem_slotAt {slots : List Slot} {s : Slot} (hs : s ∈ slots) :
    ∃ j, j < slots.length ∧ slots.getD j default = s := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
  exact ⟨j, hj, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl⟩

/-- Distinct slot keys: a key names one slot index. -/
theorem key_inj {slots : List Slot} (hdist : slots.Pairwise fun s t => slotKey s.slot ≠ slotKey t.slot)
    {i j : Nat} (hi : i < slots.length) (hj : j < slots.length)
    (h : slotKey (slotAt slots i) = slotKey (slotAt slots j)) : i = j := by
  have hd := List.pairwise_iff_getElem.mp hdist
  simp only [slotAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.getD_some] at h
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact absurd h (hd i j hi hj hij)
  · exact hij
  · exact absurd h.symm (hd j i hj hi hij)

/-- Every slot's key with its last word, in the order of the slots. -/
def lastWrites (slots : List Slot) : List (List Nat × Nat) := slots.map fun s => (slotKey s.slot, s.last)

theorem readAfter_last : ∀ (slots : List Slot) (g : List Nat → Option (Option Raw)) (j : Nat),
    slots.Pairwise (fun s t => slotKey s.slot ≠ slotKey t.slot) → j < slots.length →
    readAfter (lastWrites slots) g (slotKey (slotAt slots j)) = some (cell (slots.getD j default).last)
  | [], _, _, _, hj => absurd hj (by simp)
  | s :: ss, g, 0, hd, _ => by
    have h0 : slotAt (s :: ss) 0 = s.slot := by simp [slotAt]
    rw [h0, show lastWrites (s :: ss) = (slotKey s.slot, s.last) :: lastWrites ss from rfl,
      readAfter_cons, readAfter_skip]
    · simp [readAfter_cell]
    · intro w hw
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
      exact fun e => (List.pairwise_cons.mp hd).1 t ht e.symm
  | s :: ss, g, j + 1, hd, hj => by
    have h1 : slotAt (s :: ss) (j + 1) = slotAt ss j := by simp [slotAt]
    have h2 : (s :: ss).getD (j + 1) default = ss.getD j default := by simp
    rw [h1, h2, show lastWrites (s :: ss) = (slotKey s.slot, s.last) :: lastWrites ss from rfl,
      readAfter_cons]
    exact readAfter_last ss _ j (List.pairwise_cons.mp hd).2 (by simpa using hj)

theorem readAfter_last_skip (slots : List Slot) (g : List Nat → Option (Option Raw)) (k : List Nat)
    (h : ∀ s ∈ slots, slotKey s.slot ≠ k) : readAfter (lastWrites slots) g k = g k :=
  readAfter_skip _ g k fun w hw => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
    exact h s hs

/-- What `Writes` says of a storage trie with its first root, unless Keccak-256 has a collision:
it holds every slot's first word at the slot's key, and the last root is the root of every trie
in Ethereum's shape holding its contents with every slot's last word written. -/
theorem writes_at (hcol : ¬Collision) : ∀ (slots : List Slot) (S S' : Raw) (X : Node),
    (∀ s ∈ slots, s.last < 2 ^ 256) →
    slots.Pairwise (fun s t => slotKey s.slot ≠ slotKey t.slot) →
    Writes S slots S' → CanonRoot 64 X → Vals X → rootOf X = S →
    (∀ s ∈ slots, X.get (slotKey s.slot) = some (some (rlpBytes (beBytes s.first)))) ∧
    ∀ V, CanonRoot 64 V → (∀ k, k.length = 64 → V.get k = readAfter (lastWrites slots) X.get k) →
      rootOf V = S'
  | [], S, S', X, _, _, hw, hX, _, hr => by
    refine ⟨fun s hs => by simp at hs, fun V hV hVg => ?_⟩
    have : V = X := canonRoot_unique hV hX fun k hk => hVg k hk
    rw [this, hr]; exact hw
  | s :: ss, S, S', X, hb, hd, hw, hX, hXv, hr => by
    obtain ⟨mid, hwa, hws⟩ := hw
    obtain ⟨hl, hn⟩ := slotKey_shape s.slot
    rcases hwa X hX hXv hr with hc | ⟨hg, hroot⟩
    · exact absurd hc hcol
    obtain ⟨X1, hs1, hsh1, hg1⟩ := store_shaped (canonRoot_shaped hX) hl hn s.last
    have hX1 := store_canonRoot hX hl hn hs1
    have hX1v := vals_store (canonRoot_shaped hX) hXv hl hn (hb s (List.mem_cons_self ..)) hs1
    have hr1 : rootOf X1 = mid := hroot X1 hX1 fun k hk => by rw [hg1 k hk, readAfter_one]
    have hdc := List.pairwise_cons.mp hd
    obtain ⟨ihg, ihr⟩ := writes_at hcol ss mid S' X1 (fun t ht => hb t (List.mem_cons_of_mem _ ht))
      hdc.2 hws hX1 hX1v hr1
    refine ⟨fun t ht => ?_, fun V hV hVg => ihr V hV fun k hk => ?_⟩
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact hg
      · have := ihg t ht
        rwa [hg1 _ (slotKey_shape t.slot).1, ite_eq_right (fun e => hdc.1 t ht e.symm)] at this
    · rw [hVg k hk, show lastWrites (s :: ss) = (slotKey s.slot, s.last) :: lastWrites ss from rfl,
        readAfter_cons]
      refine readAfter_congr _ _ _ k ?_
      rw [hg1 k hk, readAfter_one]

/-! ## The chain -/

theorem acctRLP_length (A : AcctConst) {s s' : Raw} (hs : s.length = 32) (hs' : s'.length = 32) :
    (acctRLP A s).length = (acctRLP A s').length := by
  simp only [acctRLP, rlpList, List.length_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, rlpBytes_32 hs, rlpBytes_32 hs']

/-- When every link holds whatever its end, a chain of at least one link exists between any two
roots. -/
theorem chain_all {AU : AcctUpdate} {r r' : Raw} : ∀ {calls : List (List (BitVec 64))}, calls ≠ [] →
    (∀ x call, TxAt AU r x call) → Chain AU r calls r'
  | [], h, _ => absurd rfl h
  | [c], _, h => .cons (h r' c) (.nil r')
  | _ :: _ :: _, _, h => .cons (h r _) (chain_all (by simp) h)

/-- The block's steps from the state trie `Tc` and its storage trie `X`, both without a
collision: `X` holds each slot's current word at the slot's key and the first storage trie's
contents elsewhere, `Tc` holds the first state trie's accounts with the token's storage root
`rootOf X`, and the steps run on the current words. Then the steps' calls are a chain from
`rootOf Tc` to `r'`, the root `hAend` gives once the storage root is `S'`, which `hWend` gives
once every slot holds its last word. -/
theorem chain_from (AU : AcctUpdate) (hAk : AU.key.length = 64) (hAn : Nibs AU.key)
    (hcol : ¬Collision) (slots : List Slot) (hslot : ∀ s ∈ slots, s.slot < 2 ^ 256)
    (hdist : slots.Pairwise fun s t => slotKey s.slot ≠ slotKey t.slot)
    (ST0 T0 : Node) (S' r' : Raw)
    (hWend : ∀ V, CanonRoot 64 V →
      (∀ k, k.length = 64 → V.get k = readAfter (lastWrites slots) ST0.get k) → rootOf V = S')
    (hAend : ∀ V, CanonRoot 64 V → (∀ k, k.length = 64 → V.get k =
      if k = AU.key then some (some (acctRLP AU.acct S')) else T0.get k) → rootOf V = r')
    (steps : List Step) : ∀ (cur : Nat → Nat) (X Tc : Node),
    CanonRoot 64 X → Vals X → CanonRoot 64 Tc → Vals Tc →
    (∀ j, j < slots.length → cur j < 2 ^ 256) →
    (∀ j, j < slots.length → X.get (slotKey (slotAt slots j)) = some (cell (cur j))) →
    (∀ k, k.length = 64 → (∀ s ∈ slots, slotKey s.slot ≠ k) → X.get k = ST0.get k) →
    (∀ k, k.length = 64 → Tc.get k =
      if k = AU.key then some (some (acctRLP AU.acct (rootOf X))) else T0.get k) →
    StepsRun slots cur steps →
    (∀ j, j < slots.length → after cur steps j = (slots.getD j default).last) →
    Chain AU (rootOf Tc) (steps.map (·.call)) r' := by
  induction steps with
  | nil =>
    intro cur X Tc hX _ hT _ _ hXk hXo hTg _ hlast
    have hXr : rootOf X = S' := hWend X hX fun k hk => by
      by_cases hk' : ∃ j, j < slots.length ∧ slotKey (slotAt slots j) = k
      · obtain ⟨j, hj, rfl⟩ := hk'
        rw [hXk j hj, readAfter_last slots _ j hdist hj, ← hlast j hj]; rfl
      · have hns : ∀ s ∈ slots, slotKey s.slot ≠ k := fun s hs e => by
          obtain ⟨j, hj, hjs⟩ := mem_slotAt hs
          exact hk' ⟨j, hj, by rw [slotAt, hjs]; exact e⟩
        rw [readAfter_last_skip slots _ k hns, hXo k hk hns]
    have hTr : rootOf Tc = r' := hAend Tc hT fun k hk => by rw [hTg k hk, hXr]
    show Chain AU (rootOf Tc) [] r'
    rw [hTr]; exact .nil r'
  | cons t ts ih =>
    intro cur X Tc hX hXv hT hTv hcur hXk hXo hTg hrun hlast
    obtain ⟨ha, hb, hab, hoa, hob, hruns, hrest⟩ := hrun
    have hsa := slotKey_shape (slotAt slots t.a)
    have hsb := slotKey_shape (slotAt slots t.b)
    have hka : slotAt slots t.a < 2 ^ 256 := hslot _ (slotAt_mem ha)
    have hkb : slotAt slots t.b < 2 ^ 256 := hslot _ (slotAt_mem hb)
    have hne : ∀ {i j}, i < slots.length → j < slots.length → i ≠ j →
        slotKey (slotAt slots i) ≠ slotKey (slotAt slots j) := fun hi hj hij e =>
      hij (key_inj hdist hi hj e)
    -- the storage trie after the step
    obtain ⟨X1, hs1, hsh1, hg1⟩ := store_shaped (canonRoot_shaped hX) hsa.1 hsa.2 t.outA
    have hX1 := store_canonRoot hX hsa.1 hsa.2 hs1
    have hX1v := vals_store (canonRoot_shaped hX) hXv hsa.1 hsa.2 hoa hs1
    obtain ⟨X2, hs2, _, hg2⟩ := store_shaped hsh1 hsb.1 hsb.2 t.outB
    have hX2 := store_canonRoot hX1 hsb.1 hsb.2 hs2
    have hX2v := vals_store hsh1 hX1v hsb.1 hsb.2 hob hs2
    have hX2g : ∀ k, k.length = 64 → X2.get k = readAfter [(slotKey (slotAt slots t.a), t.outA),
        (slotKey (slotAt slots t.b), t.outB)] X.get k := by
      intro k hk
      rw [hg2 k hk, hg1 k hk, readAfter_two, readAfter_one, readAfter_one]
    -- the state trie after the step
    have hTc : Canon 64 Tc := by
      rcases hT with rfl | hTc
      · have := hTg AU.key hAk; rw [ite_eq_left rfl] at this; simp at this
      · exact hTc
    obtain ⟨Tc', hp, hshT, hgT⟩ := put_get (canonRoot_shaped hT) AU.key
      (acctRLP AU.acct (rootOf X2)) hAk hAn
    have hT' : CanonRoot 64 Tc' := .inr (put_canon hTc _ _ _ hAk hAn hp)
    have hTv' : Vals Tc' := by
      intro k v hkv
      have hl := shaped_get_length hshT k v hkv
      rw [hgT k hl] at hkv
      split at hkv
      · next he =>
        cases hkv
        have h0 := hTv AU.key _ (by rw [hTg AU.key hAk, ite_eq_left rfl])
        rwa [acctRLP_length AU.acct (s := rootOf X2) (s' := rootOf X) (kec_length _) (kec_length _)]
      · exact hTv k v hkv
    -- one link
    have link : TxAt AU (rootOf Tc) (rootOf Tc') t.call := by
      intro T hTT hTTv hTr
      rcases eq_of_root hTT hTTv hT hTv hTr with hc | rfl
      · exact .inl hc
      refine .inr ⟨rootOf X, by rw [hTg AU.key hAk, ite_eq_left rfl],
        fun ST hST hSTv hSTr ctx hcode args hargs hcd hpr hnet hsen hstat s hs hm hstore horig hcold hG
          hv hc hw ht => ?_⟩
      rcases eq_of_root hST hSTv hX hXv hSTr with hc' | rfl
      · exact absurd hc' hcol
      have hra : (storeOf ctx s (Nat.toU256 (slotAt slots t.a))).toNat = cur t.a :=
        read_of_cell hstore hcol _ (hcur _ ha) (by rw [U256.toNat_toU256_of_lt hka]; exact hXk _ ha)
      have hrb : (storeOf ctx s (Nat.toU256 (slotAt slots t.b))).toNat = cur t.b :=
        read_of_cell hstore hcol _ (hcur _ hb) (by rw [U256.toNat_toU256_of_lt hkb]; exact hXk _ hb)
      obtain ⟨e', hrun, hst, hgas, hrefund⟩ := hruns ctx hcode args hargs hcd hpr hnet hsen hstat s hs hm
        hv hc hw ht hG hra hrb (horig _) (horig _) (hcold _) (hcold _)
      refine ⟨e', _, _, _, _, hrun, hst, hgas, hrefund, fun ST' hST' hST'g T' hT'c hT'g => ?_⟩
      rw [U256.toNat_toU256_of_lt hka, U256.toNat_toU256_of_lt hoa, U256.toNat_toU256_of_lt hkb,
        U256.toNat_toU256_of_lt hob] at hST'g
      have e1 : ST' = X2 := canonRoot_unique hST' hX2 fun k hk => (hST'g k hk).trans (hX2g k hk).symm
      subst e1
      have e2 : T' = Tc' := canonRoot_unique hT'c hT' fun k hk => by rw [hT'g k hk, hgT k hk]
      rw [e2]
    refine .cons link (ih (t.apply cur) X2 Tc' hX2 hX2v hT' hTv' ?_ ?_ ?_ ?_ hrest hlast)
    · intro j hj
      unfold Step.apply
      split
      · exact hob
      · split
        · exact hoa
        · exact hcur j hj
    · intro j hj
      rw [hX2g _ (slotKey_shape _).1, readAfter_two, readAfter_cell, readAfter_cell]
      unfold Step.apply
      by_cases hjb : j = t.b
      · subst hjb; simp
      · rw [ite_eq_right (hne hj hb hjb)]
        by_cases hja : j = t.a
        · subst hja; simp [hjb]
        · rw [ite_eq_right (hne hj ha hja), hXk j hj, ite_eq_right hjb, ite_eq_right hja]
    · intro k hk hns
      rw [hX2g k hk, readAfter_two, readAfter_cell, readAfter_cell,
        ite_eq_right fun e => hns _ (slotAt_mem hb) e.symm,
        ite_eq_right fun e => hns _ (slotAt_mem ha) e.symm, hXo k hk hns]
    · intro k hk
      rw [hgT k hk]
      split
      · rfl
      · next he => rw [hTg k hk, ite_eq_right he]

/-- **A block proof's facts make a chain of per-transaction statements.** Let `slots` be the
distinct storage slots a block of WETH9 transfers touches, each with its word before and after
the block, and `steps` its transfers. If every step's execution relation holds on the words the
steps before it left (`hrun`), the words after the last step are the slots' last words
(`hlast`), one storage write per slot takes the token's storage root from `S` to `S'` (`hw`),
and one account update takes the state root from `r` to `r'` with the token's storage root
going from `S` to `S'` (`ha`), then state roots exist between `r` and `r'`, one per transfer,
each link the per-transaction statement `TxAt` (`Weth9Tx.TxRoot`) for that transfer's call
words.

Who discharges the hypotheses: `hAk`, `hAn` are `decide` on the account update's shape;
`hslot`, `hdist`, `hne`, `hrun`, `hlast`, `hw` and `ha` are what the block circuit's rows
establish (bounds and distinct keys of the opened slots, the execution relations of the
transfer paths, the storage writes and the account update). -/
theorem chain_of_block (AU : AcctUpdate) (hAk : AU.key.length = 64) (hAn : Nibs AU.key)
    (slots : List Slot) (steps : List Step) (r r' S S' : Raw)
    (hslot : ∀ s ∈ slots, s.slot < 2 ^ 256 ∧ s.first < 2 ^ 256 ∧ s.last < 2 ^ 256)
    (hdist : slots.Pairwise fun s t => slotKey s.slot ≠ slotKey t.slot)
    (hne : steps ≠ [])
    (hrun : StepsRun slots (fun j => (slots.getD j default).first) steps)
    (hlast : ∀ j, j < slots.length →
      after (fun j => (slots.getD j default).first) steps j = (slots.getD j default).last)
    (hw : Writes S slots S') (ha : AcctAt AU r r' S S') :
    Chain AU r (steps.map (·.call)) r' := by
  have hcalls : steps.map (·.call) ≠ [] := by simpa using hne
  by_cases hcol : Collision
  · exact chain_all hcalls fun _ _ _ _ _ _ => .inl hcol
  by_cases hex : ∃ T0 ST0 : Node, ∃ st0 : U256 → U256, CanonRoot 64 T0 ∧ Vals T0 ∧ rootOf T0 = r ∧
      CanonRoot 64 ST0 ∧ Vals ST0 ∧ rootOf ST0 = S ∧ StorageOf ST0 st0
  case neg =>
    -- no state trie with root `r` holds a storage trie with root `S` that a frame can run on
    refine chain_all hcalls fun _ _ T hT hTv hTr => ?_
    rcases ha T hT hTv hTr with hc | ⟨hg, _⟩
    · exact .inl hc
    exact .inr ⟨S, hg, fun ST hST hSTv hSTr _ _ _ _ _ _ _ _ _ _ _ _ hstore =>
      absurd ⟨T, ST, _, hT, hTv, hTr, hST, hSTv, hSTr, hstore⟩ hex⟩
  obtain ⟨T0, ST0, st0, hT0, hT0v, hT0r, hST0, hST0v, hST0r, hst0⟩ := hex
  rcases ha T0 hT0 hT0v hT0r with hc | ⟨hT0g, hAend⟩
  · exact absurd hc hcol
  obtain ⟨hfirst, hWend⟩ := writes_at hcol slots S S' ST0 (fun s hs => (hslot s hs).2.2) hdist hw
    hST0 hST0v hST0r
  -- the storage the frame runs on makes every first word the word the trie holds
  have hcell : ∀ s ∈ slots, ST0.get (slotKey s.slot) = some (cell s.first) := by
    intro s hs
    have hk := U256.toNat_toU256_of_lt (hslot s hs).1
    have hrd := read_of_get hst0 hcol (Nat.toU256 s.slot) (hslot s hs).2.1 (by rw [hk]; exact hfirst s hs)
    have := storageOf_get hst0 hcol (Nat.toU256 s.slot)
    rwa [hk, hrd] at this
  have := chain_from AU hAk hAn hcol slots (fun s hs => (hslot s hs).1) hdist ST0 T0 S' r' hWend hAend
    steps (fun j => (slots.getD j default).first) ST0 T0 hST0 hST0v hT0 hT0v
    (fun j hj => (hslot _ (slotAt_mem hj)).2.1) (fun j hj => hcell _ (slotAt_mem hj))
    (fun _ _ _ => rfl)
    (fun k _ => by
      split
      · next he => subst he; rw [hT0g, hST0r]
      · rfl)
    hrun hlast
  rwa [hT0r] at this

#assert_std_axioms chain_of_block

end Dreggference.Evm.Weth9Block
