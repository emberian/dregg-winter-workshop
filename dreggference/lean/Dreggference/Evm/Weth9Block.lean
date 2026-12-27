-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import Dreggference.Evm.Weth9Tx

/-!
# A block of WETH9 transfers as one statement: what it says

`Weth9Tx.tx_root` is one transfer between two state roots. A sequence of transfers proved one
by one opens the token's account once per transfer and each balance's storage path twice per
transfer. A block of them can be proved with one opening per distinct balance and one of the
account: the balances between transfers are words of the witness, never of a trie. This module
is the statement of that rewriting, apart from any circuit: what such a proof establishes, in
the terms of the per-transaction statement.

* `Weth9Tx.TxAt AU r r' call` is the per-transaction statement between the state roots `r` and
  `r'` for the twenty call words (the sixteen words of the call value, caller, amount and
  recipient, then the four of the gas the call starts with); `Weth9Tx.TxRoot` is it at a
  circuit's public words. It names its openings (`Weth9Tx.TxOpen`) and states the gas the call
  uses: the run returns `1` with exactly `transferGas` less gas and the refund counter it found,
  for calls under priced rules with net-metered `SSTORE`, not static, whose token storage is as
  at the transaction's start with none of its slots warm.
* `Chain AU r calls r'`: state roots exist between `r` and `r'`, one per call, each link a
  `TxAt`. This is what a receipt of the recursive cycle over transfers proved one per step
  (`Weth9Cycle.transfers`) states.
* A block is `slots` (the distinct storage slots it touches, each with its word before the
  block and after) and `steps` (each transfer: which two slots, its call and gas words, the two
  words it writes). `StepsRun`: each step's execution relation (`Runs`, the conclusion of
  `Weth9.transfer_of_gas` for one step) holds on the words the steps before it left. `Writes`:
  one opened storage path per slot (`WriteAt`), from its first word to its last, in order,
  between storage roots. `AcctAt`: one opened path of the token's account between the two state
  roots.
* `chain_of_block`: for the state trie and the token's storage trie at the first roots, those
  facts give a `StepChain` with the exact openings and its projection to a `Chain`, or
  two of the byte strings they hash have one Keccak-256 digest (the openings' nodes, the two
  tries', and the nodes of the tries the slot writes make of the storage trie: `storeNodes`).
  The state roots between are those of the tries holding the words each step leaves, and each
  link names those tries as its openings; `eq_of_root` (two tries in Ethereum's shape with one
  root are one trie, or two of their nodes have one digest) puts every trie a link quantifies
  over at the one constructed.
-/

namespace Dreggference.Evm.Weth9Block
open Jaune Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.Sym Dreggference.Evm.Weth9 Dreggference.Evm.StateTrie Dreggference.Evm.TrieCircuit
open Dreggference.Evm.Weth9Tx
set_option autoImplicit false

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

/-- One opened storage path (what an update piece establishes, with the word before as the trie
holds it, so that a slot absent before reads `cell 0`): `P`, with root `S`, holds `cell v` at
`key`, and writing `v'` there gives a path with root `S'`. -/
def WriteAt (S S' : Raw) (key : List Nat) (v v' : Nat) (P : Node) : Prop :=
  Wf true P ∧ P.isStub = false ∧ rootOf P = S ∧ P.get key = some (cell v) ∧
    ∃ P', P.storeAll [(key, v')] = some P' ∧ rootOf P' = S'

/-- One write per slot, in order, from storage root `S` to `S'`, on the opened paths `ps`, one per
slot. -/
def Writes : Raw → List Slot → List Node → Raw → Prop
  | S, [], [], S' => S = S'
  | S, s :: ss, P :: ps, S' => ∃ mid, WriteAt S mid (slotKey s.slot) s.first s.last P ∧ Writes mid ss ps S'
  | _, _, _, _ => False

/-- The opened path of the token's account (what an account update piece establishes): `P`, with
root `r`, holds at `AU.key` the account with storage root `S`, and replacing that storage root by
`S'` gives a path with root `r'`. -/
def AcctAt (AU : AcctUpdate) (r r' S S' : Raw) (P : Node) : Prop :=
  Wf true P ∧ P.isStub = false ∧ rootOf P = r ∧ P.get AU.key = some (some (acctRLP AU.acct S)) ∧
    ∃ P', P.put AU.key (acctRLP AU.acct S') = some P' ∧ P'.isStub = false ∧ rootOf P' = r'

/-- The nodes of a storage trie and of each trie the writes `ws` make of it, in order. -/
def storeNodes : Node → List (List Nat × Nat) → List Raw
  | X, [] => X.nodes
  | X, (k, v) :: ws => X.nodes ++ match X.store k v with
    | some X1 => storeNodes X1 ws
    | none => []

theorem storeNodes_cons {X X1 : Node} {k : List Nat} {v : Nat} (ws : List (List Nat × Nat))
    (h : X.store k v = some X1) : storeNodes X ((k, v) :: ws) = X.nodes ++ storeNodes X1 ws := by
  simp only [storeNodes, h]

/-- A whole trie is an opened path with no stubs. -/
theorem wf_lift {s : Bool} {t : Node} (h : Wf s t) : Wf true t := by
  induction h with
  | empty => exact .empty true
  | stub hd => exact .stub hd
  | leaf hp hl hv => exact .leaf hp hl hv
  | ext hp hl _ ih => exact .ext hp hl ih
  | branch hl _ ih => exact .branch hl ih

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

/-- A storage trie holding `cell x` at a slot's key reads `x` there, zero included, when the slot's
bytes and those of every slot with a word do not collide among `Q`. -/
theorem read_of_cell {ST : Node} {st : U256 → U256} (hST : StorageOf ST st) {Q : List Raw} (nb : ¬ Clash Q)
    (hs : ∀ y, st y ≠ 0 → y.toBytes ∈ Q) {slot : U256} (hq : slot.toBytes ∈ Q)
    {x : Nat} (hx : x < 2 ^ 256) (hg : ST.get (slotKey slot.toNat) = some (cell x)) : (st slot).toNat = x := by
  have h := storageOf_get hST nb hs hq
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
trie, or two of their nodes have one Keccak-256 digest. -/
theorem eq_of_root {A B : Node} (hA : CanonRoot 64 A) (hAv : Vals A) (hB : CanonRoot 64 B)
    (hBv : Vals B) (h : rootOf A = rootOf B) : Clash (A.nodes ++ B.nodes) ∨ A = B := by
  by_cases nb : Clash (A.nodes ++ B.nodes)
  · exact .inl nb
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

/-- **One opened storage path on a whole storage trie** (`TrieCircuit.write_root`, with the word
before as the trie holds it): either two of the nodes `P` and `T` hash have one Keccak-256 digest,
or `T` holds `cell v` at `key` and `S'` is the root of every trie in Ethereum's shape holding `T`'s
contents with `v'` written there. -/
theorem write_at {S S' : Raw} {key : List Nat} {v v' : Nat} {P T : Node} (hw : WriteAt S S' key v v' P)
    (hT : CanonRoot 64 T) (hv : Vals T) (hr : rootOf T = S) (hk : key.length = 64) (hkn : Nibs key) :
    Clash (P.nodes ++ T.nodes) ∨ (T.get key = some (cell v) ∧
      ∀ V, CanonRoot 64 V → (∀ k, k.length = 64 → V.get k = readAfter [(key, v')] T.get k) → rootOf V = S') := by
  obtain ⟨hwf, hst, hrP, hg, P', hs, hr'⟩ := hw
  rcases refines_of_root hwf (canonRoot_wf hT (by decide) hv) hst (hrP.trans hr.symm) with href | hc
  · refine .inr ⟨refines_get href _ _ hg, fun V hV hVg => ?_⟩
    rw [← hr']
    exact ((storage_root_after hT href hst (by simpa using ⟨hk, hkn⟩) hs).2 V hV hVg).symm
  · exact .inl hc

/-- **The opened account path on a whole state trie** (`TrieCircuit.put_root`): either two of the
nodes `P` and `T` hash have one Keccak-256 digest, or `T` holds at `AU.key` the account with storage
root `S`, and `r'` is the root of every trie in Ethereum's shape holding `T`'s accounts with that
account's storage root `S'`. -/
theorem acct_at {AU : AcctUpdate} {r r' S S' : Raw} {P T : Node} (ha : AcctAt AU r r' S S' P)
    (hAk : AU.key.length = 64) (hAn : Nibs AU.key) (hT : CanonRoot 64 T) (hv : Vals T) (hr : rootOf T = r) :
    Clash (P.nodes ++ T.nodes) ∨ (T.get AU.key = some (some (acctRLP AU.acct S)) ∧
      ∀ V, CanonRoot 64 V →
        (∀ k, k.length = 64 → V.get k = if k = AU.key then some (some (acctRLP AU.acct S')) else T.get k) →
        rootOf V = r') := by
  obtain ⟨hwf, hst, hrP, hg, P', hp, hst', hr'⟩ := ha
  rcases put_root hwf hst hst' hT hv (hrP.trans hr.symm) hAk hAn hg hp with hc | ⟨hTg, hV⟩
  · exact .inl hc
  · exact .inr ⟨hTg, fun V hV' hVg => (hV V hV' hVg).trans hr'⟩

/-- **What `Writes` says of a storage trie with its first root**: it holds every slot's first word at
the slot's key, and the last root is the root of every trie in Ethereum's shape holding its contents
with every slot's last word written; or two of the byte strings the writes hash have one Keccak-256
digest: the opened paths' nodes, and the nodes of `X` and of each trie the writes make of it. -/
theorem writes_at : ∀ (slots : List Slot) (ps : List Node) (S S' : Raw) (X : Node),
    (∀ s ∈ slots, s.last < 2 ^ 256) →
    slots.Pairwise (fun s t => slotKey s.slot ≠ slotKey t.slot) →
    Writes S slots ps S' → CanonRoot 64 X → Vals X → rootOf X = S →
    Clash (ps.flatMap Node.nodes ++ storeNodes X (lastWrites slots)) ∨
    ((∀ s ∈ slots, X.get (slotKey s.slot) = some (cell s.first)) ∧
      ∀ V, CanonRoot 64 V → (∀ k, k.length = 64 → V.get k = readAfter (lastWrites slots) X.get k) →
        rootOf V = S')
  | [], [], S, S', X, _, _, hw, hX, _, hr => by
    refine .inr ⟨fun s hs => by simp at hs, fun V hV hVg => ?_⟩
    have : V = X := canonRoot_unique hV hX fun k hk => hVg k hk
    rw [this, hr]; exact hw
  | [], _ :: _, _, _, _, _, _, hw, _, _, _ => False.elim hw
  | _ :: _, [], _, _, _, _, _, hw, _, _, _ => False.elim hw
  | s :: ss, P :: ps, S, S', X, hb, hd, hw, hX, hXv, hr => by
    obtain ⟨mid, hwa, hws⟩ := hw
    obtain ⟨hl, hn⟩ := slotKey_shape s.slot
    obtain ⟨X1, hs1, hsh1, hg1⟩ := store_shaped (canonRoot_shaped hX) hl hn s.last
    have hsN : storeNodes X (lastWrites (s :: ss)) = X.nodes ++ storeNodes X1 (lastWrites ss) :=
      storeNodes_cons _ hs1
    rcases write_at hwa hX hXv hr hl hn with hc | ⟨hg, hroot⟩
    · refine .inl (hc.mono fun x hx => ?_)
      rw [List.flatMap_cons, hsN]
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ (List.mem_append_left _ hx)
      · exact List.mem_append_right _ (List.mem_append_left _ hx)
    have hX1 := store_canonRoot hX hl hn hs1
    have hX1v := vals_store (canonRoot_shaped hX) hXv hl hn (hb s (List.mem_cons_self ..)) hs1
    have hr1 : rootOf X1 = mid := hroot X1 hX1 fun k hk => by rw [hg1 k hk, readAfter_one]
    have hdc := List.pairwise_cons.mp hd
    rcases writes_at ss ps mid S' X1 (fun t ht => hb t (List.mem_cons_of_mem _ ht)) hdc.2 hws hX1 hX1v hr1 with
      hc | ⟨ihg, ihr⟩
    · refine .inl (hc.mono fun x hx => ?_)
      rw [List.flatMap_cons, hsN]
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ (List.mem_append_right _ hx)
      · exact List.mem_append_right _ (List.mem_append_right _ hx)
    refine .inr ⟨fun t ht => ?_, fun V hV hVg => ihr V hV fun k hk => ?_⟩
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

/-- At a step boundary the current words are those in the storage trie. Untouched keys
and accounts still have the contents of the original tries. -/
structure AtBoundary (AU : AcctUpdate) (slots : List Slot) (ST0 T0 : Node)
    (cur : Nat → Nat) (X Tc : Node) : Prop where
  storage : CanonRoot 64 X
  storageVals : Vals X
  state : CanonRoot 64 Tc
  stateVals : Vals Tc
  bounded : ∀ j, j < slots.length → cur j < 2 ^ 256
  reads : ∀ j, j < slots.length → X.get (slotKey (slotAt slots j)) = some (cell (cur j))
  untouched : ∀ k, k.length = 64 → (∀ s ∈ slots, slotKey s.slot ≠ k) → X.get k = ST0.get k
  accounts : ∀ k, k.length = 64 → Tc.get k =
    if k = AU.key then some (some (acctRLP AU.acct (rootOf X))) else T0.get k

/-- The first write ends where the second starts. The slots, inputs and writes are fixed
by the supplied step and the balances carried through the chain. -/
def Step.opening (t : Step) (slots : List Slot) (cur : Nat → Nat)
    (Tc Tc' X X1 X2 : Node) : TxWit :=
  ⟨Tc, Tc', X, X1, X1, X2, Nat.toU256 (slotAt slots t.a), Nat.toU256 (slotAt slots t.b),
    cur t.a, t.outA, cur t.b, t.outB⟩

/-- A block with the supplied steps, both tries and the current slot words at every boundary.
Each execution and its exception sets refer to the same concrete opening. -/
inductive StepChain (AU : AcctUpdate) (slots : List Slot) (ST0 T0 : Node) (S' r' : Raw) :
    (Nat → Nat) → Node → Node → List Step → Prop
  | nil {cur X Tc} : AtBoundary AU slots ST0 T0 cur X Tc →
      (∀ j, j < slots.length → cur j = (slots.getD j default).last) →
      rootOf X = S' → rootOf Tc = r' → StepChain AU slots ST0 T0 S' r' cur X Tc []
  | cons {cur : Nat → Nat} {X Tc X1 X2 Tc' : Node} {t : Step} {ts : List Step} :
      AtBoundary AU slots ST0 T0 cur X Tc →
      t.a < slots.length → t.b < slots.length → t.a ≠ t.b →
      t.outA < 2 ^ 256 → t.outB < 2 ^ 256 →
      Runs (slotAt slots t.a) (slotAt slots t.b) (cur t.a) (cur t.b) t.outA t.outB t.call →
      CanonRoot 64 X1 → Vals X1 →
      TxAtWith AU (rootOf Tc) (rootOf Tc') t.call (t.opening slots cur Tc Tc' X X1 X2) →
      StepChain AU slots ST0 T0 S' r' (t.apply cur) X2 Tc' ts →
      StepChain AU slots ST0 T0 S' r' cur X Tc (t :: ts)

/-- Forgetting the openings gives precisely the call-only receipt. -/
theorem StepChain.chain {AU : AcctUpdate} {slots : List Slot} {ST0 T0 X Tc : Node}
    {S' r' : Raw} {cur : Nat → Nat} {steps : List Step}
    (h : StepChain AU slots ST0 T0 S' r' cur X Tc steps) :
    Chain AU (rootOf Tc) (steps.map (·.call)) r' := by
  induction h with
  | nil _ _ _ hr => rw [hr]; exact .nil _
  | cons _ _ _ _ _ _ _ _ _ link _ ih => exact .cons ⟨_, link⟩ ih

/-- A changed final write is detected even if the call words have been kept unchanged. -/
#tooth tooth_chain_wrong_last_write :
    ∀ {AU : AcctUpdate} {slots : List Slot} {ST0 T0 X Tc : Node} {S' r' : Raw}
      {cur : Nat → Nat} {t : Step}, t.outA ≠ (slots.getD t.a default).last →
      ¬ StepChain AU slots ST0 T0 S' r' cur X Tc [t] := by
  intro AU slots ST0 T0 X Tc S' r' cur t changed chain
  cases chain with
  | cons _ ha _ hab _ _ _ _ _ _ rest =>
    cases rest with
    | nil _ last _ _ => exact changed (by simpa [Step.apply, hab] using last t.a ha)

#assert_std_axioms StepChain.chain tooth_chain_wrong_last_write

/-- The block's steps from the state trie `Tc` and its storage trie `X`: `X` holds each slot's
current word at the slot's key and the first storage trie's contents elsewhere, `Tc` holds the first
state trie's accounts with the token's storage root `rootOf X`, and the steps run on the current
words. Then the steps' calls are a chain from `rootOf Tc` to `r'`, the root `hAend` gives once the
storage root is `S'`, which `hWend` gives once every slot holds its last word. Each link's openings
are the tries between: the state tries before and after the step, and the storage tries before,
between and after its two writes. -/
theorem chain_from (AU : AcctUpdate) (hAk : AU.key.length = 64) (hAn : Nibs AU.key)
    (slots : List Slot) (hslot : ∀ s ∈ slots, s.slot < 2 ^ 256)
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
    StepChain AU slots ST0 T0 S' r' cur X Tc steps := by
  induction steps with
  | nil =>
    intro cur X Tc hX hXv hT hTv hcur hXk hXo hTg _ hlast
    have hXr : rootOf X = S' := hWend X hX fun k hk => by
      by_cases hk' : ∃ j, j < slots.length ∧ slotKey (slotAt slots j) = k
      · obtain ⟨j, hj, rfl⟩ := hk'
        rw [hXk j hj, readAfter_last slots _ j hdist hj, ← hlast j hj]; rfl
      · have hns : ∀ s ∈ slots, slotKey s.slot ≠ k := fun s hs e => by
          obtain ⟨j, hj, hjs⟩ := mem_slotAt hs
          exact hk' ⟨j, hj, by rw [slotAt, hjs]; exact e⟩
        rw [readAfter_last_skip slots _ k hns, hXo k hk hns]
    have hTr : rootOf Tc = r' := hAend Tc hT fun k hk => by rw [hTg k hk, hXr]
    exact .nil ⟨hX, hXv, hT, hTv, hcur, hXk, hXo, hTg⟩ hlast hXr hTr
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
    have hX1b : X1.get (slotKey (slotAt slots t.b)) = some (cell (cur t.b)) := by
      rw [hg1 _ hsb.1, if_neg (hne hb ha (Ne.symm hab)), hXk _ hb]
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
    have hxa := U256.toNat_toU256_of_lt hka
    have hxb := U256.toNat_toU256_of_lt hkb
    have gTc : Tc.get AU.key = some (some (acctRLP AU.acct (rootOf X))) := by rw [hTg AU.key hAk, if_pos rfl]
    have gX : X.get (slotKey (Nat.toU256 (slotAt slots t.a)).toNat) = some (cell (cur t.a)) := by
      rw [hxa]; exact hXk _ ha
    have sX : X.store (slotKey (Nat.toU256 (slotAt slots t.a)).toNat) t.outA = some X1 := by rw [hxa]; exact hs1
    have gX1 : X1.get (slotKey (Nat.toU256 (slotAt slots t.b)).toNat) = some (cell (cur t.b)) := by
      rw [hxb]; exact hX1b
    have sX1 : X1.store (slotKey (Nat.toU256 (slotAt slots t.b)).toNat) t.outB = some X2 := by rw [hxb]; exact hs2
    -- one link, whose openings are the tries between
    have link : TxAtWith AU (rootOf Tc) (rootOf Tc') t.call (t.opening slots cur Tc Tc' X X1 X2) := by
      unfold Step.opening
      refine ⟨⟨⟨wf_lift (canonRoot_wf hT (by decide) hTv), canonRoot_not_stub hT, canonRoot_not_stub hT', rfl, rfl,
            gTc, hp⟩,
          ⟨wf_lift (canonRoot_wf hX (by decide) hXv), canonRoot_not_stub hX, gX, sX⟩,
          ⟨wf_lift (canonRoot_wf hX1 (by decide) hX1v), canonRoot_not_stub hX1, rfl, gX1, sX1⟩⟩,
        fun T hTT hTTv hTr => ?_⟩
      rcases eq_of_root hT hTv hTT hTTv hTr.symm with hc | rfl
      · exact .inl hc
      refine .inr ⟨rootOf X, gTc,
        fun ST hST hSTv hSTr ctx hcode args hargs hcd hpr hnet hsen hstat s hs hm hstore horig hcold hG
          hv hc hw ht => ?_⟩
      by_cases hcol : Clash (X.nodes ++ X1.nodes ++ X1.nodes ++ ST.nodes ++
          [(Nat.toU256 (slotAt slots t.a)).toBytes, (Nat.toU256 (slotAt slots t.b)).toBytes] ++
          StateHolds.slotBytes (Jaune.State.get s.world.state ctx.recipient).storage)
      · exact .inl hcol
      right
      have qslots : ∀ y, storeOf ctx s y ≠ 0 → y.toBytes ∈ X.nodes ++ X1.nodes ++ X1.nodes ++ ST.nodes ++
          [(Nat.toU256 (slotAt slots t.a)).toBytes, (Nat.toU256 (slotAt slots t.b)).toBytes] ++
          StateHolds.slotBytes (Jaune.State.get s.world.state ctx.recipient).storage := fun y hy =>
        List.mem_append_right _
          (StateHolds.mem_slotBytes (st := (Jaune.State.get s.world.state ctx.recipient).storage) hy)
      rcases eq_of_root hX hXv hST hSTv hSTr.symm with hc' | rfl
      · exact absurd (hc'.mono fun x hx => by
          rcases List.mem_append.mp hx with hx | hx <;> simp [hx]) hcol
      have hra : (storeOf ctx s (Nat.toU256 (slotAt slots t.a))).toNat = cur t.a :=
        read_of_cell hstore hcol qslots (by simp) (hcur _ ha) (by rw [hxa]; exact hXk _ ha)
      have hrb : (storeOf ctx s (Nat.toU256 (slotAt slots t.b))).toNat = cur t.b :=
        read_of_cell hstore hcol qslots (by simp) (hcur _ hb) (by rw [hxb]; exact hXk _ hb)
      obtain ⟨e', hrun, hst, hgas, hrefund⟩ := hruns ctx hcode args hargs hcd hpr hnet hsen hstat s hs hm
        hv hc hw ht hG hra hrb (horig _) (horig _) (hcold _) (hcold _)
      refine ⟨e', hrun, hst, hgas, hrefund, fun ST' hST' hST'g T' hT'c hT'g => ?_⟩
      try dsimp only at hST'g
      rw [hxa, hxb] at hST'g
      have e1 : ST' = X2 := canonRoot_unique hST' hX2 fun k hk => (hST'g k hk).trans (hX2g k hk).symm
      subst e1
      have e2 : T' = Tc' := canonRoot_unique hT'c hT' fun k hk => by rw [hT'g k hk, hgT k hk]
      rw [e2]
    refine .cons ⟨hX, hXv, hT, hTv, hcur, hXk, hXo, hTg⟩ ha hb hab hoa hob hruns hX1 hX1v link
      (ih (t.apply cur) X2 Tc' hX2 hX2v hT' hTv' ?_ ?_ ?_ ?_ hrest hlast)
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
(`hlast`), one opened storage path per slot (`ps`) takes the token's storage root from `S` to `S'`
(`hw`), and the opened path `Pa` of the token's account takes the state root from `r` to `r'` with
its storage root going from `S` to `S'` (`ha`), then for every state trie `T0` in Ethereum's shape
with root `r` and storage trie `ST0` with root `S`: either two of the byte strings these hash have
one Keccak-256 digest (the nodes of `Pa`, of `T0`, of the storage paths, and of `ST0` and each trie
the slot writes make of it), or the steps give a chain of the exact openings from the supplied
tries to the advertised final roots (`StepChain`), with its per-call `Chain` projection.

Who discharges the hypotheses: `hAk`, `hAn` are `decide` on the account update's shape;
`hslot`, `hdist`, `hrun`, `hlast`, `hw` and `ha` are what the block circuit's rows establish
(bounds and distinct keys of the opened slots, the execution relations of the transfer paths, the
storage paths and the account path); `T0` and `ST0` are the chain's state trie and the token's
storage trie at those roots. -/
theorem chain_of_block (AU : AcctUpdate) (hAk : AU.key.length = 64) (hAn : Nibs AU.key)
    (slots : List Slot) (steps : List Step) (r r' S S' : Raw) (Pa : Node) (ps : List Node)
    (hslot : ∀ s ∈ slots, s.slot < 2 ^ 256 ∧ s.first < 2 ^ 256 ∧ s.last < 2 ^ 256)
    (hdist : slots.Pairwise fun s t => slotKey s.slot ≠ slotKey t.slot)
    (hrun : StepsRun slots (fun j => (slots.getD j default).first) steps)
    (hlast : ∀ j, j < slots.length →
      after (fun j => (slots.getD j default).first) steps j = (slots.getD j default).last)
    (hw : Writes S slots ps S') (ha : AcctAt AU r r' S S' Pa)
    (T0 ST0 : Node) (hT0 : CanonRoot 64 T0) (hT0v : Vals T0) (hT0r : rootOf T0 = r)
    (hST0 : CanonRoot 64 ST0) (hST0v : Vals ST0) (hST0r : rootOf ST0 = S) :
    Clash (Pa.nodes ++ T0.nodes ++ ps.flatMap Node.nodes ++ storeNodes ST0 (lastWrites slots)) ∨
      (StepChain AU slots ST0 T0 S' r' (fun j => (slots.getD j default).first) ST0 T0 steps ∧
        Chain AU r (steps.map (·.call)) r') := by
  by_cases nb : Clash (Pa.nodes ++ T0.nodes ++ ps.flatMap Node.nodes ++ storeNodes ST0 (lastWrites slots))
  · exact .inl nb
  right
  rcases acct_at ha hAk hAn hT0 hT0v hT0r with hc | ⟨hT0g, hAend⟩
  · exact absurd (hc.mono fun x hx => List.mem_append_left _ (List.mem_append_left _ hx)) nb
  rcases writes_at slots ps S S' ST0 (fun s hs => (hslot s hs).2.2) hdist hw hST0 hST0v hST0r with
    hc | ⟨hfirst, hWend⟩
  · refine absurd (hc.mono fun x hx => ?_) nb
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ (List.mem_append_right _ hx)
    · exact List.mem_append_right _ hx
  have := chain_from AU hAk hAn slots (fun s hs => (hslot s hs).1) hdist ST0 T0 S' r' hWend hAend
    steps (fun j => (slots.getD j default).first) ST0 T0 hST0 hST0v hT0 hT0v
    (fun j hj => (hslot _ (slotAt_mem hj)).2.1) (fun j hj => hfirst _ (slotAt_mem hj))
    (fun _ _ _ => rfl)
    (fun k _ => by
      split
      · next he => subst he; rw [hT0g, hST0r]
      · rfl)
    hrun hlast
  exact ⟨this, by rw [← hT0r]; exact this.chain⟩

#assert_std_axioms write_at acct_at writes_at chain_from chain_of_block

#assert_std_axioms storeNodes_cons wf_lift slotKey_shape cell_inj read_of_cell canonRoot_not_stub shaped_get_some eq_of_root
  readAfter_cell readAfter_cons readAfter_skip readAfter_congr slotAt_mem mem_slotAt key_inj readAfter_last readAfter_last_skip
  acctRLP_length

/-! ## Reading the individual circuits of a block

The gas-accounted statement above takes a transfer path per call, a storage
update per distinct slot, and one account update. Check their public links
while replaying the rows. The path list used for collision accounting is
computed from these same witnesses. This uses the in-place leaf circuits,
so a slot absent at entry needs a different storage piece. -/

open Dsig.Compiler.SlabDsl

/-- The public words and assignment of a flat circuit. -/
structure Piece where
  io : List (BitVec 64)
  witness : Nat → BitVec 64

/-- Link the four call words, the cold gas budget, both reads and both writes
of a transfer. These are the nonzero, changed-value cases of transfer_of_gas. -/
def checkTransfer (slots : List Slot) (cur : Nat → Nat) (t : Step) (p : Piece) : Bool :=
  let v := pubNat p.io
  SlabSolve.checkB transferCircuit p.io p.witness &&
    decide (t.a < slots.length ∧ t.b < slots.length ∧ t.a ≠ t.b ∧ t.call.length = 20 ∧
      pubNat t.call 0 = v 0 ∧ pubNat t.call 1 = v 1 ∧ pubNat t.call 2 = v 2 ∧ pubNat t.call 3 = v 3 ∧
      transferGas ≤ pubNat t.call 4 ∧
      slotAt slots t.a = v 4 ∧ slotAt slots t.b = v 5 ∧ cur t.a = v 6 ∧ cur t.b = v 7 ∧
      t.outA = v 9 ∧ t.outB = v 11 ∧ Nat.toU256 (v 5) ≠ Nat.toU256 (v 4) ∧
      v 8 = v 4 ∧ v 10 = v 5 ∧ v 6 ≠ 0 ∧ v 7 ≠ 0 ∧
      v 9 ≠ v 6 ∧ v 11 ≠ v 7 ∧ v 9 ≠ 0 ∧ v 11 ≠ 0)

theorem transfer_checked {slots : List Slot} {cur : Nat → Nat} {t : Step} {p : Piece}
    (ok : checkTransfer slots cur t p = true) :
    t.a < slots.length ∧ t.b < slots.length ∧ t.a ≠ t.b ∧ t.outA < 2 ^ 256 ∧ t.outB < 2 ^ 256 ∧
      Runs (slotAt slots t.a) (slotAt slots t.b) (cur t.a) (cur t.b) t.outA t.outB t.call := by
  simp only [checkTransfer, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨rows, links⟩ := ok
  obtain ⟨ha, hb, hab, _, v0, v1, v2, v3, gas, sa, sb, ia, ib, oa, ob, keys, wa, wb,
    nzA, nzB, diffA, diffB, outA, outB⟩ := links
  rw [sa, sb, ia, ib, oa, ob]
  refine ⟨ha, hb, hab, pubNat_lt _ _, pubNat_lt _ _, ?_⟩
  have sat := SlabSolve.checkB_sat _ _ _ rows
  unfold transferCircuit at sat
  obtain ⟨hpub, path⟩ := SlabM.run_sound (lowerPath_sound p.witness transferSpec) sat
  generalize ((lowerPath transferSpec).run SlabSt.empty).1 = pub at hpub path
  have words : pub.words.map (·.val p.witness) = p.io := hpub.symm
  intro ctx hc args hl cd pr met sent hstatic s stack mem value caller wad dest gl ra rb a b coldA coldB
  have budget : 8662 + 2100 + 2100 ≤ s.machine.gasLeft := by rw [gl]; exact gas
  obtain ⟨e, ran, store, left, refund⟩ := transfer_of_gas pub.words pub.len_eq p.io words path
    ctx hc args hl cd s stack mem (v0.symm.trans value) (v1.symm.trans caller)
    (v2.symm.trans wad) (v3.symm.trans dest) ra rb pr met sent hstatic keys wa wb a b
    nzA nzB diffA diffB outA outB 2100 2100 (by rw [coldA]; rfl) (by rw [coldB]; rfl) budget
  exact ⟨e, ran, by rw [store, wa, wb], by rw [left, gl]; rfl, refund⟩

def checkSteps (slots : List Slot) : (Nat → Nat) → List Step → List Piece → Bool
  | _, [], [] => true
  | cur, t :: ts, p :: ps => checkTransfer slots cur t p && checkSteps slots (t.apply cur) ts ps
  | _, _, _ => false

/-- Each path is checked against the two words left by its predecessors. -/
theorem steps_checked (slots : List Slot) : ∀ (cur : Nat → Nat) (ts : List Step) (ps : List Piece),
    checkSteps slots cur ts ps = true → StepsRun slots cur ts
  | _, [], [], _ => trivial
  | _, [], _ :: _, h => by cases h
  | _, _ :: _, [], h => by cases h
  | cur, t :: ts, p :: ps, h => by
    rw [checkSteps, Bool.and_eq_true] at h
    obtain ⟨ha, hb, ne, oa, ob, run⟩ := transfer_checked h.1
    exact ⟨ha, hb, ne, oa, ob, run, steps_checked slots (t.apply cur) ts ps h.2⟩

structure StoragePiece extends Piece where
  shape : Update

def StoragePiece.path (p : StoragePiece) : Node := updPath p.shape p.witness (pubNat p.io 2)

def checkWrite (S : Raw) (s : Slot) (p : StoragePiece) : Bool :=
  p.shape.ok && SlabSolve.checkB (updateCircuit p.shape) p.io p.witness &&
    decide (pubBytes p.io 0 = S ∧ p.shape.key = slotKey s.slot ∧ pubNat p.io 2 = s.first ∧
      pubNat p.io 3 = s.last ∧ s.first ≠ 0)

theorem write_checked {S : Raw} {s : Slot} {p : StoragePiece} (ok : checkWrite S s p = true) :
    WriteAt S (pubBytes p.io 1) (slotKey s.slot) s.first s.last p.path := by
  simp only [checkWrite, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨shape, rows⟩, start, key, old, new, nz⟩ := ok
  obtain ⟨P, P', path, wf, openP, root, read, write, root'⟩ :=
    update_proved p.shape shape (pubIo := p.io) (w := p.witness) (SlabSolve.checkB_sat _ _ _ rows)
  rw [key, old] at read
  rw [key, new] at write
  rw [StoragePiece.path, ← path]
  exact ⟨wf, openP, root.trans start, by rw [cell, ite_eq_right nz]; exact read, P', write, root'⟩

def checkWrites : Raw → List Slot → List StoragePiece → Raw → Bool
  | S, [], [], S' => decide (S = S')
  | S, s :: ss, p :: ps, S' => checkWrite S s p && checkWrites (pubBytes p.io 1) ss ps S'
  | _, _, _, _ => false

/-- Each update's public post-root is the next one's required pre-root. -/
theorem writes_checked : ∀ (S : Raw) (slots : List Slot) (ps : List StoragePiece) (S' : Raw),
    checkWrites S slots ps S' = true → Writes S slots (ps.map StoragePiece.path) S'
  | _, [], [], _, h => by simpa [checkWrites, Writes] using h
  | _, [], _ :: _, _, h => by cases h
  | _, _ :: _, [], _, h => by cases h
  | S, s :: ss, p :: ps, S', h => by
    rw [checkWrites, Bool.and_eq_true] at h
    exact ⟨pubBytes p.io 1, write_checked h.1, writes_checked _ ss ps S' h.2⟩

/-- Recover the account path itself, before comparing it with a full state trie. -/
theorem acct_checked (U : AcctUpdate) (hU : U.ok = true) {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (rows : SlabSolve.checkB (acctCircuit U) pubIo w = true) :
    AcctAt U (pubBytes pubIo 0) (pubBytes pubIo 1) (pubBytes pubIo 2) (pubBytes pubIo 3)
      (acctPath U w (pubBytes pubIo 2)) := by
  have hsat := SlabSolve.checkB_sat _ _ _ rows
  obtain ⟨hpub, P, P', hP, hwf, hst, hst', hr, hg, hs, hr'⟩ := SlabM.run_sound (acctM_soundAt w U hU) hsat
  have h0 : (((acctM U).run SlabSt.empty).1.words.headD default).idx = 0 := by
    simp only [acctM, SlabM.run_bind, SlabM.run_pure]; rfl
  rw [h0] at hP
  generalize ((acctM U).run SlabSt.empty).1 = pub at hpub hP hwf hst hst' hr hg hs hr'
  have hb : ∀ i, wordBytes w (((pub.words.drop (4 * i)).take 4).map (·.idx)) = pubBytes pubIo i := by
    intro i; rw [wordBytes_idx, pubBytes, hpub, WVec.vals, List.map_take, List.map_drop]
  have hb2 := hb 2; have hb3 := hb 3
  simp only [show 4 * 2 = 8 by rfl, show 4 * 3 = 12 by rfl] at hb2 hb3
  rw [hb2] at hg hP; rw [hb3] at hs
  have hr0 : rootOf P = pubBytes pubIo 0 := by rw [hr, ← hb 0]; simp
  have hr1 : rootOf P' = pubBytes pubIo 1 := by rw [hr', ← hb 1]
  change P = acctPath U w (pubBytes pubIo 2) at hP
  rw [← hP]
  exact ⟨hwf, hst, hr0, hg, P', hs, hst', hr1⟩

/-- Replay all three sets of rows with the account's four public roots. The
remaining shape and final-balance comparisons are on the supplied block.
The collision alternative names only the paths these assignments spell. -/
theorem chain_of_checked_block (AU : AcctUpdate) (hAU : AU.ok = true)
    (hAk : AU.key.length = 64) (hAn : Nibs AU.key) (slots : List Slot) (steps : List Step)
    (calls : List Piece) (stores : List StoragePiece) (io : List (BitVec 64)) (w : Nat → BitVec 64)
    (hslot : ∀ s ∈ slots, s.slot < 2 ^ 256 ∧ s.first < 2 ^ 256 ∧ s.last < 2 ^ 256)
    (hdist : slots.Pairwise fun s t => slotKey s.slot ≠ slotKey t.slot)
    (hrun : checkSteps slots (fun j => (slots.getD j default).first) steps calls = true)
    (hlast : ∀ j, j < slots.length →
      after (fun j => (slots.getD j default).first) steps j = (slots.getD j default).last)
    (hw : checkWrites (pubBytes io 2) slots stores (pubBytes io 3) = true)
    (ha : SlabSolve.checkB (acctCircuit AU) io w = true)
    (T0 ST0 : Node) (hT0 : CanonRoot 64 T0) (hT0v : Vals T0) (hT0r : rootOf T0 = pubBytes io 0)
    (hST0 : CanonRoot 64 ST0) (hST0v : Vals ST0) (hST0r : rootOf ST0 = pubBytes io 2) :
    Clash ((acctPath AU w (pubBytes io 2)).nodes ++ T0.nodes ++
      (stores.map StoragePiece.path).flatMap Node.nodes ++ storeNodes ST0 (lastWrites slots)) ∨
      (StepChain AU slots ST0 T0 (pubBytes io 3) (pubBytes io 1)
        (fun j => (slots.getD j default).first) ST0 T0 steps ∧
        Chain AU (pubBytes io 0) (steps.map (·.call)) (pubBytes io 1)) :=
  chain_of_block AU hAk hAn slots steps _ _ _ _ _ _ hslot hdist
    (steps_checked slots _ steps calls hrun) hlast (writes_checked _ slots stores _ hw)
    (acct_checked AU hAU ha) T0 ST0 hT0 hT0v hT0r hST0 hST0v hST0r

#assert_std_axioms transfer_checked steps_checked write_checked writes_checked acct_checked chain_of_checked_block

end Dreggference.Evm.Weth9Block
