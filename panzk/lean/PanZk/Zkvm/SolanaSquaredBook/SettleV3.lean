-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Closed

/-!
# What the seven-instruction vault settles a batch by

The vault of `SolanaLift.Vault.Clean` takes a batch on a receipt whose 32 words are `SettleStatementV3`
(`dsig_solana_wire::bridge_vault`): its own key, the ledger's root before and after, a successor's commitment, the root of a tree of
exits, their number and their lamports, the committee, the chain of its inbox at the last entry taken, that entry's number, and a slot.
Its hashes are Keccak-256, and its exits are leaves of a tree that a claim climbs. A proof of the step book names the entries it took
and the exits it pays by two chains of its own hash.

Here is that statement over words, as a function of what a step leaves:

* `kLink`, `kLeaf`, `kNode`: the vault's three hashes on whole words, over the permutation `F` of 24 rounds. A digest is four words, its
  first byte the lowest of the first.
* `Record`: an entry of the vault's inbox, its 160 hashed bytes as 20 words; `linked` is the inbox's chain over a list of them.
* `EntersAs`: the crossing that the ledger takes a record in as: lamports or tokens for whom the record names. Whether tokens stay is the ledger's (`Step.bring`, `Step.tokens`).
* `exitLeaf`: the leaf of an exit (`solana_squared_node::l1_clean::leaves`): a call keeps the digest of what it calls, tokens their mint
  and decimals, and everything else is lamports, to whoever settles where the exit says so.
* `exitRoot`: the tree of 2,048 leaves, zero past the last, and zero for no exit at all (`bridge_vault::exit_v3_root`).
* `Settled`: the statement, and `Settled.words` its 32 words in the vault's order.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

/-! ## The vault's hashes over words -/

/-- Eight bytes as a word, the first the lowest. -/
def leWord (b : List UInt8) : Word := b.foldr (fun x acc => acc <<< 8 ||| BitVec.ofNat 64 x.toNat) 0#64

/-- `SSQILNK1`, `SSQEXIT3`, `SSQENOD3`. -/
def tagLink : Word := 0x314b4e4c49515353#64
def tagLeaf : Word := 0x3354495845515353#64
def tagNode : Word := 0x33444f4e45515353#64

example : tagLink = leWord (['S', 'S', 'Q', 'I', 'L', 'N', 'K', '1'].map fun c => c.toNat.toUInt8) := by decide
example : tagLeaf = leWord (['S', 'S', 'Q', 'E', 'X', 'I', 'T', '3'].map fun c => c.toNat.toUInt8) := by decide
example : tagNode = leWord (['S', 'S', 'Q', 'E', 'N', 'O', 'D', '3'].map fun c => c.toNat.toUInt8) := by decide

/-- The last word of a block that ends a message of Keccak-256, and the word after a message that ends with a word. -/
def padEnd : Word := 0x8000000000000000#64
def padOne : Word := 1#64

/-- An entry of the vault's inbox: the 160 bytes of its account from byte 8 on. `kindDec` has the kind in its low four bytes and the
decimals in the fifth. -/
structure Record where
  seq : Word
  posted : Word
  mint : Dg
  amount : Word
  refund : Dg
  recipient : Dg
  kindDec : Word
  payload : Dg

def Record.words (r : Record) : List Word :=
  [r.seq, r.posted] ++ r.mint.words ++ [r.amount] ++ r.refund.words ++ r.recipient.words ++ [r.kindDec] ++ r.payload.words

theorem Record.words_length (r : Record) : r.words.length = 20 := rfl

def Record.kind (r : Record) : Word := r.kindDec &&& 0xffffffff#64
def Record.decimals (r : Record) : Word := r.kindDec >>> 32

/-- `Keccak256("SSQILNK1" ‖ chain ‖ record)`: 200 bytes, two blocks. -/
def linkBlocks (prev : Dg) (r : Record) : List Word :=
  [tagLink] ++ prev.words ++ r.words ++ [padOne] ++ List.replicate 7 0#64 ++ [padEnd]

def kLink (F : Permutation) (prev : Dg) (r : Record) : Dg := headDg (twoBlocks F (linkBlocks prev r))

/-- The inbox's chain after `rs`, from `prev`. -/
def linked (F : Permutation) : Dg → List Record → Dg
  | prev, [] => prev
  | prev, r :: rs => linked F (kLink F prev r) rs

theorem linked_append (F : Permutation) (prev : Dg) (a b : List Record) : linked F prev (a ++ b) = linked F (linked F prev a) b := by
  induction a generalizing prev with
  | nil => rfl
  | cons r a ih => exact ih _

/-- One exit of a batch, as a claim shows it. -/
structure ExitV3 where
  mint : Dg
  amount : Word
  decimals : Word
  recipient : Dg
  callHash : Dg
  deriving DecidableEq

/-- `Keccak256("SSQEXIT3" ‖ vault ‖ index ‖ mint ‖ amount ‖ decimals ‖ recipient ‖ call)`: 160 bytes, two blocks. -/
def leafBlocks (vault : Dg) (i : Word) (x : ExitV3) : List Word :=
  [tagLeaf] ++ vault.words ++ [i] ++ x.mint.words ++ [x.amount, x.decimals] ++ x.recipient.words ++ x.callHash.words ++ [padOne] ++
    List.replicate 12 0#64 ++ [padEnd]

def kLeaf (F : Permutation) (vault : Dg) (i : Word) (x : ExitV3) : Dg := headDg (twoBlocks F (leafBlocks vault i x))

/-- `Keccak256("SSQENOD3" ‖ left ‖ right)`: 72 bytes, one block. -/
def nodeBlock (l r : Dg) : List Word := [tagNode] ++ l.words ++ r.words ++ [padOne] ++ List.replicate 6 0#64 ++ [padEnd]

def kNode (F : Permutation) (l r : Dg) : Dg := headDg (F (nodeBlock l r ++ List.replicate 8 0#64))

theorem linkBlocks_length (prev : Dg) (r : Record) : (linkBlocks prev r).length = 34 := rfl
theorem leafBlocks_length (vault : Dg) (i : Word) (x : ExitV3) : (leafBlocks vault i x).length = 34 := rfl
theorem nodeBlock_length (l r : Dg) : (nodeBlock l r).length = 17 := rfl

/-! ## The tree of exits -/

/-- The root of a tree of zero leaves of depth `d`. -/
def zeroAt (F : Permutation) : Nat → Dg
  | 0 => Dg.zero
  | d + 1 => kNode F (zeroAt F d) (zeroAt F d)

/-- The root of the tree of depth `d` over the first `2 ^ d` of `l`, zero where `l` has none. -/
def treeRoot3 (F : Permutation) : Nat → List Dg → Dg
  | 0, l => l.headD Dg.zero
  | d + 1, l => kNode F (treeRoot3 F d (l.take (2 ^ d))) (treeRoot3 F d (l.drop (2 ^ d)))

theorem treeRoot3_nil (F : Permutation) : ∀ d, treeRoot3 F d [] = zeroAt F d
  | 0 => rfl
  | d + 1 => by simp only [treeRoot3, List.take_nil, List.drop_nil, treeRoot3_nil F d, zeroAt]

def exitDepth : Nat := 11

/-- The leaves of `xs`, the first at the index `i`. -/
def leavesFrom (F : Permutation) (vault : Dg) : Nat → List ExitV3 → List Dg
  | _, [] => []
  | i, x :: xs => kLeaf F vault (w64 i) x :: leavesFrom F vault (i + 1) xs

theorem leavesFrom_length (F : Permutation) (vault : Dg) : ∀ (i : Nat) (xs : List ExitV3), (leavesFrom F vault i xs).length = xs.length
  | _, [] => rfl
  | i, _ :: xs => by simp only [leavesFrom, List.length_cons, leavesFrom_length F vault (i + 1) xs]

/-- `exit_v3_root`: zero for no exit. -/
def exitRoot (F : Permutation) (vault : Dg) (xs : List ExitV3) : Dg :=
  if xs = [] then Dg.zero else treeRoot3 F exitDepth (leavesFrom F vault 0 xs)

/-! ## What an exit is paid as -/

/-- The 32 bytes `SSQ exit to whoever settled this`, and what a leaf has in their place. -/
def settlerKey : Dg := ⟨0x7469786520515353#64, 0x656f6877206f7420#64, 0x7474657320726576#64, 0x736968742064656c#64⟩
def settlerSentinel : Dg := ⟨BitVec.allOnes 64, BitVec.allOnes 64, BitVec.allOnes 64, BitVec.allOnes 64⟩

example : settlerKey.words = (List.range 4).map fun i => leWord ((("SSQ exit to whoever settled this".toList.map fun c => c.toNat.toUInt8).drop (8 * i)).take 8) := by decide

/-- The leaf of an exit. Tokens: their mint and decimals, to whom they go. A call: its lamports, and the digest of what it calls. Anything
else is lamports for whom it names, and for whoever settles where it names them. -/
def exitLeaf (x : Crossing) : ExitV3 :=
  if x.token then ⟨x.data, x.n, x.kind >>> 8, x.to, Dg.zero⟩
  else if x.kind = kCall then ⟨Dg.zero, x.n, 0#64, x.to, x.data⟩
  else ⟨Dg.zero, x.n, 0#64, if x.to = settlerKey ∧ x.kind = kValue then settlerSentinel else x.to, Dg.zero⟩

/-- The lamports of the leaves without a mint. -/
def solTotal (xs : List ExitV3) : Nat := (xs.map fun x => if x.mint = Dg.zero then x.amount.toNat else 0).sum

/-! ## What a record is taken in as -/

/-- The kind of tokens with `decimals`. -/
def tokenKind (decimals : Word) : Word := decimals <<< 8 ||| kToken

/-- **The crossing a record enters the ledger as**, whatever the vault took it with: every record that the vault's `enqueue` makes has
one. A record with a mint is that many tokens, which the batch gives back whole to whom it names for that. One without is lamports for its
recipient, of whatever kind: the ledger does not read what a record brings, so no record's payload can stand in a batch's way. A message
that an entry orders is therefore not run by it here. -/
inductive EntersAs (H : Comp) : Record → Crossing → Prop where
  | lamports (r : Record) (native : r.mint = Dg.zero) : EntersAs H r ⟨r.recipient, r.amount, kValue, carried H r.refund Dg.zero⟩
  | tokens (r : Record) (minted : r.mint ≠ Dg.zero) :
      EntersAs H r ⟨r.recipient, r.amount, tokenKind r.decimals, carried H r.refund r.mint⟩

/-- Every record enters. -/
theorem EntersAs.total (H : Comp) (r : Record) : ∃ x, EntersAs H r x := by
  by_cases h : r.mint = Dg.zero
  · exact ⟨_, .lamports r h⟩
  · exact ⟨_, .tokens r h⟩

/-- A record enters as one crossing. -/
theorem EntersAs.unique {H : Comp} {r : Record} {x y : Crossing} (a : EntersAs H r x) (b : EntersAs H r y) : x = y := by
  cases a with
  | lamports native =>
    cases b with
    | lamports => rfl
    | tokens minted => exact absurd native minted
  | tokens minted =>
    cases b with
    | lamports native => exact absurd native minted
    | tokens => rfl

/-- The block of `carried` that a record's crossing is made of was compressed. -/
def Record.Carried (Q : Asked) (r : Record) : Prop := Q r.refund (if r.mint = Dg.zero then Dg.zero else r.mint)

/-- The records `rs` are numbered from `i` on, none was posted after the slot `ref`, and they enter as `ds`. -/
inductive Taken (H : Comp) (ref : Word) : Word → List Record → List Crossing → Prop where
  | nil (i : Word) : Taken H ref i [] []
  | cons {i : Word} {r : Record} {x : Crossing} {rs : List Record} {ds : List Crossing} (seq : r.seq = i) (old : r.posted.toNat ≤ ref.toNat)
      (enters : EntersAs H r x) (rest : Taken H ref (i + 1#64) rs ds) : Taken H ref i (r :: rs) (x :: ds)

theorem Taken.length {H : Comp} {ref i : Word} {rs : List Record} {ds : List Crossing} (h : Taken H ref i rs ds) : rs.length = ds.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp only [List.length_cons, ih]

/-! ## The statement -/

/-- What the vault reads of a receipt (`SettleStatementV3`). -/
structure Settled where
  vault : Dg
  pre : Dg
  post : Dg
  rotation : Dg
  exits : Dg
  count : Word
  total : Word
  committee : Dg
  inbox : Dg
  consumedTo : Word
  ref : Word

/-- The 32 words, in the order of the receipt's bytes 136 to 392. -/
def Settled.words (s : Settled) : List Word :=
  s.vault.words ++ s.pre.words ++ s.post.words ++ s.rotation.words ++ s.exits.words ++ [s.count, s.total] ++ s.committee.words ++
    s.inbox.words ++ [s.consumedTo, s.ref]

theorem Settled.words_length (s : Settled) : s.words.length = 32 := rfl

/-- The 20 words that a run of the custody book returns: the statement without the vault's key and the two roots, which are the run's own. -/
def Settled.outs (s : Settled) : List Word :=
  s.rotation.words ++ s.exits.words ++ [s.count, s.total] ++ s.committee.words ++ s.inbox.words ++ [s.consumedTo, s.ref]

theorem Settled.words_outs (s : Settled) : s.words = s.vault.words ++ s.pre.words ++ s.post.words ++ s.outs := by
  simp only [Settled.words, Settled.outs, List.append_assoc]

/-! ## What the committee signs -/

/-- The blocks of what a committee says of a settlement: the roots, the successor, the exits, the inbox, the root `data` of what the batch publishes
(Keccak-256 of its header's commitment), and the one-time key's number. -/
def settleOf (s : Settled) (data : Dg) (nonce : Word) : List Dg :=
  [s.pre, s.post, s.rotation, s.exits, ⟨s.count, s.total, s.consumedTo, s.ref⟩, s.inbox, data, ⟨18#64, nonce, 0#64, 0#64⟩]

/-- **The committee `s.committee` agreed to the settlement**: a key of several of the ledger's own says its digest, sealed with the instance,
with the one-time keys of some number. -/
def Approved (H : Comp) (Q : Asked) (inst : Dg) (s : Settled) : Prop :=
  ∃ (data : Dg) (nonce : Word), nonce.toNat % 2 ^ keyDepth < changeKeys ∧ ChainIn H Q Dg.zero (settleOf s data nonce) ∧
    ChainIn H Q Dg.zero (sealOf (chain H (settleOf s data nonce)) inst) ∧
    Says H Q s.committee nonce.toNat (chain H (sealOf (chain H (settleOf s data nonce)) inst))

/-! ## The instance of a vault -/

/-- **The instance of the vault `vault`**: the digest that `RunsHere` opens, of an identity that is the vault's key and 18 zero bytes. -/
def InstOf (P : Permutation) (vault inst : Dg) (here : Word × Word × Word) : Prop :=
  ∃ (chain : D50) (book : List Word), book.length = 6 ∧ chain.g.toNat < 2 ^ 16 ∧ here = (chain.a, chain.b, chain.c) ∧
    inst = headDg (twoBlocks P (instanceBlocks (headD50 (twoBlocks P (solanaBlocks ⟨vault.a, vault.b, vault.c, vault.d, 0#64, 0#64, 0#64⟩ chain))) book))

theorem InstOf.runsHere {P : Permutation} {vault inst : Dg} {here : Word × Word × Word} (h : InstOf P vault inst here) : RunsHere P inst here := by
  obtain ⟨chain, book, len, small, eh, ei⟩ := h
  exact ⟨⟨vault.a, vault.b, vault.c, vault.d, 0#64, 0#64, 0#64⟩, chain, book, len, (by show (0#64).toNat < 2 ^ 16; decide), small, eh, ei⟩

#assert_std_axioms linked_append treeRoot3_nil leavesFrom_length EntersAs.total EntersAs.unique Taken.length Settled.words_outs InstOf.runsHere

end PanZk.Zkvm.SolanaSquared.Book
