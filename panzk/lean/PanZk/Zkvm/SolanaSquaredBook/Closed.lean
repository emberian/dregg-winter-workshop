-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Sound
import PanZk.Zkvm.SolanaSquaredBook.ClosedProgramSpec

/-!
# The step book with its claims checked in the same run

A run of the step book names by one digest what it does not check. The book here has the step book's regions as they are, a new entry, and
regions that check claims. The entry calls the step book's own, takes the digest of the claims it leaves, and walks a second tape on
which the claims are, each checked by the region of its kind and added to a chain that begins at zero. The run ends when that chain is
the digest the step left, and returns the step's outputs with zero in its place. So its proof is a proof of a batch without claims: who
checks it holds no bundle, and no statement of what was claimed.

It is one run and one proof. No proof is verified inside another: what a claim's own proof would say, the regions here check directly.

**What is checked here**: an `Order`, a message that an entry of the queue ordered (`posted`): one System transfer (`Sent`), or one `Transfer` of the SPL Token
program by the owner of the account (`Paid`). Its signer signed it above, so it carries no signature. The lane makes the bytes of the message from the transfer,
its digest by two permutations, the transaction's digest of that, and the claim from what the transfer does to the accounts; of a Token account it opens the
digest of the data, for the mint, the owner and the state. The message names this instance (`RunsHere`).

And what a key says (`Says`): a one-time signature, or as many of them as a key of several asks (`quorumKey`). So a leg under a key of several is checked here, the
step's own region having checked those of a key of one; and the present key's consent to a change of key, which is signed with the instance, a claim of consent
naming none (`sealOf`). A floor may be a list of the keys an account may have (`listOf`), and the next key is shown at its place in it.

And a leg under a key that is a program (`Ran`, `ClosedProgramSpec`): the lane of that program runs it on the leg's statement and on a message that stays with
whoever made the leg (`ClosedProgram`). Any other claim has no region here and the run does not end; such a batch is settled with its claims, as before.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

/-! ## The permutation as wires -/

/-- The Keccak-p permutation the sponge's aligned rows are of. -/
abbrev Permutation := List Word → List Word

/-- A row of 25 words and 25 is the permutation `P`. -/
def IsPerm (P : Permutation) (sponge : SpongeRel) : Prop :=
  ∀ a b : List Word, a.length = 25 → b.length = 25 → sponge (a ++ b) → b = P a

/-- The permutation of 25 words. It is made in every lane, whatever the guard. -/
def permW (l : List (W .u64)) : SemM (List (W .u64)) := fun _ => do
  let a ← CertSP.emitOp (.hashAl (l.map (·.id)) 25) rfl
  return (List.range 25).map fun i => ⟨a + i⟩

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

private theorem agree_at {V : Nat → Word} {es es' : ESt} {k : Nat} (h : es.Extends es') (ha : Agree V es') (hk : k < es.vals.length) :
    es.v k = V k := by
  obtain ⟨x, e⟩ := h
  have := ha k (by rw [e, List.length_append]; omega)
  rw [this]; unfold ESt.v
  rw [e, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

theorem permW_bwp {P : Permutation} (hp : IsPerm P sponge) {l : List (W .u64)} (len : l.length = 25) (hl : ∀ w ∈ l, w.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (permW l) (fun o n' _ => n ≤ n' ∧ (o.length = 25 ∧ ∀ w ∈ o, w.id < n') ∧
      o.map (fun w => V w.id) = P (l.map fun w => V w.id)) := ⟨by
  intro hlen hg hgVal hAg hSt hLog
  dsimp only [runSem, permW] at hAg hSt hLog ⊢
  let op : SOp := .hashAl (l.map (·.id)) 25
  let es' := estep es op
  change Agree V es' at hAg
  change ∀ qr ∈ es'.log, _ at hLog
  have hext : es.Extends es' := (estep_vals_len_and_extends es op rfl).2
  have hins : (l.map (·.id)).map es.v = l.map fun w => V w.id := by
    rw [List.map_map]
    exact List.map_congr_left fun w hw => agree_at hext hAg (hlen ▸ hl w hw)
  have hes' : es' = (es.ask (.hash (l.map fun w => V w.id) 25)).pushAll ((List.range 25).map fun i => es.reply.getD i 0#64) := by
    simp only [es', op, estep, hashAlOp, hins]
  have hget : ∀ k < 25, V (n + k) = es.reply.getD k 0#64 := by
    intro k hk
    rw [hAg (n + k) (by rw [(estep_vals_len_and_extends es op rfl).1, hlen]; show n + k < n + 25; omega), hes']
    simp only [ESt.pushAll, ESt.ask, ESt.v, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), show n + k - es.vals.length = k by omega]
    simp [hk]
  have hmem : (Query.hash (l.map fun w => V w.id) 25, es.reply) ∈ es'.log := by
    rw [hes']; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨hr, hs⟩ := (hLog _ hmem).1
  refine ⟨Nat.le_add_right _ _, ⟨?_, ?_⟩, ?_⟩
  · show ((List.range 25).map fun i => (⟨n + i⟩ : W .u64)).length = 25
    rw [List.length_map, List.length_range]
  · intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
    show n + i < n + 25
    have := List.mem_range.1 hi; omega
  · rw [← hp _ _ (by simpa using len) hr hs]
    show ((List.range 25).map fun i => (⟨n + i⟩ : W .u64)).map (fun w => V w.id) = es.reply
    rw [List.map_map]
    apply List.ext_getElem
    · simp [hr]
    · intro i h₁ h₂
      have hi : i < 25 := by simpa using h₁
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
      rw [hget i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some]⟩

end


/-! ## A transfer -/

/-- What a message pays: one signature. -/
def feeW : Word := 5000#64

/-- The address of the program by whose instructions lamports leave: a transfer to it is an exit and not a transfer. -/
def bridgeKey : Dg := ⟨0x7153616e616c6f53#64, 0x7262206465726175#64, 0x6f72702065676469#64, 0x2e3176206d617267#64⟩

/-- A message of one System transfer: who pays and to whom, the 32 bytes it has in place of a recent blockhash, the lamports; and what the
ledger held when it ran: the lamports of the payer and of the other, whether that one was there, and the slot. -/
structure Sent where
  src : Dg
  dst : Dg
  life : Dg
  n : Word
  l : Word
  m : Word
  there : Bool
  slot : Word

/-- The words of `digest50("solana-squared.tx/v1", message)` that the sponge absorbs first: the label and the message's length, each with
its own length before it; then the message, `1 0 1` and three keys: the payer, the other, the System program. The message begins in the
middle of a word, and its keys with a word. -/
def Sent.block₁ (s : Sent) : List Word :=
  [20#64, 0x732d616e616c6f73#64, 0x742e646572617571#64, 0x0000009631762f78#64, 0x0301000100000000#64] ++ s.src.words ++ s.dst.words ++
    [0#64, 0#64, 0#64, 0#64]

/-- And then: the lifetime, one instruction, of key 2 on keys 0 and 1, of twelve bytes: a 2 of four bytes and the lamports; and the sponge's padding. -/
def Sent.block₂ (s : Sent) : List Word :=
  s.life.words ++ [0x00020c0100020201#64, s.n <<< 16, s.n >>> 48 ||| 0x1f0000#64] ++ List.replicate 9 0#64 ++ [0x8000000000000000#64]

/-- A block of 17 words into a state. -/
def absorbed (st block : List Word) : List Word := List.zipWith (· ^^^ ·) (st.take 17) block ++ st.drop 17

def headDg (l : List Word) : Dg := ⟨l.getD 0 0#64, l.getD 1 0#64, l.getD 2 0#64, l.getD 3 0#64⟩

/-- The state after 34 words, two blocks: the hash of a message of 136 to 271 bytes, padded. -/
def twoBlocks (P : Permutation) (l : List Word) : List Word := P (absorbed (P (l.take 17 ++ List.replicate 8 0#64)) (l.drop 17))

/-- The digest of the message, which is the salt of its transaction. -/
def Sent.salt (P : Permutation) (s : Sent) : Dg := headDg (twoBlocks P (s.block₁ ++ s.block₂))

/-- An account of the System program with `n` lamports and no data. -/
def wallet (n : Word) : Account := .svm n.toNat none (wide emptyData)

/-- What the transaction did: the payer has the lamports and the fee less, the other has the lamports more. -/
def Sent.items (s : Sent) : List EvItem :=
  [.posted, .write s.src (some (wallet s.l)) (wallet (s.l - feeW - s.n)), .write s.dst (if s.there then some (wallet s.m) else none) (wallet (s.m + s.n))]

/-- **The transfer runs**: the payer has what it sends and the fee, the two are two accounts, and neither the program's nor the bridge's. -/
structure Sent.Runs (s : Sent) : Prop where
  covers : s.n.toNat + feeW.toNat ≤ s.l.toNat
  payer : s.l.toNat < lim
  held : s.m.toNat < lim
  fits : s.m.toNat + s.n.toNat < lim
  absent : s.there = false → s.m = 0#64
  two : s.src ≠ s.dst
  system : s.dst ≠ Dg.zero
  bridge : s.dst ≠ bridgeKey

/-! ## Whose messages run

A message is written for one instance: 24 bytes of its lifetime are the digest of the instance's Solana configuration. What a proof names is the digest
`inst`, made of that one by two hashes over bytes that no word boundary fits. -/

/-- `l` as bytes from `k` bits into a word on, `j` being the bits of a word that are left; `x` is the word before. -/
def spill (k j : Nat) : Word → List Word → List Word
  | _, [] => []
  | x, y :: l => (x >>> j ^^^ y <<< k) :: spill k j y l

/-- A digest of 50 bytes: seven words, the last of two bytes. -/
structure D50 where
  a : Word
  b : Word
  c : Word
  d : Word
  e : Word
  f : Word
  g : Word

def D50.words (x : D50) : List Word := [x.a, x.b, x.c, x.d, x.e, x.f, x.g]

/-- The first 50 bytes of a state. -/
def headD50 (l : List Word) : D50 := ⟨l.getD 0 0#64, l.getD 1 0#64, l.getD 2 0#64, l.getD 3 0#64, l.getD 4 0#64, l.getD 5 0#64, l.getD 6 0#64 &&& 0xffff#64⟩

/-- What is absorbed for `digest50("solana-squared.step-solana/v1", id, chain)`. -/
def solanaBlocks (id chain : D50) : List Word :=
  [0x1d#64, 0x732d616e616c6f73#64, 0x732e646572617571#64, 0x616c6f732d706574#64, 0x00003231762f616e#64] ++ (spill 40 24 0#64 id.words).take 6 ++
    [(spill 40 24 0#64 id.words).getD 6 0#64 ^^^ 0x3200000000000000#64] ++ spill 56 8 0#64 chain.words ++ [chain.g >>> 8 ^^^ 0x1f00#64] ++
    List.replicate 13 0#64 ++ [0x8000000000000000#64]

/-- And for `digest50("solana-squared.step-instance/v1", id, book)`, with a book's digest of 48 bytes. -/
def instanceBlocks (id : D50) (book : List Word) : List Word :=
  [0x1f#64, 0x732d616e616c6f73#64, 0x732e646572617571#64, 0x74736e692d706574#64, 0x3231762f65636e61#64] ++ spill 56 8 0#64 id.words ++
    [id.g >>> 8 ^^^ 0x3000#64] ++ spill 8 56 0#64 book ++ [book.getD 5 0#64 >>> 56 ^^^ 0x1f00#64] ++ List.replicate 13 0#64 ++ [0x8000000000000000#64]

/-- **The instance `inst` runs the messages whose lifetime begins with `here`**: `inst` is made of a configuration whose digest does. -/
def RunsHere (P : Permutation) (inst : Dg) (here : Word × Word × Word) : Prop :=
  ∃ (id chain : D50) (book : List Word), book.length = 6 ∧ id.g.toNat < 2 ^ 16 ∧ chain.g.toNat < 2 ^ 16 ∧ here = (chain.a, chain.b, chain.c) ∧
    inst = headDg (twoBlocks P (instanceBlocks (headD50 (twoBlocks P (solanaBlocks id chain))) book))

/-! ## A transfer of tokens -/

/-- The address of the SPL Token program. -/
def tokenKey : Dg := ⟨0x93a165d7e1f6dd06#64, 0xac79ebce46e1cbd9#64, 0x91375b5fed85b41c#64, 0xa900ff7e85f58c3a#64⟩

/-- The data of an account of the Token program, but for the amount, which the ledger has beside its digest: the mint, the owner, and the twelve words
from byte 72 on, of which the last has five bytes. -/
structure TokenData where
  mint : Dg
  owner : Dg
  rest : List Word

/-- What is absorbed for `digest50("solana-squared.account/v1", token program, 0, data)`, the amount being zero. -/
def TokenData.blocks (d : TokenData) : List Word :=
  [0x19#64, 0x732d616e616c6f73#64, 0x612e646572617571#64, 0x762f746e756f6363#64, 0x2031#64, 0xa165d7e1f6dd0600#64, 0x79ebce46e1cbd993#64, 0x375b5fed85b41cac#64,
    0x00ff7e85f58c3a91#64, 0x1a9#64, 0xa50000#64] ++ (spill 16 48 0#64 (d.mint.words ++ d.owner.words ++ [0#64] ++ d.rest)).take 20 ++
    [(spill 16 48 0#64 (d.mint.words ++ d.owner.words ++ [0#64] ++ d.rest)).getD 20 0#64 ^^^ 0x1f00000000000000#64] ++ [0#64, 0x8000000000000000#64]

def TokenData.digest (P : Permutation) (d : TokenData) : Dg := headDg (twoBlocks P d.blocks)

/-- The account is initialized and not frozen (byte 108 is 1), is not of wrapped lamports (bytes 109 to 112 are 0), and has 165 bytes. -/
structure TokenData.Live (d : TokenData) : Prop where
  words : d.rest.length = 12
  state : d.rest.getD 4 0#64 >>> 32 = 1#64
  plain : d.rest.getD 5 0#64 &&& 0xff#64 = 0#64
  ends : (d.rest.getD 11 0#64).toNat < 2 ^ 40

/-- A message of one `Transfer` of the Token program: its payer, who owns the first of two accounts of a mint and signs alone; the two accounts; its lifetime and the
amount; and what the ledger held: the payer's lamports, each account's tokens, lamports and data, and the slot. -/
structure Paid where
  payer : Dg
  src : Dg
  dst : Dg
  life : Dg
  n : Word
  l : Word
  a : Word
  ls : Word
  b : Word
  ld : Word
  slot : Word
  own : TokenData
  other : TokenData

/-- The message: `1 0 1` and four keys, the payer, the two accounts and the program; the lifetime; one instruction, of key 3 on keys 1, 2 and 0, of nine bytes, a 3 and the
amount. -/
def Paid.blocks (t : Paid) : List Word :=
  [20#64, 0x732d616e616c6f73#64, 0x742e646572617571#64, 0x000000b431762f78#64, 0x0401000100000000#64] ++ t.payer.words ++ t.src.words ++ t.dst.words ++
    (tokenKey.words ++ t.life.words ++ [0x0309000201030301#64, t.n, 0x1f#64] ++ List.replicate 5 0#64 ++ [0x8000000000000000#64])

/-- An account of the Token program with `lam` lamports and `n` of the asset `a`. -/
def tokens (lam a n : Word) (x : Dg) : Account := .svm lam.toNat (some (a, n.toNat)) (wide x)

/-- The asset of the mint. -/
def Paid.asset (H : Comp) (t : Paid) : Word := (mintOf H t.own.mint).a

/-- What the transaction did: the payer has the fee less, and `n` went from the one account to the other. -/
def Paid.items (H : Comp) (P : Permutation) (t : Paid) : List EvItem :=
  [.posted, .write t.payer (some (wallet t.l)) (wallet (t.l - feeW)),
    .write t.src (some (tokens t.ls (t.asset H) t.a (t.own.digest P))) (tokens t.ls (t.asset H) (t.a - t.n) (t.own.digest P)),
    .write t.dst (some (tokens t.ld (t.asset H) t.b (t.other.digest P))) (tokens t.ld (t.asset H) (t.b + t.n) (t.other.digest P))]

/-- **The transfer runs**: the payer has the fee, and owns an account with what it sends, which is something, and which nobody else may spend from; the other is of the same
mint; both are live; and the message's four keys are four. These are the transfers of which the Token program's bytecode has a certificate (`SolanaLift.SplToken`). -/
structure Paid.Runs (H : Comp) (t : Paid) : Prop where
  fee : feeW.toNat ≤ t.l.toNat
  payer : t.l.toNat < lim
  some : t.n ≠ 0#64
  covers : t.n.toNat ≤ t.a.toNat
  held : t.a.toNat < lim
  others : t.b.toNat < lim
  fits : t.b.toNat + t.n.toNat < lim
  lamports : t.ls.toNat < lim ∧ t.ld.toNat < lim
  there : t.ls ≠ 0#64 ∧ t.ld ≠ 0#64
  live : t.own.Live ∧ t.other.Live
  owner : t.own.owner = t.payer
  undelegated : t.own.rest.getD 0 0#64 &&& 0xff#64 = 0#64
  mint : t.other.mint = t.own.mint
  asset : t.asset H ≠ 0#64
  apart : t.payer ≠ t.src ∧ t.payer ≠ t.dst ∧ t.src ≠ t.dst
  program : t.src ≠ tokenKey ∧ t.dst ≠ tokenKey

/-! ## What an entry of the queue orders -/

/-- A message that the book reads. -/
inductive Order where
  | lamports (s : Sent)
  | tokens (t : Paid)

/-- The digest of the message, the accounts it touches in its order, the 24 bytes it names its instance by, the slot it ran in, and what it did. -/
def Order.salt (P : Permutation) : Order → Dg
  | .lamports s => s.salt P
  | .tokens t => headDg (twoBlocks P t.blocks)
def Order.keys : Order → List Dg
  | .lamports s => [s.src, s.dst]
  | .tokens t => [t.payer, t.src, t.dst]
def Order.here : Order → Word × Word × Word
  | .lamports s => (s.life.a, s.life.b, s.life.c)
  | .tokens t => (t.life.a, t.life.b, t.life.c)
def Order.slot : Order → Word
  | .lamports s => s.slot
  | .tokens t => t.slot
def Order.items (H : Comp) (P : Permutation) : Order → List EvItem
  | .lamports s => s.items
  | .tokens t => t.items H P
def Order.Runs (H : Comp) : Order → Prop
  | .lamports s => s.Runs
  | .tokens t => t.Runs H

/-- The transaction: of the message's digest, without exits, of its accounts. -/
def Order.names (H : Comp) (P : Permutation) (o : Order) : List Dg := H (o.salt P) Dg.zero :: o.keys
def Order.tx (H : Comp) (P : Permutation) (o : Order) : Dg := chain H (o.names H P)

/-- The claim that an order is the evidence of. -/
def Order.claim (H : Comp) (P : Permutation) (o : Order) : Dg := chain H (evBlocks H (o.tx H P) o.slot feeW (o.items H P))

/-- The blocks of its digests were asked. -/
structure Order.Hashed (H : Comp) (Q : Asked) (P : Permutation) (o : Order) : Prop where
  salt : Q (o.salt P) Dg.zero
  names : ChainIn H Q Dg.zero (o.names H P)
  items : ∀ x ∈ o.items H P, x.Hashed H Q (o.tx H P)
  claim : ChainIn H Q Dg.zero (evBlocks H (o.tx H P) o.slot feeW (o.items H P))

/-! ## What a key says -/

/-- What the holder of a key signs of the claim `y`, in the instance `inst`: a claim of consent names no instance. -/
def sealOf (y inst : Dg) : List Dg := [y, inst, ⟨12#64, 0#64, 0#64, 0#64⟩]

/-- Where the digest of a key of several starts: a block of its own, with how many of its keys sign. -/
def quorumHead (t : Word) : Dg := ⟨13#64, t, 0#64, 0#64⟩

/-- The block that the digest of a key of several ends with, as many times as a tree of one-time keys has levels. -/
def tailBlock : Dg := ⟨15#64, 0#64, 0#64, 0#64⟩

/-- **A key of the one-time keys `ks`, of which `t` sign.** A key that is in the list twice signs for two. Each signs with the number that is the account's count,
as a key of one does, so a member's one-time keys are for one account of one instance, and an account has as many counts in all as a tree has keys: a change of
key does not start them again. A key of one is the root of a tree of `keyDepth` levels over digests of chains from zero, and a
digest is read as one wherever a path of that many levels leads from it to such a chain. The path from this one leads down the tail, where each sibling is the
tail's block, to a chain that starts at `quorumHead`: so no member's key is a subtree of it, and the key is no key of one (`several_is_not_one`). -/
def quorumKey (H : Comp) (t : Word) (ks : List Dg) : Dg := chainFrom H (quorumHead t) (ks ++ List.replicate keyDepth tailBlock)

/-- The blocks of `quorumKey` were asked. -/
def QuorumIn (H : Comp) (Q : Asked) (t : Word) (ks : List Dg) : Prop := ChainIn H Q (quorumHead t) (ks ++ List.replicate keyDepth tailBlock)

/-- A floor that lists the keys an account under it may have: `root` is of a tree of `listDepth` levels over them. -/
def listOf (root : Dg) : List Dg := [root, ⟨14#64, 0#64, 0#64, 0#64⟩]

def listDepth : Nat := 10

/-- `c` of the keys `ks` sign `m`, each with its one-time key number `i`. -/
inductive Members (H : Comp) (Q : Asked) (i : Nat) (m : Dg) : List Dg → Nat → Prop where
  | none : Members H Q i m [] 0
  | signs (k : Dg) (ks : List Dg) (c : Nat) (s : Sig) (path : List Dg) (ok : SigOk H Q k i m s path) (rest : Members H Q i m ks c) :
      Members H Q i m (k :: ks) (c + 1)
  | skips (k : Dg) (ks : List Dg) (c : Nat) (rest : Members H Q i m ks c) : Members H Q i m (k :: ks) c

/-- **The key `vk` says `m` with its number `i`**: by a one-time signature, or, a key of several, by as many of theirs as it asks, which is one or more. -/
inductive Says (H : Comp) (Q : Asked) (vk : Dg) (i : Nat) (m : Dg) : Prop where
  | one (s : Sig) (path : List Dg) (ok : SigOk H Q vk i m s path)
  | several (t : Word) (ks : List Dg) (asks : t ≠ 0#64) (key : vk = quorumKey H t ks) (hashed : QuorumIn H Q t ks)
      (signed : Members H Q i m ks t.toNat)

/-- The claims this book checks, for the instance `inst`, which `here` names. -/
inductive Shown (H : Comp) (Q : Asked) (P : Permutation) (inst : Dg) (here : Word × Word × Word) : Dg → Prop where
  | order (o : Order) (runs : o.Runs H) (names : o.here = here) (hashed : o.Hashed H Q P) : Shown H Q P inst here (o.claim H P)
  /-- A leg that its account's key says, with the account's count. -/
  | leg (tx key com : Dg) (d0 a d1 : Word) (before vk : Dg) (nonce slot : Word)
      (hashed : ChainIn H Q Dg.zero (legOf tx key com d0 a d1 before vk inst nonce slot))
      (says : Says H Q vk nonce.toNat (chain H (legOf tx key com d0 a d1 before vk inst nonce slot))) :
      Shown H Q P inst here (chain H (legOf tx key com d0 a d1 before vk inst nonce slot))
  /-- A leg under a key that is a program, which takes it. -/
  | ran (tx key com : Dg) (d0 a d1 : Word) (before vk : Dg) (nonce slot : Word)
      (hashed : ChainIn H Q Dg.zero (legOf tx key com d0 a d1 before vk inst nonce slot))
      (took : Ran H Q before com d0 a d1 vk (chain H (legOf tx key com d0 a d1 before vk inst nonce slot))) :
      Shown H Q P inst here (chain H (legOf tx key com d0 a d1 before vk inst nonce slot))
  /-- The present key says that the account is to have the key `next`, for this instance. -/
  | consent (vk key next : Dg) (n : Word) (hu : ChainIn H Q Dg.zero (handoverOf key next n))
      (hashed : ChainIn H Q Dg.zero (consentOf vk (chain H (handoverOf key next n))))
      (sealed : ChainIn H Q Dg.zero (sealOf (chain H (consentOf vk (chain H (handoverOf key next n)))) inst))
      (says : Says H Q vk n.toNat (chain H (sealOf (chain H (consentOf vk (chain H (handoverOf key next n)))) inst))) :
      Shown H Q P inst here (chain H (consentOf vk (chain H (handoverOf key next n))))
  /-- The key is one of those the floor lists. -/
  | floor (root vk : Dg) (i : Nat) (sibs : List Dg) (len : sibs.length = listDepth) (listed : Path H Q sibs i vk root)
      (list : ChainIn H Q Dg.zero (listOf root)) (hashed : ChainIn H Q Dg.zero (floorOf (chain H (listOf root)) vk)) :
      Shown H Q P inst here (chain H (floorOf (chain H (listOf root)) vk))

/-- From the chain `acc` to the chain `target` by claims that are checked. -/
def Rest (H : Comp) (Q : Asked) (P : Permutation) (inst : Dg) (here : Word × Word × Word) (acc target : Dg) : Prop :=
  ∃ cl : List Dg, (∀ y ∈ cl, Shown H Q P inst here y) ∧ ChainIn H Q acc cl ∧ chainFrom H acc cl = target

/-- `n` members of a key are left, a lane each. `qacc` is the chain of the key so far, and ends in `vk`; `need` of those left sign `m` with the number `i`; and then
the claims go on from `acc`. -/
def MembersLeft (H : Comp) (Q : Asked) (P : Permutation) (inst : Dg) (here : Word × Word × Word) (n : Nat) (qacc m vk : Dg) (i need : Word)
    (acc target : Dg) : Prop :=
  n ≠ 0 → ∃ ks : List Dg, ks.length = n ∧ ChainIn H Q qacc ks ∧ chainFrom H qacc ks = vk ∧ Members H Q i.toNat m ks need.toNat ∧
    Rest H Q P inst here acc target

/-! ## The regions -/

def rEntry : Nat := 19
def rEnd : Nat := 20
def rSent : Nat := 21
def rPaid : Nat := 22
def rConsent : Nat := 23
def rFloor : Nat := 24
def rLeg : Nat := 25
def rAgreed : Nat := 26
def rMember : Nat := 27
/-- The lane of the first program; the others follow in their order. -/
def rProg : Nat := 28

/-- Call the region of the next claim, whose tag is the first word of cell `p`. The regions up to `19` check none. Carried are the chain so far and where it is to
end, and how the instance is named: by three words in its messages, and by its digest. -/
def nextM (p : W .u64) (acc target : DW) (here : W .u64 × W .u64 × W .u64) (inst : DW) : SemM (W .u64) := do
  let t ← consReadW p.toConsPtr
  let b ← constW (BitVec.ofNat 64 rEntry)
  requireLtW b t.1
  let q ← addKW p 2#64
  callW t.1 q q (acc.wires ++ target.wires ++ [here.1, here.2.1, here.2.2] ++ inst.wires)

/-- Require that two digests differ. -/
def apartM (x y : DW) : SemM Unit := do
  let a ← xorW x.a y.a
  let b ← xorW x.b y.b
  let c ← xorW x.c y.c
  let d ← xorW x.d y.d
  let e ← a ||w b
  let f ← c ||w d
  let o ← e ||w f
  let u ← neZeroW o
  requireW u

def xorsW : List (W .u64) → List (W .u64) → SemM (List (W .u64))
  | a :: l, b :: m => do
    let x ← xorW a b
    let r ← xorsW l m
    pure (x :: r)
  | _, _ => pure []

def headD (l : List (W .u64)) : DW := ⟨l.getD 0 ⟨0⟩, l.getD 1 ⟨0⟩, l.getD 2 ⟨0⟩, l.getD 3 ⟨0⟩⟩

/-- `twoBlocks`. -/
def twoBlocksM (l : List (W .u64)) (zero : W .u64) : SemM (List (W .u64)) := do
  let st ← permW (l.take 17 ++ List.replicate 8 zero)
  let x ← xorsW (st.take 17) (l.drop 17)
  permW (x ++ st.drop 17)

/-- The digest of the message of a transfer. -/
def saltM (src dst life : DW) (n zero : W .u64) : SemM DW := do
  let c0 ← constW 20#64
  let c1 ← constW 0x732d616e616c6f73#64
  let c2 ← constW 0x742e646572617571#64
  let c3 ← constW 0x0000009631762f78#64
  let c4 ← constW 0x0301000100000000#64
  let c5 ← constW 0x00020c0100020201#64
  let a ← shlW n 16
  let b ← shrW n 48
  let c ← constW 0x1f0000#64
  let d ← b ||w c
  let c6 ← constW 0x8000000000000000#64
  let o ← twoBlocksM ([c0, c1, c2, c3, c4] ++ src.wires ++ dst.wires ++ List.replicate 4 zero ++ (life.wires ++ [c5, a, d] ++ List.replicate 9 zero ++ [c6])) zero
  pure (headD o)

/-- `spill`. -/
def spillM (k j : UInt8) : W .u64 → List (W .u64) → SemM (List (W .u64))
  | _, [] => pure []
  | x, y :: l => do
    let a ← shrW x j
    let b ← shlW y k
    let c ← xorW a b
    let r ← spillM k j y l
    pure (c :: r)

/-- The words from cell `p` on, two a cell. -/
def cellsM (p : W .u64) : Nat → SemM (List (W .u64))
  | 0 => pure []
  | n + 1 => do
    let c ← consReadW p.toConsPtr
    let q ← addKW p 1#64
    let r ← cellsM q n
    pure (c.1 :: c.2 :: r)

/-- Open the instance on the advice at `p`: the identity's seven words, the configuration's, and the six of the step book's digest. What the messages of
its transactions name it by. -/
def hereM (p : W .u64) (inst : DW) (zero : W .u64) : SemM (W .u64 × W .u64 × W .u64) := do
  let l ← cellsM p 10
  let at_ := fun i => l.getD i zero
  let small ← constW 0x10000#64
  requireLtW (at_ 6) small
  requireLtW (at_ 13) small
  let top ← constW 0x8000000000000000#64
  let pad ← constW 0x1f00#64
  let s0 ← constW 0x1d#64
  let l1 ← constW 0x732d616e616c6f73#64
  let l2 ← constW 0x732e646572617571#64
  let s3 ← constW 0x616c6f732d706574#64
  let s4 ← constW 0x00003231762f616e#64
  let a ← spillM 40 24 zero (l.take 7)
  let len ← constW 0x3200000000000000#64
  let a6 ← xorW (a.getD 6 zero) len
  let b ← spillM 56 8 zero ((l.drop 7).take 7)
  let u ← shrW (at_ 13) 8
  let b7 ← xorW u pad
  let d ← twoBlocksM ([s0, l1, l2, s3, s4] ++ a.take 6 ++ [a6] ++ b ++ [b7] ++ List.replicate 13 zero ++ [top]) zero
  let low ← constW 0xffff#64
  let g ← andW (d.getD 6 zero) low
  let i0 ← constW 0x1f#64
  let i3 ← constW 0x74736e692d706574#64
  let i4 ← constW 0x3231762f65636e61#64
  let e ← spillM 56 8 zero (d.take 6 ++ [g])
  let v ← shrW g 8
  let len' ← constW 0x3000#64
  let e7 ← xorW v len'
  let f ← spillM 8 56 zero (l.drop 14)
  let w ← shrW (at_ 19) 56
  let f6 ← xorW w pad
  let o ← twoBlocksM ([i0, l1, l2, i3, i4] ++ e ++ [e7] ++ f ++ [f6] ++ List.replicate 13 zero ++ [top]) zero
  sameD (headD o) inst
  pure (at_ 7, at_ 8, at_ 9)

/-- The leaf of an account of the System program without data. -/
def walletM (z e k : DW) (one n : W .u64) : SemM DW := chainM z [k, e, ⟨one, n, z.a, z.a⟩, z, z, z]

/-- `21`: a transfer that an entry of the queue ordered. At `p`: the payer, the other, the lifetime, `(lamports, the payer's)`, `(the other's,
whether it was there)`, `(slot, _)`. -/
def sentProg : SemM (W .u64) := do
  let p ← arg0W
  let acc : DW := dwAt 2
  let target : DW := dwAt 6
  -- Three words: how this instance is named.
  let here : W .u64 × W .u64 × W .u64 := (⟨10⟩, ⟨11⟩, ⟨12⟩)
  let zero ← constW 0#64
  let one ← constW 1#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let src ← readD p
  let p₁ ← addKW p 2#64
  let dst ← readD p₁
  let p₂ ← addKW p 4#64
  let life ← readD p₂
  -- It was written for this instance.
  requireEqW life.a here.1
  requireEqW life.b here.2.1
  requireEqW life.c here.2.2
  let p₃ ← addKW p 6#64
  let (n, l) ← consReadW p₃.toConsPtr
  let p₄ ← addKW p 7#64
  let (m, w) ← consReadW p₄.toConsPtr
  let p₅ ← addKW p 8#64
  let (slot, _) ← consReadW p₅.toConsPtr
  let fee ← constW feeW
  -- What each has after.
  amountM n
  amountM l
  amountM m
  let l₁ ← l -w fee
  let l₂ ← l₁ -w n
  amountM l₂
  let m₂ ← m +w n
  amountM m₂
  let th ← neZeroW w
  let m₀ ← muxW th m zero
  requireEqW m₀ m
  apartM src dst
  apartM dst z
  let b0 ← constW bridgeKey.a
  let b1 ← constW bridgeKey.b
  let b2 ← constW bridgeKey.c
  let b3 ← constW bridgeKey.d
  apartM dst ⟨b0, b1, b2, b3⟩
  -- The transaction.
  let salt ← saltM src dst life n zero
  let s₁ ← hashD salt z
  let tx ← chainM z [s₁, src, dst]
  -- What it did.
  let e0 ← constW emptyData.a
  let e1 ← constW emptyData.b
  let e2 ← constW emptyData.c
  let e3 ← constW emptyData.d
  let e : DW := ⟨e0, e1, e2, e3⟩
  let a ← walletM z e src one l
  let a' ← walletM z e src one l₂
  let d ← walletM z e dst one m
  let d' ← walletM z e dst one m₂
  let d₀ ← muxD th d z
  let u ← chainM z [a, a']
  let v ← chainM z [d₀, d']
  let ten ← constW 10#64
  let six ← constW 6#64
  let nine ← constW 9#64
  let ev ← chainM z [tx, ⟨ten, zero, zero, zero⟩, ⟨six, zero, zero, zero⟩, u, ⟨six, zero, zero, zero⟩, v, ⟨nine, fee, slot, zero⟩]
  let acc' ← hashD acc ev
  let q ← addKW p 10#64
  nextM q acc' target here (dwAt 13)

/-- The digest of a Token account's data without its amount, which it requires to be live. -/
def dataM (mint owner : DW) (r : List (W .u64)) (zero one : W .u64) : SemM DW := do
  let u ← shrW (r.getD 4 zero) 32
  requireEqW u one
  let low ← constW 0xff#64
  let v ← andW (r.getD 5 zero) low
  requireEqW v zero
  let five ← constW 0x10000000000#64
  requireLtW (r.getD 11 zero) five
  let c0 ← constW 0x19#64
  let c1 ← constW 0x732d616e616c6f73#64
  let c2 ← constW 0x612e646572617571#64
  let c3 ← constW 0x762f746e756f6363#64
  let c4 ← constW 0x2031#64
  let c5 ← constW 0xa165d7e1f6dd0600#64
  let c6 ← constW 0x79ebce46e1cbd993#64
  let c7 ← constW 0x375b5fed85b41cac#64
  let c8 ← constW 0x00ff7e85f58c3a91#64
  let c9 ← constW 0x1a9#64
  let c10 ← constW 0xa50000#64
  let s ← spillM 16 48 zero (mint.wires ++ owner.wires ++ [zero] ++ r)
  let pad ← constW 0x1f00000000000000#64
  let t ← xorW (s.getD 20 zero) pad
  let top ← constW 0x8000000000000000#64
  let o ← twoBlocksM ([c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10] ++ s.take 20 ++ [t] ++ [zero, top]) zero
  pure (headD o)

/-- The digest of the message of a transfer of tokens; `t` is the program's address. -/
def paidSaltM (payer src dst t life : DW) (n zero : W .u64) : SemM DW := do
  let c0 ← constW 20#64
  let c1 ← constW 0x732d616e616c6f73#64
  let c2 ← constW 0x742e646572617571#64
  let c3 ← constW 0x000000b431762f78#64
  let c4 ← constW 0x0401000100000000#64
  let c5 ← constW 0x0309000201030301#64
  let c6 ← constW 0x1f#64
  let c7 ← constW 0x8000000000000000#64
  let o ← twoBlocksM ([c0, c1, c2, c3, c4] ++ payer.wires ++ src.wires ++ dst.wires ++
    (t.wires ++ life.wires ++ [c5, n, c6] ++ List.replicate 5 zero ++ [c7])) zero
  pure (headD o)

/-- The leaf of an account of the Token program. -/
def tokensM (z k x : DW) (two lam a n : W .u64) : SemM DW := chainM z [k, x, ⟨two, lam, a, n⟩, z, z, z]

/-- What the ledger holds is below `lim`, and what each has after the transfer: the payer's lamports, and the two amounts. -/
def paidAmountsM (n l a ls b ld fee : W .u64) : SemM (W .u64 × W .u64 × W .u64) := do
  amountM n
  amountM l
  amountM a
  amountM ls
  amountM b
  amountM ld
  let l₁ ← l -w fee
  amountM l₁
  let a₁ ← a -w n
  amountM a₁
  let b₁ ← b +w n
  amountM b₁
  let s₁ ← neZeroW n
  requireW s₁
  let s₂ ← neZeroW ls
  requireW s₂
  let s₃ ← neZeroW ld
  requireW s₃
  pure (l₁, a₁, b₁)

/-- `22`: a transfer of tokens that an entry of the queue ordered. At `p`: the payer, the two accounts, the lifetime; `(amount, the payer's lamports)`, `(tokens, lamports)` of each
account, `(slot, _)`; the mint; the data of the first past its amount; the owner of the second, and its data past the amount. -/
def paidProg : SemM (W .u64) := do
  let p ← arg0W
  let acc : DW := dwAt 2
  let target : DW := dwAt 6
  let here : W .u64 × W .u64 × W .u64 := (⟨10⟩, ⟨11⟩, ⟨12⟩)
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let payer ← readD p
  let p₁ ← addKW p 2#64
  let src ← readD p₁
  let p₂ ← addKW p 4#64
  let dst ← readD p₂
  let p₃ ← addKW p 6#64
  let life ← readD p₃
  requireEqW life.a here.1
  requireEqW life.b here.2.1
  requireEqW life.c here.2.2
  let p₄ ← addKW p 8#64
  let (n, l) ← consReadW p₄.toConsPtr
  let p₅ ← addKW p 9#64
  let (a, ls) ← consReadW p₅.toConsPtr
  let p₆ ← addKW p 10#64
  let (b, ld) ← consReadW p₆.toConsPtr
  let p₇ ← addKW p 11#64
  let (slot, _) ← consReadW p₇.toConsPtr
  let p₈ ← addKW p 12#64
  let mint ← readD p₈
  let p₉ ← addKW p 14#64
  let r ← cellsM p₉ 6
  let q₀ ← addKW p 20#64
  let owner ← readD q₀
  let q₁ ← addKW p 22#64
  let r' ← cellsM q₁ 6
  let fee ← constW feeW
  let (l₁, a₁, b₁) ← paidAmountsM n l a ls b ld fee
  apartM payer src
  apartM payer dst
  apartM src dst
  let t0 ← constW tokenKey.a
  let t1 ← constW tokenKey.b
  let t2 ← constW tokenKey.c
  let t3 ← constW tokenKey.d
  let t : DW := ⟨t0, t1, t2, t3⟩
  apartM src t
  apartM dst t
  let x ← dataM mint payer r zero one
  let y ← dataM mint owner r' zero one
  -- The first has no delegate.
  let low ← constW 0xff#64
  let free ← andW (r.getD 0 zero) low
  requireEqW free zero
  let as_ ← chainM z [mint, ⟨two, zero, zero, zero⟩]
  let some_ ← neZeroW as_.a
  requireW some_
  -- The transaction.
  let salt ← paidSaltM payer src dst t life n zero
  let s₁ ← hashD salt z
  let tx ← chainM z [s₁, payer, src, dst]
  -- What it did.
  let e0 ← constW emptyData.a
  let e1 ← constW emptyData.b
  let e2 ← constW emptyData.c
  let e3 ← constW emptyData.d
  let e : DW := ⟨e0, e1, e2, e3⟩
  let k ← walletM z e payer one l
  let k' ← walletM z e payer one l₁
  let g ← tokensM z src x two ls as_.a a
  let g' ← tokensM z src x two ls as_.a a₁
  let h ← tokensM z dst y two ld as_.a b
  let h' ← tokensM z dst y two ld as_.a b₁
  let u ← chainM z [k, k']
  let v ← chainM z [g, g']
  let w ← chainM z [h, h']
  let ten ← constW 10#64
  let six ← constW 6#64
  let nine ← constW 9#64
  let ev ← chainM z [tx, ⟨ten, zero, zero, zero⟩, ⟨six, zero, zero, zero⟩, u, ⟨six, zero, zero, zero⟩, v, ⟨six, zero, zero, zero⟩, w, ⟨nine, fee, slot, zero⟩]
  let acc' ← hashD acc ev
  let q ← addKW p 28#64
  nextM q acc' target here (dwAt 13)

/-! ### The lanes of what a key says -/

/-- A signature at `sig`, with the salt `salt`, of the digest `l` by the one-time key number `idx` of `vk`, whose siblings are at `ksib`. -/
def signedM (l vk : DW) (idx salt sig ksib zero : W .u64) : SemM Unit := do
  let z : DW := ⟨zero, zero, zero, zero⟩
  let two ← constW 2#64
  let lanes ← constW 32#64
  let msg ← hashD l ⟨salt, zero, zero, zero⟩
  let o ← callW two sig lanes (msg.wires ++ z.wires ++ [zero])
  let key ← readD o
  let x ← climbM ksib idx (BitVec.ofNat 64 keyDepth) key key
  sameD x.1 vk

/-- The claim that the key `vk` agrees to the account `key` having the key `next`, at the count `nonce`. -/
def consentM (z vk key next : DW) (nonce zero : W .u64) : SemM DW := do
  let three ← constW 3#64
  let four ← constW 4#64
  let u ← chainM z [key, next, ⟨three, nonce, zero, zero⟩]
  chainM z [vk, u, ⟨four, zero, zero, zero⟩]

/-- What a key signs of the claim `y`. -/
def sealM (z y inst : DW) (zero : W .u64) : SemM DW := do
  let c ← constW 12#64
  chainM z [y, inst, ⟨c, zero, zero, zero⟩]

/-- The `n` members of the key `vk`, of whom `t` sign `m` with their number `idx`, and `t` is one or more. At `q` is the digest of the key before its tail,
which is added here; then a lane a member, which those lanes are called for. The last of them goes on to the next claim, with the chain `acc`. -/
def membersM (q n t : W .u64) (vk m : DW) (idx : W .u64) (acc target : DW) (here : W .u64 × W .u64 × W .u64) (inst : DW) (zero : W .u64) :
    SemM (W .u64) := do
  let some_ ← neZeroW n
  requireW some_
  let asks ← neZeroW t
  requireW asks
  let tag ← constW 13#64
  let last ← constW 15#64
  let head : DW := ⟨tag, t, zero, zero⟩
  let inner ← readD q
  let key ← chainM inner (List.replicate keyDepth ⟨last, zero, zero, zero⟩)
  sameD key vk
  let r ← constW (BitVec.ofNat 64 rMember)
  let q' ← addKW q 2#64
  callW r q' n (acc.wires ++ target.wires ++ [here.1, here.2.1, here.2.2] ++ inst.wires ++ head.wires ++ m.wires ++ inner.wires ++ [idx, t])

/-- `23`: the present key of an account signs that it is to have another. At `p`: the present key, the account, the next key, `(count, the signature's salt)`,
`(signature, siblings of the one-time key)`. -/
def consentProg : SemM (W .u64) := do
  let p ← arg0W
  let acc : DW := dwAt 2
  let target : DW := dwAt 6
  let here : W .u64 × W .u64 × W .u64 := (⟨10⟩, ⟨11⟩, ⟨12⟩)
  let inst : DW := dwAt 13
  let zero ← constW 0#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let vk ← readD p
  let p₁ ← addKW p 2#64
  let key ← readD p₁
  let p₂ ← addKW p 4#64
  let next ← readD p₂
  let p₃ ← addKW p 6#64
  let (nonce, salt) ← consReadW p₃.toConsPtr
  let p₄ ← addKW p 7#64
  let (sig, ksib) ← consReadW p₄.toConsPtr
  let y ← consentM z vk key next nonce zero
  let m ← sealM z y inst zero
  signedM m vk nonce salt sig ksib zero
  let acc' ← hashD acc y
  let q ← addKW p 8#64
  nextM q acc' target here inst

/-- `24`: a key is one of those its floor lists. At `p`: the floor, the key, the root of the list, `(the key's place, its siblings)`. -/
def floorProg : SemM (W .u64) := do
  let p ← arg0W
  let acc : DW := dwAt 2
  let target : DW := dwAt 6
  let here : W .u64 × W .u64 × W .u64 := (⟨10⟩, ⟨11⟩, ⟨12⟩)
  let inst : DW := dwAt 13
  let zero ← constW 0#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let fl ← readD p
  let p₁ ← addKW p 2#64
  let vk ← readD p₁
  let p₂ ← addKW p 4#64
  let root ← readD p₂
  let p₃ ← addKW p 6#64
  let (idx, sib) ← consReadW p₃.toConsPtr
  let c ← constW 14#64
  let five ← constW 5#64
  let f ← chainM z [root, ⟨c, zero, zero, zero⟩]
  sameD f fl
  let x ← climbM sib idx (BitVec.ofNat 64 listDepth) vk vk
  sameD x.1 root
  let y ← chainM z [fl, vk, ⟨five, zero, zero, zero⟩]
  let acc' ← hashD acc y
  let q ← addKW p 8#64
  nextM q acc' target here inst

/-- `25`: a leg under a key of several. At `p`: the transaction, the account, the commitment after, `(lamports, asset)`, `(amount, _)`, the commitment before, the
key, `(count, slot)`, `(how many sign, how many there are)`, the digest of the key before its tail; then a lane a member. -/
def legClaimProg : SemM (W .u64) := do
  let p ← arg0W
  let acc : DW := dwAt 2
  let target : DW := dwAt 6
  let here : W .u64 × W .u64 × W .u64 := (⟨10⟩, ⟨11⟩, ⟨12⟩)
  let inst : DW := dwAt 13
  let zero ← constW 0#64
  let one ← constW 1#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let tx ← readD p
  let p₁ ← addKW p 2#64
  let key ← readD p₁
  let p₂ ← addKW p 4#64
  let com ← readD p₂
  let p₃ ← addKW p 6#64
  let (d0, a) ← consReadW p₃.toConsPtr
  let p₄ ← addKW p 7#64
  let (d1, _) ← consReadW p₄.toConsPtr
  let p₅ ← addKW p 8#64
  let before ← readD p₅
  let p₆ ← addKW p 10#64
  let vk ← readD p₆
  let p₇ ← addKW p 12#64
  let (nonce, slot) ← consReadW p₇.toConsPtr
  let p₈ ← addKW p 13#64
  let (t, n) ← consReadW p₈.toConsPtr
  let y ← chainM z [tx, key, com, ⟨d0, a, d1, zero⟩, before, vk, inst, ⟨one, nonce, slot, zero⟩]
  let acc' ← hashD acc y
  let q ← addKW p 14#64
  membersM q n t vk y nonce acc' target here inst zero

/-- `26`: a key of several agrees to a change of key. At `p`: the present key, the account, the next key, `(count, _)`, `(how many sign, how many there are)`, the
digest of the key before its tail; then a lane a member. -/
def agreedProg : SemM (W .u64) := do
  let p ← arg0W
  let acc : DW := dwAt 2
  let target : DW := dwAt 6
  let here : W .u64 × W .u64 × W .u64 := (⟨10⟩, ⟨11⟩, ⟨12⟩)
  let inst : DW := dwAt 13
  let zero ← constW 0#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let vk ← readD p
  let p₁ ← addKW p 2#64
  let key ← readD p₁
  let p₂ ← addKW p 4#64
  let next ← readD p₂
  let p₃ ← addKW p 6#64
  let (nonce, _) ← consReadW p₃.toConsPtr
  let p₄ ← addKW p 7#64
  let (t, n) ← consReadW p₄.toConsPtr
  let y ← consentM z vk key next nonce zero
  let m ← sealM z y inst zero
  let acc' ← hashD acc y
  let q ← addKW p 8#64
  membersM q n t vk m nonce acc' target here inst zero

/-- `27`: a member of a key of several, a lane each. At `p`: its one-time keys' root, `(whether it signs, the signature's salt)`, `(signature, siblings of the
one-time key)`. Carried beside the claims' chain: the chain of the key so far, what is signed, the digest of the key before its tail, the count, and how many
have still to sign. -/
def memberProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let acc : DW := dwAt 2
  let target : DW := dwAt 6
  let here : W .u64 × W .u64 × W .u64 := (⟨10⟩, ⟨11⟩, ⟨12⟩)
  let inst : DW := dwAt 13
  let qacc : DW := dwAt 17
  let m : DW := dwAt 21
  let vk : DW := dwAt 25
  let idx ← carryInW 27
  let need ← carryInW 28
  let zero ← constW 0#64
  let one ← constW 1#64
  let k ← readD p
  let p₁ ← addKW p 2#64
  let (how, salt) ← consReadW p₁.toConsPtr
  let p₂ ← addKW p 3#64
  let (sig, ksib) ← consReadW p₂.toConsPtr
  let qacc' ← hashD qacc k
  let signs ← bit0W how
  let _ ← withGuard signs (do
    let owed ← neZeroW need
    requireW owed
    signedM m k idx salt sig ksib zero)
  let less ← need -w one
  let need' ← muxW signs less need
  let p' ← addKW p 4#64
  let n' ← n -w one
  let more ← neZeroW n'
  let r ← constW (BitVec.ofNat 64 rMember)
  let o ← withGuard more
    (callNextW r p' n' (acc.wires ++ target.wires ++ [here.1, here.2.1, here.2.2] ++ inst.wires ++ qacc'.wires ++ m.wires ++ vk.wires ++ [idx, need']))
  let last ← ~w more
  let e ← withGuard last (do
    requireEqW need' zero
    sameD qacc' vk
    nextM p' acc target here inst)
  muxW more o e

/-- `20`: every claim was checked. -/
def endProg : SemM (W .u64) := do
  sameD (dwAt 2) (dwAt 6)
  constW 0#64

/-- `0`: a run of the step book, then its claims. Cell `9` has where their tape is and where the instance's opening is. What the step returns, without the claims. -/
def closeProg : SemM (W .u64) := do
  let pre : DW := dwAt 2
  let inst : DW := dwAt 6
  let zero ← constW 0#64
  let k ← constW (BitVec.ofNat 64 rEntry)
  let r ← callW k zero zero (pre.wires ++ inst.wires)
  let (root, l) ← consReadW r.toConsPtr
  let (acts, l₁) ← consReadW l.toConsPtr
  let (a, l₂) ← consReadW l₁.toConsPtr
  let (b, l₃) ← consReadW l₂.toConsPtr
  let (c, l₄) ← consReadW l₃.toConsPtr
  let (d, l₅) ← consReadW l₄.toConsPtr
  let nine ← constW 9#64
  let (tape, names) ← consReadW nine.toConsPtr
  let here ← hereM names inst zero
  let _ ← nextM tape ⟨zero, zero, zero, zero⟩ ⟨a, b, c, d⟩ here inst
  let s4 ← consAllocW zero l₅
  let s3 ← consAllocW zero s4.fromConsPtr
  let s2 ← consAllocW zero s3.fromConsPtr
  let s1 ← consAllocW zero s2.fromConsPtr
  let s0 ← consAllocW acts s1.fromConsPtr
  let ret ← consAllocW root s0.fromConsPtr
  pure ret.fromConsPtr

def closeSrc : SemSrc := SemM.regionC 0 "ssq_close" 1 8 closeProg
def openSrc : SemSrc := SemM.regionC rEntry "ssq_entry" 1 8 entryProg
def endSrc : SemSrc := SemM.regionC rEnd "ssq_shown" 1 15 endProg
def sentSrc : SemSrc := SemM.regionC rSent "ssq_sent" 1 15 sentProg
def paidSrc : SemSrc := SemM.regionC rPaid "ssq_paid" 1 15 paidProg
def consentSrc : SemSrc := SemM.regionC rConsent "ssq_consent" 1 15 consentProg
def floorSrc : SemSrc := SemM.regionC rFloor "ssq_listed" 1 15 floorProg
def legClaimSrc : SemSrc := SemM.regionC rLeg "ssq_leg_of_several" 1 15 legClaimProg
def agreedSrc : SemSrc := SemM.regionC rAgreed "ssq_agreed" 1 15 agreedProg
def memberSrc : SemSrc := SemM.regionC rMember "ssq_member" 1 29 memberProg

#assert_std_axioms permW_bwp

end PanZk.Zkvm.SolanaSquared.Book
