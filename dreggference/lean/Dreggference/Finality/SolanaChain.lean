-- SPDX-License-Identifier: Apache-2.0 OR MIT
import PanZk.Solana.Blake3
import PanZk.Passkey.Sha256
import Dreggference.Finality.Bank

/-!
# The consensus half of a proof of Solana

What a proof of a chain of Solana banks establishes, given the account changes of each bank in the
form the Accounts Lattice Hash consumes (`PanZk.Solana.Change`, `PanZk.Solana.image`), and what its
verifier must already hold.

**Held by the verifier (the checkpoint).** One bank hash it trusts (`Checkpoint.bank`) and, for
Alpenglow finality, the voter table of the checkpoint's epoch (`Checkpoint.schedule`). Nothing
else: the checkpoint's lattice vector is opened inside the proof against the trusted hash
(`Opens`), and each later bank hash is computed inside it.

**Established inside the proof, for every bank of the chain (`Step`).**
* the change table has Agave's shape: keys strictly increasing on each side, live images of
  73 bytes to 10 MiB with positive lamports and a 0/1 executable byte, no unchanged image
  (`Bank.shape`, the same check `consensus/src/delta.rs` makes);
* the child's lattice vector is the parent's plus the lattice hash of every new image minus that
  of every old image, coordinatewise modulo `2^16` (`advance`, SIMD-0215 with BLAKE3: `lattice`);
* the bank hash is Agave's ordinary formula without a hard-fork suffix:
  `SHA-256(SHA-256(parent ‖ LE64 signatures ‖ last blockhash) ‖ lattice vector as 1024 LE u16)`
  (`bankHash`, as `delta.rs::authenticate`).

**What it does not establish.** Proof of history is left out: the last blockhash and the
signature count are inputs of each step, not derived from the block's entries (hundreds of
thousands of sequential SHA-256 per slot; Alpenglow removes it). Execution is the leaves' half:
here a change table is any table of the right shape; that the transactions of the block produce it
is what the transaction leaves prove (`PanZk.Solana.Effect`, joined by `PanZk.Solana.run_net`).

**What a receipt means (`chain_binds`).** Two chains of the same length from the same checkpoint
to the same final bank hash remove and add exactly the same account images at every bank, or one
of them exhibits an explicit SHA-256 collision, or an explicit short relation in the lattice
(`Bank.RelationFound`: coefficients in `[-2, 2]` on distinct images summing to zero in every
coordinate). No property of the hash functions is assumed; the failure cases are the exact
objects whose existence their security rules out. So a receipt ending at the bank hash that
consensus finalized speaks for the chain's real account changes.

**Finality.** Alpenglow certificates sign `(slot, BlockId)` (`Votor.Vote.payload`); the BlockId
opens to the bank hash through the block's shred Merkle tree. The two cryptographic facts this
module does not prove are explicit parameters, each the statement a circuit will discharge:
`SignatureFacts.aggregate` (the `curves` lane: BLS12-381) and `FooterOpens` (the footer tree,
`consensus/src/footer.rs`). `checks` turns them into the `Votor.Checks` that
`Votor.unique_target_given_honest` and `Votor.unique_received_given_honest` take.
-/

namespace Dreggference.Finality.SolanaChain

open PanZk.Solana (Change pre post)
open PanZk.Passkey (sha256 sha256Iter sha256Pad digestBytes)
open SignedDifference (Lattice Delta)

set_option autoImplicit false

abbrev Bytes := List UInt8

/-- A lattice vector: 1024 coordinates in `Z/2^16`. -/
abbrev Raw := Fin 1024 → Fin 65536

/-- The Accounts Lattice Hash of one image (SIMD-0215). -/
def L : Lattice := fun img i => PanZk.Solana.Blake3.lattice img i

/-- The live images a change table removes and adds, in key order. -/
def delta (cs : List Change) : Delta := ⟨post cs, pre cs⟩

def rawInt (r : Raw) : Fin 1024 → Int := fun i => (r i).val

/-- Add the new images' lattice hashes and subtract the old ones', modulo `2^16`. -/
def advance (r : Raw) (cs : List Change) : Raw := fun i =>
  ⟨(SignedDifference.advance (rawInt r) (delta cs) L i).toNat, by
    unfold SignedDifference.advance; omega⟩

theorem advance_int (r : Raw) (cs : List Change) :
    rawInt (advance r cs) = SignedDifference.advance (rawInt r) (delta cs) L := by
  funext i
  simp only [rawInt, advance]
  unfold SignedDifference.advance
  omega

/-- The 2048 bytes Agave hashes: each coordinate as a little-endian `u16`. -/
def serialize (r : Raw) : Bytes :=
  List.ofFn fun j : Fin 2048 =>
    let x := (r ⟨j.val / 2, by omega⟩).val
    UInt8.ofNat (if j.val % 2 = 0 then x % 256 else x / 256)

def le64 (x : UInt64) : Bytes := PanZk.Solana.leBytes 8 x.toNat

/-- `delta.rs::authenticate`: SHA-256 of the inner hash and the lattice vector, where the inner
hash is SHA-256 of the parent bank hash, the signature count and the last blockhash. -/
def bankHash (parent : Bytes) (signatures : UInt64) (last : Bytes) (r : Raw) : Bytes :=
  sha256 (sha256 (parent ++ le64 signatures ++ last) ++ serialize r)

/-- A bank: its hash and its lattice vector. -/
structure State where
  hash : Bytes
  raw : Raw

/-- What one bank adds to its parent: the transaction signature count, the last blockhash (a
proof-of-history output, taken as given), and the complete net change table. -/
structure Block where
  signatures : UInt64
  last : Bytes
  changes : List Change

structure Step (p : State) (b : Block) (c : State) : Prop where
  shape : Bank.shape (delta b.changes) = true
  last : b.last.length = 32
  raw : c.raw = advance p.raw b.changes
  hash : c.hash = bankHash p.hash b.signatures b.last c.raw

/-- Banks in order; the last step is outermost. -/
inductive Chain : State → List Block → State → Prop
  | nil (s : State) : Chain s [] s
  | snoc {s m t : State} {bs : List Block} {b : Block} :
      Chain s bs m → Step m b t → Chain s (bs ++ [b]) t

/-- What the verifier of the final proof holds. -/
structure Checkpoint where
  bank : Bytes
  slot : Nat
  schedule : Votor.Schedule

/-- The checkpoint's lattice vector, opened inside the proof against the trusted hash: some
32-byte inner hash and this vector hash to it. -/
def Opens (cp : Checkpoint) (s : State) : Prop :=
  s.hash = cp.bank ∧ ∃ inner : Bytes, inner.length = 32 ∧ cp.bank = sha256 (inner ++ serialize s.raw)

/-- The relation a chain receipt certifies. -/
def Receipt (cp : Checkpoint) (blocks : List Block) (target : Bytes) : Prop :=
  ∃ s0 s, Opens cp s0 ∧ Chain s0 blocks s ∧ s.hash = target

/-- An explicit SHA-256 collision. -/
def Collision : Prop := ∃ x y : Bytes, x ≠ y ∧ sha256 x = sha256 y

/-- An explicit short lattice relation between two change tables (see `Bank.RelationFound`). -/
def Relation (cs ds : List Change) : Prop :=
  Bank.RelationFound L (delta cs) (delta ds) (Bank.size (delta cs)) (Bank.size (delta ds))

/-! ## Binding -/

theorem sha256_length (m : Bytes) : (sha256 m).length = 32 := by
  simp only [sha256, digestBytes, List.length_flatMap]
  have h (n : Nat) : (PanZk.Passkey.beBytes 4 n).length = 4 := rfl
  simp only [h]
  decide

theorem serialize_length (r : Raw) : (serialize r).length = 2048 := by
  simp only [serialize, List.length_ofFn]

theorem serialize_injective {r r' : Raw} (h : serialize r = serialize r') : r = r' := by
  unfold serialize at h
  funext i
  have lo := congrArg (fun l => l[2 * i.val]?) h
  have hi := congrArg (fun l => l[2 * i.val + 1]?) h
  simp only [List.getElem?_ofFn, show 2 * i.val < 2048 by omega, show 2 * i.val + 1 < 2048 by omega,
    ↓reduceDIte, Option.some.injEq] at lo hi
  simp only [show 2 * i.val / 2 = i.val by omega, show (2 * i.val + 1) / 2 = i.val by omega,
    show 2 * i.val % 2 = 0 by omega, show (2 * i.val + 1) % 2 = 1 by omega, ↓reduceIte,
    Nat.one_ne_zero] at lo hi
  have l := congrArg UInt8.toNat lo
  have u := congrArg UInt8.toNat hi
  simp only [UInt8.toNat_ofNat', Fin.eta] at l u
  have := (r i).isLt
  have := (r' i).isLt
  exact Fin.ext (by omega)

/-- Equal hashes of two `prefix ‖ vector` preimages with prefixes of equal length: equal
prefixes and vectors, or a collision. -/
theorem open_binds {a a' : Bytes} {r r' : Raw} (len : a.length = a'.length)
    (eq : sha256 (a ++ serialize r) = sha256 (a' ++ serialize r')) :
    (a = a' ∧ r = r') ∨ Collision := by
  by_cases same : a ++ serialize r = a' ++ serialize r'
  · obtain ⟨x, y⟩ := List.append_inj same len
    exact .inl ⟨x, serialize_injective y⟩
  · exact .inr ⟨_, _, same, eq⟩

theorem inner_binds {p p' l l' : Bytes} {s s' : UInt64} (hp : p.length = p'.length)
    (eq : sha256 (p ++ le64 s ++ l) = sha256 (p' ++ le64 s' ++ l')) :
    (p = p' ∧ s = s' ∧ l = l') ∨ Collision := by
  by_cases same : p ++ le64 s ++ l = p' ++ le64 s' ++ l'
  · have h8 : (p ++ le64 s).length = (p' ++ le64 s').length := by
      simp [le64, hp]
    obtain ⟨front, back⟩ := List.append_inj same h8
    obtain ⟨x, y⟩ := List.append_inj front hp
    have sig : s = s' := UInt64.toNat_inj.1
      (PanZk.Solana.leBytes_injective 8 _ _ s.toNat_lt s'.toNat_lt y)
    exact .inl ⟨x, sig, back⟩
  · exact .inr ⟨_, _, same, eq⟩

theorem step_hash_length {p c : State} {b : Block} (h : Step p b c) : c.hash.length = 32 := by
  rw [h.hash, bankHash, sha256_length]

/-- **A chain receipt binds every bank's change table.** Two chains of equal length from
openings of the same checkpoint that end at the same bank hash agree on the final vector and
on the images every bank removes and adds, unless a SHA-256 collision or a lattice relation
between the two tables of some bank is exhibited. -/
theorem chain_binds {cp : Checkpoint} {s0 s0' s s' : State} {bs bs' : List Block}
    (o : Opens cp s0) (o' : Opens cp s0') (hc : Chain s0 bs s) (hc' : Chain s0' bs' s')
    (len : bs.length = bs'.length) (eq : s.hash = s'.hash) :
    (s.raw = s'.raw ∧ ∀ (k : Nat) (b b' : Block), bs[k]? = some b → bs'[k]? = some b' →
        delta b.changes = delta b'.changes) ∨
      Collision ∨
      ∃ k : Nat, ∃ b b' : Block, bs[k]? = some b ∧ bs'[k]? = some b' ∧ Relation b.changes b'.changes := by
  induction hc generalizing bs' s' with
  | nil =>
    cases hc' with
    | nil =>
      obtain ⟨_, inner, il, hi⟩ := o
      obtain ⟨_, inner', il', hi'⟩ := o'
      rcases open_binds (il.trans il'.symm) (hi.symm.trans hi') with ⟨_, r⟩ | c
      · exact .inl ⟨r, fun k b _ hb => by simp at hb⟩
      · exact .inr (.inl c)
    | snoc _ _ => simp at len
  | @snoc m t bs b pre step ih =>
    cases hc' with
    | nil => simp at len
    | @snoc m' t' bs'' b' pre' step' =>
      have len' : bs.length = bs''.length := by simpa using len
      rw [step.hash, step'.hash, bankHash, bankHash] at eq
      rcases open_binds (by rw [sha256_length, sha256_length]) eq with ⟨inner, raw⟩ | c
      · have mlen : m.hash.length = m'.hash.length := by
          have a (st x : State) (y : List Block) (h : Chain st y x) (o : Opens cp st) :
              x.hash.length = 32 := by
            cases h with
            | nil => rw [o.1]; obtain ⟨_, i, _, hb⟩ := o; rw [hb, sha256_length]
            | snoc _ st => exact step_hash_length st
          rw [a _ m bs pre o, a _ m' bs'' pre' o']
        rcases inner_binds mlen inner with ⟨hp, _, _⟩ | c
        · rcases ih pre' len' hp with ⟨mr, earlier⟩ | c | ⟨k, x, y, hx, hy, rel⟩
          · have adv : SignedDifference.advance (rawInt m.raw) (delta b.changes) L =
                SignedDifference.advance (rawInt m.raw) (delta b'.changes) L := by
              rw [← advance_int, ← advance_int, ← step.raw, mr, ← step'.raw, raw]
            rcases Bank.exact_or_relation step.shape step'.shape _ _ adv with d | rel
            · refine .inl ⟨raw, fun k x y hx hy => ?_⟩
              by_cases last : k = bs.length
              · subst last
                simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.some.injEq] at hx
                rw [len'] at hy
                simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.some.injEq] at hy
                subst hx hy
                exact d
              · have lt : k < bs.length := by
                  have := (List.getElem?_eq_some_iff.1 hx).1
                  simp at this; omega
                rw [List.getElem?_append_left lt] at hx
                rw [List.getElem?_append_left (len' ▸ lt)] at hy
                exact earlier k x y hx hy
            · refine .inr (.inr ⟨bs.length, b, b', by simp, by rw [len']; simp, rel⟩)
          · exact .inr (.inl c)
          · have lt : k < bs.length := by
              have := (List.getElem?_eq_some_iff.1 hx).1; omega
            refine .inr (.inr ⟨k, x, y, ?_, ?_, rel⟩)
            · rw [List.getElem?_append_left lt]; exact hx
            · rw [List.getElem?_append_left (len' ▸ lt)]; exact hy
        · exact .inr (.inl c)
      · exact .inr (.inl c)

/-! ## Finality and signatures -/

/-- The signature facts this module takes as hypotheses, each the statement a circuit of the
`curves` lane discharges (its soundness theorem then instantiates the field).

* `aggregate msg keys sig`: `sig` (96 bytes, compressed BLS12-381 G2) verifies on `msg` under the
  unweighted sum of `keys` (48 bytes each, compressed G1), min-pk with DST
  `BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_` (solana-bls-signatures 4.0.2). Alpenglow: `msg`
  is a `Votor.Vote.payload` (`01 ‖ LE64 slot ‖ BlockId ‖ LE16 shred version` to notarize,
  `02 ‖ LE64 slot ‖ LE16 shred version` to finalize), `keys` the bitmap's ranks, each once.
* `ed25519 msg key sig`: RFC 8032 `verify_strict` of the 64-byte `sig` on `msg` under the
  32-byte `key`. Tower BFT (before Alpenglow): `msg` is a vote transaction's serialized message
  carrying `VoteInstruction::TowerSync` (bincode tag 14) with the voted bank hash, `key` the vote
  account's authorized voter. -/
structure SignatureFacts where
  aggregate : Bytes → List Bytes → Bytes → Prop
  ed25519 : Bytes → Bytes → Bytes → Prop

/-- The checks Votor's theorems take, from the signature facts, the footer opening (a target's
BlockId commits to a block whose footer records its bank hash, last blockhash and time; the
footer tree of `consensus/src/footer.rs`) and the schedule succession (`Succession`). -/
noncomputable def checks (sig : SignatureFacts) (opens : Votor.Target → Prop)
    (transition : Votor.Schedule → Votor.Schedule → Prop) : Votor.Checks := by
  classical
  exact ⟨fun v keys s => decide (∃ msg, v.payload = some msg ∧
      sig.aggregate msg (keys.map (PanZk.Passkey.beBytes 48)) (PanZk.Passkey.beBytes 96 s)),
    fun t _ => decide (opens t), fun a b => decide (transition a b)⟩

/-- The whole relation: a chain receipt from the checkpoint to the bank hash of a target that a
Votor certificate finalizes, under the checkpoint's schedule advanced by authenticated
successions. -/
def Finalized (sig : SignatureFacts) (opens : Votor.Target → Prop)
    (transition : Votor.Schedule → Votor.Schedule → Prop) (cp : Checkpoint)
    (successions : List Votor.Schedule) (blocks : List Block) (cert : Votor.Certificate)
    (footer : Votor.Footer) : Prop :=
  Receipt cp blocks (PanZk.Passkey.beBytes 32 footer.target.bank) ∧
    Votor.receive (checks sig opens transition) cp.schedule successions cert footer = some footer.target

/-- **Finality binds the account changes.** Two finalized receipts for the same slot, from the
same checkpoint and with chains of equal length, remove and add the same account images at
every bank, unless a SHA-256 collision or a lattice relation is exhibited. The consensus
premises are Votor's (`Votor.unique_received_given_honest`): succession is functional
(`Votor.Canonical`), a footer opening binds its target (`Votor.Binding`), and in every schedule
reached less than a fifth of the stake is faulty and honest voters notarize one block per slot
(`Votor.HonestVotes`, which rests on BLS unforgeability and the voting rule). -/
theorem finalized_binds {sig : SignatureFacts} {opens : Votor.Target → Prop}
    {transition : Votor.Schedule → Votor.Schedule → Prop} {cp : Checkpoint}
    {xs ys : List Votor.Schedule} {bs bs' : List Block} {c d : Votor.Certificate}
    {f g : Votor.Footer}
    (left : Finalized sig opens transition cp xs bs c f)
    (right : Finalized sig opens transition cp ys bs' d g)
    (slot : f.target.slot = g.target.slot) (len : bs.length = bs'.length)
    (canonical : Votor.Canonical (checks sig opens transition))
    (binding : Votor.Binding (checks sig opens transition))
    (discipline : ∀ b, Votor.Chain (checks sig opens transition) cp.schedule xs b →
      ∃ bad : Votor.Voter → Bool, 5 * Votor.weight ((Votor.ranks b).filter bad) <
        Votor.weight (Votor.ranks b) ∧ Votor.HonestVotes (checks sig opens transition) b bad) :
    (∀ (k : Nat) (b b' : Block), bs[k]? = some b → bs'[k]? = some b' →
        delta b.changes = delta b'.changes) ∨
      Collision ∨
      ∃ k : Nat, ∃ b b' : Block, bs[k]? = some b ∧ bs'[k]? = some b' ∧ Relation b.changes b'.changes := by
  have same := Votor.unique_received_given_honest left.2 right.2 slot canonical binding discipline
  obtain ⟨s0, s, o, ch, hs⟩ := left.1
  obtain ⟨s0', s', o', ch', hs'⟩ := right.1
  rw [same] at hs
  rcases chain_binds o o' ch ch' len (hs.trans hs'.symm) with ⟨_, all⟩ | c | r
  · exact .inl all
  · exact .inr (.inl c)
  · exact .inr (.inr r)

/-! ## Stake and epochs -/

/-- Every account owned by the stake or vote program, by key in increasing order. -/
abbrev StakeAccounts := List (Bytes × PanZk.Solana.Account)

/-- Apply the changes of one bank to the tracked accounts: a change whose old or new account is
owned by one of `programs` replaces (or removes) that key's entry. Because a step's table is the
bank's complete net change (`chain_binds`), the tracked set stays complete. -/
def track (programs : List Bytes) (sa : StakeAccounts) (cs : List Change) : StakeAccounts :=
  cs.foldl (fun sa c =>
    let owned := fun (a : PanZk.Solana.Account) => programs.contains a.owner
    let relevant := (c.old.map owned).getD false || (c.new.map owned).getD false
    if !relevant then sa else
    let rest := sa.filter (·.1 != c.key)
    match c.new with
    | none => rest
    | some a => (rest ++ [(c.key, a)]).mergeSort (fun x y => decide (x.1 ≤ y.1))) sa

/-- Validator-set succession. At the checkpoint the verifier holds, besides the bank hash, the
complete stake and vote accounts (`held`; a lattice hash cannot open a subset of accounts, so
completeness at the checkpoint is trusted, and afterwards maintained by `track`). `rule` is
Agave's epoch-stakes computation (`runtime/src/epoch_stakes.rs`, `vote/src/vote_account.rs`:
activation against stake history, the BLS key of each vote account, the VAT filter and the 2000
cap, ranks by descending stake then ascending key) from the tracked accounts at the first bank of
an epoch. A schedule `b` succeeds `a` when it is `rule` applied to the accounts tracked along
the chain up to that boundary. -/
def Succession (programs : List Bytes) (rule : StakeAccounts → Nat → Votor.Schedule)
    (held : StakeAccounts) (blocks : List Block) (boundary : Nat → Nat)
    (a b : Votor.Schedule) : Prop :=
  b.epoch = a.epoch + 1 ∧
    b = rule ((blocks.take (boundary b.epoch)).foldl (fun sa x => track programs sa x.changes) held) b.epoch

/-- **The receipt determines the schedules.** Two chains whose change tables agree image for
image at every bank (the first case of `chain_binds`) and whose tables are canonical determine
the same tracked accounts, hence the same successor schedule. -/
theorem succession_binds (programs : List Bytes) (rule : StakeAccounts → Nat → Votor.Schedule)
    (held : StakeAccounts) (boundary : Nat → Nat) {bs bs' : List Block}
    (same : ∀ (k : Nat) (b b' : Block), bs[k]? = some b → bs'[k]? = some b' → b.changes = b'.changes)
    (len : bs.length = bs'.length) {a b b' : Votor.Schedule}
    (hb : Succession programs rule held bs boundary a b)
    (hb' : Succession programs rule held bs' boundary a b') (epoch : b.epoch = b'.epoch) :
    b = b' := by
  have tables : bs.map Block.changes = bs'.map Block.changes := by
    apply List.ext_getElem?
    intro k
    simp only [List.getElem?_map]
    cases hk : bs[k]? with
    | none =>
      have : bs'[k]? = none := by
        rw [List.getElem?_eq_none_iff] at hk ⊢; omega
      simp [this]
    | some x =>
      obtain ⟨y, hy⟩ : ∃ y, bs'[k]? = some y := by
        have := (List.getElem?_eq_some_iff.1 hk).1
        exact ⟨bs'[k]'(by omega), by simp [show k < bs'.length by omega]⟩
      simp [hy, same k x y hk hy]
  have fold (n : Nat) : (bs.take n).foldl (fun sa x => track programs sa x.changes) held =
      (bs'.take n).foldl (fun sa x => track programs sa x.changes) held := by
    have t : (bs.take n).map Block.changes = (bs'.take n).map Block.changes := by
      rw [List.map_take, List.map_take, tables]
    rw [← List.foldl_map (f := Block.changes) (g := track programs),
      ← List.foldl_map (f := Block.changes) (g := track programs), t]
  rw [hb.2, hb'.2, epoch, fold]

end Dreggference.Finality.SolanaChain
