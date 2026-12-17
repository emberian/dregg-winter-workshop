-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Solana.Blake3
import PanZk.Solana.BankSlab
import PanZk.Passkey.Sha256
import Solana.Bank

/-!
# The consensus half of a proof of Solana

What a proof of a chain of Solana banks establishes, given the account changes of each bank in the
form the Accounts Lattice Hash consumes (`PanZk.Solana.Change`, `PanZk.Solana.image`), and what its
verifier must already hold.

**Held by the verifier (the checkpoint).** One bank hash it trusts (`Checkpoint.bank`), and for
finality what its consensus regime holds (a voter table; `Consensus.Regime.Held`). Nothing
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

**Finality** is `Solana.Consensus`: which bank hash a slot finalizes, under
each of Solana's consensus regimes (tower votes, Alpenglow certificates, and the hash-based votes
that are to replace them), and that a receipt ending at a finalized bank hash binds the changes.

**Where a step comes from.** `PanZk.Solana.Table.Step` states one bank over its accounts;
`Step.step_of_table` makes it a `Step`. The runtime side proves Svm's block execution gives
one (`SolanaLift.Consensus.Step`), the circuit side that a satisfied bank circuit does
(`Step.stepCircuit_step`). `SolanaLift.Consensus.Finality` joins the runtime side to this chain and
to consensus: Svm's run of a chain of blocks is a `Chain`, and under a safe regime every receipt
finalized at its last slot states the account changes Svm made.
-/

namespace Solana.Chain

open PanZk.Solana (Change pre post)
open PanZk.Passkey (sha256 sha256Iter sha256Pad digestBytes)
open SignedDifference (Lattice Delta)
open PanZk.Solana.BankSlab (Raw serialize serialize_length le64 bankHash)

set_option autoImplicit false

abbrev Bytes := List UInt8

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

theorem chain_nil {s t : State} (h : Chain s [] t) : s = t := by
  generalize e : ([] : List Block) = l at h
  cases h with
  | nil => rfl
  | snoc _ _ => simp at e

/-- Two chains, the second starting where the first ends, are one chain. -/
theorem chain_append {s m : State} {bs : List Block} (h1 : Chain s bs m) :
    ∀ {bs' : List Block} {t : State}, Chain m bs' t → Chain s (bs ++ bs') t := by
  intro bs' t h2
  induction h2 with
  | nil => simpa using h1
  | snoc _ st ih => rw [← List.append_assoc]; exact Chain.snoc ih st

/-- What two blocks share when they are the same bank: the images the table removes and adds,
the signature count and the last blockhash. -/
def Same (b b' : Block) : Prop :=
  delta b.changes = delta b'.changes ∧ b.signatures = b'.signatures ∧ b.last = b'.last

/-- **A chain receipt binds every bank's change table.** Two chains of equal length from
openings of the same checkpoint that end at the same bank hash agree on the final vector and,
at every bank, on the images it removes and adds, its signature count and its last blockhash,
unless a SHA-256 collision or a lattice relation between the two tables of some bank is
exhibited. -/
theorem chain_binds {cp : Checkpoint} {s0 s0' s s' : State} {bs bs' : List Block}
    (o : Opens cp s0) (o' : Opens cp s0') (hc : Chain s0 bs s) (hc' : Chain s0' bs' s')
    (len : bs.length = bs'.length) (eq : s.hash = s'.hash) :
    (s.raw = s'.raw ∧ ∀ (k : Nat) (b b' : Block), bs[k]? = some b → bs'[k]? = some b' → Same b b') ∨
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
        rcases inner_binds mlen inner with ⟨hp, hsig, hlast⟩ | c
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
                exact ⟨d, hsig, hlast⟩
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

end Solana.Chain
