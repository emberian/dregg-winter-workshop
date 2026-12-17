import PanZk.Solana.BankStep

/-!
# One bank's step, in the circuits' vocabulary

What one bank does to the chain, stated over the accounts it changes (`PanZk.Solana.Change`) and
the definitions the circuits compute (`Blake3.lattice` through `BankStep.latOpt`,
`BankSlab.bankHash`), so that both the runtime side and the receiver side can state it:

* `Ok cs`: the change table has the bank proof's shape: every row well-formed (`Change.WF`: a
  32-byte address, live accounts with 32-byte owners and at most 10 MiB of data) and a change (an
  account that differs before and after; a leaf's reads, `old = new`, are not rows of a bank),
  addresses strictly increasing, at most 65,536 rows.
* `advance r cs`: the child's lattice vector, each coordinate the parent's plus the lattice hash of
  every new image minus that of every old image, modulo `2^16` (SIMD-0215).
* `Step`: a parent bank hash and vector, a signature count, a last blockhash of 32 bytes and an
  `Ok` table give the child's vector by `advance` and its hash by Agave's formula without a
  hard-fork suffix (`bankHash`).

`solana-lift` proves the runtime specification's block execution gives a `Step`
(`SolanaLift.Consensus.Step`); `Solana.Step.step_of_table` turns one into the
chain statement's step, whose binding theorems need Agave's table shape (`Bank.shape`), derived
here from `Ok` (`image_live`, `image_key`).
-/

namespace PanZk.Solana.Table

open PanZk.Solana (Change Account image leBytes)
open PanZk.Solana.BankSlab (Raw bankHash)
open PanZk.Solana.BankStep (Increasing latOpt Live keyOf lamportsOf maxImage)

set_option autoImplicit false

abbrev Bytes := List UInt8

/-- A change table with the bank proof's shape. -/
structure Ok (cs : List Change) : Prop where
  wf : ∀ c ∈ cs, c.WF
  changed : ∀ c ∈ cs, c.old ≠ c.new
  increasing : Increasing (cs.map Change.key)
  size : cs.length ≤ 65536

/-- Coordinate `i` of what a table adds to the lattice vector, before reduction. -/
def net (cs : List Change) (i : Fin 1024) : Int :=
  (cs.map fun c => latOpt c.post i - latOpt c.pre i).sum

/-- The child's lattice vector. -/
def advance (r : Raw) (cs : List Change) : Raw := fun i =>
  ⟨((((r i).val : Int) + net cs i) % 65536).toNat, by omega⟩

/-- **One bank.** From the parent's hash and vector, through the block's signature count, last
blockhash and change table, to the child's hash and vector. -/
structure Step (parent : Bytes) (parentRaw : Raw) (signatures : UInt64) (last : Bytes)
    (cs : List Change) (hash : Bytes) (raw : Raw) : Prop where
  table : Ok cs
  lastLength : last.length = 32
  child : raw = advance parentRaw cs
  bank : hash = bankHash parent signatures last raw

/-! ## The images of a well-formed table -/

theorem foldr_leBytes : ∀ (k n : Nat),
    (leBytes k n).foldr (fun b acc => b.toNat + 256 * acc) 0 = n % 256 ^ k
  | 0, n => by simp [leBytes, Nat.mod_one]
  | k + 1, n => by
    simp only [leBytes, List.foldr_cons, foldr_leBytes k (n / 256), UInt8.toNat_ofNat']
    rw [show 256 ^ (k + 1) = 256 * 256 ^ k by rw [Nat.pow_succ, Nat.mul_comm], Nat.mod_mul]
    omega

/-- The address of an image is its last 32 bytes. -/
theorem image_key (k : Bytes) (a : Account) (hk : k.length = 32) : keyOf (image k a) = k := by
  unfold keyOf image
  rw [List.length_append, hk, Nat.add_sub_cancel, List.drop_left' rfl]

/-- The image of a live account at a 32-byte address is live in the table's sense. -/
theorem image_live (k : Bytes) (a : Account) (hk : k.length = 32) (wf : a.WF) :
    Live (image k a) := by
  have len := PanZk.Solana.image_length k a hk wf.owner
  have hd := wf.data
  unfold PanZk.Solana.maxData at hd
  refine ⟨⟨by omega, by unfold maxImage; omega⟩, ?_, ?_⟩
  · rw [len, show 73 + a.data.length - 65 = (leBytes 8 a.lamports.toNat ++ a.data).length by
      simp; omega]
    unfold image
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self]
    cases a.executable <;> simp [PanZk.Solana.flagByte]
  · unfold lamportsOf image
    rw [List.append_assoc, List.append_assoc, List.append_assoc,
      List.take_left' (leBytes_length 8 _), foldr_leBytes,
      Nat.mod_eq_of_lt a.lamports.toNat_lt]
    exact wf.live

end PanZk.Solana.Table
