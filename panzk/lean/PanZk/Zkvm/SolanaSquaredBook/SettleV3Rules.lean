-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Program
import PanZk.Zkvm.SolanaSquaredBook.ClosedSound
import PanZk.Zkvm.MlDsaBook.Rules

/-!
# The custody book's contracts

* `recordsAt`, `crossingsAt`: the records and the exits that the cells of a run hold.
* `recordC`, `outC`, `leafC`, `nodeC`: what the four lanes compute of them. The permutation of the vault's hashes is `keccakF24`, the 24
  rounds on 25 words.
* `Settles`: what region `0` says: a closed step for the instance of the vault, and the vault's statement of it.
* `custodyContracts`: the closed book's contracts, with these.

That the regions meet them: `SettleV3Lifts` (every region of the closed book, here as there, no call of theirs passing as many carried words
as a new region takes), `SettleV3Lanes`, `SettleV3Tree`, `SettleV3Entry`.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Permutation} {sponge : SpongeRel}

/-- `Keccak-f[1600]` on 25 words. -/
def keccakF24 : Permutation := fun a => (List.range 25).map (Dsig.Compiler.SlabKeccak.keccakF fun j => a.getD j 0#64)

/-! ## What the cells hold -/

/-- The four words of the cells `p` and `p + 1`. -/
def pairAt (mem : Heap) (p : Word) : Dg := ⟨(mem p).1, (mem p).2, (mem (p + 1#64)).1, (mem (p + 1#64)).2⟩

/-- The record in the ten cells from `p`. -/
def recordAt (mem : Heap) (p : Word) : Record where
  seq := (mem p).1
  posted := (mem p).2
  mint := pairAt mem (p + 1#64)
  amount := (mem (p + 3#64)).1
  refund := pairAt mem (p + 4#64)
  recipient := pairAt mem (p + 6#64)
  kindDec := (mem (p + 3#64)).2
  payload := pairAt mem (p + 8#64)

/-- The `n` records from `p`. -/
def recordsAt (mem : Heap) : Nat → Word → List Record
  | 0, _ => []
  | n + 1, p => recordAt mem p :: recordsAt mem n (p + 10#64)

/-- The exit in the five cells from `p`. -/
def crossingAt (mem : Heap) (p : Word) : Crossing := ⟨pairAt mem p, (mem (p + 4#64)).1, (mem (p + 4#64)).2, pairAt mem (p + 2#64)⟩

/-- The `n` exits from `p`. -/
def crossingsAt (mem : Heap) : Nat → Word → List Crossing
  | 0, _ => []
  | n + 1, p => crossingAt mem p :: crossingsAt mem n (p + 5#64)

theorem recordsAt_length (mem : Heap) : ∀ (n : Nat) (p : Word), (recordsAt mem n p).length = n
  | 0, _ => rfl
  | n + 1, p => by simp only [recordsAt, List.length_cons, recordsAt_length mem n]

theorem crossingsAt_length (mem : Heap) : ∀ (n : Nat) (p : Word), (crossingsAt mem n p).length = n
  | 0, _ => rfl
  | n + 1, p => by simp only [crossingsAt, List.length_cons, crossingsAt_length mem n]

/-- The leaves of the `n` exits from `base`, for the vault `vault`. -/
def leavesAt (mem : Heap) (vault : Dg) (n : Nat) (base : Word) : List Dg :=
  leavesFrom keccakF24 vault 0 ((crossingsAt mem n base).map exitLeaf)

/-! ## Contracts -/

/-- `35`. Carried: the chain of entries so far (`0..3`), where it ends (`4..7`), the vault's chain (`8..11`), the first record's number
(`12`), the slot (`13`), the calls (`14`). The records from `p` enter as crossings whose blocks take the first chain to its end, and the
five words returned are the vault's chain after them and the calls. -/
def recordC (H : Comp) (Q : Asked) : RegionContract := fun mem p n cs ret => cs.length = 16 ∧ (n ≠ 0#64 →
  ∃ ds : List Crossing, Taken H (cs.getD 13 0#64) (cs.getD 12 0#64) (recordsAt mem n.toNat p) ds ∧
    (∀ r ∈ recordsAt mem n.toNat p, r.Carried Q) ∧
    ChainIn H Q (dgAt cs 0) (inBlocks ds) ∧ chainFrom H (dgAt cs 0) (inBlocks ds) = dgAt cs 4 ∧
    (List.range 5).map (spineWord mem ret) = (linked keccakF24 (dgAt cs 8) (recordsAt mem n.toNat p)).words ++ [cs.getD 14 0#64])

/-- `36`. Carried: the chain of exits so far (`0..3`), where it ends (`4..7`), the lamports so far (`8`), which are an amount. The blocks of
the exits from `p` take the chain to its end, and what is returned is the lamports with those of their leaves without a mint, an amount. -/
def outC (H : Comp) (Q : Asked) : RegionContract := fun mem p n cs ret => cs.length = 10 ∧ (n ≠ 0#64 → (cs.getD 8 0#64).toNat < lim →
  ChainIn H Q (dgAt cs 0) (outBlocks (crossingsAt mem n.toNat p)) ∧ chainFrom H (dgAt cs 0) (outBlocks (crossingsAt mem n.toNat p)) = dgAt cs 4 ∧
    ret.toNat = (cs.getD 8 0#64).toNat + solTotal ((crossingsAt mem n.toNat p).map exitLeaf) ∧ ret.toNat < lim)

/-- `38`. Carried: where the exits are (`0`), how many (`1`), the vault's key (`2..5`). Returned is where leaf number `i` is, zero past the
last. -/
def leafC : RegionContract := fun mem i _ cs ret => cs.length = 6 ∧ ((cs.getD 1 0#64).toNat ≤ 2048 → i.toNat < 2048 →
  recAt mem ret = ((leavesAt mem (dgAt cs 2) (cs.getD 1 0#64).toNat (cs.getD 0 0#64)).drop i.toNat).headD Dg.zero)

/-- `37`. Carried as `38`. Returned is where the root of the tree of depth `d` over the leaves from number `i` on is, `span` being `2 ^ d`. -/
def nodeC : RegionContract := fun mem i span cs ret => cs.length = 6 ∧ ((cs.getD 1 0#64).toNat ≤ 2048 →
  ∀ d : Nat, 1 ≤ d → d ≤ 11 → span = w64 (2 ^ d) → i.toNat + 2 ^ d ≤ 2048 →
    recAt mem ret = treeRoot3 keccakF24 d ((leavesAt mem (dgAt cs 2) (cs.getD 1 0#64).toNat (cs.getD 0 0#64)).drop i.toNat))

/-- **What a run of the custody book says**, of the root `pre` and the vault's key `vault`: a step of the book for the instance of that
vault, with its claims checked; the ledger's count of entries before it; records numbered from that count, none posted after the
statement's slot, that enter as crossings with the digest of what the step took in; exits with the digest of what the step pays, whose
tree, number and lamports the statement has; the vault's chain over the records, or zero for none; the count after; a committee that
approved, or no successor and as many actions as there are records. Returned are the root after and the statement's twenty words. -/
def Settles (H : Comp) (Q : Asked) (P : Permutation) (mem : Heap) (pre vault : Dg) (ret : Word) : Prop :=
  ∃ (inst : Dg) (here : Word × Word × Word) (x : Left) (i0 : Word) (rs : List Record) (ds es : List Crossing) (prev : Dg) (s : Settled),
    InstOf P vault inst here ∧
    BookStep H Q pre inst s.post x ∧ zeroAc.In H Q x ∧ (∃ named, RunsHere P inst named ∧ Rest H Q P inst named Dg.zero (chain H x.claims)) ∧
    (∃ (acc done reg : Dg) (held fees slot bond : Word),
      ChainIn H Q Dg.zero [acc, done, ⟨fees, i0, 0#64, 0#64⟩] ∧
      ChainIn H Q Dg.zero [chain H [acc, done, ⟨fees, i0, 0#64, 0#64⟩], reg, ⟨held, slot, bond, 0#64⟩] ∧
      chain H [chain H [acc, done, ⟨fees, i0, 0#64, 0#64⟩], reg, ⟨held, slot, bond, 0#64⟩] = pre) ∧
    Taken H s.ref i0 rs ds ∧ (∀ r ∈ rs, r.Carried Q) ∧
    ChainIn H Q Dg.zero (inBlocks ds) ∧ chain H (inBlocks ds) = chain H (inBlocks x.deposits) ∧
    ChainIn H Q Dg.zero (outBlocks es) ∧ chain H (outBlocks es) = chain H (outBlocks x.exits) ∧ es.length ≤ 2048 ∧
    s.vault = vault ∧ s.pre = pre ∧
    s.exits = exitRoot keccakF24 vault (es.map exitLeaf) ∧ s.count = w64 es.length ∧ s.total.toNat = solTotal (es.map exitLeaf) ∧
    s.inbox = (if rs = [] then Dg.zero else linked keccakF24 prev rs) ∧ s.consumedTo = i0 + w64 rs.length ∧ rs.length < 2 ^ 64 ∧
    (s.committee ≠ Dg.zero → Approved H Q inst s) ∧
    (s.committee = Dg.zero → s.rotation = Dg.zero ∧ w64 x.acts = w64 rs.length) ∧
    recAt mem (mem ret).1 = s.post ∧ (List.range 20).map (spineWord mem (mem ret).2) = s.outs

/-- The closed book's contracts, with the entry's and those of the four lanes. The closed book's own entry is at `rClose3`. -/
def custodyContracts (H : Comp) (Q : Asked) (P : Permutation) : BookContracts custodyBook := fun k =>
  if k = 0 then fun mem _ _ cs ret => cs.length = 8 ∧ Settles H Q P mem (dgAt cs 0) (dgAt cs 4) ret
  else if k = rClose3 then fun mem _ _ cs ret => cs.length = 8 ∧ Closes H Q P mem (dgAt cs 0) (dgAt cs 4) ret
  else if k = rRecord then recordC H Q
  else if k = rOut then outC H Q
  else if k = rNode then nodeC
  else if k = rLeaf then leafC
  else closedContracts H Q P k

/-- A region of the closed book but its entry answers a call here as it does there. -/
theorem custody_low {k : Nat} (pos : 0 < k) (low : k < rClose3) : custodyContracts H Q P k = closedContracts H Q P k := by
  have a : k ≠ 0 := by omega
  have b : k ≠ rClose3 := by omega
  have c : k ≠ rRecord := by unfold rRecord; unfold rClose3 at low; omega
  have d : k ≠ rOut := by unfold rOut; unfold rClose3 at low; omega
  have e : k ≠ rNode := by unfold rNode; unfold rClose3 at low; omega
  have f : k ≠ rLeaf := by unfold rLeaf; unfold rClose3 at low; omega
  simp only [custodyContracts, a, b, c, d, e, f, if_false]

/-- Not eight carried words, sixteen, ten or six: what the regions that are new here take. No region of the closed book calls with as many
(`SettleV3Lifts.sv3_closed_calls`). -/
def closedCall : SOp → Bool := callsOf fun n => n != 8 && n != 16 && n != 10 && n != 6

end PanZk.Zkvm.SolanaSquared.Book
