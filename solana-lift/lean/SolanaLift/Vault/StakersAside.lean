-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.ProgramLife
import SolanaLift.Vault.Stages
import SolanaLift.Vault.Stakers

/-!
# What stakers do leaves the port alone

A stake, a certificate and a conviction write the vault's consensus, the stakers' accounts and the pages of their table. None of that is in the port (`Held`), nor in any of the vault's records, and the vault's
lamports stay: `aside_kept` says so of any handler whose last states show it; `StakersKept` has the six.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

set_option autoImplicit false

/-- An account of a staker or a page of their table, still under its name or closed. -/
def staked (r : Nat) (o : Trail) : Bool := (named r Stakers.stakerTag o || named r Stakers.pageTag o) && (headKept r o || gone_ r o)
/-- What is asked of the last states: the port and the records are as they were, and of the accounts that are written each is a staker's, a page, or another program's. -/
def aside (Ks : List Nat) (v : Nat) (who : Nat → Nat) (o : Trail) : Bool := tidy (who v + 1) Ks who staked o && sits (who v + 1) o && untouches o.at_ (who v + 1)

section
variable {S : Runtime} {Tx : Acc → Prop} {K : List UInt8 → Nat → UInt64} {Q : Asked} {H : Comp} {N : Native Unit} {vault : Dg}

/-- **A handler that writes nothing of the port, nor of the vault's records, keeps the books.** -/
theorem aside_kept {Ks : List Nat} {s : Stm} {v : Nat} (kv : v ∈ Ks) (few : ∀ i ∈ Ks, i < 32)
    (count : ∀ {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}, Began g0 g c A L D l → s.eval S statements (n + 1) 1 g = .ok g' → ∀ i ∈ Ks, i < c) (e : EndsAs S Ks s (aside Ks v)) :
    Kept H N vault S Tx K Q v s :=
  Sure.kept <| quiet_ends (spec := fun _ => staked) kv count
    (fun B lt r => by
      obtain ⟨who, o, ε, q, says, rest⟩ := e B lt r
      simp only [aside, Bool.and_eq_true] at says
      exact ⟨who, o, ε, q, by rw [Bool.and_eq_true]; exact says.1, rest⟩)
    (fun B r _ _ _ _ hV => by
      obtain ⟨who, o, ε, q, says, eb, -, e0, H', -, -⟩ := e B (count B r) r
      simp only [aside, Bool.and_eq_true] at says
      obtain ⟨f1, f2, f3⟩ := q.first v kv
      rw [f3] at hV ⊢
      have h := untouched H' eb e0 (i := who v) (few _ f1) (mem_regionsOf.2 (.inl rfl)) (mem_regionsOf.2 (.inr (.inr (.inr ⟨who v, f1, f2, rfl⟩)))) says.2 hV
      exact ⟨_, [], .inl rfl, .inl rfl, h.1, h.2⟩)
    fun {g0 g g' c D l n A L who o ε} B r W q H' e0 eb j hj wj h => by
      have lt := count B r
      simp only [staked, Bool.and_eq_true, Bool.or_eq_true] at h
      have p := placeIn (who := who) B e0 eb (lt j hj) hj wj
      have go : ∀ {u : UInt64}, u ∈ otherNames → u ≠ vaultTag_ → u ≠ Settle.checkTag → named (j + 1) u o = true →
          (∃ u ∈ otherNames, (Acc.mk g (A j)).own (progOf g D l) ∧ (Acc.mk g (A j)).w 0 = some u) ∧ Did S Tx (progOf g D l) (keyOf_ g A v) (keyOf_ g A j) ⟨g, A j⟩ ⟨g', A j⟩ := fun {u} hu n1 n2 n => by
        obtain ⟨own, tag⟩ := named_ok W B H' e0 eb (lt j hj) n
        refine ⟨⟨u, hu, own, tag⟩, .kept u own tag (.other (by simp only [List.cons_append, List.mem_cons, List.mem_append]; exact .inr (.inl hu)) n1) (fun e => absurd e n2) ?_⟩
        rcases h.2 with k | k
        · obtain ⟨own', tag'⟩ := headKept_ok W B H' p k own tag
          exact .inr ⟨own', tag', fun e => absurd e n1, unkind (by simp only [List.cons_append, List.mem_cons, List.mem_append]; exact .inr (.inl hu))⟩
        · exact .inl ⟨n1, gone_ok W B H' e0 eb p.lt p.there k⟩
      have a := strange_apart Stakers.stakerTag (by simp [strangeNames])
      have b := strange_apart Stakers.pageTag (by simp [strangeNames])
      rcases h.1 with n | n
      · exact go (by simp [otherNames]) a.1 a.2 n
      · exact go (by simp [otherNames]) b.1 b.2 n
end

/-! ## Branches that are run once

What a branch or a loop writes of the heap can be read off it, through the functions that it calls. What it writes of accounts is said beside it. -/

/-- Bytes of the heap at a fixed place. -/
def heapSpan (p : UInt64) (n : Nat) : List Span := if heap ≤ p.toNat ∧ p.toNat + n ≤ heap + 32768 then [⟨0, p.toNat - heap, some n⟩] else []

/-- Where a statement writes at fixed places of the heap, when `call` says that of the functions. What it writes elsewhere is not in this. -/
def Stm.heapOutsBy (call : Nat → List Span) : Stm → List Span
  | .st w (.lit p) o _ => heapSpan (p + .ofNat o) (size w)
  | .sys name args => ((outArgs name).getD []).flatMap fun (i, k) => match args[i]? with
    | some (.lit p) => heapSpan p k
    | _ => []
  | .seq a b => a.heapOutsBy call ++ b.heapOutsBy call
  | .unless _ s | .loop s _ => s.heapOutsBy call
  | .call f => call f
  | _ => []
/-- Through at most `n` calls one in another. -/
def Stm.heapOuts : Nat → Stm → List Span
  | 0 => Stm.heapOutsBy fun _ => []
  | n + 1 => Stm.heapOutsBy fun f => if f = fPermute then heapSpan (.ofNat lanes) 448 else ((statements[f]?).map (Stm.heapOuts n)).getD []

/-- Whether that is all it writes, when `call` says that of the functions. -/
def Stm.heapOnlyBy (call : Nat → Bool) : Stm → Bool
  | .skip | .refuse _ => true
  | .st _ (.lit _) _ _ => true
  | .sys name args => match outArgs name with
    | some l => l.all fun (i, _) => match args[i]? with
      | some (.lit _) => true
      | _ => false
    | none => false
  | .seq a b => a.heapOnlyBy call && b.heapOnlyBy call
  | .unless _ s | .loop s _ => s.heapOnlyBy call
  | .call f => call f
  | _ => false
def Stm.heapOnly : Nat → Stm → Bool
  | 0 => Stm.heapOnlyBy fun _ => false
  | n + 1 => Stm.heapOnlyBy fun f => f = fPermute || ((statements[f]?).map (Stm.heapOnly n)).getD false

/-- The branches and loops in a statement, those in others too. -/
def Stm.turns : Stm → List Stm
  | .seq a b => a.turns ++ b.turns
  | .unless t s => if (Stm.unless t s).asks.isSome then [] else .unless t s :: s.turns
  | .loop s t => .loop s t :: s.turns
  | _ => []

/-- Each is run once, and forgotten with what it writes: words of the heap, and those bytes of accounts. -/
def onceJ (accounts : List Span) (ss : List Stm) : List Join := (ss.flatMap (·.turns)).eraseDups.map fun s => { stm := s, outs := (s.heapOuts 3).eraseDups ++ accounts }
/-- Those of them that write the heap alone. -/
def heapJ (ss : List Stm) : List Join := ((ss.flatMap (·.turns)).eraseDups.filter (·.heapOnly 3)).map fun s => { stm := s, outs := (s.heapOuts 3).eraseDups }

namespace Stakers

/-- What is behind the name of a staker's account, and of a page. -/
def staker_ (r : Nat) : Span := ⟨r, sf 8, some (stakerLen - 8)⟩
def page_ (r : Nat) : Span := ⟨r, sf 8, some (pageLen - 8)⟩
/-- What the vault has of the last tables. -/
def tables_ (r : Nat) : List Span := [⟨r, sf vEpochs, some 168⟩, ⟨r, sf vConvicted, some 32⟩]

/-- A division leaves a word that a place may be counted by, so it has a name. How many epochs began is one plus that, or none: whether the ledger has begun is not forgotten. -/
def epochsJ : List Join := quotF.loops.map (fun s => { stm := s, outs := (s.heapOuts 3).eraseDups, names := [(0, kQuot - heap)] }) ++ (heapJ [quotF]).filter fun j => !quotF.loops.contains j.stm

/-- What a stake is moved by, of the stake in the regions `ks`, the vault in `v` and the pages in `ps`. Whether an account is there is asked in two ways, and so is not forgotten. -/
def movesJ (v : Nat) (ks ps : List Nat) : List Join :=
  epochsJ ++ heapJ [owedF, clearF, spendF, releasedAfter, weighF, standF] ++ onceJ (ks.map staker_) [standing] ++ onceJ (ps.map page_) [layerF] ++ onceJ (tables_ v) [enterF]

def certifyJ : List Join := epochsJ ++ heapJ [certify]

section
variable {S : Runtime} {Tx : Acc → Prop} {K : List UInt8 → Nat → UInt64} {Q : Asked} {H : Comp} {N : Native Unit} {vault : Dg}

def unbondJ (who : Nat → Nat) : List Join := movesJ (who 1 + 1) [who 2 + 1] ((List.range 4).map fun i => who (4 + i) + 1) ++ heapJ [unbond]

/-- The regions of the four pages, from account `i` on. -/
def leaves_ (who : Nat → Nat) (i : Nat) : List Nat := (List.range 4).map fun l => who (i + l) + 1

/-! Of the branches of a handler itself, those that write some words of an account are named by what they test. -/

def tests (p : Test → Bool) (s : Stm) : List Stm := s.turns.eraseDups.filter fun
  | .unless t _ => p t
  | _ => false
def joins (accounts : List Span) (l : List Stm) : List Join := l.map fun s => { stm := s, outs := (s.heapOuts 3).eraseDups ++ accounts }

def releaseJ (who : Nat → Nat) : List Join := movesJ (who 1 + 1) [who 2 + 1] [who 6 + 1] ++ heapJ [release]

/-- What was signed is noted at one of two places. -/
def heardJ : List Join := let l := Stm.loop heard (Kit.lt (at_ SealedQueue.wI) (at_ SealedQueue.wCount)); [{ stm := l, outs := heapAt kSaid 32 :: (l.heapOuts 3).eraseDups, names := [(0, SealedQueue.wI - heap)] }]
def slashJ (who : Nat → Nat) : List Join :=
  movesJ (who 0 + 1) [who 1 + 1] (leaves_ who 8) ++ heardJ ++ joins (tables_ (who 0 + 1)) (tests (fun t => t.op = .lt && t.a = at_ kN) slash) ++
  joins [staker_ (who 1 + 1)] (tests (fun t => t = Kit.eq (at_ kNext) 0) slash) ++ heapJ [slash]

def shareJ (who : Nat → Nat) : List Join :=
  movesJ (who 0 + 1) [who 1 + 1] (leaves_ who 8) ++ joins [staker_ (who 1 + 1)] (tests (fun t => t = Kit.le (at_ kUntil) (w8 rec_ (sf sRelease))) share) ++ heapJ [share]

/-- Whether the staker is new is not forgotten, nor what is found of the account of one that is not. -/
def bondJ (who : Nat → Nat) : List Join :=
  movesJ (who 1 + 1) [who 2 + 1] (leaves_ who 10) ++ joins [⟨who 1 + 1, sf vPlaces, some 8⟩] (tests (fun t => t.a = at_ kN) (takePlace (acct 10))) ++
  (heapJ [bond]).filter fun j => match j.stm with
    | .unless t _ => t.a != at_ kNew && t.a != other32 rec_ pid aOwner 0
    | _ => true

/-! ## In stages

What is kept from one stage to the next (`cutTo`): where the accounts are, which of them are the program's and under what name, how long each is, and whether a staker is new. All else that a stage found or wrote is
forgotten, but for which bytes it may have written: a staker's account and a page behind their names, what the vault has of the table and of who left it, and token accounts. -/

/-- The heap, but for the instruction's tag. -/
def heapSpans : List Span := [⟨0, 0, some (tagAt - heap)⟩, ⟨0, tagAt - heap + 8, some (32768 - (tagAt - heap + 8))⟩]
/-- The vault: how many places, the last given up, and all that `enterF` writes. -/
def bookSpans (r : Nat) : List Span := [⟨r, sf vStaked, some 16⟩, ⟨r, sf vTable, some 32⟩] ++ tables_ r
def tokenSpans (r : Nat) : List Span := [⟨r, aLamports, some 8⟩, ⟨r, aData, none⟩]
/-- One that this run may have made: all from its lamports on, and its owner. -/
def madeSpans (r : Nat) : List Span := [⟨r, aOwner, some 32⟩, ⟨r, aLamports, some 8⟩, ⟨r, aLen, some 8⟩, ⟨r, aData, none⟩, ⟨r, aOwner, none⟩]

/-- Of the header of an account, or of its name. -/
def ofHead (f : Fact) : Bool := match f.a with
  | .old _ r o => decide (1 ≤ r ∧ r ≤ 32 ∧ o ≤ aData)
  | _ => false
/-- How long an account is that this run made. -/
def ofMade : List Fact → Bool
  | [⟨.eq, .new _, .lit n, true⟩] => n == .ofNat stakerLen || n == .ofNat pageLen
  | _ => false
/-- The words that say where all is, and whether a staker is new. -/
def wheres (Ks : List Nat) : List (Nat × Nat) :=
  [(0, dataAt - heap), (0, idAt - heap), (0, kVault - heap), (0, kRecord - heap), (0, kNew - heap), (0, kMake - heap), (0, kPayer - heap), (0, kGuilty - heap), (0, kBonds - heap), (0, kMint - heap), (0, kBounty - heap)] ++
  Ks.map fun i => (0, table + 8 * i - heap)
/-- What is known of the header and the name of one that may have been made. -/
def headOf (r : Nat) : List (Nat × Nat) := [(r, aLamports), (r, aLen), (r, aData)] ++ (List.range 4).map fun j => (r, aOwner + 8 * j)
/-- Words that places are counted by. -/
def counters : List Nat := [kNext, kPlace, kEpoch, kTable, kLeft, kAmount, kN].map (· - heap)
def cutTo (Ks : List Nat) (spans : List Span) (made free : List Nat) : Cut := ⟨heapSpans ++ spans, wheres Ks ++ made.flatMap headOf, fun l => l.all ofHead || ofMade l, 0, counters, fun x => x.r == 0 || free.contains x.r, [], []⟩

/-- A text in pieces of these lengths, each with that cut after it; the runtime gives fewer than a hundred words in each. -/
def pieces_ (c : Cut) : List Nat → Nat → List Stm → List (List Stm × Cut)
  | [], g, l => [(l, { c with given := g + 100 })]
  | k :: ks, g, l => (l.take k, { c with given := g + 100 }) :: pieces_ c ks (g + 100) (l.drop k)

/-- Where the vault, the record and the four pages are, which are accounts `v`, `r` and those from `i` on; and what `enterF` may write: the heap, the vault's table, and what the pages have behind their name. -/
def table_ (v r i : Nat) (who : Nat → Nat) : List (Nat × V) × List Span :=
  ([(dataAt - heap, .ptr rData 0), (idAt - heap, .ptr rProg 0), (kVault - heap, .ptr (who v + 1) 0), (kRecord - heap, .ptr (who r + 1) 0)] ++ (List.range 4).map fun l => (table + 8 * (i + l) - heap, .ptr (who (i + l) + 1) 0),
    heapSpans ++ [⟨who v + 1, sf vStaked, some 8⟩, ⟨who v + 1, sf vTable, some 32⟩] ++ tables_ (who v + 1) ++ (leaves_ who i).map page_)
def unbondCut (who : Nat → Nat) : Cut := cutTo unbondKs (bookSpans (who 1 + 1) ++ staker_ (who 2 + 1) :: staker_ (who 3 + 1) :: (leaves_ who 4).map page_) [] [who 1 + 1]
def shareCut (who : Nat → Nat) : Cut :=
  cutTo shareKs (bookSpans (who 0 + 1) ++ staker_ (who 1 + 1) :: staker_ (who 3 + 1) :: (leaves_ who 8).map page_ ++ [4, 5, 6].flatMap fun i => tokenSpans (who i + 1)) [] ([0, 4, 5, 6].map (who · + 1))
def slashCut (who : Nat → Nat) : Cut :=
  cutTo slashKs (bookSpans (who 0 + 1) ++ staker_ (who 1 + 1) :: staker_ (who 2 + 1) :: (leaves_ who 8).map page_ ++ [3, 4, 5].flatMap fun i => tokenSpans (who i + 1)) [] ([0, 3, 4, 5].map (who · + 1))
def bondCut (who : Nat → Nat) : Cut :=
  cutTo bondKs (bookSpans (who 1 + 1) ++ (leaves_ who 10).map page_ ++ staker_ (who 2 + 1) :: madeSpans (who 2 + 1) ++ staker_ (who 3 + 1) :: staker_ (who 4 + 1) :: ⟨who 0 + 1, aLamports, some 8⟩ :: (leaves_ who 10).flatMap madeSpans ++ [5, 7].flatMap fun i => tokenSpans (who i + 1))
    ((who 2 + 1) :: leaves_ who 10) ([1, 5, 7].map (who · + 1))

/-- The stage that is `enterF`, run by itself. -/
def enters : List (List Stm × Cut) → Nat → List (Nat × V) × List Span → List (List Stm × Cut)
  | [], _, _ => []
  | (p, c) :: l, 0, ws => (p, { c with alone := ws.1, writes := ws.2 }) :: l
  | x :: l, k + 1, ws => x :: enters l k ws

def unbondWay : Staged := ⟨unbond.list, fun who => enters (pieces_ (unbondCut who) [7, 1, 5, 6, 7] 0 unbond.list) 5 (table_ 1 2 4 who)⟩
/-- A bond by a staker that is there, and by a new one: the branch in which its record is made. -/
def bondFlat : List Stm := bond.list.flatMap Stm.flat
def bondPast : Staged := ⟨pastBranch 80 bondFlat, fun who => enters (pieces_ (bondCut who) [11, 11, 11, 11, 10, 25, 1, 1, 17, 5, 5, 1, 11, 7, 1, 5, 4, 4, 4, 1] 0 (pastBranch 80 bondFlat)) 20 (table_ 1 2 10 who)⟩
def bondThrough : Staged := ⟨throughBranch 80 bondFlat, fun who => enters (pieces_ (bondCut who) [11, 11, 11, 11, 10, 25, 1, 15, 17, 5, 5, 1, 11, 7, 1, 5, 4, 4, 4, 1] 0 (throughBranch 80 bondFlat)) 20 (table_ 1 2 10 who)⟩
/-- What of a `share` takes from the stake in the table is a branch, the last thing that it does; and the conviction in a `slash`. -/
def sharePast : Staged := ⟨pastBranch 24 share.list, fun who => pieces_ (shareCut who) [7, 2, 2, 8, 1, 1, 3] 0 (pastBranch 24 share.list)⟩
def shareThrough : Staged := ⟨throughBranch 24 share.list, fun who => enters (pieces_ (shareCut who) [7, 2, 2, 8, 1, 1, 3, 3] 0 (throughBranch 24 share.list)) 8 (table_ 0 1 8 who)⟩
def slashPast : Staged := ⟨pastBranch 19 slash.list, fun who => pieces_ (slashCut who) [6, 3, 5, 2, 1, 1, 1] 0 (pastBranch 19 slash.list)⟩
def slashThrough : Staged := ⟨throughBranch 19 slash.list, fun who => enters (pieces_ (slashCut who) [6, 3, 5, 2, 1, 1, 1, 3, 2, 1, 1, 5, 1, 1] 0 (throughBranch 19 slash.list)) 13 (table_ 0 1 8 who)⟩

/-! ## In every shape

The ways in which the accounts of an instruction may be one another, and that the run in stages ends as it is asked in one of them. -/

def unbondShapes : List (List Nat) := shapesBut (unbondApart.map fun p => (unbondKs.idxOf p.1, unbondKs.idxOf p.2)) unbondKs.length
def unbondOk (l : List Nat) : Bool := stagesOk unbondKs unbondJ 12000 unbondWay (aside unbondKs 1) l
def shareShapes : List (List Nat) := shapesBut (shareApart.map fun p => (shareKs.idxOf p.1, shareKs.idxOf p.2)) shareKs.length
def shareOk (y : Staged) (l : List Nat) : Bool := stagesOk shareKs shareJ 12000 y (aside shareKs 0) l
def slashShapes : List (List Nat) := shapesBut (slashApart.map fun p => (slashKs.idxOf p.1, slashKs.idxOf p.2)) slashKs.length
def slashOk (y : Staged) (l : List Nat) : Bool := stagesOk slashKs slashJ 12000 y (aside slashKs 0) l
def bondShapes : List (List Nat) := shapesBut (bondApart.map fun p => (bondKs.idxOf p.1, bondKs.idxOf p.2)) bondKs.length
def bondOk (y : Staged) (l : List Nat) : Bool := stagesOk bondKs bondJ 12000 y (aside bondKs 1) l

end
end Stakers
#assert_std_axioms aside_kept
end SolanaLift.Vault
