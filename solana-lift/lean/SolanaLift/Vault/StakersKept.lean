-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.ProgramLife
import SolanaLift.Vault.Stakers

/-!
# What stakers do leaves the port alone

A stake, a certificate and a conviction write the vault's consensus, the stakers' accounts and the pages of their table. None of that is in the port (`Held`), nor in any of the vault's records, and the vault's
lamports stay: `aside_kept` says so of any handler whose last states show it, and `certify_kept` and those after it are its cases.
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
    (count : ∀ {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}, Began g0 g c A L D l → s.eval S statements (n + 1) 1 g = .ok g' → ∀ i ∈ Ks, i < c) (e : Ends S Ks s (aside Ks v)) :
    Kept H N vault S Tx K Q v s :=
  quiet_ends (spec := fun _ => staked) kv count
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
          exact .inr ⟨own', tag', fun e => absurd e n1⟩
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

theorem certify_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S Tx K Q 0 certify :=
  aside_kept (Ks := [0]) (by decide) (by decide) (fun B r i hi => by cases List.mem_singleton.1 hi; exact at_least (N := 1) B (by decide) rfl r)
    (ends_of T Y (by decide) (J := fun _ => certifyJ) (n := 4000) (by decide +kernel))

def unbondJ (who : Nat → Nat) : List Join := movesJ (who 1 + 1) [who 2 + 1] ((List.range 4).map fun i => who (4 + i) + 1) ++ heapJ [unbond]


theorem unbond_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S Tx K Q 1 unbond :=
  aside_kept (Ks := unbondKs) (by decide) (by decide) (fun B r i hi => Nat.lt_of_lt_of_le ((by decide : ∀ i ∈ unbondKs, i < 8) i hi) (at_least (N := 8) B (by decide) rfl r))
    (ends_but T Y (ps := unbondApart) (by decide) (by decide +kernel) ⟨_, _, _, rfl⟩ (J := unbondJ) (n := 8000) (by decide +kernel))


/-- The regions of the four pages, from account `i` on. -/
def leaves_ (who : Nat → Nat) (i : Nat) : List Nat := (List.range 4).map fun l => who (i + l) + 1

/-! Of the branches of a handler itself, those that write some words of an account are named by what they test. -/

def tests (p : Test → Bool) (s : Stm) : List Stm := s.turns.eraseDups.filter fun
  | .unless t _ => p t
  | _ => false
def joins (accounts : List Span) (l : List Stm) : List Join := l.map fun s => { stm := s, outs := (s.heapOuts 3).eraseDups ++ accounts }

def releaseJ (who : Nat → Nat) : List Join := movesJ (who 1 + 1) [who 2 + 1] [who 6 + 1] ++ heapJ [release]
theorem release_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S Tx K Q 1 release :=
  aside_kept (Ks := releaseKs) (by decide) (by decide) (fun B r i hi => Nat.lt_of_lt_of_le ((by decide : ∀ i ∈ releaseKs, i < 7) i hi) (at_least (N := 7) B (by decide) rfl r))
    (ends_but T Y (ps := releaseApart) (by decide) (by decide +kernel) ⟨_, _, _, rfl⟩ (J := releaseJ) (n := 8000) (by decide +kernel))

/-- What was signed is noted at one of two places. -/
def heardJ : List Join := let l := Stm.loop heard (Kit.lt (at_ SealedQueue.wI) (at_ SealedQueue.wCount)); [{ stm := l, outs := heapAt kSaid 32 :: (l.heapOuts 3).eraseDups, names := [(0, SealedQueue.wI - heap)] }]
def slashJ (who : Nat → Nat) : List Join :=
  movesJ (who 0 + 1) [who 1 + 1] (leaves_ who 8) ++ heardJ ++ joins (tables_ (who 0 + 1)) (tests (fun t => t.op = .lt && t.a = at_ kN) slash) ++
  joins [staker_ (who 1 + 1)] (tests (fun t => t = Kit.eq (at_ kNext) 0) slash) ++ heapJ [slash]
theorem slash_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S Tx K Q 0 slash :=
  aside_kept (Ks := slashKs) (by decide) (by decide) (fun B r => by rw [count_is (N := 12) (by decide +kernel) B r]; decide)
    (ends_but T Y (ps := slashApart) (by decide) (by decide +kernel) ⟨_, _, _, rfl⟩ (J := slashJ) (n := 12000) (by decide +kernel))

def shareJ (who : Nat → Nat) : List Join :=
  movesJ (who 0 + 1) [who 1 + 1] (leaves_ who 8) ++ joins [staker_ (who 1 + 1)] (tests (fun t => t = Kit.le (at_ kUntil) (w8 rec_ (sf sRelease))) share) ++ heapJ [share]
theorem share_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S Tx K Q 0 share :=
  aside_kept (Ks := shareKs) (by decide) (by decide) (fun B r => by rw [count_is (N := 12) (by decide +kernel) B r]; decide)
    (ends_but T Y (ps := shareApart) (by decide) (by decide +kernel) ⟨_, _, _, rfl⟩ (J := shareJ) (n := 12000) (by decide +kernel))

/-- Whether the staker is new is not forgotten, nor what is found of the account of one that is not. -/
def bondJ (who : Nat → Nat) : List Join :=
  movesJ (who 1 + 1) [who 2 + 1] (leaves_ who 10) ++ joins [⟨who 1 + 1, sf vPlaces, some 8⟩] (tests (fun t => t.a = at_ kN) (takePlace (acct 10))) ++
  (heapJ [bond]).filter fun j => match j.stm with
    | .unless t _ => t.a != at_ kNew && t.a != other32 rec_ pid aOwner 0
    | _ => true
theorem bond_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S Tx K Q 1 bond :=
  aside_kept (Ks := bondKs) (by decide) (by decide) (fun B r i hi => Nat.lt_of_lt_of_le ((by decide : ∀ i ∈ bondKs, i < 14) i hi) (at_least (N := 14) B (by decide) rfl r))
    (ends_but T Y (ps := bondApart) (by decide) (by decide +kernel) ⟨_, _, _, rfl⟩ (J := bondJ) (n := 12000) (by decide +kernel))

end
end Stakers
#assert_std_axioms aside_kept Stakers.certify_kept Stakers.unbond_kept Stakers.release_kept Stakers.slash_kept Stakers.share_kept Stakers.bond_kept
end SolanaLift.Vault
