-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Resolves
import SolanaLift.Vault.Posted
import Dsig.Tooth

/-!
# An account that lands is an exit that is claimed

`land_acts`: a landing that goes through is the model's `claim`, of an exit that has the account's address, or its shell's where a departure is given back. The path that it shows is hashed as `claim`'s is
(`claimRoot_ok`), its bit in the batch's record is written once (`bit_ok`), and the rest, whether the account is a token account or not and whether it grows, takes the exit's lamports from the vault and
nothing else of it. Of the record it writes what is left, or closes it.

Who sends it may name one account twice. It is run in every shape of the six that are written (`shapes`), and goes through in five of them (`landShape`).
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Life Crossing

set_option autoImplicit false

/-! ## The text, in parts -/

def landHead : List Stm := land.list.take 4 ++ [exitPlace]
def landTail : List Stm := exitTaken.list.drop 3 ++ land.list.drop 5
theorem land_text : land.list = land.list.take 4 ++ (takeExit :: land.list.drop 5) := by decide +kernel
theorem take_text : takeExit.list = [exitPlace] ++ (.call 9 :: sameRoot :: exitTaken.list) := by decide +kernel

/-- Which of the accounts may be the same: who carries the landing, who paid for the batch's record, and the account that comes home. -/
def landShape (who : Nat → Nat) : Bool := decide (who 0 = 0 ∧ who 1 = 1 ∧ who 2 = 2 ∧ (who 3 = 3 ∨ who 3 = 0) ∧ (who 4 = 4 ∨ who 4 = 3 ∨ who 4 = 0) ∧ who 5 = 5)
def landPs (who : Nat → Nat) : List (Nat × Nat) := [(xVault, 2), (xBatch, 3), (xSponsor, who 3 + 1), (xLander, 1), (xKey, who 4 + 1), (xShell, 6), (dataAt, rData), (idAt, rProg)]
/-- A token account's shell gets what is told of it, and the lamports. -/
def landedToken : Stm := landedF.list.getD 1 .skip
/-- What the instruction brings, and whether the account is of tokens, is not followed: each is one of the words that `names` has. -/
def landJ (who : Nat → Nat) : List Join :=
  let named (l : List Nat) := l.map fun p => (0, p - heap)
  [{ stm := ownerOf 8, outs := [heapAt slices 192, heapAt names 32, heapAt bumpAt 40, heapAt xOwner 8, heapAt xAt 16, heapAt xMover 8], names := named [xOwner, xAt, xLeft] },
   { stm := brought, outs := [heapAt xBytes 16, heapAt xNeed 8, heapAt xAt 16], names := named [xBytes, xLen] },
   { stm := marked (w8 shell (sf sMark)) (at_ xOwner) (at_ xBytes) (at_ xLen), outs := [heapAt lanes 520] },
   { stm := tokens xNeed, outs := [heapAt xNeed 8], names := named [xNeed] },
   { stm := landedToken, outs := [⟨who 5 + 1, aLamports, some 8⟩, ⟨who 5 + 1, aData + sLander, none⟩] },
   { stm := .unless (le (least (at_ xLen + lit sData)) (w8 shell aLamports)) (put xNeed (least (at_ xLen + lit sData) - w8 shell aLamports)), outs := [heapAt xNeed 8] }] ++
  rent.branches.map fun s => { stm := s, outs := [heapAt perByteAt 8] }

/-- Up to the path: only the heap is written, the batch's record is this program's at the address of the claim's number, the exit has a place in it, and it is for the account or its shell. -/
def landLooks (who : Nat → Nat) (o : Trail) : Bool :=
  o.at_.sym.cells.all Cell.inHeap && (landPs who).all (fun x => Sym.look .b8 0 (x.1 - heap) o.at_.sym.cells = some (.ptr x.2 0)) &&
  (Sym.look .b8 0 (xTo - heap) o.at_.sym.cells = some (.ptr (who 4 + 1) aKey) &&
      [⟨.ne, .old .b8 rData cKind, .lit (.ofNat kBack), true⟩] ∈ o.at_.sym.facts ||
    Sym.look .b8 0 (xTo - heap) o.at_.sym.cells = some (.ptr 6 aKey) &&
      [⟨.ne, .old .b8 rData cKind, .lit (.ofNat kBack), false⟩] ∈ o.at_.sym.facts) &&
  [⟨.lt, .old .b4 rData cIndex, .lit 256, true⟩] ∈ o.at_.sym.facts && tagFree o.at_ && (List.range 4).all (fun j => [⟨.eq, .old .b8 3 (aOwner + 8 * j), .old .b8 rProg (8 * j), true⟩] ∈ o.at_.sym.facts) &&
  o.at_.log.any fun c => findsAt c "SSQBATCH" 2 rData cSeq 8 && (List.range 4).all fun j => [⟨.eq, .old .b8 3 (aKey + 8 * j), .new (c.given + j), true⟩] ∈ o.at_.sym.facts

/-- One of several was found to be so, and of each that it is not. -/
def noneOf (s : Sym) : Bool := s.facts.any fun l => l.all fun f => f.op = .eq && f.is = true && [⟨.ne, f.a, f.b, true⟩] ∈ s.facts

theorem not_noneOf {ε : Env} {U : List Nat} {s : Sym} {g : GuestMem} (H : Holds ε U s g) : noneOf s = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨l, hl, h⟩ := List.any_eq_true.1 h
  obtain ⟨f, hf, a⟩ := H.facts l hl
  have := List.all_eq_true.mp h f hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨e1, e2⟩, m⟩ := this
  have b := H.fact m
  unfold Fact.holds at a b
  rw [e1, e2] at a
  simp only [evalJcc64, beq_iff_eq, bne_iff_ne] at a b
  exact b a

/-- A word is a constant, and no less than one that is larger: an account is as long as a batch's record, and has a shell's data. -/
def tooShort (s : Sym) : Bool := s.facts.any fun l => match l with
  | [⟨.eq, v, .lit x, true⟩] => s.facts.any fun m => match m with
    | [⟨.ge, u, .lit y, true⟩] => decide (u = v ∧ x < y)
    | _ => false
  | _ => false

theorem not_tooShort {ε : Env} {U : List Nat} {s : Sym} {g : GuestMem} (H : Holds ε U s g) : tooShort s = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨l, hl, h⟩ := List.any_eq_true.1 h
  split at h
  · rename_i v x
    obtain ⟨m, hm, h⟩ := List.any_eq_true.1 h
    split at h
    · rename_i u y
      have a := H.fact hl; have b := H.fact hm
      obtain ⟨rfl, lt⟩ := of_decide_eq_true h
      simp only [Fact.holds, evalJcc64, beq_iff_eq, V.val, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le] at a b
      rw [a] at b
      rw [UInt64.lt_iff_toNat_lt] at lt
      omega
    · cases h
  · cases h

/-- What a landing brings, whichever way: the account as it is now, or this shell's departure given back. -/
def landedWhat : Stm := .seq (land.list.getD 2 .skip) (land.list.getD 3 .skip)
/-- The text, with those two ways as one statement. -/
def landText : List Stm := land.list.take 2 ++ (landedWhat :: land.list.drop 4)
def landJ' (who : Nat → Nat) : List Join :=
  { stm := landedWhat, outs := [heapAt slices 192, heapAt names 32, heapAt bumpAt 40, heapAt lanes 520, heapAt xBytes 32, heapAt xAt 16, heapAt xMover 16, heapAt xTo 8], names := [xTo, xTold, xOwner, xBytes, xLen].map fun p => (0, p - heap) } ::
    landJ who

theorem land_ran {S : Runtime} {g g' : GuestMem} {n d : Nat} (h : Crossing.land.eval S statements (n + 1) d g = .ok g') : Runs S statements landText g g' := by
  obtain ⟨m1, e1, r⟩ := Res.bind_ok h
  obtain ⟨m2, e2, r⟩ := Res.bind_ok r
  obtain ⟨m3, e3, r⟩ := all_ok r
  obtain ⟨m4, e4, r⟩ := all_ok r
  refine ⟨n + 1, d, m1, e1, n + 1, d, m2, e2, n + 1, d, m4, ?_, (Runs.one r).list⟩
  show Res.bind _ _ = _
  rw [show Stm.evalWith S statements (Stm.eval S statements n) d (land.list.getD 2 .skip) m2 = .ok m3 from e3]
  exact e4

/-- With the exit's place by itself. -/
theorem land_looked {S : Runtime} {g g' : GuestMem} {n d : Nat} (h : Crossing.land.eval S statements (n + 1) d g = .ok g') : Runs S statements (landText.take 3 ++ [exitPlace] ++ (takeExit.list.drop 1 ++ land.list.drop 5)) g g' := by
  obtain ⟨m, r1, r⟩ := Runs.cut (a := landText.take 3) (b := takeExit :: land.list.drop 5) (land_ran h)
  obtain ⟨n1, d1, m2, e, r⟩ := r.cons
  rw [List.append_assoc]
  exact r1.join (Runs.join (a := [exitPlace] ++ takeExit.list.drop 1) (Runs.one e).list r)

/-- Which two of its accounts are never one: the program says so of those that lamports go to, and the vault, the record and the shell have other names or lengths. -/
def landApart : List (Nat × Nat) := [(0, 1), (3, 1), (4, 1), (0, 2), (3, 2), (4, 2), (0, 5), (3, 5), (4, 5)]
def apartSays (who : Nat → Nat) (o : Trail) : Bool := tooShort o.at_.sym || decide (who 1 = 1 ∧ who 2 = 2 ∧ who 5 = 5) &&
  landApart.all fun x => ([⟨.ne, .old .b8 0 (table + 8 * x.1 - heap), .ptr (x.2 + 1) 0, true⟩] : List Fact) ∈ o.at_.sym.facts
theorem apart_runs : ((shapes 3).all fun w => match sweep (regionsOf [1, 2, 5] (whoAt [1, 2, 5] w)) (landJ' (whoAt [1, 2, 5] w)) 4000 ⟨⟨begins [1, 2, 5] (whoAt [1, 2, 5] w), [], landText.take 3 ++ [exitPlace]⟩, []⟩ with
  | some outs => outs.all fun o => absurd_ o.at_.sym || apartSays (whoAt [1, 2, 5] w) o | none => false) = true := by decide +kernel

def Ks : List Nat := [0, 1, 2, 3, 4, 5]
/-- The shapes in which none of those are one. -/
def landShapes : List (List Nat) := (shapes 6).filter fun w => ((1, 2) :: (1, 5) :: (2, 5) :: landApart).all fun x => whoAt Ks w x.1 != whoAt Ks w x.2
theorem landShapes_are : landShapes = [[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 0, 5], [0, 1, 2, 3, 3, 5], [0, 1, 2, 0, 4, 5], [0, 1, 2, 0, 0, 5]] := by decide +kernel
/-- What is so in each of the five shapes, each by itself: all at once is more than the kernel has room for. -/
theorem in_five {f : (Nat → Nat) → Bool} (a : f (whoAt Ks [0, 1, 2, 3, 4, 5]) = true) (b : f (whoAt Ks [0, 1, 2, 3, 0, 5]) = true) (c : f (whoAt Ks [0, 1, 2, 3, 3, 5]) = true) (d : f (whoAt Ks [0, 1, 2, 0, 4, 5]) = true)
    (e : f (whoAt Ks [0, 1, 2, 0, 0, 5]) = true) : ∀ w ∈ landShapes, f (whoAt Ks w) = true := by
  rw [landShapes_are]; simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨a, b, c, d, e⟩
theorem shape_five : ∀ w ∈ landShapes, landShape (whoAt Ks w) = true := by decide +kernel

/-- **Of what a landing goes through with, the accounts are in one of the five.** -/
theorem land_shaped {S : Runtime} {g0 g g' : GuestMem} {c D l n d : Nat} {A L : Nat → Nat} (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (h : Crossing.land.eval S statements (n + 1) d g = .ok g') (c6 : 6 ≤ c) :
    ∃ w ∈ landShapes, SameOf Ks A (whoAt Ks w) := by
  have W := B.walked
  have few := W.few; have hi := W.high
  have lt3 : ∀ i ∈ [1, 2, 5], i < c := fun i hi => Nat.lt_of_lt_of_le ((by decide : ∀ i ∈ [1, 2, 5], i < 6) i hi) c6
  have bound : ∀ i, i < 6 → A i < 2 ^ 41 := fun i hi => by have := W.walk.top i (by omega); simp only [span] at this; omega
  obtain ⟨m, r1, -⟩ := Runs.cut (a := landText.take 3 ++ [exitPlace]) (b := takeExit.list.drop 1 ++ land.list.drop 5) (land_looked h)
  obtain ⟨v, hv, q3⟩ := shapedOf A (K := [1, 2, 5]) (by decide)
  have e := List.all_eq_true.mp apart_runs v hv
  generalize whoAt [1, 2, 5] v = who at q3 e
  split at e
  case h_2 => cases e
  rename_i outs hs
  obtain ⟨o, ho, ε, eb, -, e0, H, -, -⟩ := sweepOf_ran T Y B lt3 q3 hs r1
  have says := List.all_eq_true.mp e o ho
  unfold apartSays at says
  rw [not_absurd H, not_tooShort H, Bool.false_or, Bool.false_or] at says
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at says
  obtain ⟨⟨w1, w2, w5⟩, fs⟩ := says
  have b0 : ε.base 0 = heap := H.lay.heap
  have far : ∀ x ∈ landApart, A x.1 ≠ A x.2 := fun x hx ae => by
    have small : x.1 < 6 ∧ x.2 < 6 := (by decide : ∀ x ∈ landApart, x.1 < 6 ∧ x.2 < 6) x hx
    have f := H.fact (fs x hx)
    simp only [Fact.holds, evalJcc64, bne_iff_ne] at f
    refine f ?_
    show (ε.g0.load _ (.ofNat (ε.base 0 + (table + 8 * x.1 - heap)))).getD 0 = UInt64.ofNat (ε.base (x.2 + 1) + 0)
    have t0 : heap ≤ table := by decide
    rw [e0, b0, eb, base_acct (by omega), show heap + (table + 8 * x.1 - heap) = table + 8 * x.1 by omega, show g.load .b8 (.ofNat (table + 8 * x.1)) = some (.ofNat (A x.1)) from W.walk.table _ (by omega), ae]; rfl
  obtain ⟨w, hw, q⟩ := shapedOf A (K := Ks) (by decide)
  refine ⟨w, List.mem_filter.2 ⟨hw, List.all_eq_true.mpr fun x hx => bne_iff_ne.2 fun same => ?_⟩, q⟩
  have mem : x.1 ∈ Ks ∧ x.2 ∈ Ks := (by decide : ∀ x ∈ (1, 2) :: (1, 5) :: (2, 5) :: landApart, x.1 ∈ Ks ∧ x.2 ∈ Ks) x hx
  have ae : A x.1 = A x.2 := by rw [(q.first _ mem.1).2.2, (q.first _ mem.2).2.2, same]
  simp only [List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | hx
  · exact q3.apart 1 (by decide) 2 (by decide) w1 w2 (by decide) ae
  · exact q3.apart 1 (by decide) 5 (by decide) w1 w5 (by decide) ae
  · exact q3.apart 2 (by decide) 5 (by decide) w2 w5 (by decide) ae
  · exact far x (List.mem_cons.2 (by simpa only [landApart, List.mem_cons] using hx)) ae

def landRuns (who : Nat → Nat) : Bool := match sweep (regionsOf Ks who) (landJ who) 4000 ⟨⟨begins Ks who, [], landHead⟩, []⟩ with
  | some outs => outs.all fun o => absurd_ o.at_.sym || (noneOf o.at_.sym || landLooks who o) | none => false
theorem land_runs_1 : landRuns (whoAt Ks [0, 1, 2, 3, 4, 5]) = true := by decide +kernel
theorem land_runs_2 : landRuns (whoAt Ks [0, 1, 2, 3, 0, 5]) = true := by decide +kernel
theorem land_runs_3 : landRuns (whoAt Ks [0, 1, 2, 3, 3, 5]) = true := by decide +kernel
theorem land_runs_4 : landRuns (whoAt Ks [0, 1, 2, 0, 4, 5]) = true := by decide +kernel
theorem land_runs_5 : landRuns (whoAt Ks [0, 1, 2, 0, 0, 5]) = true := by decide +kernel

/-- The write stays in its region, and if that is `r`, in the `n` bytes at `p`. -/
def Cell.only (U : List Nat) (r p n : Nat) : Cell → Bool
  | .word w q o _ => U.contains q && decide (o + size w ≤ room q) && (q != r || decide (p ≤ o ∧ o + size w ≤ p + n))
  | .gone q o k => U.contains q && decide (o + k ≤ room q) && (q != r || decide (p ≤ o ∧ o + k ≤ p + n))
  | .tail q o => U.contains q && decide (o ≤ room q) && q != r

/-- Bytes of the region `r` that are none of those were not written. -/
theorem only_off {ε : Env} {U : List Nat} {s : Sym} {m : GuestMem} (H : Holds ε U s m) {r p n : Nat} (hr : r ∈ U) (r1 : r ≤ 32) (h : s.cells.all (·.only U r p n) = true) {o k : Nat} (f : o + k ≤ p ∨ p + n ≤ o) (hk : o + k ≤ room r) :
    Off (s.cells.map (·.range ε.base ε.ext)) (ε.base r + o) k := fun w hw => by
  obtain ⟨cl, hc, rfl⟩ := List.mem_map.1 hw
  have ok := List.all_eq_true.mp h cl hc
  have wr := H.lay.wide _ hr
  have far : ∀ {q a b : Nat}, U.contains q = true → a + b ≤ ε.ext q → q ≠ r → ε.base r + o + k ≤ ε.base q + a ∨ ε.base q + a + b ≤ ε.base r + o := fun {q a b} hq hp ne => by
    have := H.lay.apart _ hr _ (List.contains_iff_mem.1 hq) (Ne.symm ne) r1; omega
  have wide_ : ∀ {q}, U.contains q = true → room q ≤ ε.ext q := fun hq => H.lay.wide _ (List.contains_iff_mem.1 hq)
  cases cl with
  | word w q a v =>
    simp only [Cell.only, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at ok
    obtain ⟨⟨hq, hp⟩, z⟩ := ok
    have := wide_ hq
    by_cases e : q = r
    · subst e; have := z.resolve_left (fun n => n rfl); simp only [Cell.range]; omega
    · have := far (a := a) (b := size w) hq (by omega) e; simp only [Cell.range]; omega
  | gone q a b =>
    simp only [Cell.only, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at ok
    obtain ⟨⟨hq, hp⟩, z⟩ := ok
    have := wide_ hq
    by_cases e : q = r
    · subst e; have := z.resolve_left (fun n => n rfl); simp only [Cell.range]; omega
    · have := far (a := a) (b := b) hq (by omega) e; simp only [Cell.range]; omega
  | tail q a =>
    simp only [Cell.only, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at ok
    have := wide_ ok.1.1
    have := far (a := a) (b := ε.ext q - a) ok.1.1 (by omega) ok.2; simp only [Cell.range]; omega

/-- From the bit on: what the vault has. -/
def landPays (o : Trail) : Bool :=
  let l (p : Nat) (v : V) : Bool := Sym.look .b8 2 p o.at_.sym.cells = some v
  keeps o.at_.sym 2 fields && Sym.look .b1 2 (aData + vFrozen) o.at_.sym.cells = some (.old .b1 2 (aData + vFrozen)) && l (aData + vClaimed) (.bin .add (was 2 vClaimed) asked) && l aLamports (.bin .sub (lam 2) asked) &&
  tagFree o.at_ && [⟨.le, asked, .bin .sub most (was 2 vClaimed), true⟩, ⟨.le, asked, lam 2, true⟩].all fun f : Fact => [f] ∈ o.at_.sym.facts
/-- And the batch's record: what is left in it is less by that, and no other byte of it was written; or nothing is left, and it is nobody's. -/
def landLeaves (who : Nat → Nat) (o : Trail) : Bool :=
  [⟨.le, asked, was 3 bLeft, true⟩] ∈ o.at_.sym.facts && ([⟨.ne, .bin .sub (was 3 bLeft) asked, .lit 0, false⟩] ∈ o.at_.sym.facts && (List.range 4).all (fun j => Sym.look .b8 3 (aOwner + 8 * j) o.at_.sym.cells = some (.lit 0)) ||
    o.at_.sym.cells.all (·.only (regionsOf Ks who) 3 (sf bLeft) 8) && Sym.look .b8 3 (sf bLeft) o.at_.sym.cells = some (.bin .sub (was 3 bLeft) asked))
def landWs (who : Nat → Nat) : List (Nat × V) := (landPs who).map fun x => (x.1, .ptr x.2 0)
def payRuns (who : Nat → Nat) : Bool := match sweep (regionsOf Ks who) (landJ who) 4000 ⟨⟨{ words (landWs who) with facts := [] }, [], landTail⟩, []⟩ with
  | some outs => outs.all fun o => landPays o && landLeaves who o | none => false
theorem pay_runs_1 : payRuns (whoAt Ks [0, 1, 2, 3, 4, 5]) = true := by decide +kernel
theorem pay_runs_2 : payRuns (whoAt Ks [0, 1, 2, 3, 0, 5]) = true := by decide +kernel
theorem pay_runs_3 : payRuns (whoAt Ks [0, 1, 2, 3, 3, 5]) = true := by decide +kernel
theorem pay_runs_4 : payRuns (whoAt Ks [0, 1, 2, 0, 4, 5]) = true := by decide +kernel
theorem pay_runs_5 : payRuns (whoAt Ks [0, 1, 2, 0, 0, 5]) = true := by decide +kernel

variable {M : Type} {H : Comp} {Q : Asked} {N : Native M} {vault : Dg} {S : Runtime} {K : List UInt8 → Nat → UInt64} {g0 g g' : GuestMem} {c D l n d : Nat} {A L : Nat → Nat}

/-- The destination is fixed by the input kind before checking the exit path. -/
def landRecipient (g : GuestMem) (A : Nat → Nat) (D : Nat) : Dg :=
  if wAt g (.ofNat (D + cKind)) = .ofNat kBack then dgOf g (.ofNat (A 5 + aKey))
  else dgOf g (.ofNat (A 4 + aKey))

#tooth cannot_redirect_return :
    wAt g (.ofNat (D + cKind)) = .ofNat kBack →
    dgOf g (.ofNat (A 5 + aKey)) ≠ dgOf g (.ofNat (A 4 + aKey)) →
    landRecipient g A D ≠ dgOf g (.ofNat (A 4 + aKey)) := by
  intro back distinct
  rw [landRecipient, ite_eq_left back]
  exact distinct

/-- Payouts that do not return to the shell must credit the account itself. -/
#tooth cannot_redirect_nonreturn :
    wAt g (.ofNat (D + cKind)) ≠ .ofNat kBack →
    dgOf g (.ofNat (A 4 + aKey)) ≠ dgOf g (.ofNat (A 5 + aKey)) →
    landRecipient g A D ≠ dgOf g (.ofNat (A 5 + aKey)) := by
  intro other distinct
  rw [landRecipient, ite_eq_right other]
  exact distinct

/-- **An account that lands is the model's claim**, or two things that were hashed have one digest (`Collides`). The premise is that of `claim_acts`,
and what there is to say of the batch's record is said as there. Whatever accounts are given: those that may not be the same the program refuses. -/
theorem land_acts (T : Tidy' S) (Y : SystemDoes S) (hK : Hashes S K) (B : Began g0 g c A L D l) (Wh : Whole g D l) (h : Crossing.land.eval S statements (n + 1) d g = .ok g') (c6 : 6 ≤ c)
    {P : Port} {rent now : Nat} (hV : Held P rent g (A 1)) (hP : Paid P g (A 1)) (k : Kept' P.v) {first : Nat} {es : List Exit}
    (hrec : (∀ j, j < 4 → ∀ x, wd g (A 2 + (aOwner + 8 * j)) = some x → ∀ y, wd g (D + l + 8 * j) = some y → x = y) →
      Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQBATCH", dgB (dgOf g (.ofNat (A 1 + aKey))), leB 8 (wAt g (.ofNat (D + cSeq)))] (dgOf g (.ofNat (A 2 + aKey))) →
      IsBatch K P g (A 2) (dgOf g (.ofNat (A 1 + aKey))) (wAt g (.ofNat (D + cSeq))) first es) :
    let i := ((g.load .b4 (.ofNat (D + cIndex))).getD 0).toNat
    let to := landRecipient g A D
    (∀ j, j < 4 → ∀ x, wd g (A 2 + (aOwner + 8 * j)) = some x → ∀ y, wd g (D + l + 8 * j) = some y → x = y) ∧
      Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQBATCH", dgB (dgOf g (.ofNat (A 1 + aKey))), leB 8 (wAt g (.ofNat (D + cSeq)))] (dgOf g (.ofNat (A 2 + aKey))) ∧
      (to = dgOf g (.ofNat (A 4 + aKey)) ∨ to = dgOf g (.ofNat (A 5 + aKey))) ∧ (Collides K (dgOf g (.ofNat (A 1 + aKey))) (wAt g (.ofNat (D + cSeq))) es (sibsOf g D) i (claimExit g D to) ∨
      ∃ m, P.v.exits[first + i]? = some (to, m) ∧ (i < es.length ∧ first + i ∉ P.v.claimed) ∧ Acts H Q N vault now P [(to, m)] (claimedPort P (first + i) m) ∧ Held (claimedPort P (first + i) m) rent g' (A 1) ∧
        Paid (claimedPort P (first + i) m) g' (A 1) ∧
        (IsBatch K (claimedPort P (first + i) m) g' (A 2) (dgOf g (.ofNat (A 1 + aKey))) (wAt g (.ofNat (D + cSeq))) first es ∧ (∀ j, j < 4 → wd g' (A 2 + (aOwner + 8 * j)) = wd g (A 2 + (aOwner + 8 * j))) ∨
          (∀ j, j < 4 → wd g' (A 2 + (aOwner + 8 * j)) = some 0) ∧ still (flows es) first (claimedPort P (first + i) m).v.claimed = 0) ∧ TagSame g g') := by
  have W := B.walked
  have F := B.flat
  have few := W.few; have hi := W.high; have lo := W.low
  have i0 : input = 17179869184 := rfl
  have c0 : heap = 12884901888 := rfl
  have ai : ∀ i, i < 6 → input ≤ A i ∧ A i + 10328 ≤ D := fun i hi => by
    have := W.walk.low i (by omega); have t := W.walk.top i (by omega); simp only [span, aData, growth] at t; omega
  have a1 := ai 1 (by decide); have a2 := ai 2 (by decide); have a4 := ai 4 (by decide); have a5 := ai 5 (by decide)
  have ltK : ∀ i ∈ Ks, i < c := fun i hi => by have : ∀ i ∈ Ks, i < 6 := by decide
                                               have := this i hi; omega
  obtain ⟨w, hw, q⟩ := land_shaped T Y B h c6
  let who := whoAt Ks w
  have q : SameOf Ks A who := q
  have mem0 : 0 ∈ regionsOf Ks who := mem_regionsOf.2 (.inl rfl)
  have R : Roomy 32768 g := by
    obtain ⟨y, hy⟩ := Wh.heap
    exact roomy_of F (o := 32760) (by decide) hy
  have there : ∀ {w : MemWidth} {p : Nat}, input ≤ p → p + size w ≤ D + l + 32 → ∃ x, g.load w (.ofNat p) = some x := fun h1 h2 => by
    obtain ⟨y, hy⟩ := Wh.input
    exact load_below F hy (by omega) (by omega) (.inl h1)
  -- Up to the path.
  have r := (Runs.one h).list
  rw [land_text] at r
  obtain ⟨m0, r1, r⟩ := Runs.cut r
  obtain ⟨n1, d1, m9, e1, rz⟩ := r.cons
  have r2 := (Runs.one e1).list
  rw [take_text] at r2
  obtain ⟨m, r3, r2⟩ := Runs.cut r2
  obtain ⟨n2, d2, m1, e2, r2⟩ := (Runs.called (b := exitRootF) rfl r2).cons
  obtain ⟨n3, d3, m1', e3, r2⟩ := r2.cons
  obtain ⟨m3, rb, rc⟩ := Runs.cut (a := exitTaken.list.take 3) (b := exitTaken.list.drop 3) r2
  have hd := in_five (f := landRuns) land_runs_1 land_runs_2 land_runs_3 land_runs_4 land_runs_5 w hw
  unfold landRuns at hd
  split at hd
  case h_2 => cases hd
  rename_i outs hs
  obtain ⟨o, ho, ε, eb, -, e0, Kh, log, -⟩ := sweepOf_ran T Y B ltK q hs (r1.join r3)
  have says := List.all_eq_true.mp hd o ho
  rw [not_absurd Kh, not_noneOf Kh, Bool.false_or, Bool.false_or] at says
  simp only [landLooks, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true, List.mem_range] at says
  obtain ⟨⟨⟨⟨⟨⟨cells, ps⟩, tw⟩, fi⟩, ft⟩, fo⟩, cl, hc, fc, fk⟩ := says
  have sh' : landShape who = true := shape_five w hw
  simp only [landShape, decide_eq_true_eq] at sh'
  obtain ⟨-, own1, own2, -, -, own5⟩ := sh'
  have own : ∀ i, i = 1 ∨ i = 2 → who i = i := fun i hi => by rcases hi with rfl | rfl <;> assumption
  have mem : 0 ∈ regionsOf Ks who ∧ 2 ∈ regionsOf Ks who ∧ rData ∈ regionsOf Ks who ∧ 3 ∈ regionsOf Ks who :=
    ⟨mem0, mem_regionsOf.2 (.inr (.inr (.inr ⟨1, by decide, own1, rfl⟩))), mem_regionsOf.2 (.inr (.inl rfl)), mem_regionsOf.2 (.inr (.inr (.inr ⟨2, by decide, own2, rfl⟩)))⟩
  have b0 : ε.base 0 = heap := Kh.lay.heap
  have b2 : ε.base 2 = A 1 := by rw [eb]; exact base_acct (i := 1) (by decide)
  have b3 : ε.base 3 = A 2 := by rw [eb]; exact base_acct (i := 2) (by decide)
  have b5 : ε.base (who 4 + 1) = A 4 := by
    obtain ⟨k1, -, k3⟩ := q.first 4 (by decide)
    have := ltK _ k1
    rw [eb, base_acct (by omega)]; exact k3.symm
  have b6 : ε.base 6 = A 5 := by rw [eb]; exact base_acct (i := 5) (by decide)
  have bd : ε.base rData = D := by rw [eb]; rfl
  have bp : ε.base rProg = D + l := by rw [eb]; rfl
  have old : ∀ {w : MemWidth} {r o a : Nat} {x : UInt64}, ε.base r = a → g.load w (.ofNat (a + o)) = some x → (V.old w r o).val ε = x := fun hb e => by
    show (ε.g0.load _ (.ofNat (ε.base _ + _))).getD 0 = _; rw [hb, e0, e]; rfl
  have Km : Keeps [(heap, 32768)] g m := by have := Kh.only_heap (List.all_eq_true.mpr cells); rwa [e0] at this
  have say : ∀ {p : Nat} {v : V}, heap ≤ p → p + 8 ≤ heap + 32768 → Sym.look .b8 0 (p - heap) o.at_.sym.cells = some v → wd m p = some (v.val ε) := fun h1 h2 hl =>
    Kh.heap_word mem.1 (N := 32768) (by rw [e0]; exact R) (Nat.le_refl _) h1 h2 hl
  have pw : ∀ x ∈ landPs who, heap ≤ x.1 ∧ x.1 + 8 ≤ heap + 32768 := fun x hx => by
    simp only [landPs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide
  have note : ∀ x ∈ landPs who, wd m x.1 = some (.ofNat (baseOf A D l x.2)) := fun x hx => by
    have := say (pw x hx).1 (pw x hx).2 (ps x hx)
    rw [this]; show some (UInt64.ofNat (ε.base x.2 + 0)) = _; rw [eb]; rfl
  obtain ⟨ix, hix⟩ := there (w := .b4) (p := D + cIndex) (by omega) (by simp only [size, cIndex]; omega)
  have small : ix.toNat < 256 := by
    have := Kh.fact fi
    simp only [Fact.holds, evalJcc64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at this
    rwa [old bd hix] at this
  have place : Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQBATCH", dgB (dgOf g (.ofNat (A 1 + aKey))), leB 8 (wAt g (.ofNat (D + cSeq)))] (dgOf g (.ofNat (A 2 + aKey))) := by
    have := derived_then T (log cl hc) mem.1 (by rw [e0]; exact R) (by decide) fc (by rw [b2]; omega) (by rw [bd]; omega) (by rw [bp]; omega) (by decide)
    simp only [Env.at_, b2, bd, bp, e0, Nat.add_zero, bytes_word] at this
    have key : dgOf g (.ofNat (A 2 + aKey)) = dg4 fun j => ε.gave (cl.given + j) := by
      refine dg4_congr fun j hj => ?_
      obtain ⟨x, hx⟩ := there (w := .b8) (p := A 2 + (aKey + 8 * j)) (by omega) (by simp only [size, aKey]; omega)
      have f := Kh.fact (fk j hj)
      simp only [Fact.holds, evalJcc64, beq_iff_eq] at f
      rw [old b3 hx] at f
      show wAt g (_ + _) = _
      rw [ofNat_add, Nat.add_assoc, wAt_load F hx, f]; rfl
    rw [key]; exact this
  have E := hrec (fun j hj x hx y hy => by
    have := Kh.fact (fo j hj)
    simp only [Fact.holds, evalJcc64, beq_iff_eq] at this
    rwa [old b3 hx, old bp hy] at this) place
  -- Whom it is for, and the path.
  obtain ⟨kind, hk⟩ := there (w := .b8) (p := D + cKind) (by omega) (by simp only [size, cKind]; omega)
  obtain ⟨t, ht, hto, dest⟩ : ∃ t, (t = A 4 ∨ t = A 5) ∧ wd m xTo = some (.ofNat (t + aKey)) ∧
      landRecipient g A D = dgOf g (.ofNat (t + aKey)) := by
    rcases tw with ⟨e, tag⟩ | ⟨e, tag⟩
    · refine ⟨A 4, .inl rfl, ?_, ?_⟩
      · rw [say (by decide) (by decide) e]; show some (UInt64.ofNat (ε.base (who 4 + 1) + aKey)) = _; rw [b5]
      · have different := Kh.fact tag
        simp only [Fact.holds, evalJcc64, bne_iff_ne, old bd hk] at different
        change kind ≠ UInt64.ofNat kBack at different
        rw [landRecipient, wAt_load F hk, ite_eq_right different]
    · refine ⟨A 5, .inr rfl, ?_, ?_⟩
      · rw [say (by decide) (by decide) e]; show some (UInt64.ofNat (ε.base 6 + aKey)) = _; rw [b6]
      · have back := Kh.fact tag
        simp only [Fact.holds, evalJcc64, bne_eq_false_iff_eq, old bd hk] at back
        change kind = UInt64.ofNat kBack at back
        rw [landRecipient, wAt_load F hk, ite_eq_left back]
  have tr : input ≤ t ∧ t + 10328 ≤ D := by rcases ht with rfl | rfl <;> assumption
  have ka : aKey = 8 := rfl
  have wV := note (xVault, 2) (by simp [landPs]); have wD := note (dataAt, rData) (by simp [landPs])
  have Z : Shows m (.ofNat (A 1)) (.ofNat D) (.ofNat (t + aKey)) := ⟨by rw [wV, show baseOf A D l 2 = A 1 from base_acct (i := 1) (by decide)], wD, hto, by rw [lit_toNat (by omega)]; omega, by rw [lit_toNat (by omega)]; omega, by
    rw [lit_toNat (by omega)]; intro x hx
    have cs : slices = 12884902192 := rfl
    have cn : nameAt 1 = 12884903648 := rfl
    have cx : xNode = 12884904416 := rfl
    simp only [rootW, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp only <;> omega, by rw [lit_toNat (by omega)]; omega⟩
  obtain ⟨Kr, root⟩ := claimRoot_ok T.tidy hK F Km Z (by omega) (by omega) hix e2
  have dt : dgOf m (.ofNat (t + aKey)) = dgOf g (.ofNat (t + aKey)) := Km.dg (by rw [lit_toNat (by omega)]; exact off_heap (by omega)) (by rw [lit_toNat (by omega)]; omega)
  rw [dt] at root
  have Kr' : Keeps [(heap, 32768)] m m1 := Kr.widen fun x hx => ⟨_, List.mem_singleton_self _, by
    simp only [rootW, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> decide⟩
  have K1 := Km.trans Kr'
  have note1 : ∀ x ∈ landPs who, wd m1 x.1 = some (.ofNat (baseOf A D l x.2)) := fun x hx => by
    rw [Kr.wd Km.flat (by have := pw x hx; omega) ?_]; exact note x hx
    simp only [landPs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide
  have wB : wd m1 xBatch = some (.ofNat (A 2)) := by rw [note1 (xBatch, 3) (by simp [landPs]), show baseOf A D l 3 = A 2 from base_acct (i := 2) (by decide)]
  have wD1 := note1 (dataAt, rData) (by simp [landPs])
  obtain ⟨es_, same⟩ := same_words e3
  obtain rfl : m1 = m1' := es_.symm
  have be : sf bExits = 128 := rfl
  have xn : xNode = 12884904416 := rfl
  have eq_ : dgOf m1 (.ofNat xNode) = dgOf g (.ofNat (A 2 + sf bExits)) := by
    rw [← K1.dg (a := .ofNat (A 2 + sf bExits)) (by rw [lit_toNat (by omega)]; exact off_heap (by omega)) (by rw [lit_toNat (by omega)]; omega)]
    refine dg4_congr fun j hj => ?_
    obtain ⟨x, h1, h2⟩ := same j hj
    have h1 : m1.load .b8 (UInt64.ofNat xNode + off (.ofNat (0 + 8 * j))) = some x := h1
    rw [show w8 (at_ xBatch) (sf bExits + 8 * j) = _root_.SolanaLift.Vault.E.ld .b8 (at_ xBatch) (sf bExits + 8 * j) from rfl, ld_at wB] at h2
    rw [ofNat_off _ (by omega), Nat.zero_add] at h1; rw [ofNat_off _ (by omega)] at h2
    show wAt m1 (_ + _) = wAt m1 (_ + _)
    rw [ofNat_add, ofNat_add, wAt_load K1.flat h1, Nat.add_assoc, wAt_load K1.flat h2]
  dsimp only
  rw [hix, dest]
  refine ⟨fun j hj x hx y hy => ?_, place, by rcases ht with rfl | rfl <;> simp, ?_⟩
  · have := Kh.fact (fo j hj)
    simp only [Fact.holds, evalJcc64, beq_iff_eq] at this
    rwa [old b3 hx, old bp hy] at this
  have shown := exit_shown (K := K) (vault := dgOf g (.ofNat (A 1 + aKey))) (seq := wAt g (.ofNat (D + cSeq))) (es := es) (sibs := sibsOf g D) (i := ix.toNat) (e := claimExit g D (dgOf g (.ofNat (t + aKey)))) (by simp [sibsOf]) small
    ((root.symm.trans eq_).trans E.root)
  refine shown.imp id fun is => ?_
  -- The bit.
  obtain ⟨kb, bit0, bit1⟩ := bit_ok (D := D) (a := A 2) K1.flat wB wD1 (by omega) (by rw [K1.load F (by rw [lit_toNat (by simp only [cIndex]; omega)]; exact off_heap (by omega))]; exact hix) small rb
  have lt : ix.toNat < es.length := (List.getElem?_eq_some_iff.1 is).1
  have fw := E.few
  have cb : sf bClaimed = 232 := rfl
  have fresh : first + ix.toNat ∉ P.v.claimed := fun x => by
    have := (E.bits _ lt).2 x
    have e : Life.taken m1 (A 2) ix.toNat = Life.taken g (A 2) ix.toNat := by
      unfold Life.taken
      rw [K1.byte _ fun ⟨w, hw', p1, p2⟩ => by cases List.mem_singleton.1 hw'; rw [lit_toNat (by omega)] at p1 p2; dsimp only at p1 p2; omega]
    rw [← e, bit0] at this; cases this
  obtain ⟨ya, ha⟩ := there (w := .b8) (p := D + cAmount) (by omega) (by simp only [cAmount, size]; omega)
  have am : wAt g (.ofNat (D + cAmount)) = ya := wAt_load F ha
  have run := E.run ix.toNat _ is
  rw [show (claimExit g D (dgOf g (.ofNat (t + aKey)))).n.toNat = ya.toNat from congrArg UInt64.toNat am] at run
  have run : P.v.exits[first + ix.toNat]? = some (dgOf g (.ofNat (t + aKey)), ya.toNat) := run
  have rich := rich_exit k run fresh
  have grow : gone P.v.exits 0 ((first + ix.toNat) :: P.v.claimed) = gone P.v.exits 0 P.v.claimed + ya.toNat := gone_cons fresh _ _ (Nat.zero_le _) run
  -- The payment.
  have K3 : Keeps [(heap, 32768), (A 2 + (sf bClaimed + ix.toNat / 8), 1)] g m3 := (K1.mono (by simp)).trans (kb.mono (by simp))
  have ap := q.apart 1 (by decide) 2 (by decide) (own 1 (.inl rfl)) (own 2 (.inr rfl)) (by decide)
  have apr := W.walk.apart 1 2 (by omega) (by omega)
  simp only [span, aData, growth] at apr
  have off_ : ∀ x ∈ [(heap, 32768), (A 2 + (sf bClaimed + ix.toNat / 8), 1)], A 1 + 10328 ≤ x.1 ∨ x.1 + x.2 ≤ A 1 := fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simp only; omega
    · simp only; rcases apr with ⟨e, -⟩ | e | e
      · exact absurd e ap
      · omega
      · omega
  have hV3 := hV.kept K3 F (by omega) off_
  have c1 : m3.load .b8 (.ofNat (A 1 + (aData + vClaimed))) = g.load .b8 (.ofNat (A 1 + (aData + vClaimed))) := K3.load F fun x hx => by
    rw [lit_toNat (by have : aData + vClaimed < 10000 := by decide
                      omega)]; have := off_ x hx; have : aData + vClaimed + 8 ≤ 10328 := by decide
    simp only [size]; omega
  have pr := in_five (f := payRuns) pay_runs_1 pay_runs_2 pay_runs_3 pay_runs_4 pay_runs_5 w hw
  unfold payRuns at pr
  split at pr
  case h_2 => cases pr
  rename_i outs' hs'
  have lens : ∀ i, i ∈ Ks → aData + ((wd m3 (A i + aLen)).getD 0).toNat ≤ extOf L (i + 1) := fun i hi => by
    have hc := ltK i hi
    have ii := ai i (by have : ∀ i ∈ Ks, i < 6 := by decide
                        exact this i hi)
    have h3 : L i ≤ 2 ^ 24 := W.walk.most i hc
    have al : aLen = 80 := rfl
    have t2 := W.walk.apart i 2 hc (by omega); simp only [span, aData, growth] at t2
    rw [K3.wd F (by omega) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp only; omega
      · simp only; rcases t2 with ⟨e, -⟩ | e | e <;> omega), W.walk.len i hc, Option.getD_some, lit_toNat (by omega)]
    unfold extOf rData rProg; rw [ite_eq_right (by omega)]; show _ ≤ aData + L i + growth; omega
  have six : ∀ i ∈ Ks, i < 6 := by decide
  obtain ⟨o', ho', ε', eb', -, e0', K'⟩ := sweep_words T Y kb.flat (begins_holds F W ltK q).lay ⟨fun r hr h1 h2 => by
      rcases mem_regionsOf.1 hr with rfl | rfl | rfl | ⟨i, hi, -, rfl⟩
      · omega
      · simp [rData] at h2
      · simp [rProg] at h2
      · show aData + ((wd m3 (baseOf A D l (i + 1) + aLen)).getD 0).toNat ≤ _
        rw [base_acct (by have := ltK i hi; omega)]; exact lens i hi, fun r hr h1 h2 => by
      rcases mem_regionsOf.1 hr with rfl | rfl | rfl | ⟨i, hi, -, rfl⟩
      · omega
      · simp [rData] at h2
      · simp [rProg] at h2
      · show input ≤ baseOf A D l (i + 1)
        rw [base_acct (by have := ltK i hi; omega)]; exact (ai i (six i hi)).1⟩ (ws := landWs who) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      refine ⟨(pw y hy).1, rfl, fun z hz => ?_⟩
      have hz : wd m3 y.1 = some z := hz
      rw [kb.wd K1.flat (by have := pw y hy; omega) (fun w hw' => by cases List.mem_singleton.1 hw'; have := pw y hy; simp only; omega)] at hz
      rw [note1 y hy] at hz
      cases hz; rfl) (fs := []) (fun _ h => by cases h) (fun _ h => by cases h) hs' (rc.join rz)
  have says := List.all_eq_true.mp pr o' ho'
  rw [Bool.and_eq_true] at says
  obtain ⟨says, leaves_⟩ := says
  simp only [landPays, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true] at says
  obtain ⟨⟨⟨⟨⟨kf, lf⟩, lc⟩, ll⟩, lt'⟩, f1, f2⟩ := says
  have b2' : ε'.base 2 = A 1 := by rw [eb']; exact base_acct (D := D) (l := l) (i := 1) (by decide)
  have bd' : ε'.base rData = D := by rw [eb']; rfl
  have old' : ∀ {w : MemWidth} {r o a : Nat} {x : UInt64}, ε'.base r = a → m3.load w (.ofNat (a + o)) = some x → (V.old w r o).val ε' = x := fun hb e => by
    show (ε'.g0.load _ (.ofNat (ε'.base _ + _))).getD 0 = _; rw [hb, e0', e]; rfl
  have after : ∀ {w : MemWidth} {o'' : Nat} {v : V} {y : UInt64}, o'' + size w ≤ 10328 → Sym.look w 2 o'' o'.at_.sym.cells = some v → m3.load w (.ofNat (A 1 + o'')) = some y → g'.load w (.ofNat (A 1 + o'')) = some (v.val ε') := fun ho hl e => by
    have := K'.field mem.2.1 ho hl (y := _) (by rw [e0']; show m3.load _ (.ofNat (ε'.base _ + _)) = _; rw [b2']; exact e)
    rwa [show ε'.at_ _ _ = .ofNat (_ + _) from congrArg (fun a => UInt64.ofNat (a + _)) b2'] at this
  obtain ⟨xc, h1, h2⟩ := hP.claimed
  obtain ⟨lv, v1, v2⟩ := hV3.lamports
  have h1' := c1.trans h1
  have ha' : m3.load .b8 (.ofNat (D + cAmount)) = some ya := by
    rw [K3.load F fun x hx => ?_]; exact ha
    rw [lit_toNat (by simp only [cAmount]; omega)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp only [size, cAmount] <;> omega
  have va : asked.val ε' = ya := old' bd' ha'
  have vc : (was 2 vClaimed).val ε' = xc := old' b2' h1'
  have vl : (lam 2).val ε' = lv := old' b2' v1
  have big : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have := xc.toNat_lt; have := ya.toNat_lt
  have g1 := K'.fact f1; have g2 := K'.fact f2
  simp only [Fact.holds, evalJcc64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at g1 g2
  rw [va, show (V.bin .sub most (was 2 vClaimed)).val ε' = 0xffffffffffffffff - xc by show _ - V.val ε' _ = _; rw [vc]; rfl, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big] at g1
  rw [va, vl] at g2
  have kw : ∀ o ∈ fields, ∀ x, dw m3 (A 1) o = some x → dw g' (A 1) o = some x := fun o ho x e => by
    have := kept_word K' mem.2.1 kf ho (x := x) (by rw [b2', e0']; exact e)
    rwa [b2'] at this
  have go : ∀ {o : Nat}, o ∈ fields → ∀ {p : UInt64 → Prop}, (∃ x, dw m3 (A 1) o = some x ∧ p x) → ∃ x, dw g' (A 1) o = some x ∧ p x := fun ho _ ⟨x, e, q⟩ => ⟨x, kw _ ho x e, q⟩
  -- The batch's record.
  have b3' : ε'.base 3 = A 2 := by rw [eb']; exact base_acct (D := D) (l := l) (i := 2) (by decide)
  have sl : sf bLeft = 224 := rfl
  have away : ∀ {p k : Nat}, p + k ≤ 232 ∨ 264 ≤ p → p + k ≤ 10328 → Off [(heap, 32768), (A 2 + (sf bClaimed + ix.toNat / 8), 1)] (A 2 + p) k := fun h1 h2 x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp only <;> omega
  have record : IsBatch K (claimedPort P (first + ix.toNat) ya.toNat) g' (A 2) (dgOf g (.ofNat (A 1 + aKey))) (wAt g (.ofNat (D + cSeq))) first es ∧ (∀ j, j < 4 → wd g' (A 2 + (aOwner + 8 * j)) = wd g (A 2 + (aOwner + 8 * j))) ∨
      (∀ j, j < 4 → wd g' (A 2 + (aOwner + 8 * j)) = some 0) ∧ still (flows es) first (claimedPort P (first + ix.toNat) ya.toNat).v.claimed = 0 := by
    have at3 : ∀ p, ε'.at_ 3 p = .ofNat (A 2 + p) := fun p => congrArg (fun a => UInt64.ofNat (a + p)) b3'
    simp only [landLeaves, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true (l := List.range 4), List.mem_range] at leaves_
    obtain ⟨f3, ⟨fz, z⟩ | ⟨only, lk⟩⟩ := leaves_
    all_goals
      obtain ⟨xl, l1, l2⟩ := E.left
      have l1' : wd m3 (A 2 + sf bLeft) = some xl := (K3.wd F (by omega) (away (by omega) (by omega))).trans l1
      have vb : (was 3 bLeft).val ε' = xl := old' b3' l1'
      have g3 := K'.fact f3
      simp only [Fact.holds, evalJcc64, decide_eq_true_eq] at g3
      rw [va, vb] at g3
      have en : (claimExit g D (dgOf g (.ofNat (t + aKey)))).n.toNat = ya.toNat := congrArg UInt64.toNat am
      have less : still (flows es) first ((first + ix.toNat) :: P.v.claimed) + ya.toNat = still (flows es) first P.v.claimed := by
        have h1 : (flows es)[first + ix.toNat - first]? = some (dgOf g (.ofNat (t + aKey)), ya.toNat) := by
          rw [Nat.add_sub_cancel_left, flows, List.getElem?_map, is, Option.map_some, en]; rfl
        have h2 := gone_cons fresh (flows es) first (Nat.le_add_right _ _) h1
        have h3 := gone_still (flows es) first P.v.claimed
        have h4 := gone_still (flows es) first ((first + ix.toNat) :: P.v.claimed)
        omega
    · refine .inr ⟨fun j hj => ?_, by
        have f := K'.fact fz
        simp only [Fact.holds, evalJcc64] at f
        have f : (was 3 bLeft).val ε' - asked.val ε' = 0 := by simpa [V.val, Bop.val] using f
        rw [vb, va] at f
        have f := congrArg UInt64.toNat f
        rw [UInt64.toNat_sub_of_le _ _ g3, show (0 : UInt64).toNat = 0 from rfl] at f
        have g3 := UInt64.le_iff_toNat_le.1 g3
        show still (flows es) first ((first + ix.toNat) :: P.v.claimed) = 0
        omega⟩
      obtain ⟨x, hx⟩ := there (w := .b8) (p := A 2 + (aOwner + 8 * j)) (by omega) (by simp only [size, aOwner]; omega)
      have := K'.field (w := .b8) (r := 3) (o := aOwner + 8 * j) mem.2.2.2 (by show aOwner + 8 * j + 8 ≤ 10328; simp only [aOwner]; omega) (z j hj) (y := x) (by
        rw [e0', at3]; exact (K3.wd F (by simp only [aOwner]; omega) (away (by simp only [aOwner]; omega) (by simp only [aOwner]; omega))).trans hx)
      rw [at3] at this; exact this
    · refine .inl ?_
      have fr := K'.frame
      rw [e0'] at fr
      have offs : ∀ {p k : Nat}, p + k ≤ 224 ∨ 232 ≤ p → p + k ≤ 10328 → Off (o'.at_.sym.cells.map (·.range ε'.base ε'.ext)) (A 2 + p) k := fun h1 h2 => by
        have := only_off K' (r := 3) (p := sf bLeft) (n := 8) mem.2.2.2 (by decide) only (h1.imp (fun h => by omega) fun h => by omega) (show _ ≤ 10328 from h2)
        rwa [b3'] at this
      refine ⟨⟨E.few, E.run, ?_, fun j hj => ?_, (V.bin .sub (was 3 bLeft) asked).val ε', ?_, ?_⟩, fun j hj => ?_⟩
      rotate_right
      · -- Its owner was not written.
        have ao : aOwner = 40 := rfl
        exact (fr.wd K3.flat (by omega) (offs (by omega) (by omega))).trans (K3.wd F (by omega) (away (by omega) (by omega)))
      · rw [fr.dg (by rw [lit_toNat (by omega)]; exact offs (by omega) (by omega)) (by rw [lit_toNat (by omega)]; omega), K3.dg (by rw [lit_toNat (by omega)]; exact away (by omega) (by omega)) (by rw [lit_toNat (by omega)]; omega)]
        exact E.root
      · have byte_ : ∀ {W : List (Nat × Nat)} {a b : GuestMem}, Keeps W a b → Off W (A 2 + (sf bClaimed + j / 8)) 1 → Life.taken b (A 2) j = Life.taken a (A 2) j := fun k h => by
          unfold Life.taken
          rw [k.byte _ fun ⟨w, hw', p1, p2⟩ => by have := h w hw'; rw [lit_toNat (by omega)] at p1 p2; omega]
        rw [byte_ fr (offs (by omega) (by omega)), Life.taken_set bit1 fun ne => kb.byte _ fun ⟨w, hw', p1, p2⟩ => by
          cases List.mem_singleton.1 hw'; rw [lit_toNat (by omega)] at p1 p2; dsimp only at p1 p2; omega,
          byte_ K1 fun x hx => by cases List.mem_singleton.1 hx; simp only; omega, Bool.or_eq_true, E.bits j hj, decide_eq_true_eq]
        show _ ↔ first + j ∈ (first + ix.toNat) :: P.v.claimed
        rw [List.mem_cons, Nat.add_left_cancel_iff, or_comm]
      · have := K'.field (w := .b8) (r := 3) (o := sf bLeft) mem.2.2.2 (by decide) lk (y := xl) (by rw [e0', at3]; exact l1')
        rw [at3] at this; exact this
      · show ((was 3 bLeft).val ε' - asked.val ε').toNat = still (flows es) first ((first + ix.toNat) :: P.v.claimed)
        rw [vb, va, UInt64.toNat_sub_of_le _ _ g3]; omega
  refine ⟨ya.toNat, run, ⟨lt, fresh⟩, .rest P _ _ (.claim P.v _ _ _ run fresh rich) rfl rfl rfl, ⟨?_, go (by decide) hV3.made, go (by decide) hV3.sum, go (by decide) hV3.inbox, go (by decide) hV3.taken, go (by decide) hV3.exited,
    go (by decide) hV3.reclaimed, go (by decide) hV3.escaped, go (by decide) hV3.settled, go (by decide) hV3.lease, go (by decide) hV3.wind, go (by decide) hV3.window, go (by decide) hV3.gap, go (by decide) hV3.next, ?_,
    ⟨_, after (by decide) ll v1, ?_⟩⟩, ⟨⟨_, after (by decide) lc h1', ?_⟩⟩, record, fun t ht => ?_⟩
  · exact (after (by decide) lf hV3.frozen).trans (congrArg some (old' b2' hV3.frozen))
  · obtain ⟨x, hx, e⟩ := hV3.root
    have : ∀ i, i < 4 → vState + 8 * i ∈ fields := by decide
    exact ⟨x, fun i hi => kw _ (this i hi) _ (hx i hi), e⟩
  · show ((lam 2).val ε' - asked.val ε').toNat = rent + (P.v.lamports - ya.toNat)
    rw [vl, va, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr g2)]; omega
  · show ((was 2 vClaimed).val ε' + asked.val ε').toNat = gone P.v.exits 0 ((first + ix.toNat) :: P.v.claimed)
    rw [vc, va, UInt64.toNat_add, grow]; omega
  · have t1 := tag_run Kh mem.1 e0 ft t ht
    have t2 : wd m1 tagAt = some t := by rw [Kr.wd Km.flat (by decide) (by decide)]; exact t1
    have t3 := tag_off kb K1.flat (tag_input fun w hw' => by cases List.mem_singleton.1 hw'; simp only; omega) t t2
    exact tag_run K' mem.1 e0' lt' t t3

#assert_std_axioms cannot_redirect_return cannot_redirect_nonreturn land_acts
end SolanaLift.Vault
