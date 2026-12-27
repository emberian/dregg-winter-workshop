-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignBook.Think
import PanZk.Zkvm.MlDsaBook.Rules

/-! # What each region of an agent's book says

Each contract is of the heap that the run read (`mem`) and of the words that the region was called with. The regions `2` to `8` say how the blocks after follow from the blocks before: `Moves.lean` reads them as moves
of `Sovereign.step`. -/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.Samasika.Book (Climb)
open PanZk.Zkvm.ProofFission.Book (low high)

set_option autoImplicit false

def cellD (mem : Heap) (i : Nat) : Dg := recAt mem (BitVec.ofNat 64 i)
/-- The block at `k` cells after `p`. -/
def recK (mem : Heap) (p : Word) (k : Nat) : Dg := recAt mem (p + BitVec.ofNat 64 k)

def oldD (mem : Heap) (i : Nat) : Dg := cellD mem (cOld i)
def newD (mem : Heap) (i : Nat) : Dg := cellD mem (cNew i)
def termD (mem : Heap) (i : Nat) : Dg := cellD mem (cT i)

def Keep (mem : Heap) (l : List Nat) : Prop := ∀ i ∈ l, newD mem i = oldD mem i

/-- The blocks of the record at `p` after its counts. -/
def stAt (mem : Heap) (p : Word) : St := ⟨recK mem p 2, recK mem p 4, recK mem p 6, recK mem p 8⟩

def aroundM (mem : Heap) : Around := ⟨termD mem 0, termD mem 1, termD mem 2, oldD mem 0, cellD mem (cX 0)⟩

/-- `1` for a letter. -/
def flag (b : Bool) : Word := if b then 1#64 else 0#64

section
variable (H : Comp) (Q : Asked)

/-- `13`. -/
def wordC : RegionContract := fun _ _ n cs ret =>
  ∃ ws : List Word, ws.length = n.toNat ∧ ChainIn H Q (dgAt cs 2) (ws.map wordB) ∧ chainFrom H (dgAt cs 2) (ws.map wordB) = dgAt cs 6 ∧
    ret = if (cs.getD 0 0#64).toNat < n.toNat then ws[(cs.getD 0 0#64).toNat]?.getD 0#64 else cs.getD 1 0#64

/-- `14`. -/
def withoutC : RegionContract := fun mem _ n cs _ =>
  ∃ xs : List Dg, xs.length = n.toNat ∧ ChainIn H Q (dgAt cs 1) xs ∧ chainFrom H (dgAt cs 1) xs = oldD mem 7 ∧
    ChainIn H Q (dgAt cs 5) (xs.eraseIdx (cs.getD 0 0#64).toNat) ∧ chainFrom H (dgAt cs 5) (xs.eraseIdx (cs.getD 0 0#64).toNat) = newD mem 7 ∧
    ((cs.getD 0 0#64).toNat < n.toNat → xs[(cs.getD 0 0#64).toNat]? = some (dgAt cs 9))

/-- `9`. -/
def beaconC : RegionContract := fun mem _ n cs _ =>
  ∀ j : Nat, w64 j = cs.getD 0 0#64 → ∃ rs xs : List Dg, rs.length = n.toNat ∧ ChainIn H Q (dgAt cs 2) rs ∧ chainFrom H (dgAt cs 2) rs = termD mem 3 ∧
    ChainIn H Q (dgAt cs 6) xs ∧ chainFrom H (dgAt cs 6) xs = cellD mem cDraw ∧ OpensFrom H Q (termD mem 2).b.toNat (cs.getD 1 0#64).toNat j rs xs

/-- `12`. -/
def actsC : RegionContract := fun mem _ n cs _ =>
  ∀ b : Bool, cs.getD 2 0#64 = flag b → ∃ ys : List Deed, ys.length = n.toNat ∧ ChainIn H Q (dgAt cs 19) (ys.map fun y => chain H y.blocks) ∧
    chainFrom H (dgAt cs 19) (ys.map fun y => chain H y.blocks) = dgAt cs 23 ∧
    Deeds H Q (aroundM mem) b (recAt mem (cs.getD 1 0#64)) (recK mem (cs.getD 1 0#64) 2) (Amounts H Q b (recK mem (cs.getD 1 0#64) 4)) ys
      ⟨dgAt cs 3, dgAt cs 7, dgAt cs 11, dgAt cs 15⟩ (stAt mem (cs.getD 0 0#64))

/-- `11`. -/
def rulesC : RegionContract := fun mem _ n cs _ =>
  ∀ b : Bool, cs.getD 3 0#64 = flag b → ∃ rs : List RuleW, rs.length = n.toNat ∧ (∀ r ∈ rs, ChainIn H Q Dg.zero [r.head, r.does]) ∧
    ChainIn H Q (dgAt cs 7) (rs.map fun r => chain H [r.head, r.does]) ∧ chainFrom H (dgAt cs 7) (rs.map fun r => chain H [r.head, r.does]) = oldD mem 3 ∧
    ChainIn H Q (dgAt cs 11) (rs.map fun r => wordB r.count) ∧ chainFrom H (dgAt cs 11) (rs.map fun r => wordB r.count) = recAt mem (cs.getD 0 0#64) ∧
    RulesRun H Q (aroundM mem) ⟨b, cs.getD 4 0#64, cs.getD 5 0#64⟩ (recAt mem (cs.getD 2 0#64)) (recK mem (cs.getD 2 0#64) 2) (Amounts H Q b (recK mem (cs.getD 2 0#64) 4))
      (stAt mem (cs.getD 0 0#64)) (stAt mem (cs.getD 1 0#64)) (recAt mem (cs.getD 1 0#64)) rs (cs.getD 6 0#64) (dgAt cs 15)

/-- `10`. -/
def lettersC : RegionContract := fun mem _ n cs ret =>
  dgAt cs 10 = H Dg.zero reflexTag → ∃ xs : List LetterW, xs.length = n.toNat ∧ ChainIn H Q (dgAt cs 2) (xs.map fun x => chain H x.blocks) ∧
    chainFrom H (dgAt cs 2) (xs.map fun x => chain H x.blocks) = cellD mem (cX 2) ∧
    Letters H Q (aroundM mem) (oldD mem 3) (dgAt cs 6) (recAt mem ret) (stAt mem ret) xs (cs.getD 1 0#64) (recAt mem (cs.getD 0 0#64)) (stAt mem (cs.getD 0 0#64))

def pathC : RegionContract := fun _ _ n cs _ => Climb H Q n.toNat (cs.getD 0 0#64).toNat (dgAt cs 1) (dgAt cs 5)

/-! ## The moves -/

/-- `2 ^ d` for `d ≤ 32`, matching `pow2M`. -/
def pow2W (d : Word) : Word :=
  let x := if (d &&& 1#64) ≠ 0#64 then 1#64 <<< 1 else 1#64
  let x := if (d &&& 2#64) ≠ 0#64 then x <<< 2 else x
  let x := if (d &&& 4#64) ≠ 0#64 then x <<< 4 else x
  let x := if (d &&& 8#64) ≠ 0#64 then x <<< 8 else x
  let x := if (d &&& 16#64) ≠ 0#64 then x <<< 16 else x
  if (d &&& 32#64) ≠ 0#64 then x <<< 32 else x

theorem pow2W_toNat {d : Word} (h : d.toNat ≤ 32) : (pow2W d).toNat = 2 ^ d.toNat := by
  have hall : ∀ n ≤ 32, (pow2W (BitVec.ofNat 64 n)).toNat = 2 ^ n := by decide
  simpa [BitVec.ofNat_toNat] using hall d.toNat h

/-- The salt of the transaction of a letter. -/
def mailSalt (number : Word) (to l : Dg) : List Dg := [⟨0x2f5447412f515353#64, 8#64, number, 0#64⟩, to, l]

def mailC (mem : Heap) : Prop :=
  let at_ := cellD mem cAt; let from_ := cellD mem (cX 0); let more := cellD mem (cX 1); let words := cellD mem (cX 2); let o1 := oldD mem 1; let arg := cellD mem cArg
  let l := chain H [from_, more, words]
  at_.b.toNat < lim ∧ (at_.b + 1#64).toNat < (pow2W (termD mem 2).b).toNat ∧
    (more.a = 0#64 ∧ more.b = 0#64 ∧ more.c = 0#64) ∧ (termD mem 0).a.toNat ≤ more.d.toNat ∧ at_.d = more.d ∧
    (∃ ws : List Word, ws.length ≤ (termD mem 1).c.toNat ∧ ChainIn H Q Dg.zero (ws.map wordB) ∧ chain H (ws.map wordB) = words) ∧ ChainIn H Q Dg.zero [from_, more, words] ∧
    o1.a.toNat < (termD mem 1).b.toNat ∧ more.d.toNat < lim ∧ (o1.b + more.d).toNat < lim ∧ newD mem 1 = ⟨o1.a + 1#64, o1.b + more.d, o1.c, o1.d⟩ ∧
    (Q (oldD mem 5) l ∧ newD mem 5 = H (oldD mem 5) l) ∧
    cellD mem cTx = chain H [H (chain H (mailSalt arg.c (cellD mem cMe) l)) Dg.zero, from_, cellD mem cMe] ∧ Keep mem [0, 2, 3, 4, 6, 7, 8, 9]

def fundC (mem : Heap) : Prop :=
  let g := (cellD mem cAt).d; let o := oldD mem 0
  g.toNat < lim ∧ (o.a + g).toNat < lim ∧ newD mem 0 = ⟨o.a + g, o.b, o.c, o.d⟩ ∧ Keep mem [1, 2, 3, 4, 5, 6, 7, 8, 9]

def cutC (mem : Heap) : Prop :=
  let at_ := cellD mem cAt; let t0 := termD mem 0; let t1 := termD mem 1; let o0 := oldD mem 0; let o1 := oldD mem 1; let o2 := oldD mem 2; let n0 := newD mem 0
  let used := if n0.b = o0.b then o0.c else 0#64
  let own := if o1.a ≠ 0#64 then 0#64 else t1.a
  let due := o2.a ≠ 0#64 ∧ o2.b.toNat ≤ at_.b.toNat
  let c : List Dg := [⟨at_.b, if due then 1#64 else 0#64, if o1.a ≠ 0#64 then o1.b else t1.a, o0.a - own⟩,
    ⟨if t1.b.toNat < o1.c.toNat then 0#64 else t1.b - o1.c, t1.b, 0#64, 0#64⟩, oldD mem 5, Dg.zero]
  at_.b.toNat < lim ∧ (at_.b + 1#64).toNat < (pow2W (termD mem 2).b).toNat ∧ at_.d = 0#64 ∧ oldD mem 6 = Dg.zero ∧ oldD mem 9 = Dg.zero ∧
    (n0.b.toNat * t0.d.toNat ≤ at_.b.toNat ∧ at_.b.toNat - n0.b.toNat * t0.d.toNat < t0.d.toNat) ∧
    (o1.a = 0#64 → due ∧ t1.a ≠ 0#64 ∧ own.toNat ≤ o0.a.toNat ∧ (used + own).toNat ≤ t0.c.toNat ∧ t0.b.toNat ≤ (o0.a - own).toNat) ∧
    ChainIn H Q Dg.zero c ∧ newD mem 6 = chain H c ∧ n0 = ⟨o0.a - own, n0.b, used + own, o0.d⟩ ∧ newD mem 1 = ⟨0#64, 0#64, o1.c, o1.d⟩ ∧ newD mem 5 = Dg.zero ∧ Keep mem [2, 3, 4, 7, 8, 9]

/-- The blocks of the cut that is under way, and the slot. -/
def cutCells (mem : Heap) (last : Dg) : List Dg := [cellD mem (cX 0), cellD mem (cX 1), cellD mem (cX 2), last]

def passC (mem : Heap) : Prop :=
  let at_ := cellD mem cAt; let o0 := oldD mem 0; let c0 := cellD mem (cX 0)
  at_.b.toNat < lim ∧ at_.d = 0#64 ∧ ChainIn H Q Dg.zero (cutCells mem (cellD mem (cX 3))) ∧ chain H (cutCells mem (cellD mem (cX 3))) = oldD mem 6 ∧
    (c0.a + (termD mem 1).d).toNat < at_.b.toNat ∧ (o0.a + c0.c).toNat < lim ∧ (o0.d + 1#64).toNat < lim ∧ newD mem 0 = ⟨o0.a + c0.c, o0.b, o0.c, o0.d + 1#64⟩ ∧
    newD mem 2 = (if c0.b ≠ 0#64 then Dg.zero else oldD mem 2) ∧ newD mem 6 = Dg.zero ∧ Keep mem [1, 3, 4, 5, 7, 8, 9]

/-- A payment that was at place `arg.c` waits no more. -/
def Without (mem : Heap) (d : Dg) : Prop :=
  let arg := cellD mem cArg; let o1 := oldD mem 1
  (∃ xs : List Dg, ChainIn H Q Dg.zero xs ∧ chain H xs = oldD mem 7 ∧ ChainIn H Q Dg.zero (xs.eraseIdx arg.c.toNat) ∧ chain H (xs.eraseIdx arg.c.toNat) = newD mem 7 ∧ xs[arg.c.toNat]? = some d) ∧
    newD mem 1 = ⟨o1.a, o1.b, o1.c - 1#64, o1.d⟩

def dueCells (mem : Heap) : List Dg := [cellD mem (cX 0), cellD mem (cX 1), cellD mem (cX 2), cellD mem (cX 3)]

/-- The digest of the exit that pays `n` lamports to `to` above (`owed`). -/
def exitD (to : Dg) (n : Word) : Dg := H to (H Dg.zero (H ⟨8#64, n, 0#64, 0#64⟩ Dg.zero))

def collectC (mem : Heap) : Prop :=
  let x0 := cellD mem (cX 0); let to := cellD mem (cX 1); let more := cellD mem (cX 3); let me := cellD mem cMe; let arg := cellD mem cArg
  ChainIn H Q Dg.zero (dueCells mem) ∧ Without H Q mem (chain H (dueCells mem)) ∧ (cellD mem cAt).d = 0#64 - x0.b ∧ cellD mem (cX 2) = Dg.zero ∧ x0.a.toNat ≤ 2 ∧
    (x0.a = 0#64 → ∃ salt, cellD mem cTx = chain H [H salt Dg.zero, me, to]) ∧
    (x0.a = 1#64 → ∃ salt, cellD mem cTx = chain H [H salt (exitD H to x0.b), me]) ∧
    (x0.a = 2#64 → cellD mem cTx = chain H [H (chain H (mailSalt arg.d to (chain H [me, ⟨0#64, 0#64, 0#64, x0.b⟩, more]))) Dg.zero, me, to]) ∧
    Keep mem [0, 2, 3, 4, 5, 6, 8, 9]

def lapseC (mem : Heap) : Prop :=
  let x0 := cellD mem (cX 0); let o0 := oldD mem 0; let at_ := cellD mem cAt
  ChainIn H Q Dg.zero (dueCells mem) ∧ Without H Q mem (chain H (dueCells mem)) ∧ at_.d = 0#64 ∧ x0.c.toNat < at_.b.toNat ∧ (o0.a + x0.b).toNat < lim ∧
    newD mem 0 = ⟨o0.a + x0.b, o0.b, o0.c, o0.d⟩ ∧ Keep mem [2, 3, 4, 5, 6, 8, 9]

def seedCells (mem : Heap) (terms : Dg) : List Dg :=
  [⟨0x2f5447412f515353#64, 6#64, (oldD mem 0).d, (oldD mem 0).c⟩, cellD mem cMe, terms, oldD mem 3, oldD mem 4, oldD mem 6, cellD mem cDraw]

def crankC (mem : Heap) (terms : Dg) : Prop :=
  let at_ := cellD mem cAt; let t1 := termD mem 1; let o0 := oldD mem 0; let o1 := oldD mem 1; let c0 := cellD mem (cX 0); let c1 := cellD mem (cX 1); let n0 := newD mem 0
  let first : St := ⟨⟨o0.c, c0.d, c1.a, 0#64⟩, oldD mem 7, if c0.b ≠ 0#64 then Dg.zero else oldD mem 2, oldD mem 8⟩
  let seed := chain H (seedCells mem terms)
  Q Dg.zero reflexTag ∧ at_.b.toNat < lim ∧ termD mem 4 = Dg.zero ∧ termD mem 5 = Dg.zero ∧ oldD mem 9 = Dg.zero ∧ ChainIn H Q Dg.zero (cutCells mem Dg.zero) ∧ chain H (cutCells mem Dg.zero) = oldD mem 6 ∧
    (c0.a + 2#64).toNat ≤ at_.b.toNat ∧ at_.b.toNat ≤ (c0.a + t1.d).toNat ∧
    (∃ rs xs : List Dg, rs ≠ [] ∧ ChainIn H Q Dg.zero rs ∧ chain H rs = termD mem 3 ∧ ChainIn H Q Dg.zero xs ∧ chain H xs = cellD mem cDraw ∧
      OpensFrom H Q (termD mem 2).b.toNat (c0.a + 1#64).toNat 0 rs xs) ∧
    (∃ (ls : List LetterW) (m₁ m₂ : Dg) (s₁ s₂ : St) (n : Word), n = w64 ls.length ∧ ChainIn H Q Dg.zero (ls.map fun x => chain H x.blocks) ∧
      chain H (ls.map fun x => chain H x.blocks) = cellD mem (cX 2) ∧ Letters H Q (aroundM mem) (oldD mem 3) seed m₁ s₁ ls 0#64 (oldD mem 4) first ∧
      (c0.b ≠ 0#64 → ∃ lf lh words, Rules H Q (aroundM mem) ⟨false, 0#64, luckW H seed n⟩ lf lh (Amounts H Q false words) (oldD mem 3) m₁ m₂ s₁ s₂) ∧
      (c0.b = 0#64 → m₁ = m₂ ∧ s₁ = s₂) ∧
      newD mem 4 = m₂ ∧ newD mem 7 = s₂.d ∧ newD mem 2 = s₂.w ∧ newD mem 8 = s₂.x ∧
      n0 = ⟨o0.a - (s₂.s.a - o0.c), o0.b, s₂.s.a, o0.d + 1#64⟩ ∧ newD mem 1 = ⟨o1.a, o1.b, o1.c + (c1.a - s₂.s.c), o1.d⟩) ∧
    (o0.d + 1#64).toNat < lim ∧ newD mem 6 = Dg.zero ∧ at_.d = 0#64 - c0.c ∧ Keep mem [3, 5, 9]

/-- What the region of a move says. -/
def moveC (mem : Heap) (terms : Dg) : Nat → Prop
  | 2 => mailC H Q mem
  | 3 => fundC mem
  | 4 => cutC H Q mem
  | 5 => crankC H Q mem terms
  | 6 => passC H Q mem
  | 7 => collectC H Q mem
  | 8 => lapseC H Q mem
  | _ => False

def termCells (mem : Heap) : List Dg := termsTag :: (List.range 7).map (termD mem)
def oldCells (mem : Heap) : List Dg := agentTag :: (List.range 10).map (oldD mem)
def newCells (mem : Heap) : List Dg := agentTag :: (List.range 10).map (newD mem)

/-- The seventeen words that name the leg. -/
def legWords (mem : Heap) : List Word :=
  let at_ := cellD mem cAt
  at_.c :: at_.d :: 0#64 :: ((cellD mem cTx).words ++ (at_.a :: at_.b :: ((cellD mem cMe).words ++ (cellD mem cInst).words)))

/-- `0`. -/
def entryC : RegionContract := fun mem _ _ cs ret =>
  ChainIn H Q Dg.zero (termCells mem) ∧ chain H (termCells mem) = dgAt cs 4 ∧ ChainIn H Q Dg.zero (oldCells mem) ∧ chain H (oldCells mem) = dgAt cs 0 ∧ ChainIn H Q Dg.zero (newCells mem) ∧
    moveC H Q mem (dgAt cs 4) (cellD mem cAt).c.toNat ∧ recAt mem (mem ret).1 = chain H (newCells mem) ∧ (List.range 17).map (spineWord mem (mem ret).2) = legWords mem

/-- The contracts of the book's regions. -/
def agentContracts : BookContracts agentBook := fun i =>
  if i = 0 then entryC H Q
  else if i = 1 then pathC H Q
  else if i ≤ 8 then fun mem _ _ cs _ => moveC H Q mem (dgAt cs 0) i
  else if i = 9 then beaconC H Q
  else if i = 10 then lettersC H Q
  else if i = 11 then rulesC H Q
  else if i = 12 then actsC H Q
  else if i = 13 then wordC H Q
  else if i = 14 then withoutC H Q
  else fun _ _ _ _ _ => True

end

/-! ## Rules for the fragments -/

section
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem cellM_bwp (i : Nat) : SemBWP mem sponge CallOk V g gVal n es (cellM i) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ (gVal = true → o.v V = cellD mem i)) := by
  unfold cellM
  mstep p hp
  refine (readD_bwp (by widx)).weaken ?_
  intro o _ _ _ ⟨_, ho, h⟩
  exact ⟨by omega, ho, fun t => by rw [h t, hp]; rfl⟩

theorem atM_bwp {p : W .u64} (hp : p.id < n) (k : Nat) :
    SemBWP mem sponge CallOk V g gVal n es (atM p k) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ (gVal = true → o.v V = recK mem (V p.id) k)) := by
  unfold atM
  mstep q hq
  refine (readD_bwp (by widx)).weaken ?_
  intro o _ _ _ ⟨_, ho, h⟩
  exact ⟨by omega, ho, fun t => by rw [h t, hq]; rfl⟩

theorem keepM_bwp : ∀ (l : List Nat) {n : Nat} {es : ESt},
    SemBWP mem sponge CallOk V g gVal n es (keepM l) (fun _ n' _ => n ≤ n' ∧ (gVal = true → Keep mem l))
  | [], _, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ _ h => absurd h List.not_mem_nil⟩
  | i :: l, n, es => by
    unfold keepM
    refine (cellM_bwp _).step ?_
    intro a _ _ _ ⟨_, _, ha⟩
    refine (cellM_bwp _).step ?_
    intro b _ _ _ ⟨_, _, hb⟩
    refine (sameD_bwp (by dlt) (by dlt)).step ?_
    intro _ _ _ _ ⟨_, h⟩
    refine (keepM_bwp l).weaken ?_
    intro _ _ _ _ ⟨_, hl⟩
    refine ⟨by omega, fun t j m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · exact (ha t).symm.trans ((h t).trans (hb t))
    · exact hl t j m

theorem tagM_bwp (k : Nat) {a b : W .u64} (ha : a.id < n) (hb : b.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (tagM k a b) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ o.v V = ⟨0x2f5447412f515353#64, BitVec.ofNat 64 k, V a.id, V b.id⟩) := by
  unfold tagM
  mstep t ht
  mstep m hm
  refine .pure fun _ _ _ => ⟨by omega, ⟨by widx, by widx, by widx, by widx⟩, ?_⟩
  simp only [DW.v, ht, hm]

theorem DW.Lt.each {x : DW} (h : x.Lt n) : ∀ w ∈ x.wires, w.id < n := by
  intro w m
  simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl
  · exact h.a
  · exact h.b
  · exact h.c
  · exact h.d

/-- What a call of the region `i` says. -/
theorem called {book : SemBook} {K : BookContracts book} {i : Nat} {C : RegionContract} (h : K i = C) {k : Word} (e : k = BitVec.ofNat 64 i) (l : i < 2 ^ 64) {a b r : Word} {cs : List Word}
    (c : K k.toNat mem a b cs r) : C mem a b cs r := by
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt l, h] at c; exact c
end

/-- A wire of a block that is written out. -/
macro_rules | `(tactic| widx) => `(tactic| (dsimp only [dwAt, zD, W.toConsPtr, W.toHashPtr, W.fromConsPtr, W.fromHashPtr]; omega))
macro_rules | `(tactic| dlt) => `(tactic| first
  | exact DW.Lt.mono (by assumption) (by omega)
  | exact ⟨by widx, by widx, by widx, by widx⟩)

/-- Every wire that a call carries is there. -/
macro "cwires" : tactic => `(tactic| repeat' first
  | exact fun _ h => absurd h List.not_mem_nil
  | refine List.forall_mem_append.2 ⟨?_, ?_⟩
  | exact DW.Lt.each (by dlt)
  | exact DW.Lt.each (x := zD _) ⟨by widx, by widx, by widx, by widx⟩
  | refine List.forall_mem_cons.2 ⟨by widx, ?_⟩)

theorem not_zero_iff {n : Word} : (n ≠ 0#64) ↔ n.toNat ≠ 0 := ⟨fun h e => h (BitVec.eq_of_toNat_eq e), fun h e => h (by rw [e]; rfl)⟩

/-- Whether a loop goes on, and whether it is over. -/
theorem more_on {V : Nat → Word} {a b : W .mask} {n : Word} (h : V a.id = maskOf (decide (n ≠ 0#64))) (h' : V b.id = ~~~(V a.id)) :
    ((V a.id).getLsbD 0 = decide (n ≠ 0#64)) ∧ ((V b.id).getLsbD 0 = decide (n = 0#64)) := by
  rw [h', h, maskOf_not_eq, maskOf_getLsbD_zero, maskOf_getLsbD_zero]
  exact ⟨rfl, by by_cases e : n = 0#64 <;> simp [e]⟩

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem pow2M_bwp {one d : W .u64} (ho : one.id < n) (hd : d.id < n) (h1 : V one.id = 1#64) :
    SemBWP mem sponge CallOk V g gVal n es (pow2M one d) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = pow2W (V d.id)) := by
  unfold pow2M
  mstep m0 hm0; mstep b0 hb0; mstep c0 hc0
  refine (SemBWP.of_semWP (wp_shlW (by widx))).step ?_; intro s0 _ _ _ ⟨_, _, _, hs0⟩
  mstep x0 hx0
  mstep m1 hm1; mstep b1 hb1; mstep c1 hc1
  refine (SemBWP.of_semWP (wp_shlW (by widx))).step ?_; intro s1 _ _ _ ⟨_, _, _, hs1⟩
  mstep x1 hx1
  mstep m2 hm2; mstep b2 hb2; mstep c2 hc2
  refine (SemBWP.of_semWP (wp_shlW (by widx))).step ?_; intro s2 _ _ _ ⟨_, _, _, hs2⟩
  mstep x2 hx2
  mstep m3 hm3; mstep b3 hb3; mstep c3 hc3
  refine (SemBWP.of_semWP (wp_shlW (by widx))).step ?_; intro s3 _ _ _ ⟨_, _, _, hs3⟩
  mstep x3 hx3
  mstep m4 hm4; mstep b4 hb4; mstep c4 hc4
  refine (SemBWP.of_semWP (wp_shlW (by widx))).step ?_; intro s4 _ _ _ ⟨_, _, _, hs4⟩
  mstep x4 hx4
  mstep m5 hm5; mstep b5 hb5; mstep c5 hc5
  refine (SemBWP.of_semWP (wp_shlW (by widx))).step ?_; intro s5 _ _ _ ⟨_, _, _, hs5⟩
  refine (SemBWP.of_semWP (wp_muxW (by widx) (by widx) (by widx))).weaken ?_
  intro x5 _ _ _ ⟨_, _, _, hx5⟩
  refine ⟨by omega, by widx, ?_⟩
  unfold pow2W
  simp only [hx5, hc5, hb5, hm5, hs5, hx4, hc4, hb4, hm4, hs4, hx3, hc3, hb3, hm3, hs3, hx2, hc2, hb2, hm2, hs2, hx1, hc1, hb1, hm1, hs1, hx0, hc0, hb0, hm0, hs0, h1, maskOf_getLsbD_zero, decide_eq_true_eq]
  rfl

end

#assert_std_axioms cellM_bwp atM_bwp keepM_bwp tagM_bwp pow2W_toNat pow2M_bwp called more_on

end PanZk.Zkvm.SolanaSquared.Sovereign.Book
