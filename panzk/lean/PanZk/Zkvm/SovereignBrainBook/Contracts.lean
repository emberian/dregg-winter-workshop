-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignBrainBook.Program
import PanZk.Zkvm.SovereignBook.Contracts
import PanZk.Zkvm.SolanaSquaredClosingSound
import PanZk.Zkvm.TransparentMachineIs

/-!
# What each region of the brain agent's book says

`brainBook` is the machine that verifies a proof (`TransparentMachine`, regions `0` to `8`) with the regions of an agent whose mind
is a brain (`9` to `26`). This file has the contract of each of the agent's regions, over the heap that the run read and the words
that the region was called with, and proves the ones that go through lists: `10`, `11` and `19` to `26`. The moves and the entry
are in `Moves.lean`, and `Step.lean` reads the contracts of the moves as moves of `Sovereign.step`.
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.BrainBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Fold (nameWords dgS)
open PanZk.Zkvm.SolanaSquared.Closing (Checked outOf)
open PanZk.Zkvm.Samasika.Book (Climb)
open PanZk.Zkvm.SolanaSquared.Sovereign.Book

set_option autoImplicit false
set_option maxRecDepth 4096

/-! ## The regions of the book, and that its first nine are the machine -/

theorem brainBook_ids : brainBook.srcs.map (·.regionId) = List.range 27 := by
  show (TransparentMachine.machineBook.srcs ++ _).map (·.regionId) = _
  rw [List.map_append, TransparentMachine.ids]
  simp only [List.map_cons, List.map_nil,
    show entrySrc.regionId = rEntry from TransparentRun.regionC_regionId _ _ _ _ _,
    show pathSrc.regionId = rPath from TransparentRun.regionC_regionId _ _ _ _ _,
    show beaconSrc.regionId = rBeacon from TransparentRun.regionC_regionId _ _ _ _ _,
    show mailSrc.regionId = rMail from TransparentRun.regionC_regionId _ _ _ _ _,
    show fundSrc.regionId = rFund from TransparentRun.regionC_regionId _ _ _ _ _,
    show cutSrc.regionId = rCut from TransparentRun.regionC_regionId _ _ _ _ _,
    show crankSrc.regionId = rCrank from TransparentRun.regionC_regionId _ _ _ _ _,
    show passSrc.regionId = rPass from TransparentRun.regionC_regionId _ _ _ _ _,
    show collectSrc.regionId = rCollect from TransparentRun.regionC_regionId _ _ _ _ _,
    show lapseSrc.regionId = rLapse from TransparentRun.regionC_regionId _ _ _ _ _,
    show lettersSrc.regionId = rLetters from TransparentRun.regionC_regionId _ _ _ _ _,
    show wordsSrc.regionId = rWords from TransparentRun.regionC_regionId _ _ _ _ _,
    show withoutSrc.regionId = rWithout from TransparentRun.regionC_regionId _ _ _ _ _,
    show capsSrc.regionId = rCaps from TransparentRun.regionC_regionId _ _ _ _ _,
    show amountsSrc.regionId = rAmounts from TransparentRun.regionC_regionId _ _ _ _ _,
    show vaultsCutSrc.regionId = rVaultsCut from TransparentRun.regionC_regionId _ _ _ _ _,
    show vaultsDebitSrc.regionId = rVaultsDebit from TransparentRun.regionC_regionId _ _ _ _ _,
    show aDuesSrc.regionId = rADues from TransparentRun.regionC_regionId _ _ _ _ _]
  rfl

theorem installed : TransparentMachine.IsMachine brainBook := by
  have h := TransparentMachine.has_of brainBook 27 (by decide) brainBook_ids
  exact ⟨h 0 _ rfl, h 1 _ rfl, h 2 _ rfl, h 3 _ rfl, h 4 _ rfl, h 5 _ rfl, h 6 _ rfl, h 7 _ rfl, h 8 _ rfl⟩

/-! ## Numbers that a word holds, with the other assets -/

structure FitsAssetCap (c : AssetCap) : Prop where
  reserve : c.reserve < lim
  cap : c.epochCap < lim

structure FitsAssetVault (v : AssetVault) : Prop where
  treasury : v.treasury < lim
  spent : v.spent < lim

structure FitsAssetDue (d : AssetDue) : Prop where
  last : d.last < word64
  deltas : ∀ x ∈ d.deltas, x.2 < lim

structure FitsTermsBrain (T : Terms) : Prop extends FitsTerms T where
  caps : ∀ c ∈ T.assetCaps, FitsAssetCap c

structure FitsBrain (T : Terms) (s : Agent Reflex) : Prop extends Fits T s where
  vaults : ∀ v ∈ s.assetVaults, FitsAssetVault v
  adues : ∀ d ∈ s.assetDues, FitsAssetDue d
  cutAssets : ∀ c, s.cut = some c →
    (∀ x ∈ c.assetSpent, x.2 < lim) ∧
    (∀ x ∈ c.assetBudgets, x.2 < lim) ∧
    c.assetPlaces ≤ T.room

/-- There is room for the payments of assets, with those that the cut may still make. -/
structure GoodAssets (T : Terms) (s : Agent Reflex) : Prop where
  adues : s.assetDues.length ≤ T.room
  cutA : ∀ c, s.cut = some c → s.assetDues.length + c.assetPlaces ≤ T.room

structure KnownTermsBrain (H : Comp) (Q : Asked) (T : Terms) : Prop where
  asked : TermsIn H Q T
  fits : FitsTermsBrain T

structure KnowsBrain (H : Comp) (Q : Asked) (T : Terms) (s : Agent Reflex) : Prop where
  asked : AgentIn H Q s
  fits : FitsBrain T s
  good : Good T s
  goodAssets : GoodAssets T s

/-! ## `pairD` injectivity and `pairDM_bwp` -/

theorem pairD_inj {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q) {a₁ b₁ a₂ b₂ : Dg}
    (q₁ : PairIn Q a₁ b₁) (q₂ : PairIn Q a₂ b₂) (e : pairD H a₁ b₁ = pairD H a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  unfold pairD at e
  by_cases z₁ : a₁ = Dg.zero ∧ b₁ = Dg.zero
  · rw [if_pos z₁] at e
    by_cases z₂ : a₂ = Dg.zero ∧ b₂ = Dg.zero
    · exact ⟨z₁.1.trans z₂.1.symm, z₁.2.trans z₂.2.symm⟩
    · rw [if_neg z₂] at e
      exact absurd e.symm (block_ne_zero nb (q₂ z₂))
  · rw [if_neg z₁] at e
    by_cases z₂ : a₂ = Dg.zero ∧ b₂ = Dg.zero
    · rw [if_pos z₂] at e
      exact absurd e (block_ne_zero nb (q₁ z₁))
    · rw [if_neg z₂] at e
      exact block_inj nb (q₁ z₁) (q₂ z₂) e

theorem pairDM_bwp {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (hs : IsComp H Q sponge) {zero : W .u64} {a b : DW}
    (hz : zero.id < n) (ha : a.Lt n) (hb : b.Lt n) (h0 : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g true n es (pairDM zero a b) (fun o n' _ =>
      n ≤ n' ∧ o.Lt n' ∧ o.v V = pairD H (a.v V) (b.v V) ∧ Q (a.v V) (b.v V)) := by
  unfold pairDM
  have zlt : (zD zero).Lt n := ⟨hz, hz, hz, hz⟩
  refine (eqDM_bwp ha zlt).step ?_
  intro za _ _ _ ⟨_, hza, hva⟩
  refine (eqDM_bwp (hb.mono (by omega)) (zlt.mono (by omega))).step ?_
  intro zb _ _ _ ⟨_, hzb, hvb⟩
  mstep both hboth
  refine (hashD_bwp hs (ha.mono (by omega)) (hb.mono (by omega))).step ?_
  intro h _ _ _ ⟨_, hh, hhv⟩
  refine (muxD_bwp (by widx) (zlt.mono (by omega)) hh).weaken ?_
  intro o _ _ _ ⟨_, ho, hvo⟩
  have zeq : (zD zero).v V = Dg.zero := by simp [DW.v, zD, h0]; rfl
  obtain ⟨heq, hq⟩ := hhv rfl
  refine ⟨by omega, ho, ?_, hq⟩
  rw [hvo, hboth, BitVec.getLsbD_and, hva, hvb, zeq, heq]
  unfold pairD
  by_cases ha0 : a.v V = Dg.zero <;> by_cases hb0 : b.v V = Dg.zero <;> simp [ha0, hb0, zeq]

/-! ## Pure list specs matching regions 19..26 -/

/-- First-match lookup in a list of `(asset, res, cap)` triples (`Terms.assetCaps` blocks). -/
def capsFind (target : Word) : List Dg → Bool × Word × Word
  | [] => (false, 0#64, 0#64)
  | r :: rs =>
    if r.a = target then (true, r.b, r.c) else capsFind target rs

/-- First-match lookup in a list of `(asset, val)` pairs (`amountsD` blocks). -/
def amountsFind (target : Word) : List Dg → Bool × Word
  | [] => (false, 0#64)
  | r :: rs =>
    if r.a = target then (true, r.b) else amountsFind target rs

/-- Accumulator step of `brainCapsProg`. -/
def capsStep (target : Word) : Bool → Word → Word → List Dg → Word × Word
  | _, res, cap, [] => (cap, res)
  | found, res, cap, r :: rs =>
    let take := r.a = target ∧ found = false
    capsStep target (if take then true else found) (if take then r.b else res) (if take then r.c else cap) rs

theorem capsStep_cons (target : Word) (found : Bool) (res cap : Word) (r : Dg) (rs : List Dg) :
    capsStep target found res cap (r :: rs) = capsStep target (if r.a = target ∧ found = false then true else found)
      (if r.a = target ∧ found = false then r.b else res) (if r.a = target ∧ found = false then r.c else cap) rs := rfl

theorem capsStep_true (target : Word) (res cap : Word) :
    ∀ rs, capsStep target true res cap rs = (cap, res)
  | [] => rfl
  | _ :: rs => by simp [capsStep, capsStep_true target res cap rs]

theorem capsStep_false (target : Word) (res cap : Word) :
    ∀ rs, capsStep target false res cap rs =
      let x := capsFind target rs
      if x.1 then (x.2.2, x.2.1) else (cap, res)
  | [] => rfl
  | r :: rs => by
    simp only [capsStep, capsFind]
    by_cases h : r.a = target
    · simp [h, capsStep_true]
    · simp [h, capsStep_false target res cap rs]

/-- Accumulator step of `brainAmountsProg`. -/
def amountsStep (target : Word) : Bool → Word → List Dg → Word
  | _, val, [] => val
  | found, val, r :: rs =>
    let take := r.a = target ∧ found = false
    amountsStep target (if take then true else found) (if take then r.b else val) rs

theorem amountsStep_cons (target : Word) (found : Bool) (val : Word) (r : Dg) (rs : List Dg) :
    amountsStep target found val (r :: rs) = amountsStep target (if r.a = target ∧ found = false then true else found)
      (if r.a = target ∧ found = false then r.b else val) rs := rfl

theorem amountsStep_true (target : Word) (val : Word) :
    ∀ rs, amountsStep target true val rs = val
  | [] => rfl
  | _ :: rs => by simp [amountsStep, amountsStep_true target val rs]

theorem amountsStep_false (target : Word) (val : Word) :
    ∀ rs, amountsStep target false val rs =
      let x := amountsFind target rs
      if x.1 then x.2 else val
  | [] => rfl
  | r :: rs => by
    simp only [amountsStep, amountsFind]
    by_cases h : r.a = target
    · simp [h, amountsStep_true]
    · simp [h, amountsStep_false target val rs]

/-- Pure debit step of `brainVaultsDebitProg` on a list of vault blocks `⟨a, tr, sp, 0⟩`. -/
def debitRows (count a0 n0 a1 n1 : Word) : Bool → Bool → List Dg → Bool × Bool × List Dg × Prop
  | f0, f1, [] => (f0, f1, [], (count ≠ 0#64 → f0 = true) ∧ (count = 2#64 → f1 = true))
  | f0, f1, v :: vs =>
    let hit0 := count ≠ 0#64 ∧ v.a = a0 ∧ f0 = false
    let tr1 := if hit0 then v.b - n0 else v.b
    let sp1 := if hit0 then v.c + n0 else v.c
    let f0' := if hit0 then true else f0
    let hit1 := count = 2#64 ∧ v.a = a1 ∧ f1 = false
    let tr2 := if hit1 then tr1 - n1 else tr1
    let sp2 := if hit1 then sp1 + n1 else sp1
    let f1' := if hit1 then true else f1
    let rest := debitRows count a0 n0 a1 n1 f0' f1' vs
    (rest.1, rest.2.1, ⟨v.a, tr2, sp2, 0#64⟩ :: rest.2.2.1,
      (hit0 → n0.toNat ≤ v.b.toNat ∧ (v.c + n0).toNat < lim) ∧
      (hit1 → n1.toNat ≤ tr1.toNat ∧ (sp1 + n1).toNat < lim) ∧
      rest.2.2.2)

/-- Heap slice of `n` word cells starting at `a0`. -/
def heapWords (mem : Heap) (a0 : Word) (n : Nat) : List Word :=
  (List.range n).map fun i => (mem (a0 + w64 i)).1

theorem heapWords_zero (mem : Heap) (a0 : Word) : heapWords mem a0 0 = [] := rfl

theorem heapWords_succ (mem : Heap) (a0 : Word) (j : Nat) :
    heapWords mem a0 (j + 1) = (mem a0).1 :: heapWords mem (a0 + 1#64) j := by
  unfold heapWords
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp [w64]
  · refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_def]
    have e : a0 + w64 (i + 1) = a0 + 1#64 + w64 i := by
      rw [show w64 (i + 1) = 1#64 + w64 i from by rw [show (1#64 : Word) = w64 1 from rfl, Book.w64_add, Nat.add_comm], BitVec.add_assoc]
    rw [e]

theorem heapWords_length (mem : Heap) (a0 : Word) (n : Nat) : (heapWords mem a0 n).length = n := by
  simp [heapWords]

theorem getD_eq_ite_lt (ws : List Word) (k : Nat) :
    (if k < ws.length then ws[k]?.getD 0#64 else 0#64) = ws.getD k 0#64 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : k < ws.length
  · simp [h]
  · simp [h, List.getElem?_eq_none (Nat.le_of_not_lt h)]

/-- Heap slice of `n` 4-word `Dg` blocks starting at cell `a0` (stride 2 cells per block). -/
def heapDgs (mem : Heap) (a0 : Word) (n : Nat) : List Dg :=
  (List.range n).map fun i => recAt mem (a0 + w64 (2 * i))

theorem heapDgs_zero (mem : Heap) (a0 : Word) : heapDgs mem a0 0 = [] := rfl

theorem heapDgs_succ (mem : Heap) (a0 : Word) (j : Nat) :
    heapDgs mem a0 (j + 1) = recAt mem a0 :: heapDgs mem (a0 + 2#64) j := by
  unfold heapDgs
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp [w64]
  · refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_def]
    have e : a0 + w64 (2 * (i + 1)) = a0 + 2#64 + w64 (2 * i) := by
      rw [show w64 (2 * (i + 1)) = 2#64 + w64 (2 * i) from by
        rw [show (2#64 : Word) = w64 2 from rfl, Book.w64_add]; congr 1; omega, BitVec.add_assoc]
    rw [e]

theorem heapDgs_length (mem : Heap) (a0 : Word) (n : Nat) : (heapDgs mem a0 n).length = n := by
  simp [heapDgs]

/-! ## Region contracts (`9..26`) -/

section Contracts

variable (H : Comp) (Q : Asked) (CallOk : SRec → Prop)

/-- `10`: `brain_path`. -/
def brainPathC : RegionContract := fun _ _ n cs _ =>
  Climb H Q n.toNat (cs.getD 0 0#64).toNat (dgAt cs 1) (dgAt cs 5)

/-- `11`: `brain_beacon`. -/
def brainBeaconC : RegionContract := fun mem _ n cs _ =>
  ∀ j : Nat, w64 j = cs.getD 0 0#64 →
    ∃ rs xs : List Dg, rs.length = n.toNat ∧
      ChainIn H Q (dgAt cs 2) rs ∧ chainFrom H (dgAt cs 2) rs = termD mem 3 ∧
      ChainIn H Q (dgAt cs 6) xs ∧ chainFrom H (dgAt cs 6) xs = cellD mem cDraw ∧
      OpensFrom H Q (termD mem 2).b.toNat (cs.getD 1 0#64).toNat j rs xs

/-- `20`: `brain_words` (pinned to the exact heap slice `heapWords mem a0 n.toNat` so repeated
lookups at `k = 0, 1, 2` on the same `(a0, n)` refer to the same word list). -/
def brainWordsC : RegionContract := fun mem a0 n cs ret =>
  let ws := heapWords mem a0 n.toNat
  ChainIn H Q (dgAt cs 2) (ws.map wordB) ∧
  chainFrom H (dgAt cs 2) (ws.map wordB) = dgAt cs 6 ∧
  ret = if (cs.getD 0 0#64).toNat < n.toNat then ws[(cs.getD 0 0#64).toNat]?.getD 0#64 else cs.getD 1 0#64

/-- `21`: `brain_without`. -/
def brainWithoutC : RegionContract := withoutC H Q

/-- Opened letter row in `brain_letters`. -/
structure BrainLetterW where
  from_ : Dg
  hi : Dg
  words : List Word

def BrainLetterW.dg (H : Comp) (x : BrainLetterW) : Dg :=
  chain H [x.from_, x.hi, chain H (x.words.map wordB)]

/-- `19`: `brain_letters`. -/
def brainLettersC : RegionContract := fun mem _ n cs _ =>
  ∃ ls : List BrainLetterW, ls.length = n.toNat ∧
    (∀ l ∈ ls, ChainIn H Q Dg.zero (l.words.map wordB) ∧
      ChainIn H Q Dg.zero [l.from_, l.hi, chain H (l.words.map wordB)]) ∧
    ChainIn H Q (dgAt cs 2) (ls.map (BrainLetterW.dg H)) ∧
    chainFrom H (dgAt cs 2) (ls.map (BrainLetterW.dg H)) = cellD mem (cX 2) ∧
    (cs.getD 0 0#64 = 0#64 → match ls with
      | [] => cellD mem cObsSender = Dg.zero ∧ cellD mem cObsWords = Dg.zero
      | l :: _ => cellD mem cObsSender = l.from_ ∧
          cellD mem cObsWords = ⟨cs.getD 1 0#64, l.words.getD 0 0#64, l.words.getD 1 0#64, l.words.getD 2 0#64⟩)

/-- `22`: `brain_caps` (pinned to exact heap slice `heapDgs mem a0 n.toNat`). -/
def brainCapsC : RegionContract := fun mem a0 n cs ret =>
  ∀ f : Bool, cs.getD 1 0#64 = flag f →
    let rs := heapDgs mem a0 n.toNat
    (∀ r ∈ rs, r.d = 0#64) ∧
      ChainIn H Q (dgAt cs 4) rs ∧ chainFrom H (dgAt cs 4) rs = termD mem 4 ∧
      mem ret = capsStep (cs.getD 0 0#64) f (cs.getD 2 0#64) (cs.getD 3 0#64) rs

/-- `23`: `brain_amounts` (pinned to exact heap slice `heapDgs mem a0 n.toNat`). -/
def brainAmountsC : RegionContract := fun mem a0 n cs ret =>
  ∀ f : Bool, cs.getD 1 0#64 = flag f →
    let rs := heapDgs mem a0 n.toNat
    (∀ r ∈ rs, r.c = 0#64 ∧ r.d = 0#64) ∧
      ChainIn H Q (dgAt cs 3) rs ∧ chainFrom H (dgAt cs 3) rs = dgAt cs 7 ∧
      ret = amountsStep (cs.getD 0 0#64) f (cs.getD 2 0#64) rs

/-- `24`: `brain_vaults_cut`. -/
def brainVaultsCutC : RegionContract := fun mem _ n cs _ =>
  let keepEp := cs.getD 0 0#64 ≠ 0#64
  ∃ vs : List Dg, vs.length = n.toNat ∧ (∀ v ∈ vs, v.d = 0#64) ∧
    ChainIn H Q (dgAt cs 1) vs ∧ chainFrom H (dgAt cs 1) vs = cellD mem cOldVaults ∧
    ChainIn H Q (dgAt cs 5) (vs.map fun v => ⟨v.a, v.b, if keepEp then v.c else 0#64, 0#64⟩) ∧
    chainFrom H (dgAt cs 5) (vs.map fun v => ⟨v.a, v.b, if keepEp then v.c else 0#64, 0#64⟩) = cellD mem cNewVaults ∧
    ChainIn H Q (dgAt cs 9) (vs.map fun v => ⟨v.a, if keepEp then v.c else 0#64, 0#64, 0#64⟩) ∧
    chainFrom H (dgAt cs 9) (vs.map fun v => ⟨v.a, if keepEp then v.c else 0#64, 0#64, 0#64⟩) = cellD mem cCutASpent ∧
    ChainIn H Q (dgAt cs 13) (vs.map fun v => ⟨v.a, v.b, 0#64, 0#64⟩) ∧
    chainFrom H (dgAt cs 13) (vs.map fun v => ⟨v.a, v.b, 0#64, 0#64⟩) = cellD mem cCutABudgets

/-- `25`: `brain_vaults_debit`. -/
def brainVaultsDebitC : RegionContract := fun mem _ n cs _ =>
  ∀ f0 f1 : Bool, cs.getD 5 0#64 = flag f0 → cs.getD 6 0#64 = flag f1 →
    ∃ vs : List Dg, vs.length = n.toNat ∧ (∀ v ∈ vs, v.d = 0#64) ∧
      let d := debitRows (cs.getD 0 0#64) (cs.getD 1 0#64) (cs.getD 2 0#64) (cs.getD 3 0#64) (cs.getD 4 0#64) f0 f1 vs
      ChainIn H Q (dgAt cs 7) vs ∧ chainFrom H (dgAt cs 7) vs = cellD mem cOldVaults ∧
      ChainIn H Q (dgAt cs 11) d.2.2.1 ∧ chainFrom H (dgAt cs 11) d.2.2.1 = cellD mem cNewVaults ∧
      d.2.2.2

/-- `26`: `brain_adues`. -/
def brainADuesC : RegionContract := fun mem _ n cs _ =>
  ∃ xs : List Dg, xs.length = n.toNat ∧
    ChainIn H Q (dgAt cs 0) xs ∧ chainFrom H (dgAt cs 0) xs = cellD mem cOldADues

/-- `14`: multi-asset-aware `brain_cut`. -/
def brainCutC (mem : Heap) : Prop :=
  let at_ := cellD mem cAt; let t0 := termD mem 0; let t1 := termD mem 1
  let o0 := oldD mem 0; let o1 := oldD mem 1; let o2 := oldD mem 2; let n0 := newD mem 0
  let sameEp := n0.b = o0.b
  let used := if sameEp then o0.c else 0#64
  let own := if o1.a ≠ 0#64 then 0#64 else t1.a
  let due := o2.a ≠ 0#64 ∧ o2.b.toNat ≤ at_.b.toNat
  let adLen := (cellD mem cADuesArg).b
  let c3 := pairD H (cellD mem cCutASpent) (cellD mem cCutABudgets)
  let c : List Dg :=
    [⟨at_.b, if due then 1#64 else 0#64, if o1.a ≠ 0#64 then o1.b else t1.a, o0.a - own⟩,
     ⟨if t1.b.toNat < o1.c.toNat then 0#64 else t1.b - o1.c,
      if t1.b.toNat < adLen.toNat then 0#64 else t1.b - adLen, 0#64, 0#64⟩,
     oldD mem 5, c3]
  at_.b.toNat < lim ∧ (at_.b + 1#64).toNat < (pow2W (termD mem 2).b).toNat ∧
    at_.d = 0#64 ∧ oldD mem 6 = Dg.zero ∧
    (n0.b.toNat * t0.d.toNat ≤ at_.b.toNat ∧ at_.b.toNat - n0.b.toNat * t0.d.toNat < t0.d.toNat) ∧
    (pairD H (cellD mem cOldVaults) (cellD mem cOldADues) = oldD mem 9 ∧
      Q (cellD mem cOldVaults) (cellD mem cOldADues)) ∧
    (∃ vs : List Dg, (∀ v ∈ vs, v.d = 0#64) ∧
      ChainIn H Q Dg.zero vs ∧ chain H vs = cellD mem cOldVaults ∧
      ChainIn H Q Dg.zero (vs.map fun v => ⟨v.a, v.b, if sameEp then v.c else 0#64, 0#64⟩) ∧
      chain H (vs.map fun v => ⟨v.a, v.b, if sameEp then v.c else 0#64, 0#64⟩) = cellD mem cNewVaults ∧
      ChainIn H Q Dg.zero (vs.map fun v => ⟨v.a, if sameEp then v.c else 0#64, 0#64, 0#64⟩) ∧
      chain H (vs.map fun v => ⟨v.a, if sameEp then v.c else 0#64, 0#64, 0#64⟩) = cellD mem cCutASpent ∧
      ChainIn H Q Dg.zero (vs.map fun v => ⟨v.a, v.b, 0#64, 0#64⟩) ∧
      chain H (vs.map fun v => ⟨v.a, v.b, 0#64, 0#64⟩) = cellD mem cCutABudgets) ∧
    (∃ ads : List Dg, ads.length = adLen.toNat ∧ ChainIn H Q Dg.zero ads ∧ chain H ads = cellD mem cOldADues) ∧
    (newD mem 9 = pairD H (cellD mem cNewVaults) (cellD mem cOldADues) ∧
      Q (cellD mem cNewVaults) (cellD mem cOldADues)) ∧
    Q (cellD mem cCutASpent) (cellD mem cCutABudgets) ∧
    (o1.a = 0#64 → due ∧ t1.a ≠ 0#64 ∧ own.toNat ≤ o0.a.toNat ∧ (used + own).toNat ≤ t0.c.toNat ∧ t0.b.toNat ≤ (o0.a - own).toNat) ∧
    ChainIn H Q Dg.zero c ∧ newD mem 6 = chain H c ∧ n0 = ⟨o0.a - own, n0.b, used + own, o0.d⟩ ∧
    newD mem 1 = ⟨0#64, 0#64, o1.c, o1.d⟩ ∧ newD mem 5 = Dg.zero ∧ Keep mem [2, 3, 4, 7, 8]

/-- The words that a payment of `n` of the asset `a` has to be within, where `s` of the asset is spent in this epoch and `b` is
there: the region's own test of one leg, with the asset's cap and reserve looked up in the terms' rows `caps`. -/
def LegWords (caps : List Dg) (a n s b : Word) : Prop :=
  a ≠ 0#64 ∧ n ≠ 0#64 ∧ n.toNat < lim ∧ n.toNat ≤ b.toNat ∧
    (s + n).toNat ≤ (capsStep a false 0#64 0#64 caps).1.toNat ∧
    (capsStep a false 0#64 0#64 caps).2.toNat ≤ (b - n).toNat

instance (caps : List Dg) (a n s b : Word) : Decidable (LegWords caps a n s b) := by unfold LegWords; infer_instance

/-- The test of a payment of one asset (`count = 1`) or of two. A second leg of the same asset sees what the first left. -/
def PayWords (caps aSp aBg : List Dg) (count a0 n0 a1 n1 places : Word) : Prop :=
  LegWords caps a0 n0 (amountsStep a0 false 0#64 aSp) (amountsStep a0 false 0#64 aBg) ∧
    (count = 1#64 ∨ LegWords caps a1 n1
      (if a1 = a0 then amountsStep a0 false 0#64 aSp + n0 else amountsStep a1 false 0#64 aSp)
      (if a1 = a0 then amountsStep a0 false 0#64 aBg - n0 else amountsStep a1 false 0#64 aBg)) ∧
    (if count = 2#64 ∧ a1 = a0 then n0 + n1 else n0).toNat < lim ∧
    (if count = 2#64 ∧ ¬ a1 = a0 then 2 else 1) ≤ places.toNat

/-- What the crank opens before it looks at the brain's proof: the cut, the time, the draw, the seed's blocks, the brain's name,
the memory before and the letters of the cut. -/
structure CrankOpens (mem : Heap) (terms : Dg) : Prop where
  slot : (cellD mem cAt).b.toNat < lim
  cutIn : ChainIn H Q Dg.zero [cellD mem (cX 0), cellD mem (cX 1), cellD mem (cX 2), cellD mem (cX 3)]
  cut : chain H [cellD mem (cX 0), cellD mem (cX 1), cellD mem (cX 2), cellD mem (cX 3)] = oldD mem 6
  early : ((cellD mem (cX 0)).a + 2#64).toNat ≤ (cellD mem cAt).b.toNat
  late : (cellD mem cAt).b.toNat ≤ ((cellD mem (cX 0)).a + (termD mem 1).d).toNat
  draw : ∃ rs xs : List Dg, rs ≠ [] ∧ ChainIn H Q Dg.zero rs ∧ chain H rs = termD mem 3 ∧
    ChainIn H Q Dg.zero xs ∧ chain H xs = cellD mem cDraw ∧
    OpensFrom H Q (termD mem 2).b.toNat ((cellD mem (cX 0)).a + 1#64).toNat 0 rs xs
  seedIn : ChainIn H Q Dg.zero (seedCells mem terms)
  brain : cellD mem cBrainDesc ≠ Dg.zero
  mindIn : ChainIn H Q Dg.zero [tagD 2 0 0, cellD mem cBrainDesc, Dg.zero]
  mind : chain H [tagD 2 0 0, cellD mem cBrainDesc, Dg.zero] = oldD mem 3
  short : (cellD mem cBrainPtr).d.toNat ≤ 2
  mem0 : (cellD mem cBrainPtr).d = 0#64 → (cellD mem cBrainPtr).b = 0#64 ∧ (cellD mem cBrainPtr).c = 0#64 ∧ oldD mem 4 = Dg.zero
  mem1 : (cellD mem cBrainPtr).d = 1#64 → (cellD mem cBrainPtr).c = 0#64 ∧ Q Dg.zero (wordB (cellD mem cBrainPtr).b) ∧
    H Dg.zero (wordB (cellD mem cBrainPtr).b) = oldD mem 4
  mem2 : (cellD mem cBrainPtr).d = 2#64 → Q Dg.zero (wordB (cellD mem cBrainPtr).b) ∧
    Q (H Dg.zero (wordB (cellD mem cBrainPtr).b)) (wordB (cellD mem cBrainPtr).c) ∧
    H (H Dg.zero (wordB (cellD mem cBrainPtr).b)) (wordB (cellD mem cBrainPtr).c) = oldD mem 4
  letters : ∃ ls : List BrainLetterW,
    (∀ l ∈ ls, ChainIn H Q Dg.zero (l.words.map wordB) ∧
      ChainIn H Q Dg.zero [l.from_, l.hi, chain H (l.words.map wordB)]) ∧
    ChainIn H Q Dg.zero (ls.map (BrainLetterW.dg H)) ∧
    chain H (ls.map (BrainLetterW.dg H)) = cellD mem (cX 2) ∧
    (cellD mem cObsWords).a = w64 ls.length ∧
    match ls with
    | [] => cellD mem cObsSender = Dg.zero ∧ cellD mem cObsWords = Dg.zero
    | l :: _ => cellD mem cObsSender = l.from_ ∧
        cellD mem cObsWords = ⟨w64 ls.length, l.words.getD 0 0#64, l.words.getD 1 0#64, l.words.getD 2 0#64⟩
  obsIn : Q (cellD mem (cX 2)) (cellD mem cDraw)

/-- The words that the brain's proof was given, in its out record `S`: the agent, its memory, the cut, the first letter and the
seed (`seed`). -/
structure CrankAsked (mem : Heap) (obsRoot obsSender obsWords seed : Dg) (S : Nat → Word) : Prop where
  me : dgS S (nameWords + 0) = cellD mem cMe
  memory : dgS S (nameWords + 4) = oldD mem 4
  episode : S (nameWords + 8) = (oldD mem 0).d
  slot : S (nameWords + 9) = (cellD mem (cX 0)).a
  budget : S (nameWords + 10) = (cellD mem (cX 0)).d
  spent : S (nameWords + 11) = (oldD mem 0).c
  root : dgS S (nameWords + 12) = obsRoot
  count : S (nameWords + 16) = obsWords.a
  sender : dgS S (nameWords + 17) = obsSender
  word0 : S (nameWords + 21) = obsWords.b
  word1 : S (nameWords + 22) = obsWords.c
  word2 : S (nameWords + 23) = obsWords.d
  mem0 : S (nameWords + 24) = (cellD mem cBrainPtr).b
  mem1 : S (nameWords + 25) = (cellD mem cBrainPtr).c
  seed : dgS S (nameWords + 44) = seed

/-- Whether the brain's payment of lamports is within what the terms and the cut allow. -/
def NativeOk (mem : Heap) (S : Nat → Word) : Prop :=
  (S (nameWords + 29) = 1#64 ∨ S (nameWords + 29) = 2#64 ∨ S (nameWords + 29) = 7#64) ∧ S (nameWords + 34) ≠ 0#64 ∧
    (S (nameWords + 34)).toNat ≤ (cellD mem (cX 0)).d.toNat ∧
    ((oldD mem 0).c + S (nameWords + 34)).toNat ≤ (termD mem 0).c.toNat ∧
    (termD mem 0).b.toNat ≤ ((cellD mem (cX 0)).d - S (nameWords + 34)).toNat ∧ (cellD mem (cX 1)).a ≠ 0#64

instance (mem : Heap) (S : Nat → Word) : Decidable (NativeOk mem S) := by unfold NativeOk; infer_instance

/-- The number of words of memory that are kept. -/
def keptWords (mem : Heap) (S : Nat → Word) : Word :=
  let two := if (S (nameWords + 26)).toNat < 2 then S (nameWords + 26) else 2#64
  if two.toNat < (termD mem 1).c.toNat then two else (termD mem 1).c

/-- The blocks of the brain's payment of lamports, or of a call that it pays for. -/
def nativeDue (mem : Heap) (S : Nat → Word) : List Dg :=
  [⟨if S (nameWords + 29) = 1#64 then 0#64 else if S (nameWords + 29) = 2#64 then 1#64 else 3#64, S (nameWords + 34),
     (cellD mem (cX 0)).a + (termD mem 1).d, 0#64⟩,
   dgS S (nameWords + 30), Dg.zero, if S (nameWords + 29) = 7#64 then ⟨(oldD mem 0).d, 0#64, 1#64, 0#64⟩ else Dg.zero]

/-- What the brain's words make of the agent's memory, numbers, payments of lamports, wakeup and next mind. -/
structure CrankNative (mem : Heap) (S : Nat → Word) : Prop where
  word0 : Q Dg.zero (wordB (S (nameWords + 27)))
  word1 : Q (H Dg.zero (wordB (S (nameWords + 27)))) (wordB (S (nameWords + 28)))
  memory : newD mem 4 = if keptWords mem S = 0#64 then Dg.zero else if keptWords mem S = 1#64 then H Dg.zero (wordB (S (nameWords + 27)))
    else H (H Dg.zero (wordB (S (nameWords + 27)))) (wordB (S (nameWords + 28)))
  dueIn : ChainIn H Q Dg.zero (nativeDue mem S)
  duesIn : Q (oldD mem 7) (chain H (nativeDue mem S))
  dues : newD mem 7 = if NativeOk mem S then H (oldD mem 7) (chain H (nativeDue mem S)) else oldD mem 7
  episode : ((oldD mem 0).d + 1#64).toNat < lim
  numbers : newD mem 0 = ⟨(oldD mem 0).a - (if NativeOk mem S then S (nameWords + 34) else 0#64), (oldD mem 0).b,
    (oldD mem 0).c + (if NativeOk mem S then S (nameWords + 34) else 0#64), (oldD mem 0).d + 1#64⟩
  counts : newD mem 1 = ⟨(oldD mem 1).a, (oldD mem 1).b, (oldD mem 1).c + (if NativeOk mem S then 1#64 else 0#64), (oldD mem 1).d⟩
  wake : newD mem 2 = if S (nameWords + 29) = 4#64 then
      ⟨1#64, (cellD mem (cX 0)).a + (if (S (nameWords + 34)).toNat < 0x100000000 then S (nameWords + 34) else 0x100000000#64), 0#64, 0#64⟩
    else if (cellD mem (cX 0)).b ≠ 0#64 then Dg.zero else oldD mem 2
  nextIn : Q (dgS S (nameWords + 30)) ⟨0#64, 0#64, 0#64, (cellD mem (cX 0)).a + (termD mem 2).a⟩
  next : newD mem 8 = if S (nameWords + 29) = 5#64 then H (dgS S (nameWords + 30)) ⟨0#64, 0#64, 0#64, (cellD mem (cX 0)).a + (termD mem 2).a⟩
    else oldD mem 8

/-- The digest of a payment of assets to `to`, by the digest of its amounts. -/
def assetDueW (mem : Heap) (S : Nat → Word) (amounts : Dg) : List Dg :=
  [dgS S (nameWords + 35), ⟨0#64, 0#64, 0#64, (cellD mem (cX 0)).a + (termD mem 1).d⟩, amounts]

/-- The blocks of the two legs. -/
def leg0W (S : Nat → Word) : Dg := ⟨S (nameWords + 40), S (nameWords + 41), 0#64, 0#64⟩
def leg1W (S : Nat → Word) : Dg := ⟨S (nameWords + 42), S (nameWords + 43), 0#64, 0#64⟩

/-- The agent's payments of assets with the brain's: one for each asset. -/
def assetDuesW (mem : Heap) (S : Nat → Word) : Dg :=
  let old := cellD mem cOldADues
  if S (nameWords + 39) = 1#64 then H old (chain H (assetDueW mem S (H Dg.zero (leg0W S))))
  else if S (nameWords + 42) = S (nameWords + 40) then H old (chain H (assetDueW mem S (H (H Dg.zero (leg0W S)) (leg1W S))))
  else H (H old (chain H (assetDueW mem S (H Dg.zero (leg0W S))))) (chain H (assetDueW mem S (H Dg.zero (leg1W S))))

/-- What the brain's payment of assets does to the vaults and the payments that wait: `ok` says whether it is made, and it is made
exactly when the region's test holds (`PayWords`) of the terms' rows and of what the cut says is spent and there. -/
structure CrankPays (mem : Heap) (S : Nat → Word) (ok : Bool) : Prop where
  old : pairD H (cellD mem cOldVaults) (cellD mem cOldADues) = oldD mem 9 ∧ Q (cellD mem cOldVaults) (cellD mem cOldADues)
  cut : pairD H (cellD mem cCutASpent) (cellD mem cCutABudgets) = cellD mem (cX 3) ∧ Q (cellD mem cCutASpent) (cellD mem cCutABudgets)
  test : (S (nameWords + 39) = 1#64 ∨ S (nameWords + 39) = 2#64) → ∃ caps aSp aBg : List Dg,
    ChainIn H Q Dg.zero caps ∧ chain H caps = termD mem 4 ∧ ChainIn H Q Dg.zero aSp ∧ chain H aSp = cellD mem cCutASpent ∧
    ChainIn H Q Dg.zero aBg ∧ chain H aBg = cellD mem cCutABudgets ∧
    (ok = true ↔ PayWords caps aSp aBg (S (nameWords + 39)) (S (nameWords + 40)) (S (nameWords + 41)) (S (nameWords + 42)) (S (nameWords + 43))
      (cellD mem (cX 1)).b)
  none_ : ¬ (S (nameWords + 39) = 1#64 ∨ S (nameWords + 39) = 2#64) → ok = false
  vaults : ok = true → ∃ vs : List Dg, ChainIn H Q Dg.zero vs ∧ chain H vs = cellD mem cOldVaults ∧
    ChainIn H Q Dg.zero (debitRows (S (nameWords + 39)) (S (nameWords + 40)) (S (nameWords + 41)) (S (nameWords + 42)) (S (nameWords + 43)) false false vs).2.2.1 ∧
    chain H (debitRows (S (nameWords + 39)) (S (nameWords + 40)) (S (nameWords + 41)) (S (nameWords + 42)) (S (nameWords + 43)) false false vs).2.2.1 =
      cellD mem cNewVaults ∧
    (debitRows (S (nameWords + 39)) (S (nameWords + 40)) (S (nameWords + 41)) (S (nameWords + 42)) (S (nameWords + 43)) false false vs).2.2.2
  leg0 : Q Dg.zero (leg0W S)
  leg01 : Q (H Dg.zero (leg0W S)) (leg1W S)
  leg1 : Q Dg.zero (leg1W S)
  dueIn0 : ChainIn H Q Dg.zero (assetDueW mem S (H Dg.zero (leg0W S)))
  dueIn01 : ChainIn H Q Dg.zero (assetDueW mem S (H (H Dg.zero (leg0W S)) (leg1W S)))
  dueIn1 : ChainIn H Q Dg.zero (assetDueW mem S (H Dg.zero (leg1W S)))
  dues0 : Q (cellD mem cOldADues) (chain H (assetDueW mem S (H Dg.zero (leg0W S))))
  dues01 : Q (cellD mem cOldADues) (chain H (assetDueW mem S (H (H Dg.zero (leg0W S)) (leg1W S))))
  dues1 : Q (H (cellD mem cOldADues) (chain H (assetDueW mem S (H Dg.zero (leg0W S))))) (chain H (assetDueW mem S (H Dg.zero (leg1W S))))
  newIn : Q (cellD mem cNewVaults) (assetDuesW H mem S)
  new : newD mem 9 = if ok = true then pairD H (cellD mem cNewVaults) (assetDuesW H mem S) else oldD mem 9

/-- `15`: a crank whose thought is a brain's, by its proof. -/
structure brainCrankC (mem : Heap) (terms : Dg) : Prop where
  opens : CrankOpens H Q mem terms
  base : 0 < (cellD mem cBrainPtr).a.toNat
  checked : Checked CallOk mem (cellD mem cBrainPtr).a (cellD mem cBrainDesc)
  asked : CrankAsked mem (H (cellD mem (cX 2)) (cellD mem cDraw)) (cellD mem cObsSender) (cellD mem cObsWords)
    (chain H (seedCells mem terms)) (outOf mem (cellD mem cBrainPtr).a)
  native : CrankNative H Q mem (outOf mem (cellD mem cBrainPtr).a)
  pays : ∃ ok, CrankPays H Q mem (outOf mem (cellD mem cBrainPtr).a) ok
  done : newD mem 6 = Dg.zero
  gain : (cellD mem cAt).d = 0#64 - (cellD mem (cX 0)).c
  keep : Keep mem [3, 5]

/-- Dispatch contract for moves `12..18`. -/
def brainMoveC (mem : Heap) (terms : Dg) : Nat → Prop
  | 12 => mailC H Q mem
  | 13 => fundC mem
  | 14 => brainCutC H Q mem
  | 15 => brainCrankC H Q CallOk mem terms
  | 16 => passC H Q mem
  | 17 => collectC H Q mem
  | 18 => lapseC H Q mem
  | _ => False

/-- `9`: `brain_entry`. -/
def brainEntryC : RegionContract := fun mem _ _ cs ret =>
  ChainIn H Q Dg.zero (termCells mem) ∧ chain H (termCells mem) = dgAt cs 4 ∧
  ChainIn H Q Dg.zero (oldCells mem) ∧ chain H (oldCells mem) = dgAt cs 0 ∧
  ChainIn H Q Dg.zero (newCells mem) ∧
  brainMoveC H Q CallOk mem (dgAt cs 4) (cellD mem cAt).c.toNat ∧
  recAt mem (mem ret).1 = chain H (newCells mem) ∧
  (List.range 17).map (spineWord mem (mem ret).2) = legWords mem

/-- Region contract map for all regions `9..26` (regions `0..8` are `TransparentMachine` and hold `True`). -/
def brainContractAt (mem : Heap) (r : Nat) (a0 a1 : Word) (cs : List Word) (ret : Word) : Prop :=
  match r with
  | 9 => brainEntryC H Q CallOk mem a0 a1 cs ret
  | 10 => brainPathC H Q mem a0 a1 cs ret
  | 11 => brainBeaconC H Q mem a0 a1 cs ret
  | 12 => mailC H Q mem
  | 13 => fundC mem
  | 14 => brainCutC H Q mem
  | 15 => brainCrankC H Q CallOk mem (dgAt cs 0)
  | 16 => passC H Q mem
  | 17 => collectC H Q mem
  | 18 => lapseC H Q mem
  | 19 => brainLettersC H Q mem a0 a1 cs ret
  | 20 => brainWordsC H Q mem a0 a1 cs ret
  | 21 => brainWithoutC H Q mem a0 a1 cs ret
  | 22 => brainCapsC H Q mem a0 a1 cs ret
  | 23 => brainAmountsC H Q mem a0 a1 cs ret
  | 24 => brainVaultsCutC H Q mem a0 a1 cs ret
  | 25 => brainVaultsDebitC H Q mem a0 a1 cs ret
  | 26 => brainADuesC H Q mem a0 a1 cs ret
  | _ => True

/-- What is known of a call that was accepted: how it was derived, and that its region's contract holds. -/
def Known (sponge : SpongeRel) (mem : Heap) (r : SRec) : Prop :=
  BookSem brainBook mem sponge r ∧
  (r.status = 0#64 → brainContractAt H Q (BookSem brainBook mem sponge) mem r.region.toNat r.arg0 r.arg1 r.carry r.ret)

end Contracts

/-! ## `SemBWP` proofs for the ten helper regions (`10, 11, 19..26`) -/

section Helpers

variable {H : Comp} {Q : Asked} {sponge : SpongeRel} {mem : Heap} {V : Nat → Word} {es₁ : ESt}

theorem callKnownF {r : Nat} (hr : r < 2 ^ 64) {k a0 a1 f0 f1 ret : Word} {cs : List Word}
    (hk : k = BitVec.ofNat 64 r)
    (hc : Known H Q sponge mem ⟨k, a0, a1, f0, ret, f1, 0#64, cs⟩) :
    brainContractAt H Q (BookSem brainBook mem sponge) mem r a0 a1 cs ret := by
  have h := hc.2 rfl
  rw [hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr] at h
  exact h

theorem carried4B {V : Nat → Word} {cs : List Word} {m : Nat}
    (hvc : ∀ i < m, V (2 + i) = cs.getD i 0#64) (i : Nat) (h : i + 3 < m) :
    (dwAt (2 + i)).v V = dgAt cs i :=
  Dg.ext (hvc i (by omega)) (hvc (i + 1) (by omega)) (hvc (i + 2) (by omega)) (hvc (i + 3) (by omega))

theorem flag_eq_zero_iff {b : Bool} : (flag b = 0#64) ↔ b = false := by cases b <;> decide
theorem flag_ne_zero_iff {b : Bool} : (flag b ≠ 0#64) ↔ b = true := by cases b <;> decide

/-- A wire that is a word of a digest whose bound is known. -/
macro_rules | `(tactic| widx) => `(tactic| ((try dsimp only [dwAt, zD, W.toConsPtr, W.toHashPtr, W.fromConsPtr, W.fromHashPtr]); first
  | omega
  | exact Nat.lt_of_lt_of_le (DW.Lt.a (by assumption)) (by omega)
  | exact Nat.lt_of_lt_of_le (DW.Lt.b (by assumption)) (by omega)
  | exact Nat.lt_of_lt_of_le (DW.Lt.c (by assumption)) (by omega)
  | exact Nat.lt_of_lt_of_le (DW.Lt.d (by assumption)) (by omega)))

theorem zD_vB {V : Nat → Word} {z : W .u64} (h : V z.id = 0#64) : (zD z).v V = Dg.zero := by
  simp only [DW.v, zD, h]; rfl

set_option maxHeartbeats 1600000 in
theorem brainPath_bwp (hs : IsComp H Q sponge) {a0 a1 : Word} {cs : List Word}
    (e0 : V 0 = a0) (e1 : V 1 = a1) (hvc : ∀ i < 9, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge (Known H Q sponge mem) V ⟨11⟩ true 12 es₁ brainPathProg (fun r _ _ =>
      brainPathC H Q mem a0 a1 cs (V r.id)) := by
  have hi : V 2 = cs.getD 0 0#64 := hvc 0 (by decide)
  have hv : (dwAt 3).v V = dgAt cs 1 := carried4B hvc 1 (by decide)
  have hr : (dwAt 7).v V = dgAt cs 5 := carried4B hvc 5 (by decide)
  unfold brainPathProg; dsimp only
  mstep p hp; mstep n hn; mstep idx hidx
  change V idx.id = V 2 at hidx
  mstep zero h0; mstep one h1; mstep self hself; mstep more hm
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (readD_bwp (by widx)).step ?_; intro s _ _ _ ⟨_, _, _⟩
  mstep odd hodd
  refine (muxD_bwp (by widx) (by dlt) (by dlt)).step ?_; intro l _ _ _ ⟨_, _, hl⟩
  refine (muxD_bwp (by widx) (by dlt) (by dlt)).step ?_; intro r _ _ _ ⟨_, _, hr'⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with v' hv'
  mstep idx' hidx'; mstep p' hp'; mstep n' hn'
  refine (bwp_callNextW (by widx) (by widx) (by widx) (by cwires)).weaken ?_
  intro _ _ _ _ ⟨_, _, hcall, _⟩
  mstep last hlast
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  mstep u hreq
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_; intro _ _ _ _ ⟨_, hsame⟩
  refine .pure fun _ _ _ => ?_
  obtain ⟨on, off⟩ := more_on hm hlast
  rw [e1] at hn
  unfold brainPathC Climb
  rw [← hi, ← hv, ← hr]
  by_cases z : V n.id = 0#64
  · have t : (true && (V last.id).getLsbD 0) = true := by rw [off, z]; rfl
    exact ⟨[], by rw [← hn, z]; rfl, congrArg BitVec.toNat ((hidx.symm.trans (hreq t)).trans h0), hsame t⟩
  · have t : (true && (V more.id).getLsbD 0) = true := by rw [on]; simp [z]
    obtain ⟨ev', qv'⟩ := hv' t
    have ih := callKnownF (r := rPath) (by decide) hself (hcall t)
    change Climb H Q (V n'.id).toNat (V idx'.id).toNat (v'.v V) ((dwAt 7).v V) at ih
    obtain ⟨sibs, len, hp'⟩ := ih
    obtain ⟨j, hj, hj'⟩ := Samasika.Book.step_down z
    rw [hn', h1, hj'] at len
    have hbit : (V odd.id).getLsbD 0 = decide ((V 2).toNat % 2 = 1) := by
      rw [hodd, hidx, maskOf_getLsbD_zero, BitVec.getLsbD, Nat.testBit_zero]
    have hshr : (V idx'.id).toNat = (V 2).toNat / 2 := by
      rw [hidx', hidx, BitVec.toNat_ushiftRight]; rfl
    rw [hl, hr', hbit] at ev' qv'
    rw [ev', hshr] at hp'
    refine ⟨s.v V :: sibs, by rw [← hn, hj, List.length_cons, len], ?_⟩
    unfold Path
    by_cases m : (V 2).toNat % 2 = 1
    · simp only [m, decide_true, ite_true] at ev' qv' hp' ⊢; exact ⟨qv', hp'⟩
    · simp only [m, decide_false, Bool.false_eq_true, ite_false] at ev' qv' hp' ⊢; exact ⟨qv', hp'⟩

set_option maxHeartbeats 2400000 in
theorem brainBeacon_bwp (hs : IsComp H Q sponge) {a0 a1 : Word} {cs : List Word}
    (e0 : V 0 = a0) (e1 : V 1 = a1) (hvc : ∀ i < 10, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge (Known H Q sponge mem) V ⟨12⟩ true 13 es₁ brainBeaconProg (fun r _ _ =>
      brainBeaconC H Q mem a0 a1 cs (V r.id)) := by
  have cj : V 2 = cs.getD 0 0#64 := hvc 0 (by decide)
  have cs_ : V 3 = cs.getD 1 0#64 := hvc 1 (by decide)
  have cr : (dwAt 4).v V = dgAt cs 2 := carried4B hvc 2 (by decide)
  have cd : (dwAt 8).v V = dgAt cs 6 := carried4B hvc 6 (by decide)
  unfold brainBeaconProg; dsimp only
  mstep p hp; mstep n hn; mstep j hj; mstep s hs_
  change V j.id = V 2 at hj; change V s.id = V 3 at hs_
  mstep zero h0; mstep one h1; mstep kp hkp; mstep self hself; mstep more hm
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (readD_bwp (by widx)).step ?_; intro r_ _ _ _ ⟨_, _, _⟩
  refine (atM_bwp (by widx) _).step ?_; intro x _ _ _ ⟨_, _, _⟩
  refine (atM_bwp (by widx) _).step ?_; intro w _ _ _ ⟨_, _, _⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with roots' hroots
  bfrag hashD_bwp hs (by dlt) (by dlt) with draw' hdraw
  bfrag tagM_bwp _ (by widx) (by widx) with tg htg
  bfrag hashD_bwp hs (by dlt) (by dlt) with v hv
  bfrag cellM_bwp _ with t2 ht2
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).step ?_
  intro _ _ _ _ ⟨_, _, hpath, _⟩
  mstep p' hp'; mstep n' hn'; mstep j' hj'
  refine (bwp_callNextW (by widx) (by widx) (by widx) (by cwires)).weaken ?_
  intro _ _ _ _ ⟨_, _, hcall, _⟩
  mstep last hlast
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  bfrag cellM_bwp _ with t3 ht3
  refine (sameD_bwp (by dlt) (by dlt)).step ?_; intro _ _ _ _ ⟨_, hrEnd⟩
  bfrag cellM_bwp _ with d_ hd_
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_; intro _ _ _ _ ⟨_, hdEnd⟩
  refine .pure fun _ _ _ => ?_
  obtain ⟨on, off⟩ := more_on hm hlast
  rw [e1] at hn
  unfold brainBeaconC
  intro k hk
  rw [← cr, ← cd, ← cs_]
  by_cases z : V n.id = 0#64
  · have t : (true && (V last.id).getLsbD 0) = true := by rw [off, z]; rfl
    exact ⟨[], [], by rw [← hn, z]; rfl, trivial, (hrEnd t).trans (ht3 t), trivial, (hdEnd t).trans (hd_ t), trivial⟩
  · have t : (true && (V more.id).getLsbD 0) = true := by rw [on]; simp [z]
    obtain ⟨er, qr⟩ := hroots t
    obtain ⟨ed, qd⟩ := hdraw t
    obtain ⟨ev, qv⟩ := hv t
    have path_ := callKnownF (r := rPath) (by decide) hkp (hpath t)
    obtain ⟨rs, xs, len, q₁, e₁, q₂, e₂, op⟩ := callKnownF (r := rBeacon) (by decide) hself (hcall t) (k + 1) (by
      show w64 (k + 1) = V j'.id
      rw [hj', h1, hj, cj, ← hk]; exact (Book.w64_add k 1).symm)
    change rs.length = (V n'.id).toNat at len
    change ChainIn H Q (roots'.v V) _ at q₁
    change chainFrom H (roots'.v V) _ = _ at e₁
    change ChainIn H Q (draw'.v V) _ at q₂
    change chainFrom H (draw'.v V) _ = _ at e₂
    change OpensFrom H Q _ (V s.id).toNat _ rs xs at op
    obtain ⟨m, hm₁, hm₂⟩ := Samasika.Book.step_down z
    rw [hn', h1, hm₂] at len
    rw [er] at q₁ e₁
    rw [ed] at q₂ e₂
    have tblock : tg.v V = beaconBlock (V s.id).toNat k := by
      rw [htg, hj, cj, ← hk]; simp only [beaconBlock, tagD, w64_of_toNat]; rfl
    rw [tblock] at ev qv
    change Climb H Q (V t2.b.id).toNat (V s.id).toNat (v.v V) (r_.v V) at path_
    rw [ev, show V t2.b.id = (termD mem 2).b from congrArg Dg.b (ht2 t)] at path_
    rw [hs_] at op path_ qv
    exact ⟨r_.v V :: rs, x.v V :: xs, by rw [← hn, hm₁, List.length_cons, len], ⟨qr, q₁⟩, e₁, ⟨qd, q₂⟩, e₂, ⟨qv, path_, op⟩⟩

set_option maxHeartbeats 1600000 in
theorem brainWords_bwp (hs : IsComp H Q sponge) {a0 a1 : Word} {cs : List Word}
    (e0 : V 0 = a0) (e1 : V 1 = a1) (hvc : ∀ i < 10, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge (Known H Q sponge mem) V ⟨12⟩ true 13 es₁ brainWordsProg (fun r _ _ =>
      brainWordsC H Q mem a0 a1 cs (V r.id)) := by
  have ck : V 2 = cs.getD 0 0#64 := hvc 0 (by decide)
  have cv : V 3 = cs.getD 1 0#64 := hvc 1 (by decide)
  have ca : (dwAt 4).v V = dgAt cs 2 := carried4B hvc 2 (by decide)
  have cg : (dwAt 8).v V = dgAt cs 6 := carried4B hvc 6 (by decide)
  unfold brainWordsProg; dsimp only
  mstep p hp; mstep n hn; mstep k hk; mstep v hv
  change V k.id = V 2 at hk; change V v.id = V 3 at hv
  mstep zero h0; mstep one h1; mstep more hm
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  mstep c hc
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc ha
  bone (wp_isZeroW (by widx)) with here hh
  mstep v' hv'; mstep self hself; mstep p' hp'; mstep n' hn'; mstep k' hk'
  refine (bwp_callNextW (by widx) (by widx) (by widx) (by cwires)).weaken ?_
  intro r _ _ _ ⟨_, _, hcall, _⟩
  mstep last hl
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_; intro _ _ _ _ ⟨_, hend⟩
  refine (SemBWP.of_semWP (wp_muxW (by widx) (by widx) (by widx))).weaken ?_
  intro ret _ _ _ ⟨_, _, _, hret⟩
  obtain ⟨on, off⟩ := more_on hm hl
  rw [on] at hret; rw [e0] at hp; rw [e1] at hn
  unfold brainWordsC
  rw [← ck, ← cv, ← ca, ← cg]
  by_cases z : V n.id = 0#64
  · rw [z] at hn off hret
    have hn0 : a1.toNat = 0 := by rw [← hn]; rfl
    rw [hn0, heapWords_zero]
    refine ⟨trivial, hend (by rw [off]; rfl), ?_⟩
    rw [hret, hv]; simp
  · have t : (true && (V more.id).getLsbD 0) = true := by rw [on]; simp [z]
    obtain ⟨e, q⟩ := ha t
    obtain ⟨qs, es, rs⟩ := callKnownF (r := rWords) (by decide) hself (hcall t)
    change ChainIn H Q (acc.v V) ((heapWords mem (V p'.id) (V n'.id).toNat).map wordB) at qs
    change chainFrom H (acc.v V) ((heapWords mem (V p'.id) (V n'.id).toNat).map wordB) = (dwAt 8).v V at es
    change V r.id = if (V k'.id).toNat < (V n'.id).toNat then (heapWords mem (V p'.id) (V n'.id).toNat)[(V k'.id).toNat]?.getD 0#64 else V v'.id at rs
    obtain ⟨j, hj, hj'⟩ := Samasika.Book.step_down z
    have hna : a1.toNat = j + 1 := by rw [← hn, hj]
    rw [hna, heapWords_succ]
    rw [hp', hp] at qs es rs
    rw [hn', h1, hj'] at qs es rs
    have hc1 : V c.1.id = (mem a0).1 := (hc t).1.trans (by rw [show p.toConsPtr.id = p.id from rfl, hp])
    have block : DW.v V ⟨c.1, zero, zero, zero⟩ = wordB (mem a0).1 := by simp only [DW.v, hc1, h0]; rfl
    rw [block] at e q; rw [e] at qs es
    refine ⟨⟨q, qs⟩, es, ?_⟩
    rw [hret]
    simp only [z, ne_eq, not_false_eq_true, decide_true, ite_true]
    rw [rs, hk', h1, hv', hh, maskOf_getLsbD_zero, hk, hv, hc1]
    by_cases y : V 2 = 0#64
    · simp only [y, decide_true, ite_true]
      have : ¬ (0#64 - 1#64 : Word).toNat < j := by
        have := (V n.id).isLt
        rw [show (0#64 - 1#64 : Word).toNat = 18446744073709551615 from rfl]; omega
      rw [ite_eq_right this]; simp
    · obtain ⟨i, hi, hi'⟩ := Samasika.Book.step_down y
      rw [hi', hi]
      simp only [y, decide_false, Bool.false_eq_true, ite_false, List.getElem?_cons_succ, Nat.add_lt_add_iff_right]

set_option maxHeartbeats 2400000 in
theorem brainLetters_bwp (hs : IsComp H Q sponge) {a0 a1 : Word} {cs : List Word}
    (e0 : V 0 = a0) (e1 : V 1 = a1) (hvc : ∀ i < 10, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge (Known H Q sponge mem) V ⟨12⟩ true 13 es₁ brainLettersProg (fun r _ _ =>
      brainLettersC H Q mem a0 a1 cs (V r.id)) := by
  have cidx : V 2 = cs.getD 0 0#64 := hvc 0 (by decide)
  have ctot : V 3 = cs.getD 1 0#64 := hvc 1 (by decide)
  have cacc : (dwAt 4).v V = dgAt cs 2 := carried4B hvc 2 (by decide)
  unfold brainLettersProg; dsimp only
  mstep p hp; mstep n hn; mstep idx hidx; mstep total htot
  change V idx.id = V 2 at hidx; change V total.id = V 3 at htot
 
  mstep zero h0; mstep one h1; mstep two h2; mstep more hm
  bone (wp_isZeroW (by widx)) with isFirst hfirst
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (readD_bwp (by widx)).step ?_; intro from_ _ _ _ ⟨_, _, _⟩
  refine (atM_bwp (by widx) _).step ?_; intro hi _ _ _ ⟨_, _, _⟩
  refine (atM_bwp (by widx) _).step ?_; intro words _ _ _ ⟨_, _, _⟩
  refine (atM_bwp (by widx) _).step ?_; intro w _ _ _ ⟨_, _, _⟩
  refine (chainM_bwp hs _ (by dlt) (by dall)).step ?_; intro l _ _ _ ⟨_, _, hl⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc' hacc'
  mstep kw hkw
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).step ?_
  intro w0 _ _ _ ⟨_, _, hw0, _⟩
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).step ?_
  intro w1 _ _ _ ⟨_, _, hw1, _⟩
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).step ?_
  intro w2 _ _ _ ⟨_, _, hw2, _⟩
  bfrag cellM_bwp _ with obsS hobsS
  refine (sameD_bwp (by dlt) (by dlt)).step ?_; intro _ _ _ _ ⟨_, hsS⟩
  bfrag cellM_bwp _ with obsW hobsW
  refine (sameD_bwp (by dlt) (by dlt)).step ?_; intro _ _ _ _ ⟨_, hsW⟩
  refine .pure fun _ _ _ => ?_
  mstep self hself; mstep p' hp'; mstep n' hn'; mstep idx' hidx'
  refine (bwp_callNextW (by widx) (by widx) (by widx) (by cwires)).weaken ?_
  intro _ _ _ _ ⟨_, _, hcall, _⟩
  mstep last hlast
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  bfrag cellM_bwp _ with c2 hc2
  refine (sameD_bwp (by dlt) (by dlt)).step ?_; intro _ _ _ _ ⟨_, hc2s⟩
  refine bwp_withGuard_tail (by widx) fun _ _ _ _ _ => ?_
  bfrag cellM_bwp _ with obsS0 hobsS0
  refine (sameD_bwp (by dlt) (by dlt)).step ?_; intro _ _ _ _ ⟨_, hsS0⟩
  bfrag cellM_bwp _ with obsW0 hobsW0
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_; intro _ _ _ _ ⟨_, hsW0⟩
  refine .pure fun _ _ _ => ?_
  obtain ⟨on, off⟩ := more_on hm hlast
  rw [e1] at hn
  have zz := zD_vB h0
  unfold brainLettersC
  rw [← cidx, ← ctot, ← cacc]
  by_cases z : V n.id = 0#64
  · have t : (true && (V last.id).getLsbD 0) = true := by rw [off, z]; rfl
    refine ⟨[], by rw [← hn, z]; rfl, fun _ h => (nomatch h), trivial, (hc2s t).trans (hc2 t), fun iz => ?_⟩
    have t2 : (true && (V last.id).getLsbD 0 && (V isFirst.id).getLsbD 0) = true := by
      rw [t, hfirst, hidx, iz]; decide
    exact ⟨(hobsS0 t2).symm.trans ((hsS0 t2).trans zz), (hobsW0 t2).symm.trans ((hsW0 t2).trans zz)⟩
  · have t : (true && (V more.id).getLsbD 0) = true := by rw [on]; simp [z]
    obtain ⟨el, ql⟩ := hl t
    simp only [List.map_cons, List.map_nil, zz] at el ql
    obtain ⟨ea, qa⟩ := hacc' t
    obtain ⟨qw0, ew0, rw0⟩ := callKnownF (r := rWords) (by decide) hkw (hw0 t)
    change ChainIn H Q ((zD zero).v V) ((heapWords mem (V w.a.id) (V w.b.id).toNat).map wordB) at qw0
    change chainFrom H ((zD zero).v V) ((heapWords mem (V w.a.id) (V w.b.id).toNat).map wordB) = words.v V at ew0
    change V w0.id = if (V zero.id).toNat < (V w.b.id).toNat then (heapWords mem (V w.a.id) (V w.b.id).toNat)[(V zero.id).toNat]?.getD 0#64 else V zero.id at rw0
    rw [zz] at qw0 ew0
    obtain ⟨ls, lenL, eachL, qL, eL, _⟩ := callKnownF (r := rLetters) (by decide) hself (hcall t)
    change ls.length = (V n'.id).toNat at lenL
    change ChainIn H Q (acc'.v V) _ at qL
    change chainFrom H (acc'.v V) _ = _ at eL
    obtain ⟨j, hj, hj'⟩ := Samasika.Book.step_down z
    rw [hn', h1, hj'] at lenL
    let ws := heapWords mem (V w.a.id) (V w.b.id).toNat
    let hd : BrainLetterW := ⟨from_.v V, hi.v V, ws⟩
    have ewc : chain H (ws.map wordB) = words.v V := ew0
    have hdg : hd.dg H = l.v V := by
      show chain H [from_.v V, hi.v V, chain H (ws.map wordB)] = l.v V
      rw [ewc, el]; rfl
    have hq : ChainIn H Q Dg.zero [from_.v V, hi.v V, chain H (ws.map wordB)] := by rw [ewc]; exact ql
    rw [ea, ← hdg] at qL eL
    refine ⟨hd :: ls, by rw [← hn, hj, List.length_cons, lenL], fun x hx => ?_, ⟨by rw [hdg]; exact qa, qL⟩, eL, fun iz => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨qw0, hq⟩
      · exact eachL x hx
    · have t2 : (true && (V more.id).getLsbD 0 && (V isFirst.id).getLsbD 0) = true := by
        rw [t, hfirst, hidx, iz]; decide
      obtain ⟨_, _, rw1⟩ := callKnownF (r := rWords) (by decide) hkw (hw1 t2)
      change V w1.id = if (V one.id).toNat < (V w.b.id).toNat then (heapWords mem (V w.a.id) (V w.b.id).toNat)[(V one.id).toNat]?.getD 0#64 else V zero.id at rw1
      obtain ⟨_, _, rw2⟩ := callKnownF (r := rWords) (by decide) hkw (hw2 t2)
      change V w2.id = if (V two.id).toNat < (V w.b.id).toNat then (heapWords mem (V w.a.id) (V w.b.id).toNat)[(V two.id).toNat]?.getD 0#64 else V zero.id at rw2
      have hlen : ws.length = (V w.b.id).toNat := heapWords_length ..
      have ew0' : V w0.id = ws.getD 0 0#64 := by
        have g := getD_eq_ite_lt ws 0
        rw [hlen] at g
        rw [rw0, h0]; exact g
      have ew1' : V w1.id = ws.getD 1 0#64 := by
        have g := getD_eq_ite_lt ws 1
        rw [hlen] at g
        rw [rw1, h1, h0]; exact g
      have ew2' : V w2.id = ws.getD 2 0#64 := by
        have g := getD_eq_ite_lt ws 2
        rw [hlen] at g
        rw [rw2, h2, h0]; exact g
      refine ⟨(hobsS t2).symm.trans (hsS t2), (hobsW t2).symm.trans ((hsW t2).trans ?_)⟩
      show (⟨V total.id, V w0.id, V w1.id, V w2.id⟩ : Dg) = _
      rw [htot, ew0', ew1', ew2']

set_option maxHeartbeats 1600000 in
theorem brainWithout_bwp (hs : IsComp H Q sponge) {a0 a1 : Word} {cs : List Word}
    (e0 : V 0 = a0) (e1 : V 1 = a1) (hvc : ∀ i < 13, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge (Known H Q sponge mem) V ⟨15⟩ true 16 es₁ brainWithoutProg (fun r _ _ =>
      brainWithoutC H Q mem a0 a1 cs (V r.id)) := by
  have ci : V 2 = cs.getD 0 0#64 := hvc 0 (by decide)
  have ca : (dwAt 3).v V = dgAt cs 1 := carried4B hvc 1 (by decide)
  have cr : (dwAt 7).v V = dgAt cs 5 := carried4B hvc 5 (by decide)
  have cd : (dwAt 11).v V = dgAt cs 9 := carried4B hvc 9 (by decide)
  unfold brainWithoutProg; dsimp only
  mstep p hp; mstep n hn; mstep i hi
  change V i.id = V 2 at hi
  mstep zero h0; mstep one h1; mstep more hm
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (readD_bwp (by widx)).step ?_; intro x _ _ _ ⟨_, _, _⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with all ha
  bone (wp_isZeroW (by widx)) with here hh
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_; intro _ _ _ _ ⟨_, hit⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with kept hkept
  refine (muxD_bwp (by widx) (by dlt) (by dlt)).step ?_; intro rest _ _ _ ⟨_, _, hrest⟩
  mstep self hself; mstep p' hp'; mstep n' hn'; mstep i' hi'
  refine (bwp_callNextW (by widx) (by widx) (by widx) (by cwires)).weaken ?_
  intro _ _ _ _ ⟨_, _, hcall, _⟩
  mstep last hl
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  bfrag cellM_bwp _ with o7 ho
  refine (sameD_bwp (by dlt) (by dlt)).step ?_; intro _ _ _ _ ⟨_, hend⟩
  bfrag cellM_bwp _ with n7 hn7
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_; intro _ _ _ _ ⟨_, hend'⟩
  refine .pure fun _ _ _ => ?_
  obtain ⟨on, off⟩ := more_on hm hl
  rw [e1] at hn
  unfold brainWithoutC withoutC
  rw [← ci, ← ca, ← cr, ← cd]
  by_cases z : V n.id = 0#64
  · have t : (true && (V last.id).getLsbD 0) = true := by rw [off, z]; rfl
    refine ⟨[], by rw [← hn, z]; rfl, trivial, (hend t).trans (ho t), trivial, (hend' t).trans (hn7 t), fun l => ?_⟩
    rw [← hn, z] at l; exact absurd l (Nat.not_lt_zero _)
  · have t : (true && (V more.id).getLsbD 0) = true := by rw [on]; simp [z]
    obtain ⟨ea, qa⟩ := ha t
    obtain ⟨ek, qk⟩ := hkept t
    obtain ⟨xs, len, q₁, h₁, q₂, h₂, at_⟩ := callKnownF (r := rWithout) (by decide) hself (hcall t)
    change xs.length = (V n'.id).toNat at len
    change ChainIn H Q (all.v V) _ at q₁
    change chainFrom H (all.v V) _ = _ at h₁
    change ChainIn H Q (rest.v V) (xs.eraseIdx (V i'.id).toNat) at q₂
    change chainFrom H (rest.v V) (xs.eraseIdx (V i'.id).toNat) = _ at h₂
    change (V i'.id).toNat < (V n'.id).toNat → xs[(V i'.id).toNat]? = some (DW.v V (dwAt 11)) at at_
    obtain ⟨j, hj, hj'⟩ := Samasika.Book.step_down z
    rw [hn', h1, hj'] at len at_
    rw [ea] at q₁ h₁
    rw [hh, maskOf_getLsbD_zero] at hrest hit
    refine ⟨x.v V :: xs, by rw [← hn, hj, List.length_cons, len], ⟨qa, q₁⟩, h₁, ?_⟩
    rw [hi', h1, hi] at q₂ h₂ at_
    rw [hi] at hrest hit
    by_cases y : V 2 = 0#64
    · have big : xs.length ≤ (0#64 - 1#64 : Word).toNat := by
        have := (V n.id).isLt
        rw [show (0#64 - 1#64 : Word).toNat = 18446744073709551615 from rfl]; omega
      rw [y] at q₂ h₂
      rw [List.eraseIdx_of_length_le big] at q₂ h₂
      simp only [y, decide_true, ite_true] at hrest hit
      rw [hrest] at q₂ h₂
      rw [y]
      refine ⟨q₂, h₂, fun _ => ?_⟩
      have same := hit (by rw [t]; rfl)
      show some (x.v V) = _; rw [same]
    · obtain ⟨i₀, hi₀, hi₁⟩ := Samasika.Book.step_down y
      simp only [y, decide_false, Bool.false_eq_true, ite_false] at hrest
      rw [hrest, ek, hi₁] at q₂ h₂
      rw [hi₁] at at_
      rw [hi₀]
      exact ⟨⟨qk, q₂⟩, h₂, fun l => by rw [← hn, hj] at l; exact at_ (by omega)⟩

set_option maxHeartbeats 1600000 in
theorem brainCaps_bwp (hs : IsComp H Q sponge) {a0 a1 : Word} {cs : List Word}
    (e0 : V 0 = a0) (e1 : V 1 = a1) (hvc : ∀ i < 8, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge (Known H Q sponge mem) V ⟨10⟩ true 11 es₁ brainCapsProg (fun r _ _ =>
      brainCapsC H Q mem a0 a1 cs (V r.id)) := by
  have ct : V 2 = cs.getD 0 0#64 := hvc 0 (by decide)
  have cf : V 3 = cs.getD 1 0#64 := hvc 1 (by decide)
  have cres : V 4 = cs.getD 2 0#64 := hvc 2 (by decide)
  have ccap : V 5 = cs.getD 3 0#64 := hvc 3 (by decide)
  have cacc : (dwAt 6).v V = dgAt cs 4 := carried4B hvc 4 (by decide)
  unfold brainCapsProg; dsimp only
  mstep p hp; mstep n hn; mstep target htarget; mstep found hfound; mstep res hres; mstep cap hcap
  change V target.id = V 2 at htarget; change V found.id = V 3 at hfound; change V res.id = V 4 at hres; change V cap.id = V 5 at hcap
 
  mstep zero h0; mstep one h1; mstep more hm
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (readD_bwp (by widx)).step ?_; intro row _ _ _ ⟨_, _, hrow⟩
  mstep u hrowd
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc' hacc'
  mstep isM hisM
  bone (wp_isZeroW (by widx)) with nf hnf
  mstep take htake
  mstep found' hfound'; mstep res' hres'; mstep cap' hcap'
  mstep self hself; mstep p' hp'; mstep n' hn'
  refine (bwp_callNextW (by widx) (by widx) (by widx) (by cwires)).weaken ?_
  intro r _ _ _ ⟨_, _, hcall, _⟩
  mstep last hl
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  bfrag cellM_bwp _ with t4 ht4
  refine (sameD_bwp (by dlt) (by dlt)).step ?_; intro _ _ _ _ ⟨_, hsame⟩
  bstep out hout
  refine .pure fun _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_muxW (by widx) (by widx) (by widx))).weaken ?_
  intro ret _ _ _ ⟨_, _, _, hret⟩
  obtain ⟨on, off⟩ := more_on hm hl
  rw [on] at hret; rw [e0] at hp; rw [e1] at hn
  unfold brainCapsC
  intro f hf
  rw [← ct, ← cres, ← ccap, ← cacc]
  by_cases z : V n.id = 0#64
  · have t : (true && (V last.id).getLsbD 0) = true := by rw [off, z]; rfl
    rw [z] at hn hret
    have hn0 : a1.toNat = 0 := by rw [← hn]; rfl
    rw [hn0, heapDgs_zero]
    refine ⟨fun _ h => (nomatch h), trivial, (hsame t).trans (ht4 t), ?_⟩
    rw [hret]; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    have hcell := hout t
    rw [hcap, hres] at hcell
    exact hcell
  · have t : (true && (V more.id).getLsbD 0) = true := by rw [on]; simp [z]
    obtain ⟨ea, qa⟩ := hacc' t
    obtain ⟨j, hj, hj'⟩ := Samasika.Book.step_down z
    have hna : a1.toNat = j + 1 := by rw [← hn, hj]
    have hrowEq : row.v V = recAt mem a0 := (hrow t).trans (by rw [hp])
    have hfW : V found.id = flag f := by rw [hfound, cf, hf]
    have htakeBit : (V take.id).getLsbD 0 = decide ((row.v V).a = V 2 ∧ f = false) := by
      rw [htake, BitVec.getLsbD_and, hisM, hnf, maskOf_getLsbD_zero, maskOf_getLsbD_zero, htarget, hfW]
      rw [show V row.a.id = (row.v V).a from rfl]
      by_cases h1' : (row.v V).a = V 2 <;> by_cases h2' : f = false <;> simp [h1', h2', flag_eq_zero_iff]
    let f' : Bool := if (row.v V).a = V 2 ∧ f = false then true else f
    have hf' : V found'.id = flag f' := by
      rw [hfound', htakeBit, h1, hfW]
      by_cases hp'' : (row.v V).a = V 2 ∧ f = false
      · simp [f', hp'', flag]
      · simp [f', hp'']
    obtain ⟨rd0, qrs, ers, hmem⟩ := callKnownF (r := rCaps) (by decide) hself (hcall t) f' hf'
    change ∀ r ∈ heapDgs mem (V p'.id) (V n'.id).toNat, r.d = 0#64 at rd0
    change ChainIn H Q (acc'.v V) (heapDgs mem (V p'.id) (V n'.id).toNat) at qrs
    change chainFrom H (acc'.v V) (heapDgs mem (V p'.id) (V n'.id).toNat) = _ at ers
    change mem (V r.id) = capsStep (V target.id) f' (V res'.id) (V cap'.id) (heapDgs mem (V p'.id) (V n'.id).toNat) at hmem
    rw [hp', hp, hn', h1, hj'] at rd0 qrs ers hmem
    rw [ea, hrowEq] at qrs ers
    rw [hna, heapDgs_succ]
    refine ⟨fun x hx => ?_, ⟨by rw [← hrowEq]; exact qa, qrs⟩, ers, ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · rw [← hrowEq]; exact (hrowd t).trans h0
      · exact rd0 x hx
    · rw [hret]; simp only [z, ne_eq, not_false_eq_true, decide_true, ite_true]
      rw [hmem, htarget, hres', hcap', htakeBit, hres, hcap, ← hrowEq]
      rw [capsStep_cons]; simp only [f', decide_eq_true_eq]; rfl

set_option maxHeartbeats 1600000 in
theorem brainAmounts_bwp (hs : IsComp H Q sponge) {a0 a1 : Word} {cs : List Word}
    (e0 : V 0 = a0) (e1 : V 1 = a1) (hvc : ∀ i < 11, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge (Known H Q sponge mem) V ⟨13⟩ true 14 es₁ brainAmountsProg (fun r _ _ =>
      brainAmountsC H Q mem a0 a1 cs (V r.id)) := by
  have ct : V 2 = cs.getD 0 0#64 := hvc 0 (by decide)
  have cf : V 3 = cs.getD 1 0#64 := hvc 1 (by decide)
  have cv : V 4 = cs.getD 2 0#64 := hvc 2 (by decide)
  have cacc : (dwAt 5).v V = dgAt cs 3 := carried4B hvc 3 (by decide)
  have cgoal : (dwAt 9).v V = dgAt cs 7 := carried4B hvc 7 (by decide)
  unfold brainAmountsProg; dsimp only
  mstep p hp; mstep n hn; mstep target htarget; mstep found hfound; mstep val hval
  change V target.id = V 2 at htarget; change V found.id = V 3 at hfound; change V val.id = V 4 at hval
 
  mstep zero h0; mstep one h1; mstep more hm
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (readD_bwp (by widx)).step ?_; intro row _ _ _ ⟨_, _, hrow⟩
  mstep u hrc; mstep u hrd
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc' hacc'
  mstep isM hisM
  bone (wp_isZeroW (by widx)) with nf hnf
  mstep take htake; mstep found' hfound'; mstep val' hval'
  mstep self hself; mstep p' hp'; mstep n' hn'
  refine (bwp_callNextW (by widx) (by widx) (by widx) (by cwires)).weaken ?_
  intro r _ _ _ ⟨_, _, hcall, _⟩
  mstep last hl
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_; intro _ _ _ _ ⟨_, hsame⟩
  refine (SemBWP.of_semWP (wp_muxW (by widx) (by widx) (by widx))).weaken ?_
  intro ret _ _ _ ⟨_, _, _, hret⟩
  obtain ⟨on, off⟩ := more_on hm hl
  rw [on] at hret; rw [e0] at hp; rw [e1] at hn
  unfold brainAmountsC
  intro f hf
  rw [← ct, ← cv, ← cacc, ← cgoal]
  by_cases z : V n.id = 0#64
  · have t : (true && (V last.id).getLsbD 0) = true := by rw [off, z]; rfl
    rw [z] at hn hret
    have hn0 : a1.toNat = 0 := by rw [← hn]; rfl
    rw [hn0, heapDgs_zero]
    refine ⟨fun _ h => (nomatch h), trivial, hsame t, ?_⟩
    rw [hret, hval]; simp [amountsStep]
  · have t : (true && (V more.id).getLsbD 0) = true := by rw [on]; simp [z]
    obtain ⟨ea, qa⟩ := hacc' t
    obtain ⟨j, hj, hj'⟩ := Samasika.Book.step_down z
    have hna : a1.toNat = j + 1 := by rw [← hn, hj]
    have hrowEq : row.v V = recAt mem a0 := (hrow t).trans (by rw [hp])
    have hfW : V found.id = flag f := by rw [hfound, cf, hf]
    have htakeBit : (V take.id).getLsbD 0 = decide ((row.v V).a = V 2 ∧ f = false) := by
      rw [htake, BitVec.getLsbD_and, hisM, hnf, maskOf_getLsbD_zero, maskOf_getLsbD_zero, htarget, hfW]
      rw [show V row.a.id = (row.v V).a from rfl]
      by_cases h1' : (row.v V).a = V 2 <;> by_cases h2' : f = false <;> simp [h1', h2', flag_eq_zero_iff]
    let f' : Bool := if (row.v V).a = V 2 ∧ f = false then true else f
    have hf' : V found'.id = flag f' := by
      rw [hfound', htakeBit, h1, hfW]
      by_cases hp'' : (row.v V).a = V 2 ∧ f = false
      · simp [f', hp'', flag]
      · simp [f', hp'']
    obtain ⟨rcd, qrs, ers, hret'⟩ := callKnownF (r := rAmounts) (by decide) hself (hcall t) f' hf'
    change ∀ r ∈ heapDgs mem (V p'.id) (V n'.id).toNat, r.c = 0#64 ∧ r.d = 0#64 at rcd
    change ChainIn H Q (acc'.v V) (heapDgs mem (V p'.id) (V n'.id).toNat) at qrs
    change chainFrom H (acc'.v V) (heapDgs mem (V p'.id) (V n'.id).toNat) = (dwAt 9).v V at ers
    change V r.id = amountsStep (V target.id) f' (V val'.id) (heapDgs mem (V p'.id) (V n'.id).toNat) at hret'
    rw [hp', hp, hn', h1, hj'] at rcd qrs ers hret'
    rw [ea, hrowEq] at qrs ers
    rw [hna, heapDgs_succ]
    refine ⟨fun x hx => ?_, ⟨by rw [← hrowEq]; exact qa, qrs⟩, ers, ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · rw [← hrowEq]; exact ⟨(hrc t).trans h0, (hrd t).trans h0⟩
      · exact rcd x hx
    · rw [hret]; simp only [z, ne_eq, not_false_eq_true, decide_true, ite_true]
      rw [hret', htarget, hval', htakeBit, hval, ← hrowEq]
      rw [amountsStep_cons]; simp only [f', decide_eq_true_eq]; rfl

set_option maxHeartbeats 2400000 in
theorem brainVaultsCut_bwp (hs : IsComp H Q sponge) {a0 a1 : Word} {cs : List Word}
    (e0 : V 0 = a0) (e1 : V 1 = a1) (hvc : ∀ i < 17, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge (Known H Q sponge mem) V ⟨19⟩ true 20 es₁ brainVaultsCutProg (fun r _ _ =>
      brainVaultsCutC H Q mem a0 a1 cs (V r.id)) := by
  have csep : V 2 = cs.getD 0 0#64 := hvc 0 (by decide)
  have cold : (dwAt 3).v V = dgAt cs 1 := carried4B hvc 1 (by decide)
  have cnew : (dwAt 7).v V = dgAt cs 5 := carried4B hvc 5 (by decide)
  have csp : (dwAt 11).v V = dgAt cs 9 := carried4B hvc 9 (by decide)
  have cbg : (dwAt 15).v V = dgAt cs 13 := carried4B hvc 13 (by decide)
  unfold brainVaultsCutProg; dsimp only
  mstep p hp; mstep n hn; mstep sameEp hsep
  change V sameEp.id = V 2 at hsep
  mstep zero h0; mstep one h1; mstep more hm
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (readD_bwp (by widx)).step ?_; intro v _ _ _ ⟨_, _, _⟩
  mstep u hvd
  bfrag hashD_bwp hs (by dlt) (by dlt) with oldAcc' hold'
  mstep keepEp hkeep
  mstep sp' hsp'
  bfrag hashD_bwp hs (by dlt) (by dlt) with newAcc' hnew'
  bfrag hashD_bwp hs (by dlt) (by dlt) with spAcc' hspAcc'
  bfrag hashD_bwp hs (by dlt) (by dlt) with bgAcc' hbgAcc'
  mstep self hself; mstep p' hp'; mstep n' hn'
  refine (bwp_callNextW (by widx) (by widx) (by widx) (by cwires)).weaken ?_
  intro _ _ _ _ ⟨_, _, hcall, _⟩
  mstep last hl
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  bfrag cellM_bwp _ with ov hov
  refine (sameD_bwp (by dlt) (by dlt)).step ?_; intro _ _ _ _ ⟨_, s1⟩
  bfrag cellM_bwp _ with nv hnv
  refine (sameD_bwp (by dlt) (by dlt)).step ?_; intro _ _ _ _ ⟨_, s2⟩
  bfrag cellM_bwp _ with cas hcas
  refine (sameD_bwp (by dlt) (by dlt)).step ?_; intro _ _ _ _ ⟨_, s3⟩
  bfrag cellM_bwp _ with cab hcab
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_; intro _ _ _ _ ⟨_, s4⟩
  refine .pure fun _ _ _ => ?_
  obtain ⟨on, off⟩ := more_on hm hl
  rw [e1] at hn
  unfold brainVaultsCutC
  rw [← csep, ← cold, ← cnew, ← csp, ← cbg]
  by_cases z : V n.id = 0#64
  · have t : (true && (V last.id).getLsbD 0) = true := by rw [off, z]; rfl
    exact ⟨[], by rw [← hn, z]; rfl, fun _ h => (nomatch h),
      trivial, (s1 t).trans (hov t), trivial, (s2 t).trans (hnv t),
      trivial, (s3 t).trans (hcas t), trivial, (s4 t).trans (hcab t)⟩
  · have t : (true && (V more.id).getLsbD 0) = true := by rw [on]; simp [z]
    obtain ⟨eo, qo⟩ := hold' t
    obtain ⟨en, qn⟩ := hnew' t
    obtain ⟨es', qs'⟩ := hspAcc' t
    obtain ⟨eb, qb⟩ := hbgAcc' t
    obtain ⟨vs, len, vd0, q1, e1', q2, e2', q3, e3', q4, e4'⟩ := callKnownF (r := rVaultsCut) (by decide) hself (hcall t)
    change vs.length = (V n'.id).toNat at len
    change ChainIn H Q (oldAcc'.v V) vs at q1
    change chainFrom H (oldAcc'.v V) vs = _ at e1'
    change ChainIn H Q (newAcc'.v V) (vs.map fun v : Dg => (⟨v.a, v.b, if V sameEp.id ≠ 0#64 then v.c else 0#64, 0#64⟩ : Dg)) at q2
    change chainFrom H (newAcc'.v V) (vs.map fun v : Dg => (⟨v.a, v.b, if V sameEp.id ≠ 0#64 then v.c else 0#64, 0#64⟩ : Dg)) = _ at e2'
    change ChainIn H Q (spAcc'.v V) (vs.map fun v : Dg => (⟨v.a, if V sameEp.id ≠ 0#64 then v.c else 0#64, 0#64, 0#64⟩ : Dg)) at q3
    change chainFrom H (spAcc'.v V) (vs.map fun v : Dg => (⟨v.a, if V sameEp.id ≠ 0#64 then v.c else 0#64, 0#64, 0#64⟩ : Dg)) = _ at e3'
    change ChainIn H Q (bgAcc'.v V) _ at q4
    change chainFrom H (bgAcc'.v V) _ = _ at e4'
    obtain ⟨j, hj, hj'⟩ := Samasika.Book.step_down z
    rw [hn', h1, hj'] at len
    rw [hsep] at q2 e2' q3 e3'
    have hspVal : V sp'.id = if V 2 ≠ 0#64 then (v.v V).c else 0#64 := by
      rw [hsp', hkeep, maskOf_getLsbD_zero, hsep, h0]; simp only [decide_eq_true_eq]; rfl
    have hnb : DW.v V ⟨v.a, v.b, sp', zero⟩ = ⟨(v.v V).a, (v.v V).b, if V 2 ≠ 0#64 then (v.v V).c else 0#64, 0#64⟩ := by
      simp only [DW.v, hspVal, h0]
    have hsb : DW.v V ⟨v.a, sp', zero, zero⟩ = ⟨(v.v V).a, if V 2 ≠ 0#64 then (v.v V).c else 0#64, 0#64, 0#64⟩ := by
      simp only [DW.v, hspVal, h0]
    have hbb : DW.v V ⟨v.a, v.b, zero, zero⟩ = ⟨(v.v V).a, (v.v V).b, 0#64, 0#64⟩ := by
      simp only [DW.v, h0]
    rw [hnb] at en qn; rw [hsb] at es' qs'; rw [hbb] at eb qb
    rw [eo] at q1 e1'; rw [en] at q2 e2'; rw [es'] at q3 e3'; rw [eb] at q4 e4'
    refine ⟨v.v V :: vs, by rw [← hn, hj, List.length_cons, len], fun x hx => ?_,
      ⟨qo, q1⟩, e1', ⟨qn, q2⟩, e2', ⟨qs', q3⟩, e3', ⟨qb, q4⟩, e4'⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (hvd t).trans h0
    · exact vd0 x hx

set_option maxHeartbeats 3200000 in
theorem brainVaultsDebit_bwp (hs : IsComp H Q sponge) {a0 a1 : Word} {cs : List Word}
    (e0 : V 0 = a0) (e1 : V 1 = a1) (hvc : ∀ i < 15, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge (Known H Q sponge mem) V ⟨17⟩ true 18 es₁ brainVaultsDebitProg (fun r _ _ =>
      brainVaultsDebitC H Q mem a0 a1 cs (V r.id)) := by
  have ccnt : V 2 = cs.getD 0 0#64 := hvc 0 (by decide)
  have ca0 : V 3 = cs.getD 1 0#64 := hvc 1 (by decide)
  have cn0 : V 4 = cs.getD 2 0#64 := hvc 2 (by decide)
  have ca1 : V 5 = cs.getD 3 0#64 := hvc 3 (by decide)
  have cn1 : V 6 = cs.getD 4 0#64 := hvc 4 (by decide)
  have cf0 : V 7 = cs.getD 5 0#64 := hvc 5 (by decide)
  have cf1 : V 8 = cs.getD 6 0#64 := hvc 6 (by decide)
  have cold : (dwAt 9).v V = dgAt cs 7 := carried4B hvc 7 (by decide)
  have cnew : (dwAt 13).v V = dgAt cs 11 := carried4B hvc 11 (by decide)
  unfold brainVaultsDebitProg; dsimp only
  mstep p hp; mstep n hn; mstep count hcnt; mstep a0w ha0; mstep n0w hn0; mstep a1w ha1; mstep n1w hn1
  mstep f0w hf0; mstep f1w hf1
  change V count.id = V 2 at hcnt; change V a0w.id = V 3 at ha0; change V n0w.id = V 4 at hn0; change V a1w.id = V 5 at ha1; change V n1w.id = V 6 at hn1; change V f0w.id = V 7 at hf0; change V f1w.id = V 8 at hf1
  mstep zero h0; mstep one h1; mstep two h2; mstep more hm
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (readD_bwp (by widx)).step ?_; intro v _ _ _ ⟨_, _, _⟩
  mstep u hvd
  bfrag hashD_bwp hs (by dlt) (by dlt) with oldAcc' hold'
  mstep want0 hwant0; mstep want1 hwant1
  mstep m0 hm0; bone (wp_isZeroW (by widx)) with nf0 hnf0
  mstep h0a hh0a; mstep hit0 hhit0
  mstep tr1s htr1s; mstep sp1s hsp1s
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  mstep u hle0
  refine (amountM_bwp (by widx)).weaken ?_; intro _ _ _ _ ⟨_, hsp1lim⟩
  mstep tr1 htr1; mstep sp1 hsp1; mstep f0' hf0'
  mstep m1 hm1; bone (wp_isZeroW (by widx)) with nf1 hnf1
  mstep h1a hh1a; mstep hit1 hhit1
  mstep tr2s htr2s; mstep sp2s hsp2s
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  mstep u hle1
  refine (amountM_bwp (by widx)).weaken ?_; intro _ _ _ _ ⟨_, hsp2lim⟩
  mstep tr2 htr2; mstep sp2 hsp2; mstep f1' hf1'
  bfrag hashD_bwp hs (by dlt) (by dlt) with newAcc' hnew'
  mstep self hself; mstep p' hp'; mstep n' hn'
  refine (bwp_callNextW (by widx) (by widx) (by widx) (by cwires)).weaken ?_
  intro _ _ _ _ ⟨_, _, hcall, _⟩
  mstep last hl
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  mstep want0L hw0L; mstep want1L hw1L
  mstep nz0 hnz0
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireW (by widx))).weaken ?_; intro _ _ _ _ ⟨_, _, hreq0⟩
  mstep nz1 hnz1
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireW (by widx))).weaken ?_; intro _ _ _ _ ⟨_, _, hreq1⟩
  bfrag cellM_bwp _ with ov hov
  refine (sameD_bwp (by dlt) (by dlt)).step ?_; intro _ _ _ _ ⟨_, s1⟩
  bfrag cellM_bwp _ with nv hnv
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_; intro _ _ _ _ ⟨_, s2⟩
  refine .pure fun _ _ _ => ?_
  obtain ⟨on, off⟩ := more_on hm hl
  rw [e1] at hn
  unfold brainVaultsDebitC
  intro f0 f1 ef0 ef1
  rw [← ccnt, ← ca0, ← cn0, ← ca1, ← cn1, ← cold, ← cnew]
  have hf0W : V f0w.id = flag f0 := by rw [hf0, cf0, ef0]
  have hf1W : V f1w.id = flag f1 := by rw [hf1, cf1, ef1]
  by_cases z : V n.id = 0#64
  · have t : (true && (V last.id).getLsbD 0) = true := by rw [off, z]; rfl
    refine ⟨[], by rw [← hn, z]; rfl, fun _ h => (nomatch h),
      trivial, (s1 t).trans (hov t), trivial, (s2 t).trans (hnv t), ?_, ?_⟩
    · intro hne
      have t0 : (true && (V last.id).getLsbD 0 && (V want0L.id).getLsbD 0) = true := by
        rw [t, hw0L, hcnt, maskOf_getLsbD_zero]; simp [hne]
      have hok := hreq0 t0
      rw [hnz0, hf0W, maskOf_getLsbD_zero, decide_eq_true_eq] at hok
      exact flag_ne_zero_iff.1 hok
    · intro heq2
      have t1 : (true && (V last.id).getLsbD 0 && (V want1L.id).getLsbD 0) = true := by
        rw [t, hw1L, hcnt, h2, maskOf_getLsbD_zero]; simp [heq2]
      have hok := hreq1 t1
      rw [hnz1, hf1W, maskOf_getLsbD_zero, decide_eq_true_eq] at hok
      exact flag_ne_zero_iff.1 hok
  · have t : (true && (V more.id).getLsbD 0) = true := by rw [on]; simp [z]
    obtain ⟨eo, qo⟩ := hold' t
    obtain ⟨en, qn⟩ := hnew' t
    obtain ⟨j, hj, hj'⟩ := Samasika.Book.step_down z
    have hhit0Bit : (V hit0.id).getLsbD 0 = decide (V 2 ≠ 0#64 ∧ (v.v V).a = V 3 ∧ f0 = false) := by
      rw [hhit0, BitVec.getLsbD_and, hh0a, BitVec.getLsbD_and, hwant0, hm0, hnf0,
        maskOf_getLsbD_zero, maskOf_getLsbD_zero, maskOf_getLsbD_zero, hcnt, ha0, hf0W]
      rw [show V v.a.id = (v.v V).a from rfl]
      by_cases a : V 2 ≠ 0#64 <;> by_cases b : (v.v V).a = V 3 <;> by_cases c : f0 = false <;> simp [a, b, c, flag_eq_zero_iff]
    have hhit1Bit : (V hit1.id).getLsbD 0 = decide (V 2 = 2#64 ∧ (v.v V).a = V 5 ∧ f1 = false) := by
      rw [hhit1, BitVec.getLsbD_and, hh1a, BitVec.getLsbD_and, hwant1, hm1, hnf1,
        maskOf_getLsbD_zero, maskOf_getLsbD_zero, maskOf_getLsbD_zero, hcnt, h2, ha1, hf1W]
      rw [show V v.a.id = (v.v V).a from rfl]
      by_cases a : V 2 = 2#64 <;> by_cases b : (v.v V).a = V 5 <;> by_cases c : f1 = false <;> simp [a, b, c, flag_eq_zero_iff]
    let f0'B : Bool := if V 2 ≠ 0#64 ∧ (v.v V).a = V 3 ∧ f0 = false then true else f0
    let f1'B : Bool := if V 2 = 2#64 ∧ (v.v V).a = V 5 ∧ f1 = false then true else f1
    have hf0' : V f0'.id = flag f0'B := by
      rw [hf0', hhit0Bit, h1, hf0W]
      by_cases hp' : V 2 ≠ 0#64 ∧ (v.v V).a = V 3 ∧ f0 = false <;> simp [f0'B, hp', flag]
    have hf1' : V f1'.id = flag f1'B := by
      rw [hf1', hhit1Bit, h1, hf1W]
      by_cases hp' : V 2 = 2#64 ∧ (v.v V).a = V 5 ∧ f1 = false <;> simp [f1'B, hp', flag]
    obtain ⟨vs, len, vd0, q1, e1', q2, e2', hprops⟩ := callKnownF (r := rVaultsDebit) (by decide) hself (hcall t) f0'B f1'B hf0' hf1'
    change vs.length = (V n'.id).toNat at len
    change ChainIn H Q (oldAcc'.v V) vs at q1
    change chainFrom H (oldAcc'.v V) vs = _ at e1'
    change ChainIn H Q (newAcc'.v V) (debitRows (V count.id) (V a0w.id) (V n0w.id) (V a1w.id) (V n1w.id) f0'B f1'B vs).2.2.1 at q2
    change chainFrom H (newAcc'.v V) (debitRows (V count.id) (V a0w.id) (V n0w.id) (V a1w.id) (V n1w.id) f0'B f1'B vs).2.2.1 = _ at e2'
    change (debitRows (V count.id) (V a0w.id) (V n0w.id) (V a1w.id) (V n1w.id) f0'B f1'B vs).2.2.2 at hprops
    rw [hn', h1, hj'] at len
    rw [hcnt, ha0, hn0, ha1, hn1] at q2 e2' hprops
    have htr1Val : V tr1.id = if V 2 ≠ 0#64 ∧ (v.v V).a = V 3 ∧ f0 = false then (v.v V).b - V 4 else (v.v V).b := by
      rw [htr1, hhit0Bit, htr1s, hn0]; simp only [decide_eq_true_eq]; rfl
    have hsp1Val : V sp1.id = if V 2 ≠ 0#64 ∧ (v.v V).a = V 3 ∧ f0 = false then (v.v V).c + V 4 else (v.v V).c := by
      rw [hsp1, hhit0Bit, hsp1s, hn0]; simp only [decide_eq_true_eq]; rfl
    have htr2Val : V tr2.id = if V 2 = 2#64 ∧ (v.v V).a = V 5 ∧ f1 = false then V tr1.id - V 6 else V tr1.id := by
      rw [htr2, hhit1Bit, htr2s, hn1]; simp only [decide_eq_true_eq]
    have hsp2Val : V sp2.id = if V 2 = 2#64 ∧ (v.v V).a = V 5 ∧ f1 = false then V sp1.id + V 6 else V sp1.id := by
      rw [hsp2, hhit1Bit, hsp2s, hn1]; simp only [decide_eq_true_eq]
    have hnb : DW.v V ⟨v.a, tr2, sp2, zero⟩ =
        ⟨(v.v V).a,
         if V 2 = 2#64 ∧ (v.v V).a = V 5 ∧ f1 = false then (if V 2 ≠ 0#64 ∧ (v.v V).a = V 3 ∧ f0 = false then (v.v V).b - V 4 else (v.v V).b) - V 6
           else if V 2 ≠ 0#64 ∧ (v.v V).a = V 3 ∧ f0 = false then (v.v V).b - V 4 else (v.v V).b,
         if V 2 = 2#64 ∧ (v.v V).a = V 5 ∧ f1 = false then (if V 2 ≠ 0#64 ∧ (v.v V).a = V 3 ∧ f0 = false then (v.v V).c + V 4 else (v.v V).c) + V 6
           else if V 2 ≠ 0#64 ∧ (v.v V).a = V 3 ∧ f0 = false then (v.v V).c + V 4 else (v.v V).c,
         0#64⟩ := by
      show (⟨V v.a.id, V tr2.id, V sp2.id, V zero.id⟩ : Dg) = _
      rw [htr2Val, hsp2Val, htr1Val, hsp1Val, h0]; rfl
    rw [hnb] at en qn
    rw [eo] at q1 e1'; rw [en] at q2 e2'
    refine ⟨v.v V :: vs, by rw [← hn, hj, List.length_cons, len], fun x hx => ?_,
      ⟨qo, q1⟩, e1', ⟨qn, q2⟩, e2', ?_, ?_, hprops⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact (hvd t).trans h0
      · exact vd0 x hx
    · intro hh
      have th : (true && (V more.id).getLsbD 0 && (V hit0.id).getLsbD 0) = true := by
        rw [t, hhit0Bit]; simp [hh]
      have l1 := hle0 th; have l2 := hsp1lim th
      rw [hn0] at l1; rw [hsp1s, hn0] at l2
      exact ⟨l1, l2⟩
    · intro hh
      have th : (true && (V more.id).getLsbD 0 && (V hit1.id).getLsbD 0) = true := by
        rw [t, hhit1Bit]; simp [hh]
      have l1 := hle1 th; have l2 := hsp2lim th
      rw [hn1, htr1Val] at l1; rw [hsp2s, hn1, hsp1Val] at l2
      exact ⟨l1, l2⟩

set_option maxHeartbeats 1600000 in
theorem brainADues_bwp (hs : IsComp H Q sponge) {a0 a1 : Word} {cs : List Word}
    (e0 : V 0 = a0) (e1 : V 1 = a1) (hvc : ∀ i < 4, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge (Known H Q sponge mem) V ⟨6⟩ true 7 es₁ brainADuesProg (fun r _ _ =>
      brainADuesC H Q mem a0 a1 cs (V r.id)) := by
  have cacc : (dwAt 2).v V = dgAt cs 0 := carried4B hvc 0 (by decide)
  unfold brainADuesProg; dsimp only
  mstep p hp; mstep n hn; mstep zero h0; mstep one h1; mstep more hm
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (readD_bwp (by widx)).step ?_; intro x _ _ _ ⟨_, _, _⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc' hacc'
  mstep self hself; mstep p' hp'; mstep n' hn'
  refine (bwp_callNextW (by widx) (by widx) (by widx) (by cwires)).weaken ?_
  intro _ _ _ _ ⟨_, _, hcall, _⟩
  mstep last hl
  bfrag cellM_bwp _ with oad hoad
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_; intro _ _ _ _ ⟨_, hsame⟩
  refine .pure fun _ _ _ => ?_
  obtain ⟨on, off⟩ := more_on hm hl
  rw [e1] at hn
  unfold brainADuesC
  rw [← cacc]
  by_cases z : V n.id = 0#64
  · have t : (true && (V last.id).getLsbD 0) = true := by rw [off, z]; rfl
    exact ⟨[], by rw [← hn, z]; rfl, trivial, (hsame t).trans hoad⟩
  · have t : (true && (V more.id).getLsbD 0) = true := by rw [on]; simp [z]
    obtain ⟨ea, qa⟩ := hacc' t
    obtain ⟨xs, len, qxs, exs⟩ := callKnownF (r := rADues) (by decide) hself (hcall t)
    change xs.length = (V n'.id).toNat at len
    change ChainIn H Q (acc'.v V) xs at qxs
    change chainFrom H (acc'.v V) xs = _ at exs
    obtain ⟨j, hj, hj'⟩ := Samasika.Book.step_down z
    rw [hn', h1, hj'] at len
    rw [ea] at qxs exs
    exact ⟨x.v V :: xs, by rw [← hn, hj, List.length_cons, len], ⟨qa, qxs⟩, exs⟩

end Helpers

#assert_std_axioms pairD_inj pairDM_bwp capsStep_false amountsStep_false
  brainPath_bwp brainBeacon_bwp brainWords_bwp brainLetters_bwp brainWithout_bwp
  brainCaps_bwp brainAmounts_bwp brainVaultsCut_bwp brainVaultsDebit_bwp brainADues_bwp

end PanZk.Zkvm.SolanaSquared.Sovereign.BrainBook
