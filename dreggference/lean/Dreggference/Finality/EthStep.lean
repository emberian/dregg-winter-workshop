-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Finality.EthereumChain
import Dreggference.Finality.EthSlab
import Dsig.Compiler.SlabBlock
import Dsig.Compiler.SlabCallArx

/-!
# One Ethereum light-client update as rows and SHA-256 compressions

`stepRows dom e0` and `stepInsts` are the circuit of one update of the sync-committee light
client (`EthereumChain.Step`) for a network whose sync-committee domain is `dom` from epoch `e0`
on. Its public words are the program's ports: the store it starts from (34 words, `stateOf w 0`),
the aggregate claim it publishes (24 words: the signing committee's root, the 512 participation
bits, the signing root), and the store it ends in (34 words, `stateOf w 58`).

The trace holds the update: both beacon headers (their slots as integers linked to their SSZ
chunks), both execution payload headers, the execution, finality and next-committee branches,
the signature slot and six selector bits with their masks. The rows and the 98 pair hashes
(196 compressions, `EthSlab`) compute

* the roots of both headers and both payload headers, the execution branches to the body roots,
  the finality branch at 169 and (selected) the next-committee branch at 87 to the attested state
  root, and the signing root under `dom`;
* the slot order, the signature period against the store's (`signer`), relevance, the fork
  (`32 e0 < signatureSlot`), by additions without overflow and periods as `slot >>> 13`;
* the number of participants, at least 342 (`popRows`);
* the next store by selection (`muxRow`), as `EthereumChain.apply`.

`step_sound`: every satisfying trace, with the aggregate claim (`Claim`) on its public words, is
an `EthereumChain.Step` between the stores its public words hold. Who discharges `Claim`: the
sidecar lane's BLS12-381 circuit over the same three public groups (it opens the committee
against the root and aggregates the participants' keys); until then it is the named hypothesis.
-/

namespace Dreggference.Finality.EthStep

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets
open PanZk.Passkey.Sha256Slab (u wd)
open PanZk.Passkey.Sha256Words (beByte)
open PanZk.Passkey.Sha256ArxChain (ShaSat)
open Dreggference.Tactics (merkleFold)
open Ssz EthSlab EthereumChain

set_option autoImplicit false

/-! ## Layout -/

/-- A store at `b`: finalized root, slot, execution state root, current and next committee roots,
and whether the next is known (`0`/`1`). -/
def stateWords : Nat := 34
def finG (b : Nat) : Grp := at_ b
def slotW (b : Nat) : Nat := b + 8
def srootG (b : Nat) : Grp := at_ (b + 9)
def curG (b : Nat) : Grp := at_ (b + 17)
def nxtG (b : Nat) : Grp := at_ (b + 25)
def knownW (b : Nat) : Nat := b + 33

def sIn : Nat := 0
def sOut : Nat := 58
/-- The published claim: committee root, participation bits (8 words, bit `i` is bit `i % 64` of
word `i / 64`), signing root. -/
def signerG : Grp := at_ 34
def bitsW : Nat := 42
def msgG : Grp := at_ 50

def ivW : Nat := 92
def padW : Nat := 100
def zeroG : Grp := at_ 116
def domG : Grp := at_ 124
def oneW : Nat := 132
def forkW : Nat := 133
def q342W : Nat := 134

/-- A beacon header at `hb`: slot integer and chunk, proposer integer and chunk, parent, state
and body roots (42 words). -/
def attH : Nat := 135
def finH : Nat := 177
def hdrLeaf (hb : Nat) (k : Nat) : Grp :=
  match k with
  | 0 => at_ (hb + 1)
  | 1 => at_ (hb + 10)
  | 2 => at_ (hb + 18)
  | 3 => at_ (hb + 26)
  | 4 => at_ (hb + 34)
  | _ => zeroG

/-- An execution payload header at `pb`: field `k < 17` at `pb + 8 k` (the chunk, for the six
integer fields), the six integers at `pb + 136 ..` (142 words). -/
def attP : Nat := 219
def finP : Nat := 361
def payLeaf (pb : Nat) (k : Nat) : Grp := if k < 17 then at_ (pb + 8 * k) else zeroG
/-- The integer fields: block number, gas limit, gas used, timestamp, blob gas used, excess blob
gas. -/
def intField : Nat → Nat
  | 0 => 6 | 1 => 7 | 2 => 8 | 3 => 9 | 4 => 15 | _ => 16

def attX : Nat := 503
def finX : Nat := 535
def finalityB : Nat := 567
def nextRootG : Grp := at_ 623
def nextB : Nat := 631
def sigW : Nat := 679
def pathOf (b n : Nat) : List Grp := (List.range n).map fun k => at_ (b + 8 * k)

/-- Selector bits and masks. -/
def hasB : Nat := 680
def hasM : Nat := 681
def sameB : Nat := 682
def sameM : Nat := 683
def attNB : Nat := 684
def attNM : Nat := 685
def rotB : Nat := 686
def rotM : Nat := 687
def advB : Nat := 688
def advM : Nat := 689
def relB : Nat := 690
def relM : Nat := 691
def knownM : Nat := 692
def mHK : Nat := 693
def mHKnA : Nat := 694
def mKA : Nat := 695
def mKnA : Nat := 696
def mKR : Nat := 697
def mKnR : Nat := 698

/-- Periods and arithmetic. -/
def pS : Nat := 699
def pA : Nat := 700
def pF : Nat := 701
def pG : Nat := 702
def pS1 : Nat := 703
def sS1 : Nat := 704
def d1 : Nat := 705
def a1 : Nat := 706
def d2 : Nat := 707
def d3 : Nat := 708
def d4 : Nat := 709
def tA : Nat := 710
def d5 : Nat := 711
def tF : Nat := 712
def d6 : Nat := 713
def tS : Nat := 714
def slackW : Nat := 715
def newNextG : Grp := at_ 716
def bitW : Nat := 724
def accW : Nat := 1236
/-- Low-half masks of `hasM` and `mHKnA`, for the selected group equalities. -/
def hasL : Nat := 1749
def hknaL : Nat := 1750

/-- Pair-hash outputs. -/
def obAH : Nat := 1752
def obFH : Nat := obAH + treeWords 3
def obAP : Nat := obFH + treeWords 3
def obFP : Nat := obAP + treeWords 5
def obAX : Nat := obFP + treeWords 5
def obFX : Nat := obAX + branchWords 4
def obFin : Nat := obFX + branchWords 4
def obN : Nat := obFin + branchWords 7
def obS : Nat := obN + branchWords 6
/-- The finalized header's root, its low halves only: what the next store holds. -/
def finCleanG : Grp := at_ (obS + 16)
def stepWords : Nat := obS + 24

def attRootG : Grp := treeRoot 3 (hdrLeaf attH) obAH
def finRootG : Grp := treeRoot 3 (hdrLeaf finH) obFH
def attPayG : Grp := treeRoot 5 (payLeaf attP) obAP
def finPayG : Grp := treeRoot 5 (payLeaf finP) obFP

/-! ## Rows -/

/-- The big-endian `u32` of bytes `4 i .. 4 i + 3` of a chunk. -/
def be32 (v : Word) (i : Nat) : Nat :=
  ((((v.toList.getD (4 * i) 0).toNat * 256 + (v.toList.getD (4 * i + 1) 0).toNat) * 256 +
    (v.toList.getD (4 * i + 2) 0).toNat) * 256 + (v.toList.getD (4 * i + 3) 0).toNat)

/-- The group holds the chunk `v`. -/
def pinRows (g : Grp) (v : Word) : List SlabAndRow :=
  (List.range 8).map fun i => SlabAndRow.eqLin (wd (g i)) (SlabLin.const (BitVec.ofNat 64 (be32 v i)))

def pinWord (x n : Nat) : SlabAndRow := SlabAndRow.eqLin (wd x) (SlabLin.const (BitVec.ofNat 64 n))

/-- The two groups hold the same chunk: their words agree in their low halves. -/
def eqGroup (g h : Grp) : List SlabAndRow :=
  (List.range 8).map fun i => lowRow (g i) (h i)

def condGroup (m : SlabLin) (g h : Grp) : List SlabAndRow :=
  (List.range 8).map fun i => condRow m (g i) (h i)

def muxGroup (m : SlabLin) (a c out : Grp) : List SlabAndRow :=
  (List.range 8).map fun i => muxRow m (a i) (c i) (out i)

/-- `x >>> 13`, the sync-committee period of the slot `x`. -/
def periodRow (p x : Nat) : SlabAndRow :=
  SlabAndRow.eqLin (wd p) (SlabLin.shift x (.srl 13))

def mask (m : Nat) : SlabLin := wd m
def nmask (m : Nat) : SlabLin := (wd m).not

def constAll (dom : Word) (e0 : Nat) : List SlabAndRow :=
  constRows ivW padW ++ pinRows zeroG Ssz.zero ++ pinRows domG dom ++
    [pinWord oneW 1, pinWord forkW (32 * e0 + 1), pinWord q342W 342, pinWord accW 0]

def chunksAll : List SlabAndRow :=
  chunkRows attH (at_ (attH + 1)) ++ chunkRows (attH + 9) (at_ (attH + 10)) ++
  chunkRows finH (at_ (finH + 1)) ++ chunkRows (finH + 9) (at_ (finH + 10)) ++
  (List.range 6).flatMap (fun j => chunkRows (attP + 136 + j) (at_ (attP + 8 * intField j))) ++
  (List.range 6).flatMap (fun j => chunkRows (finP + 136 + j) (at_ (finP + 8 * intField j)))

def branchesAll : List SlabAndRow :=
  eqGroup (branchRoot attPayG 25 (pathOf attX 4) obAX) (at_ (attH + 34)) ++
  eqGroup (branchRoot finPayG 25 (pathOf finX 4) obFX) (at_ (finH + 34)) ++
  eqGroup (branchRoot finRootG 169 (pathOf finalityB 7) obFin) (at_ (attH + 26)) ++
  condGroup (wd hasL) (branchRoot nextRootG 87 (pathOf nextB 6) obN) (at_ (attH + 26)) ++
  eqGroup msgG (at_ (obS + 8))

def bitsAll : List SlabAndRow :=
  bitRows hasB hasM ++ bitRows sameB sameM ++ bitRows attNB attNM ++ bitRows rotB rotM ++
  bitRows advB advM ++ bitRows relB relM ++ bitRows (knownW sIn) knownM ++
  [andMaskRow (mask hasM) (mask knownM) mHK, andMaskRow (wd mHK) (nmask attNM) mHKnA,
   andMaskRow (mask knownM) (mask attNM) mKA, andMaskRow (mask knownM) (nmask attNM) mKnA,
   andMaskRow (mask knownM) (mask rotM) mKR, andMaskRow (mask knownM) (nmask rotM) mKnR,
   andMaskRow (mask hasM) (SlabLin.const lowMask) hasL,
   andMaskRow (wd mHKnA) (SlabLin.const lowMask) hknaL]

def arithAll : List SlabAndRow :=
  [periodRow pS (slotW sIn), periodRow pA attH, periodRow pF finH, periodRow pG sigW] ++
  addNoOverflowRows pS oneW pS1 ++ addNoOverflowRows (slotW sIn) oneW sS1 ++
  -- finalized slot ≤ attested slot < signature slot, the fork
  addNoOverflowRows finH d1 attH ++ addNoOverflowRows attH oneW a1 ++
  addNoOverflowRows a1 d2 sigW ++ addNoOverflowRows forkW d3 sigW ++
  -- the signature period is the store's, or the next one with the next committee known
  [condRow (mask sameM) pG pS, condRow (nmask sameM) pG pS1, condRow (nmask sameM) (knownW sIn) oneW] ++
  -- relevance
  addNoOverflowRows sS1 d4 tA ++
  [condRow (mask relM) tA attH, condRow (nmask relM) (knownW sIn) (accW),
   condRow (nmask relM) hasB oneW] ++
  -- whether the finalized slot advances
  addNoOverflowRows sS1 d5 tF ++ addNoOverflowRows finH d6 tS ++
  [condRow (mask advM) tF finH, condRow (nmask advM) tS (slotW sIn),
   condRow (nmask advM) (knownW sIn) accW, condRow (nmask advM) hasB oneW,
   -- with the next committee unknown the update finalizes in the store's period
   condRow (nmask knownM) pF pS,
   -- with it known: the attested and finalized periods are the store's or the next
   condRow (wd mKnA) pA pS, condRow (wd mKA) pA pS1,
   condRow (wd mKnR) pF pS, condRow (wd mKR) pF pS1] ++
  -- the next committee agrees with the known one in the store's period
  condGroup (wd hknaL) nextRootG (nxtG sIn)

def outAll : List SlabAndRow :=
  muxGroup (mask sameM) (curG sIn) (nxtG sIn) signerG ++
  (List.range 8).map (fun i => cleanRow (finRootG i) (finCleanG i)) ++
  muxGroup (mask advM) finCleanG (finG sIn) (finG sOut) ++
  [muxRow (mask advM) finH (slotW sIn) (slotW sOut)] ++
  muxGroup (mask advM) (at_ (finP + 16)) (srootG sIn) (srootG sOut) ++
  muxGroup (wd mKR) (nxtG sIn) (curG sIn) (curG sOut) ++
  muxGroup (mask hasM) nextRootG zeroG newNextG ++
  muxGroup (nmask mKnR) newNextG (nxtG sIn) (nxtG sOut) ++
  [muxRow (nmask mKnR) hasB (knownW sIn) (knownW sOut)]

def popAll : List SlabAndRow :=
  popRows bitsW bitW accW 512 ++ addNoOverflowRows q342W slackW (accW + 512)

/-- The rows of one update. -/
def stepRows (dom : Word) (e0 : Nat) : List SlabAndRow :=
  constAll dom e0 ++ chunksAll ++ branchesAll ++ bitsAll ++ arithAll ++ outAll ++ popAll

/-- Its 196 compressions. -/
def stepInsts : List (List Nat × List Nat) :=
  treeInsts ivW padW 3 (hdrLeaf attH) obAH ++ treeInsts ivW padW 3 (hdrLeaf finH) obFH ++
  treeInsts ivW padW 5 (payLeaf attP) obAP ++ treeInsts ivW padW 5 (payLeaf finP) obFP ++
  branchInsts ivW padW attPayG 25 (pathOf attX 4) obAX ++
  branchInsts ivW padW finPayG 25 (pathOf finX 4) obFX ++
  branchInsts ivW padW finRootG 169 (pathOf finalityB 7) obFin ++
  branchInsts ivW padW nextRootG 87 (pathOf nextB 6) obN ++
  pairInsts ivW padW attRootG domG obS

/-! ## What a trace holds -/

def stateOf (w : Nat → BitVec 64) (b : Nat) : State :=
  ⟨wordOf w (finG b), (w (slotW b)).toNat, wordOf w (srootG b), wordOf w (curG b),
    if w (knownW b) = 1#64 then some (wordOf w (nxtG b)) else none⟩

def bitsOf (w : Nat → BitVec 64) : Quorum.Bitmap := fun i => bitOf w bitsW i.val

def headerOf (w : Nat → BitVec 64) (hb : Nat) : Header :=
  ⟨UInt64.ofBitVec (w hb), UInt64.ofBitVec (w (hb + 9)), wordOf w (at_ (hb + 18)),
    wordOf w (at_ (hb + 26)), wordOf w (at_ (hb + 34))⟩

def payloadOf (w : Nat → BitVec 64) (pb : Nat) : Payload :=
  let g := fun k => wordOf w (at_ (pb + 8 * k))
  let n := fun j => UInt64.ofBitVec (w (pb + 136 + j))
  ⟨g 0, g 1, g 2, g 3, g 4, g 5, n 0, n 1, n 2, n 3, g 10, g 11, g 12, g 13, g 14, n 4, n 5⟩

def wordsOf (w : Nat → BitVec 64) (b n : Nat) : List Word := (pathOf b n).map (wordOf w)

/-- The aggregate claim the step publishes: some committee whose root is `r` and some signature
are accepted by `agg` on the signing root `msg` with the participants `bits` selects. -/
def Claim (agg : Aggregate) (r : Word) (bits : Quorum.Bitmap) (msg : Word) : Prop :=
  ∃ (c : Committee) (σ : Bytes), c.root sha = r ∧ agg msg.toList (participants c bits) σ

/-- The update a trace holds, with the signature `σ` of its claim. -/
def updateOf (w : Nat → BitVec 64) (σ : Bytes) : Update where
  attested := ⟨headerOf w attH, payloadOf w attP, wordsOf w attX 4⟩
  finalized := ⟨headerOf w finH, payloadOf w finP, wordsOf w finX 4⟩
  finalityPath := wordsOf w finalityB 7
  next := if w hasB = 1#64 then some (wordOf w nextRootG, wordsOf w nextB 6) else none
  bits := bitsOf w
  signature := σ
  signatureSlot := UInt64.ofBitVec (w sigW)

/-! ## Gadget facts -/

section Facts

variable {w : Nat → BitVec 64}

theorem pin_sound {g : Grp} {v : Word} (h : ∀ r ∈ pinRows g v, r.Sat w) : wordOf w g = v := by
  apply Vector.ext
  intro p hp
  have e := (eqLin_sat_iff w _ _).1
    (h _ (List.mem_map.2 ⟨p / 4, List.mem_range.2 (by omega), rfl⟩))
  rw [eval_word, eval_const] at e
  simp only [wordOf, Vector.getElem_ofFn]
  rw [e, PanZk.Passkey.Sha256Slab.u_ofNat]
  have vp : v[p] = v.toList.getD p 0 := by simp [List.getD_eq_getElem?_getD, hp]
  rw [vp]
  apply UInt8.toNat_inj.1
  have b0 := (v.toList.getD (4 * (p / 4)) 0).toNat_lt
  have b1 := (v.toList.getD (4 * (p / 4) + 1) 0).toNat_lt
  have b2 := (v.toList.getD (4 * (p / 4) + 2) 0).toNat_lt
  have b3 := (v.toList.getD (4 * (p / 4) + 3) 0).toNat_lt
  obtain e | e | e | e : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
  · rw [e, show p = 4 * (p / 4) by omega]
    simp only [beByte, be32, UInt8.toNat_ofNat', UInt32.toNat_ofNat',
      show 4 * (p / 4) / 4 = p / 4 by omega]
    omega
  · rw [e, show p = 4 * (p / 4) + 1 by omega]
    simp only [beByte, be32, UInt8.toNat_ofNat', UInt32.toNat_ofNat',
      show (4 * (p / 4) + 1) / 4 = p / 4 by omega]
    omega
  · rw [e, show p = 4 * (p / 4) + 2 by omega]
    simp only [beByte, be32, UInt8.toNat_ofNat', UInt32.toNat_ofNat',
      show (4 * (p / 4) + 2) / 4 = p / 4 by omega]
    omega
  · rw [e, show p = 4 * (p / 4) + 3 by omega]
    simp only [beByte, be32, UInt8.toNat_ofNat', UInt32.toNat_ofNat',
      show (4 * (p / 4) + 3) / 4 = p / 4 by omega]
    omega

theorem pinWord_sound {x n : Nat} (hn : n < 2 ^ 64) (h : (pinWord x n).Sat w) : (w x).toNat = n := by
  have e := (eqLin_sat_iff w _ _).1 h
  rw [eval_word, eval_const] at e
  rw [e, BitVec.toNat_ofNat]
  omega

theorem eqGroup_sound {g h : Grp} (r : ∀ x ∈ eqGroup g h, x.Sat w) : wordOf w g = wordOf w h :=
  wordOf_congr_u fun i hi => lowRow_sound (r _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))

theorem condGroup_sound {m : SlabLin} {g h : Grp} (r : ∀ x ∈ condGroup m g h, x.Sat w)
    (hm : m.eval w = lowMask) : wordOf w g = wordOf w h :=
  wordOf_congr_u fun i hi => condRow_low (r _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)) hm

theorem muxGroup_sound {m : SlabLin} {a c out : Grp} (r : ∀ x ∈ muxGroup m a c out, x.Sat w)
    (t : Bool) (hm : m.eval w = maskOf t) :
    wordOf w out = if t then wordOf w a else wordOf w c := by
  cases t
  · exact wordOf_congr fun i hi => by
      simpa using muxRow_sound (r _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)) false hm
  · exact wordOf_congr fun i hi => by
      simpa using muxRow_sound (r _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)) true hm

theorem period_sound {p x : Nat} (h : (periodRow p x).Sat w) : (w p).toNat = (w x).toNat / 8192 := by
  have e := (eqLin_sat_iff w _ _).1 h
  rw [eval_word, eval_shift, eval_srl _ _ (by decide)] at e
  rw [e, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem count_eq_cnt : ∀ (n : Nat) (m : Fin n → Bool) (b : Nat → Bool), (∀ i : Fin n, m i = b i.val) →
    ((List.finRange n).filter m).length = cnt b n
  | 0, _, _, _ => rfl
  | n + 1, m, b, h => by
    rw [List.finRange_succ_last, List.filter_append, List.filter_map, List.length_append,
      List.length_map, count_eq_cnt n (m ∘ Fin.castSucc) b (fun i => h i.castSucc), cnt]
    simp only [List.filter_cons, List.filter_nil, h (Fin.last n), Fin.val_last]
    cases b n <;> rfl

theorem count_bits (w : Nat → BitVec 64) : Quorum.count (bitsOf w) = cnt (bitOf w bitsW) 512 :=
  count_eq_cnt 512 _ _ fun _ => rfl

theorem branch_ok {leaf : Grp} {i : Nat} {path : List Grp} {ob : Nat} {root : Word}
    (hc : ∀ r ∈ constRows ivW padW, r.Sat w) (hs : ∀ x ∈ branchInsts ivW padW leaf i path ob, ShaSat w x)
    (hroot : wordOf w (branchRoot leaf i path ob) = root) (hi : 0 < i ∧ i < 2 ^ 64)
    (hl : path.length = i.log2) :
    branch sha (wordOf w leaf) (path.map (wordOf w)) i root = true := by
  rw [branch_iff]
  refine ⟨hi.1, hi.2, by simp [hl], ?_⟩
  rw [← hroot, branch_sound w ivW padW hc leaf i path ob hs]

theorem header_root (hb ob : Nat) (hc : ∀ r ∈ constRows ivW padW, r.Sat w)
    (hz : wordOf w zeroG = Ssz.zero)
    (h1 : ∀ r ∈ chunkRows hb (at_ (hb + 1)), r.Sat w)
    (h2 : ∀ r ∈ chunkRows (hb + 9) (at_ (hb + 10)), r.Sat w)
    (hs : ∀ x ∈ treeInsts ivW padW 3 (hdrLeaf hb) ob, ShaSat w x) :
    wordOf w (treeRoot 3 (hdrLeaf hb) ob) = (headerOf w hb).root sha := by
  rw [tree_sound w ivW padW hc 3 _ ob hs]
  unfold Header.root
  apply tree_congr
  intro i hi
  obtain h | h | h | h | h | h | h | h :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  all_goals subst h
  · exact chunkRows_sound h1
  · exact chunkRows_sound h2
  · rfl
  · rfl
  · rfl
  · exact hz
  · exact hz
  · exact hz

theorem payload_root (pb ob : Nat) (hc : ∀ r ∈ constRows ivW padW, r.Sat w)
    (hz : wordOf w zeroG = Ssz.zero)
    (hk : ∀ j, j < 6 → ∀ r ∈ chunkRows (pb + 136 + j) (at_ (pb + 8 * intField j)), r.Sat w)
    (hs : ∀ x ∈ treeInsts ivW padW 5 (payLeaf pb) ob, ShaSat w x) :
    wordOf w (treeRoot 5 (payLeaf pb) ob) = (payloadOf w pb).root sha := by
  rw [tree_sound w ivW padW hc 5 _ ob hs]
  unfold Payload.root
  apply tree_congr
  intro i hi
  have ck (j : Nat) (hj : j < 6) := chunkRows_sound (hk j hj)
  by_cases h17 : i < 17
  · rw [show payLeaf pb i = at_ (pb + 8 * i) by simp [payLeaf, h17]]
    obtain h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h :
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
        i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
    all_goals subst h
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact ck 0 (by decide)
    · exact ck 1 (by decide)
    · exact ck 2 (by decide)
    · exact ck 3 (by decide)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact ck 4 (by decide)
    · exact ck 5 (by decide)
  · rw [show payLeaf pb i = zeroG by simp [payLeaf, h17], hz]
    unfold Payload.fields
    split <;> first | omega | rfl

end Facts

section Sound

variable {w : Nat → BitVec 64}

theorem cond_pos {m x y : Nat} {t : Bool} (hm : w m = maskOf t) (r : (condRow (mask m) x y).Sat w) :
    t = true → (w x).toNat = (w y).toNat := by
  rintro rfl
  rw [condRow_sound r (by rw [mask, eval_word, hm])]

theorem cond_neg {m x y : Nat} {t : Bool} (hm : w m = maskOf t) (r : (condRow (nmask m) x y).Sat w) :
    t = false → (w x).toNat = (w y).toNat := by
  rintro rfl
  rw [condRow_sound r (not_mask (wd m) w false (by rw [eval_word, hm]))]

theorem nmask_eval {m : Nat} {t : Bool} (hm : w m = maskOf t) : (nmask m).eval w = maskOf !t :=
  not_mask (wd m) w t (by rw [eval_word, hm])

theorem mask_eval {m : Nat} {t : Bool} (hm : w m = maskOf t) : (mask m).eval w = maskOf t := by
  rw [mask, eval_word, hm]

theorem bit_eq_one {b : Nat} {t : Bool} (hb : w b = if t then 1#64 else 0#64) :
    (w b = 1#64) = (t = true) := by
  cases t <;> simp [hb]

theorem bit_toNat {b : Nat} {t : Bool} (hb : w b = if t then 1#64 else 0#64) :
    (w b).toNat = if t then 1 else 0 := by
  cases t <;> simp [hb]

/-- **The circuit of one update is the light client's `Step`.** Every trace satisfying the rows
and the compressions, whose published claim holds (a committee with the published root and a
signature accepted by `agg` on the published signing root with the published participants), is
a `Step` from the store its first 34 words hold to the store its last 34 words hold, for the
update the trace holds (`updateOf`), on every network whose sync-committee domain is `dom` from
epoch `e0` on. Who discharges `hdom`: the emitter, which pins `dom = n.domainAt e0` for a network
whose fork version is constant from `e0`. Who discharges `hc`, `ha`: the BLS circuit
(`Claim`). -/
theorem step_sound (agg : Aggregate) (n : Network) (dom : Word) (e0 : Nat)
    (hdom : ∀ e, e0 ≤ e → n.domainAt e = dom) (he0 : 32 * e0 + 1 < 2 ^ 64)
    (hr : ∀ r ∈ stepRows dom e0, r.Sat w) (hs : ∀ x ∈ stepInsts, ShaSat w x)
    {c : Committee} {σ : Bytes} (hc : c.root sha = wordOf w signerG)
    (ha : agg (wordOf w msgG).toList (participants c (bitsOf w)) σ) :
    Step agg n (stateOf w sIn) (updateOf w σ) (stateOf w sOut) := by
  have rC : ∀ r ∈ constAll dom e0, r.Sat w := fun r h => hr r (by
    simp only [stepRows, List.mem_append, h, true_or])
  have rK : ∀ r ∈ chunksAll, r.Sat w := fun r h => hr r (by
    simp only [stepRows, List.mem_append, h, true_or, or_true])
  have rB : ∀ r ∈ branchesAll, r.Sat w := fun r h => hr r (by
    simp only [stepRows, List.mem_append, h, true_or, or_true])
  have rS : ∀ r ∈ bitsAll, r.Sat w := fun r h => hr r (by
    simp only [stepRows, List.mem_append, h, true_or, or_true])
  have rA : ∀ r ∈ arithAll, r.Sat w := fun r h => hr r (by
    simp only [stepRows, List.mem_append, h, true_or, or_true])
  have rO : ∀ r ∈ outAll, r.Sat w := fun r h => hr r (by
    simp only [stepRows, List.mem_append, h, true_or, or_true])
  have rP : ∀ r ∈ popAll, r.Sat w := fun r h => hr r (by
    simp only [stepRows, List.mem_append, h, or_true])
  have iS : ∀ (l : List (List Nat × List Nat)), (∀ x ∈ l, x ∈ stepInsts) → ∀ x ∈ l, ShaSat w x :=
    fun l sub x h => hs x (sub x h)
  -- constants
  have hcr : ∀ r ∈ constRows ivW padW, r.Sat w := fun r h => rC r (by
    simp only [constAll, List.mem_append, h, true_or])
  have hz : wordOf w zeroG = Ssz.zero := pin_sound fun r h => rC r (by
    simp only [constAll, List.mem_append, h, true_or, or_true])
  have hd : wordOf w domG = dom := pin_sound fun r h => rC r (by
    simp only [constAll, List.mem_append, h, true_or, or_true])
  have one : (w oneW).toNat = 1 := pinWord_sound (by decide) (rC _ (by
    simp only [constAll, List.mem_append, List.mem_cons, true_or, or_true]))
  have fork : (w forkW).toNat = 32 * e0 + 1 := pinWord_sound he0 (rC _ (by
    simp only [constAll, List.mem_append, List.mem_cons, true_or, or_true]))
  have q342 : (w q342W).toNat = 342 := pinWord_sound (by decide) (rC _ (by
    simp only [constAll, List.mem_append, List.mem_cons, true_or, or_true]))
  have acc0 : (w accW).toNat = 0 := pinWord_sound (by decide) (rC _ (by
    simp only [constAll, List.mem_append, List.mem_cons, true_or, or_true]))
  -- headers and payloads
  have hAH : wordOf w attRootG = (headerOf w attH).root sha :=
    header_root attH obAH hcr hz (fun r h => rK r (by simp only [chunksAll, List.mem_append, h, true_or]))
      (fun r h => rK r (by simp only [chunksAll, List.mem_append, h, true_or, or_true]))
      (iS _ fun x h => by simp only [stepInsts, List.mem_append, h, true_or])
  have hFH : wordOf w finRootG = (headerOf w finH).root sha :=
    header_root finH obFH hcr hz (fun r h => rK r (by simp only [chunksAll, List.mem_append, h, true_or, or_true]))
      (fun r h => rK r (by simp only [chunksAll, List.mem_append, h, true_or, or_true]))
      (iS _ fun x h => by simp only [stepInsts, List.mem_append, h, true_or, or_true])
  have hAP : wordOf w attPayG = (payloadOf w attP).root sha :=
    payload_root attP obAP hcr hz
      (fun j hj r h => rK r (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, h⟩))))
      (iS _ fun x h => by simp only [stepInsts, List.mem_append, h, true_or, or_true])
  have hFP : wordOf w finPayG = (payloadOf w finP).root sha :=
    payload_root finP obFP hcr hz
      (fun j hj r h => rK r (List.mem_append_right _
        (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, h⟩)))
      (iS _ fun x h => by simp only [stepInsts, List.mem_append, h, true_or, or_true])
  -- selectors
  obtain ⟨tHas, mHas, bHas⟩ := bitRows_sound (b := hasB) (m := hasM) fun r h => rS r (by
    simp only [bitsAll, List.mem_append, h, true_or])
  obtain ⟨tSame, mSame, bSame⟩ := bitRows_sound (b := sameB) (m := sameM) fun r h => rS r (by
    simp only [bitsAll, List.mem_append, h, true_or, or_true])
  obtain ⟨tAttN, mAttN, bAttN⟩ := bitRows_sound (b := attNB) (m := attNM) fun r h => rS r (by
    simp only [bitsAll, List.mem_append, h, true_or, or_true])
  obtain ⟨tRot, mRot, bRot⟩ := bitRows_sound (b := rotB) (m := rotM) fun r h => rS r (by
    simp only [bitsAll, List.mem_append, h, true_or, or_true])
  obtain ⟨tAdv, mAdv, bAdv⟩ := bitRows_sound (b := advB) (m := advM) fun r h => rS r (by
    simp only [bitsAll, List.mem_append, h, true_or, or_true])
  obtain ⟨tRel, mRel, bRel⟩ := bitRows_sound (b := relB) (m := relM) fun r h => rS r (by
    simp only [bitsAll, List.mem_append, h, true_or, or_true])
  obtain ⟨tKn, mKn, bKn⟩ := bitRows_sound (b := knownW sIn) (m := knownM) fun r h => rS r (by
    simp only [bitsAll, List.mem_append, h, true_or, or_true])
  have prod (a b : SlabLin) (o : Nat) (s t : Bool) (ha : a.eval w = maskOf s) (hb : b.eval w = maskOf t)
      (mem : andMaskRow a b o ∈ bitsAll) : w o = maskOf (s && t) :=
    andMaskRow_sound (rS _ mem) s t ha hb
  have kHK := prod _ _ mHK tHas tKn (mask_eval mHas) (mask_eval mKn) (by
    simp only [bitsAll, List.mem_append, List.mem_cons, true_or, or_true])
  have kHKnA := prod _ _ mHKnA (tHas && tKn) (!tAttN) (by rw [eval_word, kHK]) (nmask_eval mAttN) (by
    simp only [bitsAll, List.mem_append, List.mem_cons, true_or, or_true])
  have kKA := prod _ _ mKA tKn tAttN (mask_eval mKn) (mask_eval mAttN) (by
    simp only [bitsAll, List.mem_append, List.mem_cons, true_or, or_true])
  have kKnA := prod _ _ mKnA tKn (!tAttN) (mask_eval mKn) (nmask_eval mAttN) (by
    simp only [bitsAll, List.mem_append, List.mem_cons, true_or, or_true])
  have kKR := prod _ _ mKR tKn tRot (mask_eval mKn) (mask_eval mRot) (by
    simp only [bitsAll, List.mem_append, List.mem_cons, true_or, or_true])
  have kKnR := prod _ _ mKnR tKn (!tRot) (mask_eval mKn) (nmask_eval mRot) (by
    simp only [bitsAll, List.mem_append, List.mem_cons, true_or, or_true])
  have lowOf (m o : SlabLin) (out : Nat) (t : Bool) (hm : m.eval w = maskOf t)
      (mem : andMaskRow m o out ∈ bitsAll) (ho : o = SlabLin.const lowMask) :
      w out = if t then lowMask else 0#64 := by
    have e := PanZk.Passkey.Sha256Slab.andRow_eq (rS _ mem)
    rw [eval_word, hm, ho, eval_const] at e
    rw [e]
    cases t <;> simp only [maskOf, ↓reduceIte, Bool.false_eq_true, BitVec.allOnes_and, BitVec.zero_and]
  have kHasL := lowOf (mask hasM) _ hasL tHas (mask_eval mHas) (by
    simp only [bitsAll, List.mem_append, List.mem_cons, true_or, or_true]) rfl
  have kHknaL := lowOf (wd mHKnA) _ hknaL _ (by rw [eval_word, kHKnA]) (by
    simp only [bitsAll, List.mem_append, List.mem_cons, true_or, or_true]) rfl
  -- arithmetic
  have rowA (r : SlabAndRow) (h : r ∈ arithAll) : r.Sat w := rA r h
  have add (a b s : Nat) (mem : ∀ r ∈ addNoOverflowRows a b s, r ∈ arithAll) :
      (w a).toNat + (w b).toNat = (w s).toNat :=
    addNoOverflowRows_sound fun r h => rA r (mem r h)
  have perS := period_sound (rowA (periodRow pS (slotW sIn)) (by
    simp only [arithAll, List.mem_append, List.mem_cons, true_or]))
  have perA := period_sound (rowA (periodRow pA attH) (by
    simp only [arithAll, List.mem_append, List.mem_cons, true_or, or_true]))
  have perF := period_sound (rowA (periodRow pF finH) (by
    simp only [arithAll, List.mem_append, List.mem_cons, true_or, or_true]))
  have perG := period_sound (rowA (periodRow pG sigW) (by
    simp only [arithAll, List.mem_append, List.mem_cons, true_or, or_true]))
  have eS1 := add pS oneW pS1 fun r h => by simp only [arithAll, List.mem_append, h, true_or, or_true]
  have eSS1 := add (slotW sIn) oneW sS1 fun r h => by
    simp only [arithAll, List.mem_append, h, true_or, or_true]
  have eD1 := add finH d1 attH fun r h => by simp only [arithAll, List.mem_append, h, true_or, or_true]
  have eA1 := add attH oneW a1 fun r h => by simp only [arithAll, List.mem_append, h, true_or, or_true]
  have eD2 := add a1 d2 sigW fun r h => by simp only [arithAll, List.mem_append, h, true_or, or_true]
  have eD3 := add forkW d3 sigW fun r h => by simp only [arithAll, List.mem_append, h, true_or, or_true]
  have eD4 := add sS1 d4 tA fun r h => by simp only [arithAll, List.mem_append, h, true_or, or_true]
  have eD5 := add sS1 d5 tF fun r h => by simp only [arithAll, List.mem_append, h, true_or, or_true]
  have eD6 := add finH d6 tS fun r h => by simp only [arithAll, List.mem_append, h, true_or, or_true]
  have cnd (r : SlabAndRow) (h : r ∈ arithAll) : r.Sat w := rA r h
  have sameP := cond_pos (x := pG) (y := pS) mSame (cnd _ (by
    simp only [arithAll, List.mem_append, List.mem_cons, true_or, or_true]))
  have sameN := cond_neg (x := pG) (y := pS1) mSame (cnd _ (by
    simp only [arithAll, List.mem_append, List.mem_cons, true_or, or_true]))
  have sameK := cond_neg (x := knownW sIn) (y := oneW) mSame (cnd _ (by
    simp only [arithAll, List.mem_append, List.mem_cons, true_or, or_true]))
  have relP := cond_pos (x := tA) (y := attH) mRel (cnd _ (by
    simp only [arithAll, List.mem_append, List.mem_cons, true_or, or_true]))
  have relK := cond_neg (x := knownW sIn) (y := accW) mRel (cnd _ (by
    simp only [arithAll, List.mem_append, List.mem_cons, true_or, or_true]))
  have relH := cond_neg (x := hasB) (y := oneW) mRel (cnd _ (by
    simp only [arithAll, List.mem_append, List.mem_cons, true_or, or_true]))
  have advP := cond_pos (x := tF) (y := finH) mAdv (cnd _ (by
    simp only [arithAll, List.mem_append, List.mem_cons, true_or, or_true]))
  have advN := cond_neg (x := tS) (y := slotW sIn) mAdv (cnd _ (by
    simp only [arithAll, List.mem_append, List.mem_cons, true_or, or_true]))
  have advK := cond_neg (x := knownW sIn) (y := accW) mAdv (cnd _ (by
    simp only [arithAll, List.mem_append, List.mem_cons, true_or, or_true]))
  have advH := cond_neg (x := hasB) (y := oneW) mAdv (cnd _ (by
    simp only [arithAll, List.mem_append, List.mem_cons, true_or, or_true]))
  have unkF := cond_neg (x := pF) (y := pS) mKn (cnd _ (by
    simp only [arithAll, List.mem_append, List.mem_cons, true_or, or_true]))
  have mcond (m x y : Nat) (t : Bool) (hm : w m = maskOf t) (h : condRow (wd m) x y ∈ arithAll) :
      t = true → (w x).toNat = (w y).toNat := cond_pos hm (cnd _ h)
  have kAttP := mcond mKnA pA pS _ kKnA (by
    simp only [arithAll, List.mem_append, List.mem_cons, true_or, or_true])
  have kAttN := mcond mKA pA pS1 _ kKA (by
    simp only [arithAll, List.mem_append, List.mem_cons, true_or, or_true])
  have kFinP := mcond mKnR pF pS _ kKnR (by
    simp only [arithAll, List.mem_append, List.mem_cons, true_or, or_true])
  have kFinN := mcond mKR pF pS1 _ kKR (by
    simp only [arithAll, List.mem_append, List.mem_cons, true_or, or_true])
  have nextEq : (tHas && tKn && !tAttN) = true → wordOf w nextRootG = wordOf w (nxtG sIn) :=
    fun h => condGroup_sound (m := wd hknaL) (g := nextRootG) (h := nxtG sIn)
      (fun r hr => rA r (List.mem_append_right _ hr)) (by rw [eval_word, kHknaL, h]; rfl)
  -- branches
  have rBi (l : List SlabAndRow) (sub : ∀ r ∈ l, r ∈ branchesAll) : ∀ r ∈ l, r.Sat w :=
    fun r h => rB r (sub r h)
  have bAX := branch_ok (leaf := attPayG) (i := 25) (path := pathOf attX 4) (ob := obAX) hcr
    (iS _ fun x h => by simp only [stepInsts, List.mem_append, h, true_or, or_true])
    (eqGroup_sound (g := branchRoot attPayG 25 (pathOf attX 4) obAX) (h := at_ (attH + 34))
      (rBi _ fun r h => by simp only [branchesAll, List.mem_append, h, true_or]))
    (by decide) (by simp [pathOf])
  have bFX := branch_ok (leaf := finPayG) (i := 25) (path := pathOf finX 4) (ob := obFX) hcr
    (iS _ fun x h => by simp only [stepInsts, List.mem_append, h, true_or, or_true])
    (eqGroup_sound (g := branchRoot finPayG 25 (pathOf finX 4) obFX) (h := at_ (finH + 34))
      (rBi _ fun r h => by simp only [branchesAll, List.mem_append, h, true_or, or_true]))
    (by decide) (by simp [pathOf])
  have bFin := branch_ok (leaf := finRootG) (i := 169) (path := pathOf finalityB 7) (ob := obFin) hcr
    (iS _ fun x h => by simp only [stepInsts, List.mem_append, h, true_or, or_true])
    (eqGroup_sound (g := branchRoot finRootG 169 (pathOf finalityB 7) obFin) (h := at_ (attH + 26))
      (rBi _ fun r h => by simp only [branchesAll, List.mem_append, h, true_or, or_true]))
    (by decide) (by simp [pathOf])
  have bNext : tHas = true → branch sha (wordOf w nextRootG) ((pathOf nextB 6).map (wordOf w)) 87
      (wordOf w (at_ (attH + 26))) = true := fun t =>
    branch_ok hcr (iS _ fun x h => by simp only [stepInsts, List.mem_append, h, true_or, or_true])
      (condGroup_sound (m := wd hasL) (g := branchRoot nextRootG 87 (pathOf nextB 6) obN)
        (h := at_ (attH + 26)) (rBi _ fun r h => by simp only [branchesAll, List.mem_append, h, true_or, or_true])
        (by rw [eval_word, kHasL, t]; rfl)) (by decide) (by simp [pathOf])
  have hMsg : wordOf w msgG = sha ((headerOf w attH).root sha) dom := by
    rw [eqGroup_sound (g := msgG) (h := at_ (obS + 8))
        (rBi _ fun r h => by simp only [branchesAll, List.mem_append, h, or_true]),
      pair_sound w ivW padW attRootG domG obS hcr
        (iS _ fun x h => by simp only [stepInsts, List.mem_append, h, or_true]), hAH, hd]
  -- outputs
  have rOi (l : List SlabAndRow) (sub : ∀ r ∈ l, r ∈ outAll) : ∀ r ∈ l, r.Sat w :=
    fun r h => rO r (sub r h)
  have oSigner := muxGroup_sound (m := mask sameM) (a := curG sIn) (c := nxtG sIn) (out := signerG) (rOi _ fun r h => by simp only [outAll, List.mem_append, h, true_or])
    tSame (mask_eval mSame)
  have hClean : wordOf w finCleanG = wordOf w finRootG := wordOf_congr_u fun i hi =>
    cleanRow_sound (rOi ((List.range 8).map fun i => cleanRow (finRootG i) (finCleanG i))
      (fun r h => by simp only [outAll, List.mem_append, h, true_or, or_true]) _
      (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
  have oFin := muxGroup_sound (m := mask advM) (a := finCleanG) (c := finG sIn) (out := finG sOut) (rOi _ fun r h => by simp only [outAll, List.mem_append, h, true_or, or_true])
    tAdv (mask_eval mAdv)
  have oSlot := muxRow_sound (m := mask advM) (a := finH) (c := slotW sIn) (out := slotW sOut) (rO _ (by
    simp only [outAll, List.mem_append, List.mem_cons, true_or, or_true])) tAdv (mask_eval mAdv)
  have oRoot := muxGroup_sound (m := mask advM) (a := at_ (finP + 16)) (c := srootG sIn)
    (out := srootG sOut) (rOi _ fun r h => by simp only [outAll, List.mem_append, h, true_or, or_true])
    tAdv (mask_eval mAdv)
  have oCur := muxGroup_sound (m := wd mKR) (a := nxtG sIn) (c := curG sIn) (out := curG sOut) (rOi _ fun r h => by simp only [outAll, List.mem_append, h, true_or, or_true])
    (tKn && tRot) (by rw [eval_word, kKR])
  have oNew := muxGroup_sound (m := mask hasM) (a := nextRootG) (c := zeroG) (out := newNextG) (rOi _ fun r h => by simp only [outAll, List.mem_append, h, true_or, or_true])
    tHas (mask_eval mHas)
  have oNxt := muxGroup_sound (m := nmask mKnR) (a := newNextG) (c := nxtG sIn) (out := nxtG sOut)
    (rOi _ fun r h => by simp only [outAll, List.mem_append, h, true_or, or_true])
    (!(tKn && !tRot)) (nmask_eval kKnR)
  have oKn := muxRow_sound (m := nmask mKnR) (a := hasB) (c := knownW sIn) (out := knownW sOut) (rO _ (by
    simp only [outAll, List.mem_append, List.mem_cons, true_or, or_true]))
    (!(tKn && !tRot)) (nmask_eval kKnR)
  -- participation
  have pop := popRows_sound 512 fun r h => rP r (List.mem_append_left _ h)
  have thr := addNoOverflowRows_sound fun r h => rP r (List.mem_append_right _ h)
  -- the decoded update and stores
  have uA : (updateOf w σ).attSlot = (w attH).toNat := by
    simp [Update.attSlot, updateOf, headerOf]
  have uF : (updateOf w σ).finSlot = (w finH).toNat := by
    simp [Update.finSlot, updateOf, headerOf]
  have uG : (updateOf w σ).sigSlot = (w sigW).toNat := by
    simp [Update.sigSlot, updateOf]
  have sNext : (stateOf w sIn).next = if tKn then some (wordOf w (nxtG sIn)) else none := by
    cases tKn <;> simp [stateOf, bKn]
  have uNext : (updateOf w σ).next =
      if tHas then some (wordOf w nextRootG, wordsOf w nextB 6) else none := by
    cases tHas <;> simp [updateOf, bHas]
  have kn := bit_toNat bKn
  have hn := bit_toNat bHas
  have sSlot : (stateOf w sIn).slot = (w (slotW sIn)).toNat := rfl
  unfold period at *
  have hA := uA; have hF := uF; have hG := uG
  refine
    { attested := by
        show branch sha ((payloadOf w attP).root sha) (wordsOf w attX 4) 25 (wordOf w (at_ (attH + 34))) = true
        rw [← hAP]; exact bAX
      finalized := by
        show branch sha ((payloadOf w finP).root sha) (wordsOf w finX 4) 25 (wordOf w (at_ (finH + 34))) = true
        rw [← hFP]; exact bFX
      order := by rw [uA, uF, uG]; omega
      relevant := ?_
      finalBranch := by
        show branch sha ((headerOf w finH).root sha) (wordsOf w finalityB 7) 169
          (wordOf w (at_ (attH + 26))) = true
        rw [← hFH]; exact bFin
      nextBranch := ?_
      nextKnown := ?_
      supermajority := ?_
      signed := ?_
      advances := ?_
      known := ?_
      result := ?_ }
  · -- relevance
    cases tRel
    · have k0 := relK rfl
      have h1 := relH rfl
      have kf : tKn = false := by cases tKn <;> simp_all
      have hf : tHas = true := by cases tHas <;> simp_all
      have sm : tSame = true := by
        cases tSame
        · have := sameK rfl; simp_all
        · rfl
      have := unkF kf
      have := sameP sm
      refine .inr ⟨by rw [sNext, kf]; rfl, by rw [uNext, hf]; rfl, ?_⟩
      rw [uA, sSlot]
      have := Nat.div_le_div_right (c := 8192) (show (w finH).toNat ≤ (w attH).toNat by omega)
      have := Nat.div_le_div_right (c := 8192) (show (w attH).toNat ≤ (w sigW).toNat by omega)
      unfold period
      omega
    · have := relP rfl
      exact .inl (by rw [uA, sSlot]; omega)
  · intro r path e
    rw [uNext] at e
    cases tHas
    · simp at e
    · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact bNext rfl
  · intro r path q e hp hq
    rw [uNext] at e
    rw [sNext] at hq
    cases tHas
    · simp at e
    · cases tKn
      · simp at hq
      · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at e hq
        obtain ⟨rfl, -⟩ := e
        subst hq
        cases tAttN
        · exact nextEq rfl
        · have := kAttN rfl
          rw [uA, sSlot] at hp
          unfold period at hp
          omega
  · show Quorum.quorum (bitsOf w) = true
    rw [Quorum.quorum_iff, count_bits]
    omega
  · refine ⟨c, ?_, ?_⟩
    · rw [hc, oSigner]
      unfold signer period
      rw [uG, sSlot]
      cases tSame
      · have := sameN rfl
        have k1 := sameK rfl
        have kt : tKn = true := by cases tKn <;> simp_all
        rw [ite_eq_right (by omega), ite_eq_left (by omega), sNext, kt]
        rfl
      · have := sameP rfl
        rw [ite_eq_left (by omega)]
        rfl
    · have dm : n.domainFor (updateOf w σ).sigSlot = dom := by
        unfold Network.domainFor epoch
        rw [uG]
        exact hdom _ (by omega)
      show agg (sha ((headerOf w attH).root sha) (n.domainFor (updateOf w σ).sigSlot)).toList
        (participants c (bitsOf w)) σ
      rw [dm, ← hMsg]
      exact ha
  · cases tAdv
    · have k0 := advK rfl
      have h1 := advH rfl
      have kf : tKn = false := by cases tKn <;> simp_all
      have hf : tHas = true := by cases tHas <;> simp_all
      have sm : tSame = true := by
        cases tSame
        · have := sameK rfl; simp_all
        · rfl
      have := unkF kf
      have := sameP sm
      refine .inr ⟨by rw [sNext, kf]; rfl, by rw [uNext, hf]; rfl, ?_⟩
      rw [uA, uF]
      have := Nat.div_le_div_right (c := 8192) (show (w finH).toNat ≤ (w attH).toNat by omega)
      have := Nat.div_le_div_right (c := 8192) (show (w attH).toNat ≤ (w sigW).toNat by omega)
      unfold period
      omega
    · have := advP rfl
      exact .inl (by rw [uF, sSlot]; omega)
  · intro none_
    rw [sNext] at none_
    have kf : tKn = false := by cases tKn <;> simp_all
    rw [uF, sSlot]
    have := unkF kf
    unfold period
    omega
  · -- the next store
    have advIff : (tAdv = true) = ((stateOf w sIn).slot < (updateOf w σ).finSlot) := by
      rw [sSlot, uF]
      cases tAdv
      · have := advN rfl
        simp only [Bool.false_eq_true]
        apply propext
        constructor
        · intro h; cases h
        · intro h; omega
      · have := advP rfl
        apply propext
        constructor
        · intro _; omega
        · intro _; rfl
    have com1 : wordOf w (curG sOut) = (committees (stateOf w sIn) (updateOf w σ)).1 := by
      rw [oCur]
      unfold committees
      rw [sNext]
      cases tKn
      · rfl
      · cases tRot
        · have := kFinP rfl
          simp only [↓reduceIte, Bool.true_and, Bool.false_eq_true]
          rw [ite_eq_right (by rw [uF, sSlot]; unfold period; omega)]
          rfl
        · have := kFinN rfl
          simp only [↓reduceIte, Bool.true_and]
          rw [ite_eq_left (by rw [uF, sSlot]; unfold period; omega)]
    have com2 : (stateOf w sOut).next = (committees (stateOf w sIn) (updateOf w σ)).2 := by
      unfold committees
      rw [sNext, uNext]
      have outNext : (stateOf w sOut).next =
          if w (knownW sOut) = 1#64 then some (wordOf w (nxtG sOut)) else none := rfl
      rw [outNext, oKn, oNxt, oNew]
      cases tKn
      · cases tHas <;> simp [bHas]
      · have k1 : w (knownW sIn) = 1#64 := by rw [bKn]; rfl
        cases tRot
        · have := kFinP rfl
          have ne : ¬ (period (updateOf w σ).finSlot = period (stateOf w sIn).slot + 1) := by
            rw [uF, sSlot]; unfold period; omega
          simp only [↓reduceIte, Bool.true_and, Bool.false_eq_true, Bool.not_false, Bool.not_true,
            ne, k1]
        · have := kFinN rfl
          have eq : period (updateOf w σ).finSlot = period (stateOf w sIn).slot + 1 := by
            rw [uF, sSlot]; unfold period; omega
          simp only [↓reduceIte, Bool.true_and, Bool.not_true, Bool.not_false, eq]
          cases tHas <;> simp [bHas]
    have state (x : State) : x = ⟨x.finalized, x.slot, x.stateRoot, x.current, x.next⟩ := rfl
    unfold apply
    split
    · next lt =>
      have ta : tAdv = true := by rw [advIff]; exact lt
      have e1 : wordOf w (finG sOut) = (updateOf w σ).finalized.beacon.root sha := by
        rw [oFin, ta, ite_eq_left rfl, hClean]; exact hFH
      have e2 : (w (slotW sOut)).toNat = (updateOf w σ).finSlot := by
        rw [oSlot, ta, ite_eq_left rfl, uF]
      have e3 : wordOf w (srootG sOut) = (updateOf w σ).finalized.execution.stateRoot := by
        rw [oRoot, ta, ite_eq_left rfl]; rfl
      rw [state (stateOf w sOut)]
      show State.mk (wordOf w (finG sOut)) (w (slotW sOut)).toNat (wordOf w (srootG sOut))
        (wordOf w (curG sOut)) (stateOf w sOut).next = _
      rw [e1, e2, e3, com1, com2]
    · next ge =>
      have ta : tAdv = false := by
        cases h : tAdv
        · rfl
        · rw [h] at advIff; exact absurd (advIff ▸ rfl) ge
      have e1 : wordOf w (finG sOut) = (stateOf w sIn).finalized := by
        rw [oFin, ta]; rfl
      have e2 : (w (slotW sOut)).toNat = (stateOf w sIn).slot := by
        rw [oSlot, ta]; rfl
      have e3 : wordOf w (srootG sOut) = (stateOf w sIn).stateRoot := by
        rw [oRoot, ta]; rfl
      rw [state (stateOf w sOut)]
      show State.mk (wordOf w (finG sOut)) (w (slotW sOut)).toNat (wordOf w (srootG sOut))
        (wordOf w (curG sOut)) (stateOf w sOut).next = _
      rw [e1, e2, e3, com1, com2]

end Sound

/-! ## The emitted circuits -/

open Dsig.Compiler.SlabArx (SlabArxCircuit ArxBlock)
open Dsig.Compiler.SlabCall (Circuit formBlock formBlock_sat templateOf rename_sound)

/-- The public words: the store in, the claim, the store out. -/
def pubWords : List Nat := List.range 92

theorem stepInsts_shape : ∀ x ∈ stepInsts, x.1.length = 24 ∧ x.2.length = 8 := by
  intro x hx
  simp only [stepInsts, List.mem_append] at hx
  rcases hx with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · exact treeInsts_shape _ _ _ _ _ x h
  · exact treeInsts_shape _ _ _ _ _ x h
  · exact treeInsts_shape _ _ _ _ _ x h
  · exact treeInsts_shape _ _ _ _ _ x h
  · exact branchInsts_shape _ _ _ _ _ _ x h
  · exact branchInsts_shape _ _ _ _ _ _ x h
  · exact branchInsts_shape _ _ _ _ _ _ x h
  · exact branchInsts_shape _ _ _ _ _ _ x h
  · exact pairInsts_shape _ _ _ _ _ x h

/-- The circuit with its compressions as one add-rotate-xor block of `Sha256Arx.prog`, run by
the batched template prover (`SlabCall.ofSlabArx` is its `SLCL` form). -/
def stepCircuit (dom : Word) (e0 : Nat) : SlabArxCircuit where
  base := { numWords := stepWords, pubIoWords := pubWords, andRows := stepRows dom e0 }
  arx := [⟨32, Dsig.Curves.Sha256Arx.prog, stepInsts⟩]

/-- **What the emitted circuit says.** -/
theorem stepCircuit_sound (agg : Aggregate) (n : Network) (dom : Word) (e0 : Nat)
    (hdom : ∀ e, e0 ≤ e → n.domainAt e = dom) (he0 : 32 * e0 + 1 < 2 ^ 64)
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) (h : (stepCircuit dom e0).Sat pubIo w)
    {c : Committee} {σ : Bytes} (hc : c.root sha = wordOf w signerG)
    (ha : agg (wordOf w msgG).toList (participants c (bitsOf w)) σ) :
    Step agg n (stateOf w sIn) (updateOf w σ) (stateOf w sOut) :=
  step_sound agg n dom e0 hdom he0 h.1.2.2.1 (h.2 _ (List.mem_singleton_self _)) hc ha

/-- The program the recursive cycle registers: the rows, then each compression as the rows of
`Sha256Slab.compressRows` (`Sha256ArxChain.instsRows`), moved to 1024-word slots and gathered
into one uniform block (`formBlock`), as `PanZk.Solana.FoldJoinBlocks` does. -/
def shaBase : Nat := stepWords

def stepSlab (dom : Word) (e0 : Nat) : Circuit :=
  ⟨{ numWords := shaBase + 936 * 196, pubIoWords := pubWords,
     andRows := stepRows dom e0 ++ PanZk.Passkey.Sha256ArxChain.instsRows stepInsts shaBase }, []⟩

def slotBase : Nat := (shaBase + 1023) / 1024 * 1024

def place (j : Nat) : Nat :=
  if shaBase ≤ j then slotBase + (j - shaBase) / 936 * 1024 + (j - shaBase) % 936 else j

def blockedWords : Nat := slotBase + 1024 * 196

def shaBlock : Dsig.Compiler.SlabCircuit.UniformRowBlock :=
  templateOf (PanZk.Passkey.Sha256Slab.compressRows slotBase) slotBase 936 1024 196

def stepBlocked (dom : Word) (e0 : Nat) : Option Circuit :=
  formBlock shaBlock ((stepSlab dom e0).rename place blockedWords)

/-- **What the cycle program says.** A satisfying witness of the blocked program, read through
`place`, is a `Step`. Who discharges `hb`: the emitter, which writes the circuit `stepBlocked`
returns. -/
theorem stepBlocked_sound (agg : Aggregate) (n : Network) (dom : Word) (e0 : Nat)
    (hdom : ∀ e, e0 ≤ e → n.domainAt e = dom) (he0 : 32 * e0 + 1 < 2 ^ 64)
    {cb : Circuit} (hb : stepBlocked dom e0 = some cb)
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) (h : cb.Sat pubIo w)
    {c : Committee} {σ : Bytes} (hc : c.root sha = wordOf (fun i => w (place i)) signerG)
    (ha : agg (wordOf (fun i => w (place i)) msgG).toList (participants c (bitsOf fun i => w (place i))) σ) :
    Step agg n (stateOf (fun i => w (place i)) sIn) (updateOf (fun i => w (place i)) σ)
      (stateOf (fun i => w (place i)) sOut) := by
  have h1 := (formBlock_sat shaBlock _ cb hb pubIo w).1 h
  have h2 := rename_sound place blockedWords (stepSlab dom e0) rfl pubIo w h1
  have rows := h2.1.2.2.1
  exact step_sound agg n dom e0 hdom he0
    (fun r hr => rows r (List.mem_append_right _ (List.mem_append_left _ hr)))
    (PanZk.Passkey.Sha256ArxChain.instsRows_sound _ stepInsts shaBase stepInsts_shape
      fun r hr => rows r (List.mem_append_right _ (List.mem_append_right _ hr))) hc ha

/-- The store words of `place`d witnesses are the witness's own: the ports lie below `shaBase`. -/
theorem place_low (j : Nat) (hj : j < shaBase) : place j = j := by
  unfold place; rw [ite_eq_right (by omega)]


/-! ## The bootstrap

`bootRows` and `bootInsts` open the store `initialize_light_client_store` builds from a trusted
block root: the header (at `attH`) whose root is the public root (words `0 .. 7`), its execution
payload header (at `attP`) by its branch at 25 to the body root, and the current committee's root
(at `curG sIn`) by its branch at 86 (siblings at `finalityB`) to the state root. The store it
opens is the public words `58 .. 91`, as a Step's output. The words are the Step layout's, so the
same gadget facts apply. -/

def rootG : Grp := at_ 0

def bootRows : List SlabAndRow :=
  constRows ivW padW ++ pinRows zeroG Ssz.zero ++
  chunkRows attH (at_ (attH + 1)) ++ chunkRows (attH + 9) (at_ (attH + 10)) ++
  (List.range 6).flatMap (fun j => chunkRows (attP + 136 + j) (at_ (attP + 8 * intField j))) ++
  eqGroup attRootG rootG ++
  eqGroup (branchRoot attPayG 25 (pathOf attX 4) obAX) (at_ (attH + 34)) ++
  eqGroup (branchRoot (curG sIn) 86 (pathOf finalityB 6) obFin) (at_ (attH + 26)) ++
  eqGroup (finG sOut) rootG ++ [SlabAndRow.eqLin (wd (slotW sOut)) (wd attH)] ++
  eqGroup (srootG sOut) (at_ (attP + 16)) ++ eqGroup (curG sOut) (curG sIn) ++
  eqGroup (nxtG sOut) zeroG ++ [pinWord (knownW sOut) 0]

def bootInsts : List (List Nat × List Nat) :=
  treeInsts ivW padW 3 (hdrLeaf attH) obAH ++ treeInsts ivW padW 5 (payLeaf attP) obAP ++
  branchInsts ivW padW attPayG 25 (pathOf attX 4) obAX ++
  branchInsts ivW padW (curG sIn) 86 (pathOf finalityB 6) obFin

def bootstrapOf (w : Nat → BitVec 64) : Bootstrap :=
  ⟨⟨headerOf w attH, payloadOf w attP, wordsOf w attX 4⟩, wordOf w (curG sIn), wordsOf w finalityB 6⟩

/-- **The bootstrap circuit opens the light client's store from the public root.** -/
theorem boot_sound (w : Nat → BitVec 64) (hr : ∀ r ∈ bootRows, r.Sat w)
    (hs : ∀ x ∈ bootInsts, ShaSat w x) :
    Boot (wordOf w rootG) (bootstrapOf w) (stateOf w sOut) := by
  have row (l : List SlabAndRow) (sub : ∀ r ∈ l, r ∈ bootRows) : ∀ r ∈ l, r.Sat w :=
    fun r h => hr r (sub r h)
  have ins (l : List (List Nat × List Nat)) (sub : ∀ x ∈ l, x ∈ bootInsts) : ∀ x ∈ l, ShaSat w x :=
    fun x h => hs x (sub x h)
  have hcr := row (constRows ivW padW) fun r h => by simp only [bootRows, List.mem_append, h, true_or]
  have hz : wordOf w zeroG = Ssz.zero := pin_sound (g := zeroG) (v := Ssz.zero) (row _ fun r h => by
    simp only [bootRows, List.mem_append, h, true_or, or_true])
  have hAH : wordOf w attRootG = (headerOf w attH).root sha :=
    header_root attH obAH hcr hz (row _ fun r h => by simp only [bootRows, List.mem_append, h, true_or, or_true])
      (row _ fun r h => by simp only [bootRows, List.mem_append, h, true_or, or_true])
      (ins _ fun x h => by simp only [bootInsts, List.mem_append, h, true_or])
  have hAP : wordOf w attPayG = (payloadOf w attP).root sha :=
    payload_root attP obAP hcr hz
      (fun j hj r h => hr r (by
        simp only [bootRows, List.mem_append]
        exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr
          (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, h⟩))))))))))))
      (ins _ fun x h => by simp only [bootInsts, List.mem_append, h, true_or, or_true])
  have root : wordOf w attRootG = wordOf w rootG := eqGroup_sound (g := attRootG) (h := rootG)
    (row _ fun r h => by simp only [bootRows, List.mem_append, h, true_or, or_true])
  have bX := branch_ok (leaf := attPayG) (i := 25) (path := pathOf attX 4) (ob := obAX) hcr
    (ins _ fun x h => by simp only [bootInsts, List.mem_append, h, true_or, or_true])
    (eqGroup_sound (g := branchRoot attPayG 25 (pathOf attX 4) obAX) (h := at_ (attH + 34))
      (row _ fun r h => by simp only [bootRows, List.mem_append, h, true_or, or_true]))
    (by decide) (by simp [pathOf])
  have bC := branch_ok (leaf := curG sIn) (i := 86) (path := pathOf finalityB 6) (ob := obFin) hcr
    (ins _ fun x h => by simp only [bootInsts, List.mem_append, h, or_true])
    (eqGroup_sound (g := branchRoot (curG sIn) 86 (pathOf finalityB 6) obFin) (h := at_ (attH + 26))
      (row _ fun r h => by simp only [bootRows, List.mem_append, h, true_or, or_true]))
    (by decide) (by simp [pathOf])
  have oFin := eqGroup_sound (g := finG sOut) (h := rootG)
    (row _ fun r h => by simp only [bootRows, List.mem_append, h, true_or, or_true])
  have oSlot := (eqLin_sat_iff w _ _).1 (row [SlabAndRow.eqLin (wd (slotW sOut)) (wd attH)]
    (fun r h => by simp only [bootRows, List.mem_append, h, true_or, or_true]) _ List.mem_cons_self)
  rw [eval_word, eval_word] at oSlot
  have oRoot := eqGroup_sound (g := srootG sOut) (h := at_ (attP + 16))
    (row _ fun r h => by simp only [bootRows, List.mem_append, h, true_or, or_true])
  have oCur := eqGroup_sound (g := curG sOut) (h := curG sIn)
    (row _ fun r h => by simp only [bootRows, List.mem_append, h, true_or, or_true])
  have oKn := pinWord_sound (x := knownW sOut) (n := 0) (by decide)
    (hr _ (by simp only [bootRows, List.mem_append, List.mem_cons, true_or, or_true]))
  refine ⟨?_, ?_, ?_, ?_⟩
  · show branch sha ((payloadOf w attP).root sha) (wordsOf w attX 4) 25 (wordOf w (at_ (attH + 34))) = true
    rw [← hAP]; exact bX
  · show (headerOf w attH).root sha = wordOf w rootG
    rw [← hAH, root]
  · exact bC
  · have kn : ¬ w (knownW sOut) = 1#64 := by
      intro e; rw [e] at oKn; simp at oKn
    show (⟨wordOf w (finG sOut), (w (slotW sOut)).toNat, wordOf w (srootG sOut), wordOf w (curG sOut),
      if w (knownW sOut) = 1#64 then some (wordOf w (nxtG sOut)) else none⟩ : State) = _
    rw [oFin, oSlot, oRoot, oCur, ite_eq_right kn]
    simp [bootstrapOf, headerOf]
    rfl

def bootCircuit : SlabArxCircuit where
  base := { numWords := stepWords, pubIoWords := List.range 8 ++ (List.range 34).map (sOut + ·),
            andRows := bootRows }
  arx := [⟨32, Dsig.Curves.Sha256Arx.prog, bootInsts⟩]

/-! ## A receipt from traces -/

/-- Update traces from the store `s` to the store `t`: each satisfies the circuit's rows and
compressions with its claim, starts from the store the previous one ended in, and the first
starts from `s`. -/
inductive Traces (agg : Aggregate) (dom : Word) (e0 : Nat) :
    State → List ((Nat → BitVec 64) × Bytes) → State → Prop
  | nil (s : State) : Traces agg dom e0 s [] s
  | cons {s t : State} {w : Nat → BitVec 64} {σ : Bytes} {rest : List ((Nat → BitVec 64) × Bytes)}
      (start : stateOf w sIn = s) (rows : ∀ r ∈ stepRows dom e0, r.Sat w)
      (insts : ∀ x ∈ stepInsts, ShaSat w x)
      (claim : ∃ c : Committee, c.root sha = wordOf w signerG ∧
        agg (wordOf w msgG).toList (participants c (bitsOf w)) σ)
      (tail : Traces agg dom e0 (stateOf w sOut) rest t) : Traces agg dom e0 s ((w, σ) :: rest) t

/-- **Traces are a chain of steps.** -/
theorem chain_of_traces {agg : Aggregate} {n : Network} {dom : Word} {e0 : Nat}
    (hdom : ∀ e, e0 ≤ e → n.domainAt e = dom) (he0 : 32 * e0 + 1 < 2 ^ 64)
    {s t : State} {ts : List ((Nat → BitVec 64) × Bytes)} (h : Traces agg dom e0 s ts t) :
    Chain agg n s (ts.map fun p => updateOf p.1 p.2) t := by
  induction h with
  | nil s => exact Chain.nil s
  | cons start rows insts claim _ ih =>
    obtain ⟨c, hc, ha⟩ := claim
    have st := step_sound _ n dom e0 hdom he0 rows insts hc ha
    rw [start] at st
    exact Chain.cons st ih

/-- **A bootstrap trace and update traces are a receipt** from the bootstrap's public root. -/
theorem receipt_of_traces {agg : Aggregate} {n : Network} {dom : Word} {e0 : Nat}
    (hdom : ∀ e, e0 ≤ e → n.domainAt e = dom) (he0 : 32 * e0 + 1 < 2 ^ 64)
    {wb : Nat → BitVec 64} (br : ∀ r ∈ bootRows, r.Sat wb) (bi : ∀ x ∈ bootInsts, ShaSat wb x)
    {t : State} {ts : List ((Nat → BitVec 64) × Bytes)}
    (h : Traces agg dom e0 (stateOf wb sOut) ts t) :
    Receipt agg n (wordOf wb rootG) (ts.map fun p => updateOf p.1 p.2) t :=
  ⟨bootstrapOf wb, stateOf wb sOut, boot_sound wb br bi, chain_of_traces hdom he0 h⟩

end Dreggference.Finality.EthStep
