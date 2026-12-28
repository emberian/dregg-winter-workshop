-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredMosaicLeg
import PanZk.Zkvm.SolanaSquaredBook.Sound
import Dsig.Compiler.SlabKeccak
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# Registered `RVCFGK01` RV64IMC guest programs as ClosingBook children

Compiles a registered `RVCFGK01` + `SSQMOSVK1` RV64IMC guest (with arbitrary data-dependent
branches, loops, and byte-addressed `ByteMem` stack/heap RAM) into a fixed 6-region `SemBook`
child of `SolanaSquared.Closing`:

- `--rvcfg-leg <cfg.key> <cfg.mosvk> <states> <dest>` (`StateAbi ⟨4, 3⟩`, registered under
  `provenKey` head `18`, zero custody gains):
  - Guest stdin: `pre[states]` (`8 * states` LE bytes) ++ arbitrary `call_args`.
  - Guest stdout: `post[states]` (`8 * states` LE bytes).
- `--rvcfg-port-leg <cfg.key> <cfg.mosvk> <states> <asset> <dest>` (`StateAbi ⟨4, 17⟩`,
  registered under `boundKey` head `23`, Closing lane `18`):
  - Guest stdin: `pre[states]` ++ `tx[4], nonce, slot, account[4], instance[4]` ++ `call_args`.
  - Guest stdout: `post[states]` ++ `[lamports, amount]` (`8 * (states + 2)` LE bytes).

Architecture (6 fixed regions, well within `root_room()`'s 24-segment limit for any ELF size):
- `0` (`rvcfg_entry`): pins the 32-byte `SSQMOSVK1` digest as `terms`, verifies `pre` and `post`
  commitments and bound outputs/gains, checks the initial RV64IMC frame (`pc = entry`,
  `sp = 0x7ff00000`, `in_len`), invokes the memory permutation & sorted-chain checkers, and
  invokes the frame loop.
- `1` (`rvcfg_frame_loop`): walks the ordered execution frames `0..numFrames-1`, verifies step
  indices, links `cur[39..78] == next[0..39]`, and checks halt/exit/output-length on the last frame.
- `2` (`rvcfg_mem_perm`): deterministic bijection check `inv[t] < M ∧ sorted[inv[t]] == (t, ops[t])`.
- `3` (`rvcfg_mem_sorted`): strictly increasing `(addr, t)`, `portKey` (8-byte alignment + non-ROM
  segment bounds), exact initial ELF cell on first access, and `rd == prev_wr` on subsequent accesses.
- `4` (`rvcfg_merkle`): shared fixed-depth TurboSHAKE12 binary Merkle inclusion checker for `text`,
  `rom`, and initialized writable `.data` tables.
- `5` (`rvcfg_rstep`): checks `R_step`'s full RV64IMC SLBC rows (`MosaicLeg.checkRows`) plus all 5
  port groups (`text`, `rom`, `mem`, `ins`, `outs`).

`RvLift.Cfg.ClosingBridge.rvcfg_closing_halts_sound` derives `RvLift.Isa.Halts` from
a registered image, `MemInvSortedOk` and `checksCfgFrames = true`. Deriving those last two
premises from an accepted run of these six regions remains a separate proof obligation.
-/

namespace PanZk.Zkvm.SolanaSquared.RvCfgLeg

open Dsig.Compiler SlabCircuit SlabKeccak
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.MosaicLeg (Wire bounded checkRows commit packOuts)

set_option autoImplicit false

/-! ## Region IDs and domain tags -/

def entryId : Nat := 0
def frameLoopId : Nat := 1
def memPermId : Nat := 2
def memSortedId : Nat := 3
def merkleId : Nat := 4
def rstepId : Nat := 5

def textLeafTag : Word := 0x5256544558543031#64  -- "RVTEXT01"
def romLeafTag  : Word := 0x5256524F4D303031#64  -- "RVROM001"
def dataLeafTag : Word := 0x5256444154413031#64  -- "RVDATA01"

def placeWords : Nat := 14

/-! ## Concrete TurboSHAKE12 compression matching `SemVm` `hashD` and Rust `step::h` -/

def compH (a b : Dg) : Dg :=
  let st : Nat → BitVec 64 := fun i =>
    match i with
    | 0 => a.a | 1 => a.b | 2 => a.c | 3 => a.d
    | 4 => b.a | 5 => b.b | 6 => b.c | 7 => b.d
    | 8 => 0x1F#64
    | 16 => (1#64 <<< 63)
    | _ => 0#64
  let out := keccakP12 st
  ⟨out 0, out 1, out 2, out 3⟩

/-- The limbs after `n` rounds, each round's computed once. `keccakRounds` is a tower of functions: a limb of one round asks for 33 of the round before, and nobody lives to see `33 ^ 12`. -/
private def roundTable (s : Nat → Word) : Nat → Array Word
  | 0 => Array.ofFn fun i : Fin 25 => s i
  | n + 1 =>
    let t := roundTable s n
    Array.ofFn fun i : Fin 25 => keccakRoundBV (rc12 n) (fun j => t.getD j 0#64) i

private theorem roundTable_eq (s : Nat → Word) (n : Nat) {i : Nat} (hi : i < 25) :
    (roundTable s n).getD i 0#64 = keccakRounds n s i := by
  induction n generalizing i with
  | zero => simp [roundTable, keccakRounds, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hi]
  | succ n ih =>
    rw [keccakRounds_succ]
    simp only [roundTable, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]
    exact keccakRoundBV_congr _ (fun j hj => by rw [← Array.getD_eq_getD_getElem?]; exact ih hj) i

def compHTable (a b : Dg) : Dg :=
  let st : Nat → BitVec 64 := fun i =>
    match i with
    | 0 => a.a | 1 => a.b | 2 => a.c | 3 => a.d
    | 4 => b.a | 5 => b.b | 6 => b.c | 7 => b.d
    | 8 => 0x1F#64
    | 16 => (1#64 <<< 63)
    | _ => 0#64
  let out := roundTable st 12
  ⟨out.getD 0 0#64, out.getD 1 0#64, out.getD 2 0#64, out.getD 3 0#64⟩

/-- What the emitter runs for `compH`. -/
@[csimp] theorem compH_eq_table : compH = compHTable := by
  funext a b
  simp only [compH, compHTable, keccakP12, roundTable_eq _ 12 (show 0 < 25 by decide), roundTable_eq _ 12 (show 1 < 25 by decide),
    roundTable_eq _ 12 (show 2 < 25 by decide), roundTable_eq _ 12 (show 3 < 25 by decide)]

#assert_std_axioms compH_eq_table

-- TurboSHAKE128 with domain byte `0x1F` of the words 1 to 8, computed apart.
#guard compH ⟨1#64, 2#64, 3#64, 4#64⟩ ⟨5#64, 6#64, 7#64, 8#64⟩ ==
  ⟨0x595df5b4c276cbf2#64, 0x1fc80b999013bcc4#64, 0x2132f13083d2ac5a#64, 0x2967b1f418dee993#64⟩

def log2Ceil (n : Nat) : Nat :=
  let rec go (fuel p k : Nat) : Nat :=
    match fuel with
    | 0 => k
    | fuel + 1 => if n ≤ p then k else go fuel (2 * p) (k + 1)
  go 32 1 0

def merkleDepth (n : Nat) : Nat := max 1 (log2Ceil n)

def textLeaf (H : Comp) (r : Array Word) : Dg :=
  let h1 := H ⟨1#64, r.getD 0 0#64, r.getD 1 0#64, r.getD 2 0#64⟩
              ⟨r.getD 3 0#64, r.getD 4 0#64, r.getD 5 0#64, r.getD 6 0#64⟩
  H h1 ⟨textLeafTag, 0#64, 0#64, 0#64⟩

def romLeaf (H : Comp) (addr val : Word) : Dg :=
  H ⟨1#64, addr, val, 0#64⟩ ⟨romLeafTag, 0#64, 0#64, 0#64⟩

def dataLeaf (H : Comp) (addr val : Word) : Dg :=
  H ⟨1#64, addr, val, 0#64⟩ ⟨dataLeafTag, 0#64, 0#64, 0#64⟩

def padLeaves (d : Nat) (leaves : List Dg) : List Dg :=
  let cap := 2 ^ d
  leaves.take cap ++ List.replicate (cap - leaves.length) Dg.zero

def foldLayer (H : Comp) : List Dg → List Dg
  | a :: b :: rest => H a b :: foldLayer H rest
  | _ => []

def merkleRoot (H : Comp) : Nat → List Dg → Dg
  | 0, l => l.headD Dg.zero
  | d + 1, l => merkleRoot H d (foldLayer H l)

def buildRoot (H : Comp) (d : Nat) (leaves : List Dg) : Dg :=
  merkleRoot H d (padLeaves d leaves)

/-- Climb a Merkle path from `cur` using LSB-first index bits `idx` and siblings `sibs`. -/
def climbPath (H : Comp) : Dg → Nat → List Dg → Dg
  | cur, _, [] => cur
  | cur, idx, s :: rest =>
    let next := if idx % 2 = 1 then H s cur else H cur s
    climbPath H next (idx / 2) rest

/-- Every hash query along `climbPath` is recorded in `Q`. -/
def PathIn (H : Comp) (Q : Asked) : Dg → Nat → List Dg → Prop
  | _, _, [] => True
  | cur, idx, s :: rest =>
    if idx % 2 = 1 then Q s cur ∧ PathIn H Q (H s cur) (idx / 2) rest
    else Q cur s ∧ PathIn H Q (H cur s) (idx / 2) rest

/-- Every internal node hash of a full binary tree layer is recorded in `Q`. -/
def LayerIn (Q : Asked) : List Dg → Prop
  | a :: b :: rest => Q a b ∧ LayerIn Q rest
  | _ => True

def TreeIn (H : Comp) (Q : Asked) : Nat → List Dg → Prop
  | 0, _ => True
  | d + 1, l => LayerIn Q l ∧ TreeIn H Q d (foldLayer H l)

private theorem length_foldLayer (H : Comp) (l : List Dg) :
    (foldLayer H l).length = l.length / 2 := by
  match l with
  | [] => rfl
  | [_] => simp [foldLayer]
  | a :: b :: rest =>
    simp only [foldLayer, List.length_cons]
    rw [length_foldLayer H rest]
    omega

private theorem foldLayer_getElem (H : Comp) (l : List Dg) (i : Nat)
    (hi : 2 * i + 1 < l.length) :
    (foldLayer H l)[i]'(by rw [length_foldLayer]; omega) =
      H (l[2 * i]'(by omega)) (l[2 * i + 1]'hi) := by
  match l, i with
  | a :: b :: rest, 0 => rfl
  | a :: b :: rest, i + 1 =>
    simp only [foldLayer, List.getElem_cons_succ]
    exact foldLayer_getElem H rest i (by simp only [List.length_cons] at hi; omega)

private theorem layerIn_getElem {Q : Asked} (l : List Dg) (hl : LayerIn Q l) (i : Nat)
    (hi : 2 * i + 1 < l.length) :
    Q (l[2 * i]'(by omega)) (l[2 * i + 1]'hi) := by
  match l, i with
  | a :: b :: rest, 0 => exact hl.1
  | a :: b :: rest, i + 1 =>
    exact layerIn_getElem rest hl.2 i (by simp only [List.length_cons] at hi; omega)

/-- Every `(left, right)` pair hashed while folding one binary tree layer. -/
def layerQueries : List Dg → List (Dg × Dg)
  | a :: b :: rest => (a, b) :: layerQueries rest
  | _ => []

/-- Every `(left, right)` pair hashed while building a depth-`d` binary Merkle tree. -/
def treeQueries (H : Comp) : Nat → List Dg → List (Dg × Dg)
  | 0, _ => []
  | d + 1, l => layerQueries l ++ treeQueries H d (foldLayer H l)

theorem layerIn_mono {Q Q' : Asked} (h : ∀ a b, Q a b → Q' a b) :
    ∀ (l : List Dg), LayerIn Q l → LayerIn Q' l
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: rest, ⟨h1, h2⟩ => ⟨h _ _ h1, layerIn_mono h rest h2⟩

theorem treeIn_mono {H : Comp} {Q Q' : Asked} (h : ∀ a b, Q a b → Q' a b) :
    ∀ (d : Nat) (l : List Dg), TreeIn H Q d l → TreeIn H Q' d l
  | 0, _, _ => trivial
  | d + 1, l, ⟨hl, ht⟩ => ⟨layerIn_mono h l hl, treeIn_mono h d (foldLayer H l) ht⟩

/-- Every internal pair of `l` is recorded in the concrete finite query list `layerQueries l`. -/
theorem layerIn_queries : ∀ (l : List Dg),
    LayerIn (fun a b => (a, b) ∈ layerQueries l) l
  | [] => trivial
  | [_] => trivial
  | _ :: _ :: rest =>
    ⟨List.mem_cons_self,
      layerIn_mono (fun _ _ h => List.mem_cons_of_mem _ h) rest (layerIn_queries rest)⟩

/-- Every internal node hash of a depth-`d` tree is recorded in `treeQueries H d l`. -/
theorem treeIn_queries (H : Comp) : ∀ (d : Nat) (l : List Dg),
    TreeIn H (fun a b => (a, b) ∈ treeQueries H d l) d l
  | 0, _ => trivial
  | d + 1, l =>
    ⟨layerIn_mono (fun _ _ h => List.mem_append_left _ h) l (layerIn_queries l),
      treeIn_mono (fun _ _ h => List.mem_append_right _ h) d (foldLayer H l)
        (treeIn_queries H d (foldLayer H l))⟩

/-- Concrete sibling path of leaf `idx` in a depth-`d` binary tree `l`. -/
def merkleSibs (H : Comp) : Nat → List Dg → Nat → List Dg
  | 0, _, _ => []
  | d + 1, l, idx =>
    let sib := if idx % 2 = 1 then l.getD (2 * (idx / 2)) Dg.zero else l.getD (2 * (idx / 2) + 1) Dg.zero
    sib :: merkleSibs H d (foldLayer H l) (idx / 2)

theorem merkleSibs_length (H : Comp) : ∀ (d : Nat) (l : List Dg) (idx : Nat),
    (merkleSibs H d l idx).length = d
  | 0, _, _ => rfl
  | d + 1, l, idx => by simp [merkleSibs, merkleSibs_length H d]

private theorem list_getD_of_lt {l : List Dg} {i : Nat} (h : i < l.length) :
    l.getD i Dg.zero = l[i]'h := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- The sibling path extracted by `merkleSibs` records every hash in `Q` whenever `TreeIn H Q d l`. -/
theorem pathIn_merkleSibs {H : Comp} {Q : Asked} :
    ∀ (d : Nat) (l : List Dg) (hlen : l.length = 2 ^ d), TreeIn H Q d l →
    ∀ (idx : Nat) (hi : idx < 2 ^ d),
      PathIn H Q (l[idx]'(by rw [hlen]; exact hi)) idx (merkleSibs H d l idx)
  | 0, _, _, _, _, _ => trivial
  | d + 1, l, hlen, htree, idx, hi => by
    have hdiv : idx / 2 < 2 ^ d := by rw [Nat.pow_succ] at hi; omega
    have hfl : (foldLayer H l).length = 2 ^ d := by rw [length_foldLayer, hlen, Nat.pow_succ]; omega
    have h2k : 2 * (idx / 2) + 1 < l.length := by rw [hlen, Nat.pow_succ]; omega
    have hq := layerIn_getElem l htree.1 (idx / 2) h2k
    have hfold := foldLayer_getElem H l (idx / 2) h2k
    have hrec := pathIn_merkleSibs d (foldLayer H l) hfl htree.2 (idx / 2) hdiv
    unfold merkleSibs PathIn
    by_cases hb : idx % 2 = 1
    · have hget : l.getD (2 * (idx / 2)) Dg.zero = l[2 * (idx / 2)]'(by omega) :=
        list_getD_of_lt (by omega)
      have hleaf : l[idx]'(by rw [hlen]; exact hi) = l[2 * (idx / 2) + 1]'h2k := by congr 1; omega
      simp only [ite_eq_left hb, hget, hleaf]
      exact ⟨hq, hfold ▸ hrec⟩
    · have hget : l.getD (2 * (idx / 2) + 1) Dg.zero = l[2 * (idx / 2) + 1]'h2k :=
        list_getD_of_lt h2k
      have hleaf : l[idx]'(by rw [hlen]; exact hi) = l[2 * (idx / 2)]'(by omega) := by congr 1; omega
      simp only [ite_eq_right hb, hget, hleaf]
      exact ⟨hq, hfold ▸ hrec⟩

/-- Unconditional concrete producer of `PathIn` over the finite query set `treeQueries H d l`. -/
theorem pathIn_queries (H : Comp) (d : Nat) (l : List Dg) (hlen : l.length = 2 ^ d)
    (idx : Nat) (hi : idx < 2 ^ d) :
    PathIn H (fun a b => (a, b) ∈ treeQueries H d l) (l[idx]'(by rw [hlen]; exact hi)) idx (merkleSibs H d l idx) :=
  pathIn_merkleSibs d l hlen (treeIn_queries H d l) idx hi

/-- Completeness of `merkleSibs`: climbing any in-bounds leaf reaches `merkleRoot H d l`. -/
theorem climbPath_merkleSibs (H : Comp) :
    ∀ (d : Nat) (l : List Dg) (hlen : l.length = 2 ^ d) (idx : Nat) (hi : idx < 2 ^ d),
      climbPath H (l[idx]'(by rw [hlen]; exact hi)) idx (merkleSibs H d l idx) = merkleRoot H d l
  | 0, l, hlen, idx, hi => by
    have hidx : idx = 0 := by simpa using hi
    match l, hlen with
    | [x], _ => subst hidx; rfl
  | d + 1, l, hlen, idx, hi => by
    have hdiv : idx / 2 < 2 ^ d := by rw [Nat.pow_succ] at hi; omega
    have hfl : (foldLayer H l).length = 2 ^ d := by rw [length_foldLayer, hlen, Nat.pow_succ]; omega
    have h2k : 2 * (idx / 2) + 1 < l.length := by rw [hlen, Nat.pow_succ]; omega
    have hfold := foldLayer_getElem H l (idx / 2) h2k
    have hrec := climbPath_merkleSibs H d (foldLayer H l) hfl (idx / 2) hdiv
    unfold merkleSibs climbPath merkleRoot
    by_cases hb : idx % 2 = 1
    · have hget : l.getD (2 * (idx / 2)) Dg.zero = l[2 * (idx / 2)]'(by omega) :=
        list_getD_of_lt (by omega)
      have hleaf : l[idx]'(by rw [hlen]; exact hi) = l[2 * (idx / 2) + 1]'h2k := by congr 1; omega
      simp only [ite_eq_left hb, hget, hleaf]
      exact hfold ▸ hrec
    · have hget : l.getD (2 * (idx / 2) + 1) Dg.zero = l[2 * (idx / 2) + 1]'h2k :=
        list_getD_of_lt h2k
      have hleaf : l[idx]'(by rw [hlen]; exact hi) = l[2 * (idx / 2)]'(by omega) := by congr 1; omega
      simp only [ite_eq_right hb, hget, hleaf]
      exact hfold ▸ hrec

#assert_std_axioms layerIn_queries treeIn_queries pathIn_merkleSibs pathIn_queries climbPath_merkleSibs

/-- **Collision-free Merkle inclusion**: under `¬ Book.Broken H Q`, any valid Merkle path of
depth `d` climbing from `leaf` at index `idx` to `merkleRoot H d l` (for a power-of-two list `l`)
proves `leaf = l[idx % 2^d]`. Each caller bounds the index by the unpadded table size. -/
theorem merkle_mem {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q) :
    ∀ (d : Nat) (l : List Dg) (hlen : l.length = 2 ^ d) (htree : TreeIn H Q d l)
      (leaf : Dg) (idx : Nat) (sibs : List Dg) (hs : sibs.length = d),
      PathIn H Q leaf idx sibs →
      climbPath H leaf idx sibs = merkleRoot H d l →
      leaf = l[idx % 2 ^ d]'(by rw [hlen]; exact Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2)))
  | 0, l, hlen, _, leaf, idx, [], _, _, heq => by
    cases l with
    | nil => simp at hlen
    | cons x xs =>
      simp only [Nat.pow_zero, Nat.mod_one, List.getElem_cons_zero]
      simpa [climbPath, merkleRoot] using heq
  | d + 1, l, hlen, htree, leaf, idx, s :: rest, hs, hp, heq => by
    have hlen' : (foldLayer H l).length = 2 ^ d := by
      rw [length_foldLayer, hlen, Nat.pow_succ]; omega
    have ih := merkle_mem nb d (foldLayer H l) hlen' htree.2
      (if idx % 2 = 1 then H s leaf else H leaf s) (idx / 2) rest
      (by simp only [List.length_cons] at hs; omega)
    have hnext_path : PathIn H Q (if idx % 2 = 1 then H s leaf else H leaf s) (idx / 2) rest := by
      unfold PathIn at hp
      by_cases hb : idx % 2 = 1
      · rw [if_pos hb] at hp ⊢; exact hp.2
      · rw [if_neg hb] at hp ⊢; exact hp.2
    have hparent : (if idx % 2 = 1 then H s leaf else H leaf s) =
        (foldLayer H l)[(idx / 2) % 2 ^ d]'(by rw [hlen']; exact Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))) :=
      ih hnext_path (by simpa [climbPath, merkleRoot] using heq)
    let k := (idx / 2) % 2 ^ d
    have hk_lt : k < 2 ^ d := Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))
    have h2k : 2 * k + 1 < l.length := by rw [hlen, Nat.pow_succ]; omega
    rw [foldLayer_getElem H l k h2k] at hparent
    have hq_tree : Q (l[2 * k]'(by omega)) (l[2 * k + 1]'h2k) := layerIn_getElem l htree.1 k h2k
    have hmod : idx % 2 ^ (d + 1) = 2 * k + idx % 2 := by
      have hdm : 2 * (idx / 2) + idx % 2 = idx := Nat.div_add_mod idx 2
      have h1 : 2 ^ d * (idx / 2 / 2 ^ d) + k = idx / 2 := Nat.div_add_mod (idx / 2) (2 ^ d)
      have h2 : idx = 2 ^ (d + 1) * (idx / 2 / 2 ^ d) + (2 * k + idx % 2) := by
        rw [Nat.pow_succ', Nat.mul_assoc]; omega
      have hlt : 2 * k + idx % 2 < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
      calc idx % 2 ^ (d + 1)
        _ = (2 ^ (d + 1) * (idx / 2 / 2 ^ d) + (2 * k + idx % 2)) % 2 ^ (d + 1) :=
          congrArg (· % 2 ^ (d + 1)) h2
        _ = (2 * k + idx % 2) % 2 ^ (d + 1) := Nat.mul_add_mod _ _ _
        _ = 2 * k + idx % 2 := Nat.mod_eq_of_lt hlt
    unfold PathIn at hp
    by_cases hb : idx % 2 = 1
    · rw [if_pos hb] at hparent hp
      have hcol : (s, leaf) = (l[2 * k]'(by omega), l[2 * k + 1]'h2k) :=
        Classical.byContradiction fun hne =>
          nb (.inl ⟨s, leaf, l[2 * k]'(by omega), l[2 * k + 1]'h2k, hp.1, hq_tree, hne, hparent⟩)
      have hleaf : leaf = l[2 * k + 1]'h2k := (Prod.mk.inj hcol).2
      have hidx : idx % 2 ^ (d + 1) = 2 * k + 1 := by omega
      simpa [hidx] using hleaf
    · have hb0 : idx % 2 = 0 := by omega
      rw [if_neg hb] at hparent hp
      have hcol : (leaf, s) = (l[2 * k]'(by omega), l[2 * k + 1]'h2k) :=
        Classical.byContradiction fun hne =>
          nb (.inl ⟨leaf, s, l[2 * k]'(by omega), l[2 * k + 1]'h2k, hp.1, hq_tree, hne, hparent⟩)
      have hleaf : leaf = l[2 * k]'(by omega) := (Prod.mk.inj hcol).1
      have hidx : idx % 2 ^ (d + 1) = 2 * k := by omega
      simpa [hidx] using hleaf

/-- Exact non-wrapping overlap test for 8-byte aligned cells against an inclusive non-empty
segment range `[lo, hiLast]` (`lo ≤ hiLast`, never wrapping even if a segment reaches `2^64`):
when `addr &&& 7 = 0`, `[addr, addr + 7]` overlaps `[lo, hiLast]` iff
`addr ≤ hiLast ∧ lo ≤ addr + 7`. -/
theorem aligned_range_disjoint_iff {addr lo hiLast : Word}
    (hal : addr &&& 7#64 = 0#64) (hvalid : lo.toNat ≤ hiLast.toNat) :
    (¬ (addr.toNat ≤ hiLast.toNat ∧ lo.toNat ≤ (addr + 7#64).toNat)) ↔
      ∀ i : Nat, i < 8 → ¬ (lo.toNat ≤ (addr + BitVec.ofNat 64 i).toNat ∧
        (addr + BitVec.ofNat 64 i).toNat ≤ hiLast.toNat) := by
  have hmod : addr.toNat % 8 = 0 := by
    have := congrArg BitVec.toNat hal
    rw [BitVec.toNat_and, show (7#64 : Word).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at this
    simpa using this
  have hlt := addr.isLt
  have hle : addr.toNat + 7 < 2 ^ 64 := by omega
  have h7 : (addr + 7#64).toNat = addr.toNat + 7 := by
    rw [BitVec.toNat_add, show (7#64 : Word).toNat = 7 from rfl, Nat.mod_eq_of_lt hle]
  have hi_add : ∀ i < 8, (addr + BitVec.ofNat 64 i).toNat = addr.toNat + i := by
    intro i hi
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro h i hi ⟨h1, h2⟩
    rw [hi_add i hi] at h1 h2
    rw [h7] at h
    exact h ⟨by omega, by omega⟩
  · intro h ⟨h1, h2⟩
    rw [h7] at h2
    by_cases hlo : lo.toNat ≤ addr.toNat
    · exact h 0 (by omega) ⟨by rw [hi_add 0 (by omega)]; omega, by rw [hi_add 0 (by omega)]; omega⟩
    · have hd : lo.toNat - addr.toNat < 8 := by omega
      exact h (lo.toNat - addr.toNat) hd
        ⟨by rw [hi_add _ hd]; omega, by rw [hi_add _ hd]; omega⟩

/-- Length of `padLeaves d leaves` is always `2 ^ d` when `leaves.length ≤ 2 ^ d`. -/
private theorem padLeaves_length (d : Nat) (leaves : List Dg) :
    (padLeaves d leaves).length = 2 ^ d := by
  unfold padLeaves
  simp only [List.length_append, List.length_take, List.length_replicate]
  omega

/-- **In-bounds collision-free Merkle inclusion**: when `idx < leaves.length ≤ 2 ^ d`, a valid
Merkle opening of `leaf` against `buildRoot H d leaves` proves `leaf = leaves[idx]` directly,
structurally excluding all padded `Dg.zero` slots. -/
theorem merkle_mem_in_bounds {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q)
    (d : Nat) (leaves : List Dg) (hle : leaves.length ≤ 2 ^ d)
    (htree : TreeIn H Q d (padLeaves d leaves))
    (leaf : Dg) (idx : Nat) (hidx : idx < leaves.length)
    (sibs : List Dg) (hs : sibs.length = d)
    (hp : PathIn H Q leaf idx sibs)
    (heq : climbPath H leaf idx sibs = buildRoot H d leaves) :
    leaf = leaves[idx]'hidx := by
  have hm := merkle_mem nb d (padLeaves d leaves) (padLeaves_length d leaves) htree leaf idx sibs hs hp heq
  have hlt : idx < 2 ^ d := Nat.lt_of_lt_of_le hidx hle
  have hmod : idx % 2 ^ d = idx := Nat.mod_eq_of_lt hlt
  have htake : (leaves.take (2 ^ d)).length = leaves.length := by
    simp only [List.length_take]; omega
  rw [hm]
  simp only [hmod, padLeaves]
  rw [List.getElem_append_left (by omega)]
  exact List.getElem_take

private theorem foldLayer_set (H : Comp) :
    ∀ (l : List Dg) (idx : Nat) (x : Dg) (h : 2 * (idx / 2) + 1 < l.length),
      foldLayer H (l.set idx x) =
        (foldLayer H l).set (idx / 2)
          (if idx % 2 = 1
           then H (l[2 * (idx / 2)]'(by omega)) x
           else H x (l[2 * (idx / 2) + 1]'h))
  | a :: b :: rest, 0, x, _ => by simp [foldLayer]
  | a :: b :: rest, 1, x, _ => by simp [foldLayer]
  | a :: b :: rest, idx + 2, x, h => by
    have hdiv : (idx + 2) / 2 = idx / 2 + 1 := by omega
    have hmod : (idx + 2) % 2 = idx % 2 := by omega
    have h2 : 2 * (idx / 2) + 1 < rest.length := by simp only [List.length_cons] at h; omega
    simp only [List.set_cons_succ, foldLayer, hdiv, hmod]
    rw [foldLayer_set H rest idx x h2]
    have hidx0 : 2 * (idx / 2 + 1) = (2 * (idx / 2)) + 2 := by omega
    split <;> simp [hidx0]
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h

/-- **Collision-free sparse Merkle single-slot update soundness**:
under `¬ Book.Broken H Q`, if `(old, idx, sibs)` opens against `merkleRoot H d l` (`l.length = 2 ^ d`,
`idx < 2 ^ d`), then climbing `new` with the **same** `sibs` and `idx` yields the exact root
`merkleRoot H d (l.set idx new)` — updating slot `idx` and leaving every other slot `k ≠ idx`
unchanged. -/
theorem merkle_update_slot {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q) :
    ∀ (d : Nat) (l : List Dg) (_hlen : l.length = 2 ^ d) (_htree : TreeIn H Q d l)
      (old new : Dg) (idx : Nat) (_hidx : idx < 2 ^ d)
      (sibs : List Dg) (_hs : sibs.length = d),
      PathIn H Q old idx sibs →
      climbPath H old idx sibs = merkleRoot H d l →
      climbPath H new idx sibs = merkleRoot H d (l.set idx new)
  | 0, l, hlen, _, _, new, idx, hidx, [], _, _, _ => by
    cases l with
    | nil => simp at hlen
    | cons x xs =>
      have h0 : idx = 0 := by simp at hidx; exact hidx
      subst h0
      rfl
  | d + 1, l, hlen, htree, old, new, idx, hidx, s :: rest, hs, hp, heq => by
    have hlen' : (foldLayer H l).length = 2 ^ d := by
      rw [length_foldLayer, hlen, Nat.pow_succ]; omega
    let oldParent := if idx % 2 = 1 then H s old else H old s
    let newParent := if idx % 2 = 1 then H s new else H new s
    have hnext_path : PathIn H Q oldParent (idx / 2) rest := by
      unfold PathIn at hp
      by_cases hb : idx % 2 = 1
      · simp only [hb, ↓reduceIte] at hp; simpa [oldParent, hb] using hp.2
      · simp only [hb, ↓reduceIte] at hp; simpa [oldParent, hb] using hp.2
    have hdiv_lt : idx / 2 < 2 ^ d := by rw [Nat.pow_succ] at hidx; omega
    have hparent_eq : oldParent = (foldLayer H l)[idx / 2]'(by rw [hlen']; exact hdiv_lt) := by
      have hm := merkle_mem nb d (foldLayer H l) hlen' htree.2 oldParent (idx / 2) rest
        (by simp only [List.length_cons] at hs; omega) hnext_path (by simpa [climbPath, merkleRoot, oldParent] using heq)
      simpa [Nat.mod_eq_of_lt hdiv_lt] using hm
    have h2k : 2 * (idx / 2) + 1 < l.length := by rw [hlen, Nat.pow_succ]; omega
    rw [foldLayer_getElem H l (idx / 2) h2k] at hparent_eq
    have hq_tree : Q (l[2 * (idx / 2)]'(by omega)) (l[2 * (idx / 2) + 1]'h2k) :=
      layerIn_getElem l htree.1 (idx / 2) h2k
    have hnew_eq : newParent =
        (if idx % 2 = 1
         then H (l[2 * (idx / 2)]'(by omega)) new
         else H new (l[2 * (idx / 2) + 1]'h2k)) := by
      unfold PathIn at hp
      by_cases hb : idx % 2 = 1
      · simp only [hb, ↓reduceIte] at hp
        simp only [oldParent, newParent, hb, ↓reduceIte] at hparent_eq ⊢
        have hcol : (s, old) = (l[2 * (idx / 2)]'(by omega), l[2 * (idx / 2) + 1]'h2k) :=
          Classical.byContradiction fun hne =>
            nb (.inl ⟨s, old, l[2 * (idx / 2)]'(by omega), l[2 * (idx / 2) + 1]'h2k, hp.1, hq_tree, hne, hparent_eq⟩)
        rw [(Prod.mk.inj hcol).1]
      · simp only [hb, ↓reduceIte] at hp
        simp only [oldParent, newParent, hb, ↓reduceIte] at hparent_eq ⊢
        have hcol : (old, s) = (l[2 * (idx / 2)]'(by omega), l[2 * (idx / 2) + 1]'h2k) :=
          Classical.byContradiction fun hne =>
            nb (.inl ⟨old, s, l[2 * (idx / 2)]'(by omega), l[2 * (idx / 2) + 1]'h2k, hp.1, hq_tree, hne, hparent_eq⟩)
        rw [(Prod.mk.inj hcol).2]
    have ih := merkle_update_slot nb d (foldLayer H l) hlen' htree.2 oldParent newParent
      (idx / 2) hdiv_lt rest (by simp only [List.length_cons] at hs; omega) hnext_path
      (by simpa [climbPath, merkleRoot, oldParent] using heq)
    simpa [climbPath, merkleRoot, newParent, foldLayer_set H l idx new h2k, ← hnew_eq] using ih

/-- Non-wrapping inclusive upper bound for 8-byte aligned writable data segments:
whenever `vaddr + dsize ≤ 2 ^ 64` and `dsize > 0`, `lo = (vaddr / 8) * 8` and
`hi = ((vaddr + dsize + 7) / 8) * 8` satisfy `hi ≤ 2 ^ 64` and `hiLast = hi - 8 < 2 ^ 64`,
and for every 8-byte aligned `addr : Word`, the non-wrapping `Word` check `lo ≤ addr ≤ hiLast`
is exact for `lo ≤ addr.toNat < hi` (even when `hi = 2 ^ 64`, where `BitVec.ofNat 64 hi` wraps to `0`). -/
theorem aligned_writable_range_iff {vaddr dsize : Nat} (hpos : 0 < dsize)
    (hfit : vaddr + dsize ≤ 2 ^ 64) {addr : Word} (hal : addr &&& 7#64 = 0#64) :
    let lo := (vaddr / 8) * 8
    let hi := ((vaddr + dsize + 7) / 8) * 8
    let hiLast := hi - 8
    lo ≤ hiLast ∧ hiLast < 2 ^ 64 ∧
      ((BitVec.ofNat 64 lo).toNat ≤ addr.toNat ∧ addr.toNat ≤ (BitVec.ofNat 64 hiLast).toNat ↔
        lo ≤ addr.toNat ∧ addr.toNat < hi) := by
  have hmod : addr.toNat % 8 = 0 := by
    have := congrArg BitVec.toNat hal
    rw [BitVec.toNat_and, show (7#64 : Word).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at this
    simpa using this
  dsimp only
  have hlo : (vaddr / 8) * 8 < 2 ^ 64 := by omega
  have hhi : ((vaddr + dsize + 7) / 8) * 8 ≤ 2 ^ 64 := by omega
  have hge8 : 8 ≤ ((vaddr + dsize + 7) / 8) * 8 := by omega
  have hlo_le : (vaddr / 8) * 8 ≤ ((vaddr + dsize + 7) / 8) * 8 - 8 := by omega
  have hlast_lt : ((vaddr + dsize + 7) / 8) * 8 - 8 < 2 ^ 64 := by omega
  refine ⟨hlo_le, hlast_lt, ?_⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlast_lt]
  omega

/-- Negative tooth: exclusive `BitVec.ofNat 64 hi` wraps to `0` for a segment reaching `2 ^ 64`,
falsely excluding its last aligned cell `2 ^ 64 - 8`, while inclusive `hiLast = hi - 8` accepts it. -/
#tooth tooth_writable_hi_wraps_at_top :
    let vaddr := 2 ^ 64 - 8
    let dsize := 8
    let lo := (vaddr / 8) * 8
    let hi := ((vaddr + dsize + 7) / 8) * 8
    let addr : Word := BitVec.ofNat 64 vaddr
    ¬ (addr.toNat < (BitVec.ofNat 64 hi).toNat) ∧
      ((BitVec.ofNat 64 lo).toNat ≤ addr.toNat ∧ addr.toNat ≤ (BitVec.ofNat 64 (hi - 8)).toNat) := by
  decide

/-- Negative tooth: out-of-bounds indices in `padLeaves d leaves` hold `Dg.zero`, showing why
`rstepProg` and `memSortedProg` enforce `idx < leaves.size` structurally. -/
#tooth tooth_padded_merkle_slot_is_zero :
    ∀ (d : Nat) (leaves : List Dg) (idx : Nat),
      leaves.length ≤ idx → (hlt : idx < 2 ^ d) →
      (padLeaves d leaves)[idx]'(by rw [padLeaves_length]; exact hlt) = Dg.zero := by
  intro d leaves idx hge hlt
  have htake : (leaves.take (2 ^ d)).length = leaves.length := by
    simp only [List.length_take]; omega
  simp only [padLeaves]
  rw [List.getElem_append_right (by omega)]
  simp

#assert_std_axioms
  merkle_mem
  merkle_mem_in_bounds
  merkle_update_slot
  aligned_range_disjoint_iff
  aligned_writable_range_iff
  tooth_writable_hi_wraps_at_top
  tooth_padded_merkle_slot_is_zero

/-! ## `RVCFGK01` key parsing (mirrors `RvLift.Cfg.Wire` and `dsig_slab::rv_cfg`) -/

structure SegImage where
  vaddr : Word
  memsz : Word
  flags : UInt32
  data : ByteArray

structure ParsedKey where
  vk : List UInt8
  entry : Word
  sp : Word
  text : Array (Array Word)
  rom : Array (Word × Word)
  segs : List SegImage
  rstep : SlabCircuit
  textPorts : List (List Nat)
  romPorts : List (List Nat)
  memPorts : List (List Nat)
  inPorts : List (List Nat)
  outPorts : List (List Nat)

private def rdU32 (b : ByteArray) (p : Nat) : Option (Nat × Nat) := do
  guard (p + 4 ≤ b.size)
  let mut v : Nat := 0
  for i in [0:4] do
    v := v ||| ((b.get! (p + i)).toNat <<< (8 * i))
  return (v, p + 4)

private def rdU64 (b : ByteArray) (p : Nat) : Option (Word × Nat) := do
  guard (p + 8 ≤ b.size)
  let mut v : Nat := 0
  for i in [0:8] do
    v := v ||| ((b.get! (p + i)).toNat <<< (8 * i))
  return (BitVec.ofNat 64 v, p + 8)

private def rdPorts (b : ByteArray) (p numWords width : Nat) : Option (List (List Nat) × Nat) := do
  let (cnt, pos0) ← rdU32 b p
  let mut pos := pos0
  let mut out : Array (List Nat) := #[]
  for _ in [0:cnt] do
    let mut row : Array Nat := #[]
    for _ in [0:width] do
      let (w, pos') ← rdU32 b pos
      guard (w < numWords)
      row := row.push w
      pos := pos'
    out := out.push row.toList
  return (out.toList, pos)

private def parseMemParams (b : ByteArray) : Option (List SegImage) := do
  let mut pos := 0
  let mut out : Array SegImage := #[]
  while pos < b.size do
    let (vaddr, p1) ← rdU64 b pos
    let (memsz, p2) ← rdU64 b p1
    let (flags, p3) ← rdU32 b p2
    let (dlen, p4) ← rdU64 b p3
    let n := dlen.toNat
    guard (p4 + n ≤ b.size)
    guard (n ≤ memsz.toNat && vaddr.toNat + memsz.toNat ≤ 2 ^ 64)
    let data := b.extract p4 (p4 + n)
    out := out.push ⟨vaddr, memsz, UInt32.ofNat flags, data⟩
    pos := p4 + n
  return out.toList

private def segByteAt (s : SegImage) (a : Nat) : Option UInt8 :=
  if s.vaddr.toNat ≤ a && a < s.vaddr.toNat + s.memsz.toNat then
    let o := a - s.vaddr.toNat
    some (if o < s.data.size then s.data.get! o else 0)
  else none

private def imageCell (segs : List SegImage) (addr : Nat) : Word := Id.run do
  let mut v : Nat := 0
  for i in [0:8] do
    let byte := (segs.findSome? (fun s => segByteAt s (addr + i))).getD 0
    v := v ||| (byte.toNat <<< (8 * i))
  return BitVec.ofNat 64 v

private def roSegRanges (segs : List SegImage) : List (Word × Word) :=
  segs.filterMap fun s =>
    if s.flags &&& 2 == 0 && s.memsz.toNat > 0 then
      some (s.vaddr, BitVec.ofNat 64 (s.vaddr.toNat + s.memsz.toNat - 1))
    else none

/-- Store the first and last aligned cell addresses, inclusive. The exclusive end can
equal `2^64`, so only convert to a word after subtracting the width of the last cell. -/
private def writableDataTable (segs : List SegImage) : List (Word × Word) × Array (Word × Word) := Id.run do
  let mut ranges : Array (Word × Word) := #[]
  let mut cells : Array (Word × Word) := #[]
  for s in segs do
    if s.flags &&& 2 != 0 && s.data.size > 0 then
      let lo := (s.vaddr.toNat / 8) * 8
      let hi := ((s.vaddr.toNat + s.data.size + 7) / 8) * 8
      ranges := ranges.push (BitVec.ofNat 64 lo, BitVec.ofNat 64 (hi - 8))
      let mut a := lo
      while a < hi do
        cells := cells.push (BitVec.ofNat 64 a, imageCell segs a)
        a := a + 8
  return (ranges.toList, cells)

-- Nine initialized bytes at the end of memory occupy the final two aligned cells.
#guard (writableDataTable [⟨0xfffffffffffffff7#64, 9#64, 2,
  ⟨#[1, 2, 3, 4, 5, 6, 7, 8, 9]⟩⟩]) ==
  ([(0xfffffffffffffff0#64, 0xfffffffffffffff8#64)],
   #[(0xfffffffffffffff0#64, 0x0100000000000000#64), (0xfffffffffffffff8#64, 0x0908070605040302#64)])

/-- Parse and validate `RVCFGK01` + `SSQMOSVK1` bytes canonically, returning the fallback `R_step`
circuit, its 5 port lists, static tables, image segments, and verified 32-byte `SSQMOSVK1` digest. -/
def parseKey (key mosvk : ByteArray) : Except String ParsedKey := do
  let some art := MosaicVk.decodeMosVkArtifact mosvk.data.toList
    | throw "invalid SSQMOSVK1 bytes"
  let expectedRoot := Dsig.Emit.turboShake256List (MosaicVk.ssqGbfStructTag ++ key.data.toList) 0x1F 32
  unless art.gbfStructureRoot == expectedRoot do
    throw "RVCFGK01 does not match SSQMOSVK1 structure root"
  unless key.size ≥ 68 && key.extract 0 8 == "RVCFGK01".toUTF8 do
    throw "expected RVCFGK01 header"
  let some (entry, p1) := rdU64 key 40 | throw "truncated entry"
  let some (sp, p2) := rdU64 key p1 | throw "truncated sp"
  let some (n, p3) := rdU32 key p2 | throw "truncated region count"
  let some (fallback, p4) := rdU32 key p3 | throw "truncated fallback index"
  unless n > 0 && fallback + 1 == n && sp == 0x7ff00000#64 && (entry &&& 1#64) == 0#64 do
    throw "invalid RVCFGK01 header invariants"
  let some (ntext, pos0) := rdU32 key p4 | throw "truncated text count"
  let mut pos := pos0
  let mut text : Array (Array Word) := #[]
  for _ in [0:ntext] do
    let mut row : Array Word := #[]
    for _ in [0:7] do
      let some (w, pos') := rdU64 key pos | throw "truncated text row"
      row := row.push w
      pos := pos'
    text := text.push row
  let some (nrom, pos1) := rdU32 key pos | throw "truncated rom count"
  pos := pos1
  let mut rom : Array (Word × Word) := #[]
  for _ in [0:nrom] do
    let some (a, pa) := rdU64 key pos | throw "truncated rom addr"
    let some (v, pv) := rdU64 key pa | throw "truncated rom word"
    rom := rom.push (a, v)
    pos := pv
  let some (imgLen, pos2) := rdU32 key pos | throw "truncated image len"
  unless pos2 + imgLen ≤ key.size do throw "truncated image params"
  let some segs := parseMemParams (key.extract pos2 (pos2 + imgLen)) | throw "invalid memParams"
  pos := pos2 + imgLen
  let mut specs : Array (Nat × Nat) := #[]
  let mut fbCircuit : Option SlabCircuit := none
  let mut fbPorts : List (List (List Nat)) := []
  for i in [0:n] do
    let some (rid, pr0) := rdU32 key pos | throw "truncated region id"
    unless rid == i && pr0 < key.size do throw "region id mismatch"
    let kind := key.get! pr0
    unless kind == (if i == fallback then 1 else 0) do throw "region kind mismatch"
    let some (_pc, pr1) := rdU64 key (pr0 + 1) | throw "truncated region pc"
    let some (_insns, pr2) := rdU32 key pr1 | throw "truncated insn count"
    let some (slbcLen, pr3) := rdU32 key pr2 | throw "truncated slbc len"
    unless pr3 + slbcLen ≤ key.size && slbcLen ≥ 32 do throw "truncated slbc"
    let slbcBytes := key.extract pr3 (pr3 + slbcLen)
    let some c := decodeSlabCircuitSlbc slbcBytes | throw "invalid region SLBC"
    unless encodeSlabCircuitSlbc c == slbcBytes do throw "noncanonical region SLBC"
    unless c.shoutTables.isEmpty && c.allShoutReads.isEmpty && bounded c && c.numWords ≥ 81 do
      throw "invalid region circuit"
    specs := specs.push (i, MosaicVk.subcubeLogBits c.numWords)
    pos := pr3 + slbcLen
    let mut plist : Array (List (List Nat)) := #[]
    for width in [9, 4, 5, 3, 3] do
      let some (ps, pos') := rdPorts key pos c.numWords width | throw "invalid region ports"
      plist := plist.push ps
      pos := pos'
    if i == fallback then
      fbCircuit := some c
      fbPorts := plist.toList
  unless pos == key.size do throw "trailing bytes in RVCFGK01"
  let layout := Dsig.Piop.MosaicGbf2Acc.packMosaicLayout
    (specs.toList ++ [(n, MosaicVk.subcubeLogBits (8 * max 2 ntext)),
                      (n + 1, MosaicVk.subcubeLogBits (4 * max 2 nrom))])
  unless art.desc == layout do throw "SSQMOSVK1 layout mismatch"
  let some rstep := fbCircuit | throw "missing fallback region"
  match fbPorts with
  | [tp, rp, mp, ip, op] =>
    return { vk := art.vk, entry, sp, text, rom, segs, rstep,
             textPorts := tp, romPorts := rp, memPorts := mp, inPorts := ip, outPorts := op }
  | _ => throw "missing fallback ports"

/-! ## SemVM helpers for packed bytes, words, and Merkle checks -/

private def constD (d : Dg) : SemM DW := do
  pure ⟨← constW d.a, ← constW d.b, ← constW d.c, ← constW d.d⟩

/-- Read `count` consecutive 64-bit words starting at cell `basePtr` (2 words per cell). -/
def readWords (basePtr : Wire) (count : Nat) : SemM (List Wire) := do
  let mut out : Array Wire := #[]
  for i in [0:(count + 1) / 2] do
    let p ← addKW basePtr (BitVec.ofNat 64 i)
    let (lo, hi) ← consReadW p.toConsPtr
    out := out.push lo
    if 2 * i + 1 < count then out := out.push hi
  return (out.toList.take count)

/-- Extract byte at byte-offset `pos` from packed little-endian 64-bit words starting at cell `basePtr`. -/
private def readPackedByte (basePtr pos : Wire) : SemM Wire := do
  let wordIdx ← shrW pos 3
  let cellOff ← shrW wordIdx 1
  let hiWord ← bit0W wordIdx
  let cellPtr ← basePtr +w cellOff
  let (lo, hi) ← consReadW cellPtr.toConsPtr
  let word ← muxW hiWord hi lo
  let b0 ← bit0W pos
  let p1 ← shrW pos 1
  let b1 ← bit0W p1
  let p2 ← shrW pos 2
  let b2 ← bit0W p2
  let w1 ← muxW b2 (← shrW word 32) word
  let w2 ← muxW b1 (← shrW w1 16) w1
  let w3 ← muxW b0 (← shrW w2 8) w2
  andW w3 (← constW 0xFF#64)

/-- Require `x` is either `0` or `1`. -/
private def requireBoolW (x : Wire) : SemM Unit := do
  let z ← eqW x (← constW 0#64)
  let o ← eqW x (← constW 1#64)
  requireW (← z ||w o)

/-! ## Region 4: Shared fixed-depth binary Merkle verifier -/

/-- A packed path has one index cell and two consecutive cells per sibling. The
first cell may be odd, so the second is at `p + 1` even when `p xor 1` points backwards. -/
def readSibling (p : Wire) : SemM DW := do
  let (a, b) ← consReadW p.toConsPtr
  let q ← addKW p 1#64
  let (c, d) ← consReadW q.toConsPtr
  pure ⟨a, b, c, d⟩

theorem readSibling_bwp {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {p : Wire} (hp : p.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (readSibling p) (fun o n' _ =>
      n ≤ n' ∧ o.Lt n' ∧ (gVal = true →
        o.v V = ⟨(mem (V p.id)).1, (mem (V p.id)).2,
          (mem (V p.id + 1#64)).1, (mem (V p.id + 1#64)).2⟩)) := by
  unfold readSibling
  refine (bwp_consReadW (p := p.toConsPtr) hp).step ?_
  intro ab n₁ _ l₁ ⟨_, ha, hb, hab, _⟩
  refine (SemBWP.of_semWP (wp_addKW (a := p) (Nat.lt_of_lt_of_le hp l₁))).step ?_
  intro q n₂ _ l₂ ⟨_, hq, _, eq⟩
  refine (bwp_consReadW (p := q.toConsPtr) hq).step ?_
  intro cd n₃ _ l₃ ⟨_, hc, hd, hcd, _⟩
  have l := Nat.le_trans l₂ l₃
  refine .pure fun _ _ _ => ⟨Nat.le_trans l₁ l,
    ⟨Nat.lt_of_lt_of_le ha l, Nat.lt_of_lt_of_le hb l, hc, hd⟩, fun t => ?_⟩
  rw [← eq]
  exact Dg.ext (hab t).1 (hab t).2 (hcd t).1 (hcd t).2

#assert_std_axioms readSibling_bwp

def merkleProg : SemM Wire := do
  let proofPtr ← arg0W
  let depth ← arg1W
  let cur : DW := dwAt 2
  let idx ← carryInW 4
  let root : DW := dwAt 7
  let one ← constW 1#64
  let self ← constW (BitVec.ofNat 64 merkleId)
  let more ← neZeroW depth
  let done ← ~w more
  whenW done (sameD cur root)
  let _ ← withGuard more (do
    let sib ← readSibling proofPtr
    let side ← bit0W idx
    let left ← muxD side sib cur
    let right ← muxD side cur sib
    let next ← hashD left right
    let p' ← addKW proofPtr 2#64
    let d' ← depth -w one
    let idx' ← shrW idx 1
    callNextW self p' d' (next.wires ++ [idx'] ++ root.wires))
  pure one

/-! ## Region 2: Deterministic memory permutation check (`inv[t] -> sorted[j]`) -/

private def memPermProg : SemM Wire := do
  let t ← arg0W
  let numOps ← arg1W
  let opsPtr ← carryInW 0
  let sortedPtr ← carryInW 1
  let invPtr ← carryInW 2
  let one ← constW 1#64
  let self ← constW (BitVec.ofNat 64 memPermId)
  let invCell ← invPtr +w t
  let (j, _) ← consReadW invCell.toConsPtr
  requireLtW j numOps
  let t2 ← shlW t 1
  let opP0 ← opsPtr +w t2
  let opP1 ← addKW opP0 1#64
  let (addr, _) ← consReadW opP0.toConsPtr
  let (rd, wr) ← consReadW opP1.toConsPtr
  let j2 ← shlW j 1
  let sP0 ← sortedPtr +w j2
  let sP1 ← addKW sP0 1#64
  let (sAddr, sT) ← consReadW sP0.toConsPtr
  let (sRd, sWr) ← consReadW sP1.toConsPtr
  requireEqW sT t
  requireEqW sAddr addr
  requireEqW sRd rd
  requireEqW sWr wr
  let t' ← t +w one
  let more ← ltW t' numOps
  let _ ← withGuard more (callNextW self t' numOps [opsPtr, sortedPtr, invPtr])
  pure one

/-! ## Region 3: Sorted memory consistency & `portKey` + initial image check -/

private def memSortedProg (roRanges dataRanges : List (Word × Word))
    (dataCount dData : Nat) (dataRoot : Dg) : SemM Wire := do
  let j ← arg0W
  let numOps ← arg1W
  let sortedPtr ← carryInW 0
  let memProofPtr ← carryInW 1
  let prevAddr ← carryInW 2
  let prevT ← carryInW 3
  let prevWr ← carryInW 4
  let isFirst ← carryInW 5
  let zero ← constW 0#64
  let one ← constW 1#64
  let seven ← constW 7#64
  let self ← constW (BitVec.ofNat 64 memSortedId)
  let j2 ← shlW j 1
  let sP0 ← sortedPtr +w j2
  let sP1 ← addKW sP0 1#64
  let (addr, t) ← consReadW sP0.toConsPtr
  let (rd, wr) ← consReadW sP1.toConsPtr
  -- Check `portKey`: 8-byte aligned and disjoint from every non-writable segment.
  requireEqW (← andW addr seven) zero
  let addrEnd ← addr +w seven
  for (lo, hiLast) in roRanges do
    let leHi ← leW addr (← constW hiLast)
    let geLo ← leW (← constW lo) addrEnd
    let hits ← leHi &&w geLo
    requireW (← ~w hits)
  let firstM ← neZeroW isFirst
  let notFirst ← ~w firstM
  let eqAddr ← eqW addr prevAddr
  let sameAddr ← notFirst &&w eqAddr
  let freshAddr ← ~w sameAddr
  -- Same address: strictly increasing timestamp and read equals previous write.
  whenW sameAddr (do
    requireLtW prevT t
    requireEqW rd prevWr)
  -- New address: strictly increasing address (after j = 0) and exact initial ELF cell.
  let needInc ← notFirst &&w freshAddr
  whenW needInc (requireLtW prevAddr addr)
  if dataRanges.isEmpty then
    whenW freshAddr (requireEqW rd zero)
  else
    let mut inData ← eqW zero one  -- false mask
    for (lo, hiLast) in dataRanges do
      let geLo ← leW (← constW lo) addr
      let leHi ← leW addr (← constW hiLast)
      let inR ← geLo &&w leHi
      inData ← inData ||w inR
    let needZero ← freshAddr &&w (← ~w inData)
    whenW needZero (requireEqW rd zero)
    let needMerkle ← freshAddr &&w inData
    whenW needMerkle (do
      let proofStride ← constW (BitVec.ofNat 64 (1 + 2 * dData))
      let (offLo, _) ← ProofFission.Book.mulW j proofStride
      let pHdr ← memProofPtr +w offLo
      let (idx, _) ← consReadW pHdr.toConsPtr
      requireLtW idx (← constW (BitVec.ofNat 64 dataCount))
      let pSibs ← addKW pHdr 1#64
      let leaf ← hashD ⟨one, addr, rd, zero⟩ ⟨← constW dataLeafTag, zero, zero, zero⟩
      let rD ← constD dataRoot
      let mId ← constW (BitVec.ofNat 64 merkleId)
      let dW ← constW (BitVec.ofNat 64 dData)
      let _ ← callW mId pSibs dW (leaf.wires ++ [idx] ++ rD.wires)
      pure ())
  let j' ← j +w one
  let more ← ltW j' numOps
  let _ ← withGuard more (callNextW self j' numOps [sortedPtr, memProofPtr, addr, t, wr, zero])
  pure one

/-! ## Region 5: Fallback `R_step` SLBC rows + all 5 port groups -/

private def rstepProg (pk : ParsedKey) (dText dRom : Nat) (textRoot romRoot : Dg) : SemM Wire := do
  let wPtr ← arg0W
  let auxPtr ← arg1W
  let numOps ← carryInW 0
  let opsPtr ← carryInW 1
  let inLen ← carryInW 2
  let inPtr ← carryInW 3
  let outLen ← carryInW 4
  let outPtr ← carryInW 5
  let zero ← constW 0#64
  let one ← constW 1#64
  let mId ← constW (BitVec.ofNat 64 merkleId)
  let mut values : Array Wire := #[]
  for i in [0:(pk.rstep.numWords + 1) / 2] do
    let p ← addKW wPtr (BitVec.ofNat 64 i)
    let (lo, hi) ← consReadW p.toConsPtr
    values := (values.push lo).push hi
  let w := fun i => values[i]?.getD zero
  requireEqW (w 0) one
  checkRows pk.rstep w
  let mut auxOff : Nat := 0
  -- Text ports: [en, tag, pc, op, rd, rs1, rs2, imm, len]
  let tRootW ← constD textRoot
  let dTextW ← constW (BitVec.ofNat 64 dText)
  let tTagW ← constW textLeafTag
  for p in pk.textPorts do
    match p with
    | [en, tag, pc, op, rd, rs1, rs2, imm, len] =>
      let on ← neZeroW (w en)
      let curAux := auxOff
      auxOff := auxOff + 1 + 2 * dText
      if pk.text.isEmpty then
        requireEqW (w en) zero
      else
        whenW on (do
          requireEqW (w tag) one
          let pHdr ← addKW auxPtr (BitVec.ofNat 64 curAux)
          let (idx, _) ← consReadW pHdr.toConsPtr
          requireLtW idx (← constW (BitVec.ofNat 64 pk.text.size))
          let pSibs ← addKW pHdr 1#64
          let h1 ← hashD ⟨one, w pc, w op, w rd⟩ ⟨w rs1, w rs2, w imm, w len⟩
          let leaf ← hashD h1 ⟨tTagW, zero, zero, zero⟩
          let _ ← callW mId pSibs dTextW (leaf.wires ++ [idx] ++ tRootW.wires)
          pure ())
    | _ => requireEqW zero one
  -- ROM ports: [en, tag, addr, rd]
  let rRootW ← constD romRoot
  let dRomW ← constW (BitVec.ofNat 64 dRom)
  let rTagW ← constW romLeafTag
  for p in pk.romPorts do
    match p with
    | [en, tag, addr, rd] =>
      let on ← neZeroW (w en)
      let curAux := auxOff
      auxOff := auxOff + 1 + 2 * dRom
      if pk.rom.isEmpty then
        requireEqW (w en) zero
      else
        whenW on (do
          requireEqW (w tag) one
          let pHdr ← addKW auxPtr (BitVec.ofNat 64 curAux)
          let (idx, _) ← consReadW pHdr.toConsPtr
          requireLtW idx (← constW (BitVec.ofNat 64 pk.rom.size))
          let pSibs ← addKW pHdr 1#64
          let leaf ← hashD ⟨one, w addr, w rd, zero⟩ ⟨rTagW, zero, zero, zero⟩
          let _ ← callW mId pSibs dRomW (leaf.wires ++ [idx] ++ rRootW.wires)
          pure ())
    | _ => requireEqW zero one
  -- Memory ports: [en, clk, addr, rd, wr]
  for p in pk.memPorts do
    match p with
    | [en, clk, addr, rd, wr] =>
      requireBoolW (w en)
      let on ← neZeroW (w en)
      whenW on (do
        requireLtW (w clk) numOps
        let c2 ← shlW (w clk) 1
        let opP0 ← opsPtr +w c2
        let opP1 ← addKW opP0 1#64
        let (oAddr, _) ← consReadW opP0.toConsPtr
        let (oRd, oWr) ← consReadW opP1.toConsPtr
        requireEqW oAddr (w addr)
        requireEqW oRd (w rd)
        requireEqW oWr (w wr))
    | _ => requireEqW zero one
  -- Input byte ports: [en, pos, val]
  for p in pk.inPorts do
    match p with
    | [en, pos, val] =>
      let on ← neZeroW (w en)
      whenW on (do
        requireLtW (w pos) inLen
        let b ← readPackedByte inPtr (w pos)
        requireEqW b (w val))
    | _ => requireEqW zero one
  -- Output byte ports: [en, pos, val]
  for p in pk.outPorts do
    match p with
    | [en, pos, val] =>
      requireBoolW (w en)
      let on ← neZeroW (w en)
      whenW on (do
        requireLtW (w pos) outLen
        let b ← readPackedByte outPtr (w pos)
        requireEqW b (w val))
    | _ => requireEqW zero one
  pure one

/-! ## Region 1: Ordered frame loop (links `cur[39..78] == next[0..39]`, checks halt) -/

private def frameLoopProg : SemM Wire := do
  let stepIdx ← arg0W
  let numFrames ← arg1W
  let framesPtr ← carryInW 0
  let numOps ← carryInW 1
  let opsPtr ← carryInW 2
  let inLen ← carryInW 3
  let inPtr ← carryInW 4
  let outLen ← carryInW 5
  let outPtr ← carryInW 6
  let zero ← constW 0#64
  let one ← constW 1#64
  let self ← constW (BitVec.ofNat 64 frameLoopId)
  let rstepW ← constW (BitVec.ofNat 64 rstepId)
  let recPtr ← framesPtr +w stepIdx
  let (wPtr, auxPtr) ← consReadW recPtr.toConsPtr
  -- Verify `R_step` SLBC rows and all 5 port groups on this frame.
  let _ ← callW rstepW wPtr auxPtr [numOps, opsPtr, inLen, inPtr, outLen, outPtr]
  -- Verify `w[33] == stepIdx` (word 33 is hi of cell 16).
  let c16 ← addKW wPtr 16#64
  let (_, stepW) ← consReadW c16.toConsPtr
  requireEqW stepW stepIdx
  let nextIdx ← stepIdx +w one
  let more ← ltW nextIdx numFrames
  let last ← ~w more
  -- Read `cont` = w[39] (hi of cell 19), `outPos` = w[75] (hi of cell 37),
  -- `exitCode` = w[79] (hi of cell 39), `halt` = w[80] (lo of cell 40).
  let c19 ← addKW wPtr 19#64
  let (_, contW) ← consReadW c19.toConsPtr
  let c37 ← addKW wPtr 37#64
  let (_, outPosW) ← consReadW c37.toConsPtr
  let c39 ← addKW wPtr 39#64
  let (_, exitW) ← consReadW c39.toConsPtr
  let c40 ← addKW wPtr 40#64
  let (haltW, _) ← consReadW c40.toConsPtr
  -- Continuing frame: `cont == 1`, `next[0..39] == cur[39..78]`, recurse.
  whenW more (do
    requireEqW contW one
    let nextRecPtr ← framesPtr +w nextIdx
    let (nextWPtr, _) ← consReadW nextRecPtr.toConsPtr
    -- Read cur[39..78] (hi of cell 19, cells 20..38) and next[0..39] (cells 0..19 lo).
    let mut curTail : Array Wire := #[contW]
    for i in [20:39] do
      let p ← addKW wPtr (BitVec.ofNat 64 i)
      let (lo, hi) ← consReadW p.toConsPtr
      curTail := (curTail.push lo).push hi
    let mut nextHead : Array Wire := #[]
    for i in [0:20] do
      let p ← addKW nextWPtr (BitVec.ofNat 64 i)
      let (lo, hi) ← consReadW p.toConsPtr
      nextHead := (nextHead.push lo).push hi
    for j in [0:39] do
      requireEqW (nextHead.getD j zero) (curTail.getD j zero)
    let _ ← callNextW self nextIdx numFrames [framesPtr, numOps, opsPtr, inLen, inPtr, outLen, outPtr]
    pure ())
  -- Final frame: `halt == 1`, `exit == 0`, `outPos == outLen`.
  whenW last (do
    requireEqW haltW one
    requireEqW exitW zero
    requireEqW outPosW outLen)
  pure one

/-! ## Region 0: Entry (pins `SSQMOSVK1` terms, commitments, root frame, RAM, loop, outputs) -/

/-- Alternative commitment discipline for a registered guest. It checks the current
root against the advice and returns the new root. All frame and I/O checks stay shared. -/
abbrev StateCheck := Wire → Wire → List Wire → List Wire → SemM DW

def entryProg (pk : ParsedKey) (states : Nat) (asset : Option UInt64)
    (check : Option StateCheck) : SemM Wire := do
  let zero ← constW 0#64
  let one ← constW 1#64
  -- Pin all 32 bytes of the registered `SSQMOSVK1` digest as the 4 `terms` words.
  let piece := fun i => constW (MosaicVkRegistry.packWord64LE ((pk.vk.drop i).take 8))
  sameD (dwAt 6) ⟨← piece 0, ← piece 8, ← piece 16, ← piece 24⟩
  -- Header cells 0..5.
  let (numFrames, framesPtr) ← consReadW (← constW 0#64).toConsPtr
  let (numOps, opsPtr) ← consReadW (← constW 1#64).toConsPtr
  let (sortedPtr, invPtr) ← consReadW (← constW 2#64).toConsPtr
  let (inLen, inPtr) ← consReadW (← constW 3#64).toConsPtr
  let (outLen, outPtr) ← consReadW (← constW 4#64).toConsPtr
  let (memProofPtr, _) ← consReadW (← constW 5#64).toConsPtr
  requireW (← neZeroW numFrames)
  let minInBytes := 8 * (states + if asset.isSome then placeWords else 0)
  let exactOutBytes := 8 * (states + if asset.isSome then 2 else 0)
  requireW (← leW (← constW (BitVec.ofNat 64 minInBytes)) inLen)
  requireEqW outLen (← constW (BitVec.ofNat 64 exactOutBytes))
  -- Read `pre` (and `place` in port mode) from `inPtr`, `post` (and gains) from `outPtr`.
  let inHead ← readWords inPtr (states + if asset.isSome then placeWords else 0)
  if check.isNone then sameD (dwAt 2) (← commit (inHead.take states) zero)
  let outHead ← readWords outPtr (states + if asset.isSome then 2 else 0)
  let postRoot ← match check with
    | none => commit (outHead.take states) zero
    | some verify => verify inPtr inLen inHead outHead
  -- Verify RAM consistency (`inv` bijection + sorted address/time chain) when `numOps > 0`.
  let hasOps ← neZeroW numOps
  whenW hasOps (do
    let _ ← callW (← constW (BitVec.ofNat 64 memPermId)) zero numOps [opsPtr, sortedPtr, invPtr]
    let _ ← callW (← constW (BitVec.ofNat 64 memSortedId)) zero numOps
      [sortedPtr, memProofPtr, zero, zero, zero, one]
    pure ())
  -- Check root frame `frames[0].w[0..39] == initial(entry, sp, inLen)`.
  let (w0Ptr, _) ← consReadW framesPtr.toConsPtr
  let mut w0 : Array Wire := #[]
  for i in [0:20] do
    let p ← addKW w0Ptr (BitVec.ofNat 64 i)
    let (lo, hi) ← consReadW p.toConsPtr
    w0 := (w0.push lo).push hi
  for j in [0:39] do
    let want ←
      if j == 0 then pure one
      else if j == 1 then constW pk.entry
      else if j == 3 then constW pk.sp
      else if j == 38 then pure inLen
      else pure zero
    requireEqW (w0.getD j zero) want
  -- Verify all frames `0..numFrames-1` in order.
  let _ ← callW (← constW (BitVec.ofNat 64 frameLoopId)) zero numFrames
    [framesPtr, numOps, opsPtr, inLen, inPtr, outLen, outPtr]
  match asset with
  | none =>
    packOuts postRoot [zero, zero, zero] zero
  | some a =>
    let place := inHead.drop states
    let cash := (outHead.drop states).getD 0 zero
    let amount := (outHead.drop states).getD 1 zero
    smallM cash
    smallM amount
    if a == 0 then requireEqW amount zero
    packOuts postRoot ([zero, cash, amount] ++ place) zero

/-- Build the 6-region `SemBook` for a parsed `RVCFGK01` key. -/
def buildBook (pk : ParsedKey) (states : Nat) (asset : Option UInt64)
    (check : Option StateCheck := none) (bookName : Option String := none) : SemBook :=
  let dText := merkleDepth pk.text.size
  let textRoot := buildRoot compH dText (pk.text.toList.map (textLeaf compH))
  let dRom := merkleDepth pk.rom.size
  let romRoot := buildRoot compH dRom (pk.rom.toList.map fun (a, v) => romLeaf compH a v)
  let roRanges := roSegRanges pk.segs
  let (dataRanges, dataCells) := writableDataTable pk.segs
  let dData := merkleDepth dataCells.size
  let dataRoot := buildRoot compH dData (dataCells.toList.map fun (a, v) => dataLeaf compH a v)
  {
    name := bookName.getD (if check.isSome then "ssq_rvcfg_kv_leg_v1" else if asset.isSome then "ssq_rvcfg_port_leg_v1" else "ssq_rvcfg_leg_v1")
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs := [
      SemM.regionC entryId     "rvcfg_entry"      1 8 (entryProg pk states asset check),
      SemM.regionC frameLoopId "rvcfg_frame_loop" 1 7 frameLoopProg,
      SemM.regionC memPermId   "rvcfg_mem_perm"   1 3 memPermProg,
      SemM.regionC memSortedId "rvcfg_mem_sorted" 1 6 (memSortedProg roRanges dataRanges dataCells.size dData dataRoot),
      SemM.regionC merkleId    "rvcfg_merkle"     1 9 merkleProg,
      SemM.regionC rstepId     "rvcfg_rstep"      1 6 (rstepProg pk dText dRom textRoot romRoot)
    ]
  }

/-- Search loaded ELF segments for a fixed ASCII ABI registration marker. -/
private def hasElfMarker (segs : List SegImage) (marker : String) : Bool := Id.run do
  let tag := marker.toUTF8
  if tag.size == 0 then return false
  let first := tag.get! 0
  for s in segs do
    for i in [:s.data.size] do
      if s.data.get! i == first && s.data.extract i (i + tag.size) == tag then
        return true
  return false

/-- The caller-scoped KV SDK keeps `"SSQKV-CALLER-v01"` in a loaded ELF segment, and the
multi-asset portfolio KV SDK keeps `"SSQKV-PORTFOL-01"`. Ordinary port/state registration refuses
both markers, `--rvcfg-kv-leg` requires `"SSQKV-CALLER-v01"` alone, and `--rvcfg-portfolio-kv-leg`
requires `"SSQKV-PORTFOL-01"` alone. The actual trust anchor is still the locally derived
descriptor pinned by the account key. -/
private def hasKvSdkMarker (segs : List SegImage) : Bool :=
  hasElfMarker segs "SSQKV-CALLER-v01"

private def hasPortfolioKvMarker (segs : List SegImage) : Bool :=
  hasElfMarker segs "SSQKV-PORTFOL-01"

#guard hasKvSdkMarker [⟨0x200800#64, 32#64, 4, "xxSSQKV-CALLER-v01yy".toUTF8⟩] == true
#guard hasKvSdkMarker [⟨0x200800#64, 32#64, 4, "plain-guest-rodata".toUTF8⟩] == false
#guard hasPortfolioKvMarker [⟨0x200800#64, 32#64, 4, "xxSSQKV-PORTFOL-01yy".toUTF8⟩] == true
#guard hasPortfolioKvMarker [⟨0x200800#64, 32#64, 4, "xxSSQKV-CALLER-v01yy".toUTF8⟩] == false
#guard hasKvSdkMarker [⟨0x200800#64, 32#64, 4, "xxSSQKV-PORTFOL-01yy".toUTF8⟩] == false

def emit (keyPath mosvkPath : String) (states : Nat) (dest : String)
    (asset : Option UInt64 := none) (check : Option StateCheck := none)
    (bookName : Option String := none) (expectedMarker : Option String := none) : IO Unit := do
  unless states > 0 do throw (IO.userError "expected positive state word count")
  let keyBytes ← IO.FS.readBinFile keyPath
  let mosvkBytes ← IO.FS.readBinFile mosvkPath
  let pk ← match parseKey keyBytes mosvkBytes with
    | .ok x => pure x
    | .error e => throw (IO.userError e)
  let kvMarked := hasKvSdkMarker pk.segs
  let portfolioMarked := hasPortfolioKvMarker pk.segs
  if check.isNone then
    if kvMarked then
      throw (IO.userError "KV guest requires --rvcfg-kv-leg")
    if portfolioMarked then
      throw (IO.userError "portfolio KV guest requires --rvcfg-portfolio-kv-leg")
  else
    match expectedMarker with
    | none =>
      if !kvMarked || portfolioMarked then
        throw (IO.userError "non-KV or portfolio guest cannot use --rvcfg-kv-leg")
    | some tag =>
      if !hasElfMarker pk.segs tag || kvMarked then
        throw (IO.userError s!"guest must embed {tag} (and not SSQKV-CALLER-v01)")
  let book := buildBook pk states asset check bookName
  let abi : StateAbi := if asset.isSome then ⟨4, 17⟩ else ⟨4, 3⟩
  IO.FS.writeBinFile dest (encodeStateBook book abi)

end PanZk.Zkvm.SolanaSquared.RvCfgLeg
