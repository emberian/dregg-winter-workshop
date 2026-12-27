-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Tactics
import Dsig.Emit.Sha256Bytes
import Dsig.Prelude.CollisionIn

/-! SSZ branches in the Fulu profile of consensus/src/bin/eth_replay/mod.rs.
Definitions take the pair hash as a parameter `H`; SSZ's is `sha`, SHA-256
of the 64 bytes of two chunks. A conflicting accepted opening produces a
collision among the actual pair inputs of the two walks. There is no global
injectivity axiom for a finite hash. Committee selection, signature checks,
freshness and canonical decoding remain separate obligations. -/
namespace Dreggference.Finality.Ssz

open Dreggference.Tactics (Digest32 merkleFold)
open Dsig.Sha256 (sha256)
set_option autoImplicit false

abbrev Word := Digest32
abbrev Hash := Word → Word → Word

theorem sha256_length (m : List UInt8) : (sha256 m).length = 32 := by
  simp only [sha256, Dsig.Sha256.digestBytes, List.length_flatMap]
  have h (n : Nat) : (Dsig.Sha256.beBytes 4 n).length = 4 := rfl
  simp only [h]
  decide

/-- SSZ's pair hash: SHA-256 of the 64 bytes `a ‖ b`. -/
def sha (a b : Word) : Word :=
  ⟨(sha256 (a.toList ++ b.toList)).toArray, by simp [sha256_length]⟩

/-- Two distinct byte strings with one SHA-256 digest. Some exist by counting; a theorem names
which: `Clash`. -/
def Collision : Prop := ∃ x y : List UInt8, x ≠ y ∧ sha256 x = sha256 y

/-- Two different byte strings among `Q` with one SHA-256 digest. -/
abbrev Clash (Q : List (List UInt8)) : Prop := Dsig.CollisionIn sha256 Q

theorem Clash.collision {Q : List (List UInt8)} (h : Clash Q) : Collision :=
  let ⟨a, _, b, _, ne, e⟩ := h
  ⟨a, b, ne, e⟩

/-- The 64 bytes a pair hash takes. -/
def pairBlock (v : Word × Word) : List UInt8 := v.1.toList ++ v.2.toList

theorem sha_digest {a b c d : Word} (h : sha a b = sha c d) : sha256 (pairBlock (a, b)) = sha256 (pairBlock (c, d)) := by
  have := congrArg (fun v : Word => v.toArray.toList) h
  simpa [sha, pairBlock] using this

theorem pairBlock_inj {v w : Word × Word} (h : pairBlock v = pairBlock w) : v = w := by
  obtain ⟨x, y⟩ := List.append_inj h (by simp)
  exact Prod.ext (Vector.toList_inj.1 x) (Vector.toList_inj.1 y)

/-- Equal pair hashes: equal chunks, or their two 64-byte preimages collide. -/
theorem sha_binds {a b c d : Word} (h : sha a b = sha c d) :
    (a = c ∧ b = d) ∨ Clash [pairBlock (a, b), pairBlock (c, d)] := by
  by_cases same : pairBlock (a, b) = pairBlock (c, d)
  · exact .inl (Prod.mk.inj (pairBlock_inj same))
  · exact .inr ⟨_, List.mem_cons_self .., _, List.mem_cons_of_mem _ (List.mem_cons_self ..), same, sha_digest h⟩

theorem pair_collision {a b c d : Word} (ne : (a, b) ≠ (c, d)) (h : sha a b = sha c d) :
    Clash [pairBlock (a, b), pairBlock (c, d)] := by
  rcases sha_binds h with ⟨rfl, rfl⟩ | c
  · exact absurd rfl ne
  · exact c

/-- Leaf first. A true bit puts the accumulator on the right. -/
def bits (i : Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => decide (i % 2 = 1) :: bits (i / 2) n

def directions (i : Nat) := bits i i.log2

/-- The leading 1 in the generalized index is the root marker. -/
def index : List Bool → Nat
  | [] => 1
  | b :: bs => 2 * index bs + if b then 1 else 0

theorem bits_length (i n : Nat) : (bits i n).length = n := by
  induction n generalizing i <;> simp [bits, *]

@[simp] theorem directions_length (i : Nat) : (directions i).length = i.log2 :=
  bits_length _ _

private theorem bits_decode (i n : Nat) (lo : 2 ^ n ≤ i) (hi : i < 2 ^ (n+1)) :
    index (bits i n) = i := by
  induction n generalizing i with
  | zero => simp [bits, index]; omega
  | succ n ih =>
    rw [Nat.pow_succ] at lo hi
    simp only [bits, index, ih (i/2) (by omega) (by omega)]
    split <;> simp_all <;> omega

theorem index_directions {i : Nat} (h : i ≠ 0) : index (directions i) = i := by
  obtain ⟨lo,hi⟩ := (Nat.log2_eq_iff h).mp rfl
  exact bits_decode i i.log2 lo hi

theorem index_bounds (ds : List Bool) :
    2 ^ ds.length ≤ index ds ∧ index ds < 2 ^ (ds.length + 1) := by
  induction ds with
  | nil => decide
  | cons b bs ih =>
    simp only [index, List.length_cons]
    rw [Nat.pow_succ 2 (bs.length + 1), Nat.pow_succ 2 bs.length]
    rw [Nat.pow_succ 2 bs.length] at ih
    split <;> omega

theorem directions_index (ds : List Bool) : directions (index ds) = ds := by
  have nz : index ds ≠ 0 := by
    have := (index_bounds ds).1
    have : 0 < 2 ^ ds.length := Nat.pow_pos (by decide)
    omega
  unfold directions
  rw [(Nat.log2_eq_iff nz).mpr (index_bounds ds)]
  clear nz
  induction ds with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [index, bits, Nat.mul_add_div, ih]

def step (H : Hash) (acc : Word) (input : Bool × Word) : Word :=
  if input.1 then H input.2 acc else H acc input.2

def walk (H : Hash) (leaf : Word) (ds : List Bool) (path : List Word) :=
  (ds.zip path).foldl (step H) leaf

theorem walk_bits (H : Hash) (leaf : Word) (i : Nat) (path : List Word) :
    walk H leaf (bits i path.length) path = merkleFold H leaf i path := by
  induction path generalizing i leaf with
  | nil => rfl
  | cons s p ih =>
    rcases Nat.mod_two_eq_zero_or_one i with he|ho
    · simpa [bits, walk, step, he, merkleFold] using ih (H leaf s) (i/2)
    · simpa [bits, walk, step, ho, merkleFold] using ih (H s leaf) (i/2)

/-- Same exact-depth check and pairing order as the receiver's u64 branch verifier. -/
def branch (H : Hash) (leaf : Word) (path : List Word) (i : Nat) (root : Word) : Bool :=
  decide (0 < i ∧ i < 2^64 ∧ path.length = i.log2) &&
    (merkleFold H leaf i path == root)

theorem branch_iff (H : Hash) (leaf : Word) (path : List Word) (i : Nat) (root : Word) :
    branch H leaf path i root = true ↔
      0 < i ∧ i < 2^64 ∧ path.length = i.log2 ∧ merkleFold H leaf i path = root := by
  simp [branch, and_assoc]

theorem branch_walk (H : Hash) (leaf : Word) (path : List Word) (i : Nat) (root : Word) :
    branch H leaf path i root = true ↔
      0 < i ∧ i < 2^64 ∧ path.length = (directions i).length ∧
      walk H leaf (directions i) path = root := by
  rw [branch_iff, directions_length]
  by_cases e : path.length = i.log2
  · rw [show directions i = bits i path.length by rw [e]; rfl, walk_bits]
  · simp [e]

/-- Compose an inner branch with an outer branch. The direction equality
checks the leading marker was removed at the *inner* root. -/
theorem compose {H : Hash} {leaf mid root : Word} {p q : List Word} {i j k : Nat}
    (hk : 0 < k ∧ k < 2^64) (bitsEq : directions k = directions i ++ directions j)
    (inner : branch H leaf p i mid = true) (outer : branch H mid q j root = true) :
    branch H leaf (p ++ q) k root = true := by
  obtain ⟨_,_,lenP,hp⟩ := (branch_walk ..).mp inner
  obtain ⟨_,_,lenQ,hq⟩ := (branch_walk ..).mp outer
  apply (branch_walk ..).mpr
  refine ⟨hk.1,hk.2,?_,?_⟩
  · rw [bitsEq, List.length_append, List.length_append, lenP, lenQ]
  · unfold walk at *
    rw [bitsEq, List.zip_append lenP.symm, List.foldl_append, hp, hq]

abbrev PairInput := Word × Word
abbrev Conflict := PairInput × PairInput

def pairInput (leaf : Word) (i : Nat) (s : Word) : PairInput :=
  if i % 2 = 0 then (leaf, s) else (s, leaf)

def digest (H : Hash) (v : PairInput) : Word := H v.1 v.2

def inputs (H : Hash) : Word → Nat → List Word → List PairInput
  | _, _, [] => []
  | x, i, s :: p => pairInput x i s :: inputs H (digest H (pairInput x i s)) (i/2) p

def collide (H : Hash) (v : Conflict) : Bool :=
  v.1 != v.2 && digest H v.1 == digest H v.2

/-- Search only pairs actually hashed at the same level in the two branches. -/
def findCollision (H : Hash) (i : Nat) (x y : Word) (p q : List Word) : Option Conflict :=
  ((inputs H x i p).zip (inputs H y i q)).find? (collide H)

theorem found {H : Hash} {i : Nat} {x y : Word} {p q : List Word} {v : Conflict}
    (h : findCollision H i x y p q = some v) :
    v ∈ (inputs H x i p).zip (inputs H y i q) ∧
      v.1 ≠ v.2 ∧ H v.1.1 v.1.2 = H v.2.1 v.2.2 := by
  unfold findCollision at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa [collide, digest] using List.find?_some h⟩

private theorem fold_step (H : Hash) (x : Word) (i : Nat) (s : Word) (p : List Word) :
    merkleFold H x i (s :: p) = merkleFold H (digest H (pairInput x i s)) (i / 2) p := by
  by_cases h : i % 2 = 0 <;> simp [merkleFold, digest, pairInput, h]

private theorem unique {H : Hash} {i : Nat} {x y : Word} {p q : List Word}
    (len : p.length = q.length)
    (eq : merkleFold H x i p = merkleFold H y i q)
    (clean : findCollision H i x y p q = none) :
    x = y ∧ p = q := by
  induction p generalizing q x y i with
  | nil =>
    cases q with
    | nil => exact ⟨eq, rfl⟩
    | cons => simp at len
  | cons s p ih =>
    cases q with
    | nil => simp at len
    | cons t q =>
      rw [fold_step, fold_step] at eq
      simp only [List.length_cons, Nat.add_right_cancel_iff] at len
      rw [findCollision, inputs, inputs, List.zip_cons_cons, List.find?_eq_none] at clean
      obtain ⟨par, tail⟩ := ih len eq (List.find?_eq_none.mpr (fun v hv =>
        clean v (List.mem_cons_of_mem _ hv)))
      have diff := clean _ List.mem_cons_self
      have same : pairInput x i s = pairInput y i t := by
        by_cases h : pairInput x i s = pairInput y i t
        · exact h
        · exact False.elim (diff (by simp [collide, par, h]))
      by_cases h : i % 2 = 0
      · simp [pairInput, h] at same
        exact ⟨same.1, by rw [same.2, tail]⟩
      · simp [pairInput, h] at same
        exact ⟨same.2, by rw [same.1, tail]⟩

/-- A constructive alternative to unachievable global injectivity on two
fixed-size digests. Agreement covers both the leaf and its entire path. -/
theorem binding {H : Hash} {i : Nat} {x y root : Word} {p q : List Word}
    (hx : branch H x p i root = true) (hy : branch H y q i root = true) :
    (x = y ∧ p = q) ∨ ∃ v, findCollision H i x y p q = some v := by
  obtain ⟨_,_,lx,ex⟩ := (branch_iff ..).mp hx
  obtain ⟨_,_,ly,ey⟩ := (branch_iff ..).mp hy
  cases h : findCollision H i x y p q with
  | none => exact .inl (unique (lx.trans ly.symm) (ex.trans ey.symm) h)
  | some v => exact .inr ⟨v, rfl⟩

/-- The 64-byte blocks a branch from `x` at index `i` with siblings `p` hashes. -/
def branchBlocks (x : Word) (i : Nat) (p : List Word) : List (List UInt8) := (inputs sha x i p).map pairBlock

/-- Two accepted SHA-256 branches to one root at one index open the same leaf, or two of the
blocks the two branches hash collide. -/
theorem sha_branch_binds {i : Nat} {x y root : Word} {p q : List Word}
    (hx : branch sha x p i root = true) (hy : branch sha y q i root = true) :
    x = y ∨ Clash (branchBlocks x i p ++ branchBlocks y i q) := by
  rcases binding hx hy with ⟨e, _⟩ | ⟨v, hv⟩
  · exact .inl e
  · obtain ⟨hm, ne, eq⟩ := found hv
    have hz := List.of_mem_zip (show (v.1, v.2) ∈ _ from hm)
    exact .inr ⟨pairBlock v.1, List.mem_append_left _ (List.mem_map_of_mem hz.1), pairBlock v.2,
      List.mem_append_right _ (List.mem_map_of_mem hz.2), fun e => ne (pairBlock_inj e), sha_digest eq⟩

/- Fulu field positions. A five-field beacon header has height three.
The 17-field execution payload header has height five, block_hash at
zero-based position 12. Finalized checkpoint.root is field 20 of the
64-wide state, then the checkpoint's right child. -/
def beaconState := 11
def beaconBody := 12
def current := 86
def nextCommittee := 87
def finality := 169
def execution := 25
def block := 44

def beaconCurrent := 726
def beaconNext := 727
def attestedFinal := 1449
def attestedBody := 11596
def attestedPayload := 185545
def attestedBlock := 5937452

theorem fulu_layout :
    beaconState = 8 + 3 ∧ beaconBody = 8 + 4 ∧
    current = 64 + 22 ∧ nextCommittee = 64 + 23 ∧
    finality = 2 * (64 + 20) + 1 ∧ execution = 16 + 9 ∧ block = 32 + 12 ∧
    directions current = [false,true,true,false,true,false] ∧
    directions nextCommittee = [true,true,true,false,true,false] ∧
    directions finality = [true,false,false,true,false,true,false] ∧
    directions execution = [true,false,false,true] ∧
    directions block = [false,false,true,true,false] ∧
    directions attestedBlock = directions block ++ directions execution ++
      directions beaconBody ++ directions finality ++ directions beaconState ∧
    attestedBlock.log2 = 22 := by decide

/-- Receive explicitly directional siblings only if their encoding is exactly
the independently expected generalized index. -/
def directional (H : Hash) (leaf : Word) (ds : List Bool) (path : List Word)
    (i : Nat) (root : Word) : Bool :=
  decide (ds.length < 64 ∧ index ds = i ∧ path.length = ds.length) &&
    (walk H leaf ds path == root)

theorem directional_iff (H : Hash) (leaf : Word) (ds : List Bool) (path : List Word)
    (i : Nat) (root : Word) :
    directional H leaf ds path i root = true ↔
    ds = directions i ∧ branch H leaf path i root = true := by
  simp only [directional, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, branch_walk]
  constructor
  · rintro ⟨⟨h, rfl, n⟩, ok⟩
    obtain ⟨lo, hi⟩ := index_bounds ds
    have hpos : 0 < 2 ^ ds.length := Nat.pow_pos (by decide)
    have hpow : 2 ^ (ds.length + 1) ≤ 2 ^ 64 :=
      Nat.pow_le_pow_right (by decide) h
    rw [directions_index]
    exact ⟨rfl, by omega, by omega, n, ok⟩
  · rintro ⟨rfl, hi, bound, n, ok⟩
    have : i.log2 < 64 := by
      by_cases h : i.log2 < 64
      · exact h
      · have hpow : 2 ^ 64 ≤ 2 ^ i.log2 := Nat.pow_le_pow_right (by decide) (by omega)
        have := ((Nat.log2_eq_iff (Nat.ne_of_gt hi)).mp rfl).1
        omega
    exact ⟨⟨by simpa using this, index_directions (by omega), n⟩, ok⟩

/-- Inner state paths for current and next are distinct. Current comes
from the enrolled header. A handoff's next branch starts at its attested
header. The outer proof must use the corresponding receiver-selected root. -/
def checkCurrent (H : Hash) (beacon state committee : Word) (sp cp : List Word) :=
  branch H state sp beaconState beacon && branch H committee cp current state

def checkNext (H : Hash) (beacon state committee : Word) (sp cp : List Word) :=
  branch H state sp beaconState beacon && branch H committee cp nextCommittee state

variable {H : Hash} {a s c : Word} {sp cp : List Word}

theorem current_discrete (ok : checkCurrent H a s c sp cp = true) :
    branch H s sp beaconState a = true ∧ branch H c cp current s = true :=
  Bool.and_eq_true _ _ |>.mp ok

theorem next_discrete (ok : checkNext H a s c sp cp = true) :
    branch H s sp beaconState a = true ∧ branch H c cp nextCommittee s = true :=
  Bool.and_eq_true _ _ |>.mp ok

theorem current_composed (ok : checkCurrent H a s c sp cp = true) :
    branch H c (cp ++ sp) beaconCurrent a = true := by
  obtain ⟨outer, inner⟩ := current_discrete ok
  exact compose (by decide) (by decide) inner outer

theorem next_composed (ok : checkNext H a s c sp cp = true) :
    branch H c (cp ++ sp) beaconNext a = true := by
  obtain ⟨outer, inner⟩ := next_discrete ok
  exact compose (by decide) (by decide) inner outer

structure ExecutionPath where
  state : Word
  finalized : Word
  body : Word
  payload : Word
  statePath : List Word
  finalityPath : List Word
  bodyPath : List Word
  executionPath : List Word
  blockPath : List Word

def ExecutionPath.flatten (p : ExecutionPath) :=
  p.blockPath ++ (p.executionPath ++ (p.bodyPath ++ (p.finalityPath ++ p.statePath)))

def checkExecution (H : Hash) (attestedRoot blockHash : Word) (p : ExecutionPath) :=
  branch H p.state p.statePath beaconState attestedRoot &&
  (branch H p.finalized p.finalityPath finality p.state &&
  (branch H p.body p.bodyPath beaconBody p.finalized &&
  (branch H p.payload p.executionPath execution p.body &&
   branch H blockHash p.blockPath block p.payload)))

variable {b : Word} {p : ExecutionPath}

theorem execution_discrete (ok : checkExecution H a b p = true) :
    branch H p.state p.statePath beaconState a = true ∧
    branch H p.finalized p.finalityPath finality p.state = true ∧
    branch H p.body p.bodyPath beaconBody p.finalized = true ∧
    branch H p.payload p.executionPath execution p.body = true ∧
    branch H b p.blockPath block p.payload = true := by
  simpa only [checkExecution, Bool.and_eq_true] using ok

theorem execution_composed (ok : checkExecution H a b p = true) :
    branch H p.finalized (p.finalityPath ++ p.statePath) attestedFinal a = true ∧
    branch H p.body (p.bodyPath ++ (p.finalityPath ++ p.statePath)) attestedBody a = true ∧
    branch H p.payload (p.executionPath ++ (p.bodyPath ++ (p.finalityPath ++ p.statePath)))
      attestedPayload a = true ∧
    branch H b p.flatten attestedBlock a = true := by
  obtain ⟨hs, hf, hb, hp, hh⟩ := execution_discrete ok
  have f := compose (k := attestedFinal) (by decide) (by decide) hf hs
  have body := compose (k := attestedBody) (by decide) (by decide) hb f
  have payload := compose (k := attestedPayload) (by decide) (by decide) hp body
  exact ⟨f, body, payload, compose (by decide) (by decide) hh payload⟩

theorem execution_binding {b' : Word} {q : ExecutionPath}
    (left : checkExecution H a b p = true) (right : checkExecution H a b' q = true) :
    (b = b' ∧ p.flatten = q.flatten) ∨
    ∃ v, findCollision H attestedBlock b b' p.flatten q.flatten = some v :=
  binding (execution_composed left).2.2.2 (execution_composed right).2.2.2

/-! A complete binary SSZ tree under a power-of-two capacity, built
bottom-up exactly as the Rust reduction loop. The sibling generator
is independent of the branch checker. -/
def parents (H : Hash) (f : Nat → Word) (i : Nat) := H (f (2*i)) (f (2*i+1))

def level (H : Hash) (f : Nat → Word) : Nat → Nat → Word
  | 0 => f
  | d+1 => level H (parents H f) d

def tree (H : Hash) (f : Nat → Word) (d : Nat) := level H f d 0

def siblings (H : Hash) (f : Nat → Word) : Nat → Nat → List Word
  | 0, _ => []
  | d+1, i =>
    f (if i % 2 = 0 then i+1 else i-1) :: siblings H (parents H f) d (i/2)

theorem siblings_length (f : Nat → Word) (d i : Nat) :
    (siblings H f d i).length = d := by
  induction d generalizing f i <;> simp [siblings, *]

private theorem merkleize_fold (f : Nat → Word) (d i : Nat) (hi : i < 2 ^ d) :
    merkleFold H (f i) (2 ^ d + i) (siblings H f d i) = tree H f d := by
  induction d generalizing f i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    rfl
  | succ d ih =>
    rw [Nat.pow_succ] at hi ⊢
    have eq : H (f (2*(i/2))) (f (2*(i/2)+1)) = parents H f (i/2) := rfl
    have next := ih (parents H f) (i/2) (by omega)
    simp only [siblings, merkleFold, show (2^d * 2 + i)/2 = 2^d + i/2 by omega]
    change _ = tree H (parents H f) d
    rw [← next, ← eq]
    by_cases he : i % 2 = 0
    · rw [ite_eq_left he, ite_eq_left (by omega), show 2*(i/2) = i by omega]
    · rw [ite_eq_right he, ite_eq_right (by omega), show 2*(i/2)+1 = i by omega,
        show 2*(i/2) = i-1 by omega]

theorem tree_branch (H : Hash) (f : Nat → Word) (d i : Nat) (hd : d < 64)
    (hi : i < 2 ^ d) :
    branch H (f i) (siblings H f d i) (2 ^ d + i) (tree H f d) = true := by
  have lo : 0 < 2 ^ d + i := by omega
  have upper : 2 ^ d + i < 2 ^ (d+1) := by rw [Nat.pow_succ]; omega
  apply (branch_iff ..).mpr
  exact ⟨lo, Nat.lt_of_lt_of_le upper (Nat.pow_le_pow_right (by decide) hd),
    (siblings_length _ _ _).trans
      ((Nat.log2_eq_iff (Nat.ne_of_gt lo)).mpr ⟨by omega,upper⟩).symm,
    merkleize_fold f d i hi⟩

def zero : Word := Vector.replicate 32 0

def chunk (n : UInt64) : Word :=
  Vector.ofFn fun i => UInt8.ofNat (n.toNat / 256 ^ i.val)

structure Header where
  slot : UInt64
  proposer : UInt64
  parent : Word
  state : Word
  body : Word

def Header.fields (h : Header) : Nat → Word
  | 0 => chunk h.slot
  | 1 => chunk h.proposer
  | 2 => h.parent
  | 3 => h.state
  | 4 => h.body
  | _ => zero

def Header.root (h : Header) (H : Hash) := tree H h.fields 3
def Header.statePath (h : Header) (H : Hash) := siblings H h.fields 3 3
def Header.bodyPath (h : Header) (H : Hash) := siblings H h.fields 3 4

theorem state_branch (H : Hash) (h : Header) :
    branch H h.state (h.statePath H) beaconState (h.root H) = true :=
  tree_branch H h.fields 3 3 (by decide) (by decide)

theorem body_branch (H : Hash) (h : Header) :
    branch H h.body (h.bodyPath H) beaconBody (h.root H) = true :=
  tree_branch H h.fields 3 4 (by decide) (by decide)

/-- Already decoded field roots in Rust payload() order. This leaves the
field-local SSZ hashing of logs_bloom and extra_data to the decoder. -/
structure Payload where
  parentHash : Word
  feeRecipientPadded : Word
  stateRoot : Word
  receiptsRoot : Word
  logsBloomRoot : Word
  prevRandao : Word
  blockNumber : UInt64
  gasLimit : UInt64
  gasUsed : UInt64
  timestamp : UInt64
  extraDataRoot : Word
  baseFeeLE : Word
  blockHash : Word
  transactionsRoot : Word
  withdrawalsRoot : Word
  blobGasUsed : UInt64
  excessBlobGas : UInt64

def Payload.fields (e : Payload) : Nat → Word
  | 0 => e.parentHash
  | 1 => e.feeRecipientPadded
  | 2 => e.stateRoot
  | 3 => e.receiptsRoot
  | 4 => e.logsBloomRoot
  | 5 => e.prevRandao
  | 6 => chunk e.blockNumber
  | 7 => chunk e.gasLimit
  | 8 => chunk e.gasUsed
  | 9 => chunk e.timestamp
  | 10 => e.extraDataRoot
  | 11 => e.baseFeeLE
  | 12 => e.blockHash
  | 13 => e.transactionsRoot
  | 14 => e.withdrawalsRoot
  | 15 => chunk e.blobGasUsed
  | 16 => chunk e.excessBlobGas
  | _ => zero

def Payload.root (e : Payload) (H : Hash) := tree H e.fields 5
def Payload.blockPath (e : Payload) (H : Hash) := siblings H e.fields 5 12

theorem block_branch (H : Hash) (e : Payload) :
    branch H e.blockHash (e.blockPath H) block (e.root H) = true :=
  tree_branch H e.fields 5 12 (by decide) (by decide)

/-- In the Rust profile the only explicit siblings needed for a finalized
execution opening are the state finality branch and finalized body branch.
All others are computed from the supplied header fields. -/
def fromHeaders (H : Hash) (att fin : Header) (e : Payload)
    (fp ep : List Word) : ExecutionPath :=
  ⟨att.state, fin.root H, fin.body, e.root H, att.statePath H, fp,
    fin.bodyPath H, ep, e.blockPath H⟩

theorem fromHeaders_exact (H : Hash) (att fin : Header) (e : Payload) (fp ep : List Word) :
    checkExecution H (att.root H) e.blockHash (fromHeaders H att fin e fp ep) = true ↔
    branch H (fin.root H) fp finality att.state = true ∧
    branch H (e.root H) ep execution fin.body = true := by
  simp only [checkExecution, fromHeaders, Bool.and_eq_true, state_branch,
    body_branch, block_branch, true_and, and_true]

theorem fulu_block {att fin : Header} {e : Payload} {fp ep : List Word}
    (hf : branch H (fin.root H) fp finality att.state = true)
    (he : branch H (e.root H) ep execution fin.body = true) :
    branch H e.blockHash (fromHeaders H att fin e fp ep).flatten attestedBlock (att.root H) = true :=
  (execution_composed ((fromHeaders_exact ..).mpr ⟨hf, he⟩)).2.2.2

theorem fulu_current {h : Header} (ok : branch H c cp current h.state = true) :
    branch H c (cp ++ h.statePath H) beaconCurrent (h.root H) = true :=
  current_composed (Bool.and_eq_true _ _ |>.mpr ⟨state_branch H h, ok⟩)

theorem fulu_next {h : Header} (ok : branch H c cp nextCommittee h.state = true) :
    branch H c (cp ++ h.statePath H) beaconNext (h.root H) = true :=
  next_composed (Bool.and_eq_true _ _ |>.mpr ⟨state_branch H h, ok⟩)

/-! The SSZ committee is a vector of 512 entries and one aggregate key.
Repeated keys occupy separate positions. The host must additionally verify
their encoding, subgroup membership and the protocol's signing conditions. -/
abbrev Key := Vector UInt8 48

def keyChunks (key : Key) : PairInput :=
  (key.extract 0 32, key.extract 32 48 ++ Vector.replicate 16 (0 : UInt8))

theorem keyChunks_injective {x y : Key} (eq : keyChunks x = keyChunks y) : x = y := by
  apply Vector.ext
  intro i hi
  by_cases h : i < 32
  · have same := congrArg (fun pair : PairInput => pair.1[i]'h) eq
    change (x.extract 0 32)[i]'h = (y.extract 0 32)[i]'h at same
    rw [Vector.getElem_extract, Vector.getElem_extract] at same
    simpa only [Nat.zero_add] using same
  · have k : i - 32 < 16 := by omega
    have same := congrArg (fun pair : PairInput => pair.2[i-32]'(by omega)) eq
    simp only [keyChunks, Vector.getElem_append_left k] at same
    change (x.extract 32 48)[i-32]'k = (y.extract 32 48)[i-32]'k at same
    rw [Vector.getElem_extract, Vector.getElem_extract] at same
    simpa only [show 32 + (i-32) = i by omega] using same

def keyRoot (H : Hash) (key : Key) := digest H (keyChunks key)

structure Committee where
  keys : Fin 512 → Key
  aggregate : Key

def Committee.fields (roster : Committee) (H : Hash) (i : Nat) : Word :=
  if h : i < 512 then keyRoot H (roster.keys ⟨i,h⟩) else zero

def Committee.vectorRoot (roster : Committee) (H : Hash) := tree H (roster.fields H) 9

def Committee.root (roster : Committee) (H : Hash) :=
  H (roster.vectorRoot H) (keyRoot H roster.aggregate)

def Committee.keyPath (roster : Committee) (H : Hash) (i : Fin 512) :=
  siblings H (roster.fields H) 9 i.val ++ [keyRoot H roster.aggregate]

theorem index_append (ds es : List Bool) :
    index (ds ++ es) = (index es - 1) * 2 ^ ds.length + index ds := by
  induction ds with
  | nil =>
    have := (index_bounds es).1
    have : 0 < 2 ^ es.length := Nat.pow_pos (by decide)
    simp only [List.nil_append, List.length_nil, Nat.pow_zero, Nat.mul_one, index]
    omega
  | cons bit ds ih =>
    simp only [List.cons_append, List.length_cons, index, ih, Nat.pow_succ, ← Nat.mul_assoc]
    omega

theorem key_branch (H : Hash) (roster : Committee) (i : Fin 512) :
    branch H (keyRoot H (roster.keys i)) (roster.keyPath H i)
      (1024 + i.val) (roster.root H) = true := by
  have h := i.isLt
  have hv : branch H (keyRoot H (roster.keys i)) (siblings H (roster.fields H) 9 i.val)
      (512+i.val) (roster.vectorRoot H) = true := by
    have leaf : roster.fields H i.val = keyRoot H (roster.keys i) := by
      unfold Committee.fields
      rw [dite_eq_left h]
    rw [← leaf]
    exact tree_branch H (roster.fields H) 9 i.val (by decide) h
  have ha : branch H (roster.vectorRoot H) [keyRoot H roster.aggregate] 2 (roster.root H) = true := by
    exact (branch_iff ..).mpr ⟨by decide, by decide, rfl, rfl⟩
  refine compose (by omega) ?_ hv ha
  have len : (512+i.val).log2 = 9 := (Nat.log2_eq_iff (by omega)).mpr ⟨by omega, by omega⟩
  have ix : index (directions (512+i.val) ++ directions 2) = 1024 + i.val := by
    rw [index_append, index_directions (by decide : 2 ≠ 0),
      index_directions (by omega : 512 + i.val ≠ 0), directions_length, len]
    omega
  rw [← ix, directions_index]

/-- A member's key digest sits below the vector (left child of the
committee) at depth ten. Its position counts even when another key is equal. -/
def memberIndex (committee : Nat) (i : Fin 512) := committee * 1024 + i.val

theorem member_branch {roster : Committee} {j : Nat} {path : List Word}
    (i : Fin 512) (width : j < 2^54)
    (ok : branch H (roster.root H) path j a = true) :
    branch H (keyRoot H (roster.keys i)) (roster.keyPath H i ++ path)
      (memberIndex j i) a = true := by
  have hj := ((branch_iff ..).mp ok).1
  have hi := i.isLt
  refine compose (by unfold memberIndex; omega) ?_ (key_branch H roster i) ok
  have len : (1024+i.val).log2 = 10 := (Nat.log2_eq_iff (by omega)).mpr ⟨by omega, by omega⟩
  have ix : index (directions (1024+i.val) ++ directions j) = memberIndex j i := by
    rw [index_append, index_directions (Nat.ne_of_gt hj),
      index_directions (by omega : 1024 + i.val ≠ 0), directions_length, len]
    unfold memberIndex
    omega
  rw [← ix, directions_index]

theorem current_member {roster : Committee} (i : Fin 512)
    (ok : checkCurrent H a s (roster.root H) sp cp = true) :
    branch H (keyRoot H (roster.keys i)) (roster.keyPath H i ++ (cp ++ sp))
      (memberIndex beaconCurrent i) a = true :=
  member_branch i (by decide) (current_composed ok)

theorem next_member {roster : Committee} (i : Fin 512)
    (ok : checkNext H a s (roster.root H) sp cp = true) :
    branch H (keyRoot H (roster.keys i)) (roster.keyPath H i ++ (cp ++ sp))
      (memberIndex beaconNext i) a = true :=
  member_branch i (by decide) (next_composed ok)

/-- Substitution at a given position within the same named committee
forces either a collision hashing the actual two key encodings or an
extractable collision on their paths to the receiver's root. -/
theorem member_binding {r t : Committee} {j : Nat} {u v : List Word}
    (i : Fin 512) (width : j < 2^54)
    (left : branch H (r.root H) u j a = true)
    (right : branch H (t.root H) v j a = true) :
    r.keys i = t.keys i ∨
    collide H (keyChunks (r.keys i), keyChunks (t.keys i)) = true ∨
    ∃ w, findCollision H (memberIndex j i) (keyRoot H (r.keys i)) (keyRoot H (t.keys i))
      (r.keyPath H i ++ u) (t.keyPath H i ++ v) = some w := by
  rcases binding (member_branch i width left) (member_branch i width right) with
    ⟨eq,_⟩ | hit
  · by_cases h : keyChunks (r.keys i) = keyChunks (t.keys i)
    · exact .inl (keyChunks_injective h)
    · exact .inr (.inl (by simp [collide, h, show digest H (keyChunks (r.keys i)) =
        digest H (keyChunks (t.keys i)) from eq]))
  · exact .inr (.inr hit)

/-- A rotation and a finalized execution read independently opened under
the same attested header agree on state or exhibit a collision. -/
theorem handoff_same_state (rotates : checkNext H a s c sp cp = true)
    (settles : checkExecution H a b p = true) :
    (s = p.state ∧ sp = p.statePath) ∨
    ∃ v, findCollision H beaconState s p.state sp p.statePath = some v :=
  binding (next_discrete rotates).1 (execution_discrete settles).1

/-! ## Light-client containers and their binding under SHA-256 -/

theorem chunk_injective {x y : UInt64} (eq : chunk x = chunk y) : x = y := by
  apply Dreggference.Tactics.leBytes_u64_injective
  apply List.ext_getElem (by simp [Dreggference.Tactics.leBytes_length])
  intro i hx hy
  have hi : i < 32 := by
    rw [Dreggference.Tactics.leBytes_length] at hx
    omega
  have h := congrArg (fun b : Word => b[i]'hi) eq
  simpa [chunk, Dreggference.Tactics.leBytes] using h

/-- The blocks the branch of leaf `i` of a tree of depth `d` hashes. -/
def treeBlocks (f : Nat → Word) (d i : Nat) : List (List UInt8) := branchBlocks (f i) (2 ^ d + i) (siblings sha f d i)

/-- Two trees of one depth with the same root have the same leaf at every position, or two of the
blocks the two leaves' branches hash collide. -/
theorem tree_binds {f g : Nat → Word} {d : Nat} (hd : d < 64) (eq : tree sha f d = tree sha g d)
    {i : Nat} (hi : i < 2 ^ d) : f i = g i ∨ Clash (treeBlocks f d i ++ treeBlocks g d i) := by
  have l := tree_branch sha f d i hd hi
  have r := tree_branch sha g d i hd hi
  rw [eq] at l
  exact sha_branch_binds l r

/-- The blocks a header's root hashes, along each of its eight leaves' branches. -/
def Header.blocks (h : Header) : List (List UInt8) := (List.range 8).flatMap (treeBlocks h.fields 3)

/-- A beacon block header's root binds all five fields, or two of the blocks the two roots hash
collide. -/
theorem header_binds {h g : Header} (eq : h.root sha = g.root sha) : h = g ∨ Clash (h.blocks ++ g.blocks) := by
  by_cases col : Clash (h.blocks ++ g.blocks)
  · exact .inr col
  have field (i : Nat) (hi : i < 8) : h.fields i = g.fields i :=
    (tree_binds (by decide) eq (by simpa using hi)).resolve_right fun c => col (c.mono fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hx⟩)
      · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hx⟩))
  have f0 := field 0 (by decide)
  have f1 := field 1 (by decide)
  have f2 := field 2 (by decide)
  have f3 := field 3 (by decide)
  have f4 := field 4 (by decide)
  obtain ⟨_, _, _, _, _⟩ := h
  obtain ⟨_, _, _, _, _⟩ := g
  simp only [Header.fields] at f0 f1 f2 f3 f4
  rw [chunk_injective f0, chunk_injective f1, f2, f3, f4]
  exact .inl rfl

theorem keyRoot_binds {x y : Key} (eq : keyRoot sha x = keyRoot sha y) :
    x = y ∨ Clash [pairBlock (keyChunks x), pairBlock (keyChunks y)] := by
  unfold keyRoot digest at eq
  rcases sha_binds eq with ⟨a, b⟩ | c
  · exact .inl (keyChunks_injective (Prod.ext a b))
  · exact .inr c

/-- The blocks a committee's root hashes: its top block, each key's branch in the key vector, each
key's and the aggregate key's own block. -/
def Committee.blocks (c : Committee) : List (List UInt8) :=
  pairBlock (c.vectorRoot sha, keyRoot sha c.aggregate) :: pairBlock (keyChunks c.aggregate) ::
    (List.range 512).flatMap (treeBlocks (c.fields sha) 9) ++
    (List.finRange 512).map fun i => pairBlock (keyChunks (c.keys i))

/-- A sync committee's root binds its 512 keys and its aggregate key, or two of the blocks the two
roots hash collide. -/
theorem committee_binds {c d : Committee} (eq : c.root sha = d.root sha) : c = d ∨ Clash (c.blocks ++ d.blocks) := by
  by_cases col : Clash (c.blocks ++ d.blocks)
  · exact .inr col
  have sub : ∀ {l : List (List UInt8)}, (∀ x ∈ l, x ∈ c.blocks ++ d.blocks) → ¬ Clash l :=
    fun s cl => col (cl.mono s)
  have inC : ∀ {x}, x ∈ c.blocks → x ∈ c.blocks ++ d.blocks := fun h => List.mem_append_left _ h
  have inD : ∀ {x}, x ∈ d.blocks → x ∈ c.blocks ++ d.blocks := fun h => List.mem_append_right _ h
  unfold Committee.root at eq
  obtain ⟨vec, agg⟩ := (sha_binds eq).resolve_right (sub fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact inC (List.mem_cons_self ..)
    · exact inD (List.mem_cons_self ..))
  have agg := (keyRoot_binds agg).resolve_right (sub fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact inC (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · exact inD (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have all : ∀ i : Fin 512, c.keys i = d.keys i := by
    intro i
    have hi : i.val ∈ List.range 512 := List.mem_range.2 i.isLt
    have same := (tree_binds (f := c.fields sha) (g := d.fields sha) (by decide) vec (i := i.val)
      (by have := i.isLt; simp)).resolve_right (sub fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact inC (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hi, hx⟩))))
        · exact inD (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hi, hx⟩)))))
    simp only [Committee.fields, dite_eq_left i.isLt] at same
    exact (keyRoot_binds same).resolve_right (sub fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact inC (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩))))
      · exact inD (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)))))
  obtain ⟨_, _⟩ := c
  obtain ⟨_, _⟩ := d
  simp only at agg all
  rw [funext all, agg]
  exact .inl rfl

/-- The Capella-and-later `LightClientHeader`: a beacon header, the execution payload header of
its block, and the payload's branch in the block body (`execution_branch`). -/
structure LightHeader where
  beacon : Header
  execution : Payload
  path : List Word

/-- `is_valid_light_client_header` after Capella: the payload header opens at generalized index
`25` (`EXECUTION_PAYLOAD_GINDEX`) of the body root. -/
def LightHeader.checked (h : LightHeader) (H : Hash) :=
  branch H (h.execution.root H) h.path Ssz.execution h.beacon.body = true

/-- Execution commitment of one decoded header, also used on the bootstrap. -/
def LightHeader.check (h : LightHeader) (H : Hash) : Bool :=
  branch H (h.execution.root H) h.path Ssz.execution h.beacon.body

/-- The finalized payload and the finality field are authenticated together.
The other three branches in the execution path come from the header fields. -/
def checkFinalized (H : Hash) (att : Header) (fin : LightHeader) (path : List Word) : Bool :=
  checkExecution H (att.root H) fin.execution.blockHash
    (fromHeaders H att fin.beacon fin.execution path fin.path)

theorem checked_of_finalized {hash : Hash} {att : Header} {fin : LightHeader} {path : List Word}
    (ok : checkFinalized hash att fin path = true) :
    fin.checked hash ∧ branch hash (fin.beacon.root hash) path finality att.state = true :=
  ((fromHeaders_exact hash att fin.beacon fin.execution path fin.path).mp ok).symm

/-- The blocks a checked light-client header hashes up to its body root: the execution payload
header's branch in the body, and the branch of its state root in the payload header. -/
def LightHeader.blocks (h : LightHeader) : List (List UInt8) :=
  branchBlocks (h.execution.root sha) Ssz.execution h.path ++ treeBlocks h.execution.fields 5 2

/-- Two checked light-client headers over the same block body carry the same execution state
root, or two of the blocks they hash collide. -/
theorem stateRoot_binds {h g : LightHeader} (hc : h.checked sha) (gc : g.checked sha)
    (body : h.beacon.body = g.beacon.body) :
    h.execution.stateRoot = g.execution.stateRoot ∨ Clash (h.blocks ++ g.blocks) := by
  unfold LightHeader.checked at hc gc
  rw [body] at hc
  rcases sha_branch_binds hc gc with eq | col
  · rcases tree_binds (f := h.execution.fields) (g := g.execution.fields) (by decide) eq
      (i := 2) (by decide) with e | col
    · exact .inl e
    · exact .inr (col.mono fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact List.mem_append_left _ (List.mem_append_right _ hx)
        · exact List.mem_append_right _ (List.mem_append_right _ hx))
  · exact .inr (col.mono fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ (List.mem_append_left _ hx)
      · exact List.mem_append_right _ (List.mem_append_left _ hx))

/-- `compute_domain(DOMAIN_SYNC_COMMITTEE, version, genesis)`: the four bytes `07 00 00 00`, then
the first 28 bytes of the fork-data root. `version` is the four-byte fork version read as a
little-endian word: mainnet Fulu `06 00 00 00` is `6`, Sepolia Gloas `90 00 00 76` is
`0x76000090`. -/
def domain (H : Hash) (version : UInt64) (genesis : Word) : Word :=
  (chunk 7).extract 0 4 ++ (H (chunk version) genesis).extract 0 28

/-- `compute_signing_root(attested, domain)`: the root of the two-field `SigningData`. -/
def message (H : Hash) (version : UInt64) (genesis attested : Word) :=
  H attested (domain H version genesis)

end Dreggference.Finality.Ssz
