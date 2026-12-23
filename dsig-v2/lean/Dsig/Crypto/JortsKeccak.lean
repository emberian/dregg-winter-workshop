/- SPDX-License-Identifier: AGPL-3.0-or-later -/
import Dsig.Tactics.StdAxioms
import Dsig.Emit.MlDsa.Spec

/-!
# `Dsig.Crypto.JortsKeccak`: a fixed-sum Winternitz signature whose every call is one Keccak-256

A key is a seed and the root of a tree of one-time leaves. A leaf is the hash of the ends of
`chains` hash chains of `w - 1` steps. A signature shows, for each chain, the value `digit` steps
from its start, where the digits are those of a salted, ground digest of the message and must add
up to `targetSum`. Every call is `Trunc_n(H(address ‖ seed ‖ payload))` with a 16-byte address
that names the profile, the role and the position, so a chain step is one sponge block
(`chain_step_one_block`) and no two roles hash the same string (`roles_disjoint`).

* `verify` is the receiver's check of the wire: exact lengths, leaf below `2 ^ height`, counter below
  the grinding limit, digit sum, and the recomputed root.
* `exact_chain_steps`: an accepted signature costs `verifySteps` chain steps whatever its digits.
* `two_signatures_one_leaf`: from two accepted signatures of different messages on one leaf one
  reads off two different strings that `verify` hashed to the same value, or a chain on which the
  second signature shows a value that walks forward to the value the first one shows. A signer that
  releases one signature a leaf (`Dsig.Crypto.BeltWal`) therefore leaves a second accepted message
  on that leaf to whoever inverts a chain step or finds such a pair.
* `keccak256` is Keccak-256 with the original padding, over the FIPS 202 permutation of
  `Dsig.Emit.MlDsa`; the theorems hold for any `H` with 32-byte output.

What is not here: the signer and its key generation (`identity/crates/dregg-belt`), so a leaf
nobody signed is covered only by the secrecy of its chain starts. A signature that crate made is
checked here (`vectorWire`): `verify` accepts it with 365 calls.
-/

namespace Dsig.Crypto.JortsKeccak

set_option autoImplicit false

abbrev Bytes := List UInt8

/-! ## Profiles -/

/-- The parameter sets. The public key fixes one before the wire is parsed. -/
inductive Profile where
  | ev80 | std128 | guard128 | cat1
  deriving DecidableEq, Repr

namespace Profile

def profileId : Profile → UInt8
  | .ev80 => 1 | .std128 => 2 | .guard128 => 3 | .cat1 => 4

/-- Bytes of a node, of the seed and of the root. -/
def nBytes : Profile → Nat
  | .ev80 => 20 | .cat1 => 16 | _ => 32

def log2W : Profile → Nat
  | .ev80 => 5 | _ => 4

def w (p : Profile) : Nat := 2 ^ p.log2W
def chains (p : Profile) : Nat := 8 * p.nBytes / p.log2W

def targetSum : Profile → Nat
  | .ev80 => 640 | .cat1 => 240 | _ => 560

/-- Tree height; `guard128` is a single one-time key. -/
def height : Profile → Nat
  | .guard128 => 0 | _ => 10

def grindLimit : Profile → Nat
  | .cat1 => 2 ^ 22 | _ => 2 ^ 24

def leafBytes (p : Profile) : Nat := if p.height = 0 then 0 else 4
def chainsOff (p : Profile) : Nat := p.leafBytes + 4 + p.nBytes
def pathOff (p : Profile) : Nat := p.chainsOff + p.chains * p.nBytes
/-- `leaf (4, none at height 0) ‖ counter (4) ‖ salt (n) ‖ one node a chain ‖ one sibling a level`. -/
def wireBytes (p : Profile) : Nat := p.pathOff + p.height * p.nBytes
def verifySteps (p : Profile) : Nat := p.chains * (p.w - 1) - p.targetSum

theorem geometry (p : Profile) :
    p.chains * p.log2W = 8 * p.nBytes ∧ 0 < p.targetSum ∧ p.targetSum < p.chains * (p.w - 1) ∧
      p.height ≤ 32 ∧ p.chains < 2 ^ 32 ∧ p.w < 2 ^ 32 ∧ p.nBytes ≤ 32 := by
  cases p <;> decide

theorem nBytes_le (p : Profile) : p.nBytes ≤ 32 := (geometry p).2.2.2.2.2.2

theorem w_pos (p : Profile) : 0 < p.w := Nat.pow_pos (by decide)

/-- The digits of a node-sized string are all of it. -/
theorem w_pow_chains (p : Profile) : p.w ^ p.chains = 256 ^ p.nBytes := by
  cases p <;> rfl

/-- Input lengths of the calls of one verification: binding the message, grinding, a chain step,
the fold of the chain ends, a tree node. `cost` prices an input of a given length. -/
def meter (p : Profile) (cost : Nat → Nat) : Nat :=
  let n := p.nBytes
  cost (16 + 3 * n + 32) + cost (16 + n + 32) +
    p.verifySteps * cost (16 + 2 * n) + cost (16 + n + p.chains * n) + p.height * cost (16 + 3 * n)

def hashCalls (p : Profile) : Nat := p.meter fun _ => 1
def spongeBlocks (p : Profile) : Nat := p.meter fun n => n / 136 + 1
/-- Solana's charge for `sol_keccak256` of one slice: `85 + max 10 (len / 2)` units. -/
def syscallCu (p : Profile) : Nat := p.meter fun n => 85 + max 10 (n / 2)

theorem one_transaction_costs :
    ev80.hashCalls = 365 ∧ ev80.spongeBlocks = 369 ∧ ev80.syscallCu = 41687 ∧
      cat1.hashCalls = 253 ∧ cat1.spongeBlocks = 257 := by decide

/-- A chain step, and a 32-byte secret under an address and the seed, are one 136-byte block. -/
theorem chain_step_one_block (p : Profile) :
    16 + 2 * p.nBytes ≤ 135 ∧ 16 + p.nBytes + 32 ≤ 135 := by
  cases p <;> decide

end Profile

open Profile in
theorem wire_geometry :
    ev80.wireBytes = 868 ∧ ev80.verifySteps = 352 ∧ cat1.wireBytes = 696 ∧ cat1.verifySteps = 240 ∧
      guard128.wireBytes = 2084 ∧ std128.wireBytes = 2408 ∧ std128.verifySteps = 400 := by decide

/-- Both one-transaction profiles fit a 1,232-byte Solana transaction beside a 245-byte envelope. -/
theorem one_transaction_fits :
    245 + Profile.ev80.wireBytes < 1232 ∧ 245 + Profile.cat1.wireBytes < 1232 := by decide

/-! ## Addresses -/

structure Adrs where
  profileId : UInt8
  role : UInt8
  keyPair : UInt32
  idx1 : UInt32
  idx2 : UInt32
  deriving DecidableEq, Repr

def le4 (x : UInt32) : Bytes :=
  [x.toUInt8, UInt8.ofNat (x.toNat / 256), UInt8.ofNat (x.toNat / 65536),
    UInt8.ofNat (x.toNat / 16777216)]

theorem le4_inj {x y : UInt32} (h : le4 x = le4 y) : x = y := by
  simp only [le4, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have lo := congrArg UInt8.toNat h0
  have b1 := congrArg UInt8.toNat h1
  have b2 := congrArg UInt8.toNat h2
  have b3 := congrArg UInt8.toNat h3
  simp only [UInt32.toNat_toUInt8, UInt8.toNat_ofNat'] at lo b1 b2 b3
  have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  have hy : y.toNat < 2 ^ 32 := y.toBitVec.isLt
  exact UInt32.toNat_inj.mp (by omega)

namespace Adrs

/-- `profile ‖ role ‖ 0 0 ‖ keyPair ‖ idx1 ‖ idx2`, the three numbers little-endian. -/
def encode (a : Adrs) : Bytes :=
  [a.profileId, a.role, 0, 0] ++ (le4 a.keyPair ++ (le4 a.idx1 ++ le4 a.idx2))

@[simp] theorem encode_length (a : Adrs) : a.encode.length = 16 := rfl

theorem encode_injective {a b : Adrs} (h : a.encode = b.encode) : a = b := by
  unfold encode at h
  obtain ⟨hdr, h⟩ := List.append_inj h rfl
  obtain ⟨kp, h⟩ := List.append_inj h rfl
  obtain ⟨i, j⟩ := List.append_inj h rfl
  simp only [List.cons.injEq, and_true] at hdr
  cases a
  cases b
  simp only [Adrs.mk.injEq]
  exact ⟨hdr.1, hdr.2, le4_inj kp, le4_inj i, le4_inj j⟩

def chainStep (p : Profile) (leaf chain step : Nat) : Adrs :=
  ⟨p.profileId, 1, .ofNat leaf, .ofNat chain, .ofNat step⟩
def tipFold (p : Profile) (leaf : Nat) : Adrs := ⟨p.profileId, 2, .ofNat leaf, 0, 0⟩
def tree (p : Profile) (level parent : Nat) : Adrs := ⟨p.profileId, 3, 0, .ofNat level, .ofNat parent⟩
def grind (p : Profile) (leaf ctr : Nat) : Adrs := ⟨p.profileId, 4, .ofNat leaf, 0, .ofNat ctr⟩
def bind (p : Profile) (leaf : Nat) : Adrs := ⟨p.profileId, 5, .ofNat leaf, 0, 0⟩

end Adrs

/-- Two hashed strings that begin with addresses begin with the same one, whatever follows. -/
theorem frame_address {a b : Adrs} {x y : Bytes} (h : a.encode ++ x = b.encode ++ y) : a = b :=
  Adrs.encode_injective (List.append_inj h rfl).1

/-- A chain step, a fold of chain ends and a tree node never hash the same string. -/
theorem roles_disjoint (p : Profile) (leaf c s level idx : Nat) (x y z : Bytes) :
    (Adrs.chainStep p leaf c s).encode ++ x ≠ (Adrs.tipFold p leaf).encode ++ y ∧
      (Adrs.chainStep p leaf c s).encode ++ x ≠ (Adrs.tree p level idx).encode ++ z ∧
      (Adrs.tipFold p leaf).encode ++ y ≠ (Adrs.tree p level idx).encode ++ z :=
  ⟨fun e => absurd (show (1 : UInt8) = 2 from congrArg Adrs.role (frame_address e)) (by decide),
    fun e => absurd (show (1 : UInt8) = 3 from congrArg Adrs.role (frame_address e)) (by decide),
    fun e => absurd (show (2 : UInt8) = 3 from congrArg Adrs.role (frame_address e)) (by decide)⟩

/-! ## The wire -/

def slice (b : Bytes) (off len : Nat) : Bytes := (b.drop off).take len

theorem slice_length {b : Bytes} {off len : Nat} (h : off + len ≤ b.length) :
    (slice b off len).length = len := by
  simp only [slice, List.length_take, List.length_drop]
  omega

/-- A little-endian number. -/
def leNat : Bytes → Nat
  | [] => 0
  | x :: xs => x.toNat + 256 * leNat xs

theorem leNat_lt : ∀ b : Bytes, leNat b < 256 ^ b.length
  | [] => by simp [leNat]
  | x :: xs => by
    have ih := leNat_lt xs
    have hx : x.toNat < 256 := x.toBitVec.isLt
    simp only [leNat, List.length_cons, Nat.pow_succ]
    omega

theorem leNat_inj : ∀ a b : Bytes, a.length = b.length → leNat a = leNat b → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | x :: xs, y :: ys, hl, h => by
    simp only [leNat] at h
    have hx : x.toNat < 256 := x.toBitVec.isLt
    have hy : y.toNat < 256 := y.toBitVec.isLt
    have e1 : x.toNat = y.toNat := by omega
    have e2 : leNat xs = leNat ys := by omega
    rw [UInt8.toNat_inj.mp e1, leNat_inj xs ys (by simpa using hl) e2]

def wireLeaf (p : Profile) (sig : Bytes) : Nat := if p.height = 0 then 0 else leNat (slice sig 0 4)
def wireCtr (p : Profile) (sig : Bytes) : Nat := leNat (slice sig p.leafBytes 4)
def wireSalt (p : Profile) (sig : Bytes) : Bytes := slice sig (p.leafBytes + 4) p.nBytes
def wireNode (p : Profile) (sig : Bytes) (c : Nat) : Bytes :=
  slice sig (p.chainsOff + c * p.nBytes) p.nBytes
def wireSibling (p : Profile) (sig : Bytes) (level : Nat) : Bytes :=
  slice sig (p.pathOff + level * p.nBytes) p.nBytes

theorem wireSalt_length {p : Profile} {sig : Bytes} (h : sig.length = p.wireBytes) :
    (wireSalt p sig).length = p.nBytes := by
  apply slice_length
  simp only [h, Profile.wireBytes, Profile.pathOff, Profile.chainsOff]
  omega

theorem wireNode_length {p : Profile} {sig : Bytes} (h : sig.length = p.wireBytes) {c : Nat}
    (hc : c < p.chains) : (wireNode p sig c).length = p.nBytes := by
  apply slice_length
  have hm : (c + 1) * p.nBytes ≤ p.chains * p.nBytes := Nat.mul_le_mul_right _ hc
  rw [Nat.succ_mul] at hm
  simp only [h, Profile.wireBytes, Profile.pathOff]
  omega

theorem wireSibling_length {p : Profile} {sig : Bytes} (h : sig.length = p.wireBytes) {l : Nat}
    (hl : l < p.height) : (wireSibling p sig l).length = p.nBytes := by
  apply slice_length
  have hm : (l + 1) * p.nBytes ≤ p.height * p.nBytes := Nat.mul_le_mul_right _ hl
  rw [Nat.succ_mul] at hm
  simp only [h, Profile.wireBytes]
  omega

/-! ## The receiver's computation -/

/-- Digit `c` of a string read as a little-endian number in base `w`. -/
def digit (p : Profile) (cw : Bytes) (c : Nat) : Nat := leNat cw / p.w ^ c % p.w

def digits (p : Profile) (cw : Bytes) : List Nat := (List.range p.chains).map (digit p cw)

theorem digit_lt (p : Profile) (cw : Bytes) (c : Nat) : digit p cw c < p.w :=
  Nat.mod_lt _ p.w_pos

@[simp] theorem digits_length (p : Profile) (cw : Bytes) : (digits p cw).length = p.chains := by
  simp [digits]

/-- What binds the message: the full 32 bytes of this call are hashed again by `grindInput`. -/
def bindInput (p : Profile) (seed root salt msg : Bytes) (leaf : Nat) : Bytes :=
  (Adrs.bind p leaf).encode ++ seed ++ (root ++ (salt ++ msg))

def grindInput (p : Profile) (seed : Bytes) (leaf ctr : Nat) (bound : Bytes) : Bytes :=
  (Adrs.grind p leaf ctr).encode ++ seed ++ bound

/-- The string whose digits are signed. -/
def codeBytes (p : Profile) (H : Bytes → Bytes) (seed root msg sig : Bytes) (leaf : Nat) : Bytes :=
  (H (grindInput p seed leaf (wireCtr p sig)
    (H (bindInput p seed root (wireSalt p sig) msg leaf)))).take p.nBytes

/-- Step `i` of chain `c` of a leaf. -/
def chainStep (p : Profile) (H : Bytes → Bytes) (seed : Bytes) (leaf c i : Nat) (x : Bytes) : Bytes :=
  (H ((Adrs.chainStep p leaf c i).encode ++ seed ++ x)).take p.nBytes

/-- `k` steps from position `i`. -/
def advance (step : Nat → Bytes → Bytes) : Nat → Nat → Bytes → Bytes
  | _, 0, x => x
  | i, k + 1, x => advance step (i + 1) k (step i x)

/-- The end of chain `c`, from the node the signature shows at the chain's digit. -/
def tip (p : Profile) (H : Bytes → Bytes) (seed sig : Bytes) (leaf : Nat) (cw : Bytes) (c : Nat) :
    Bytes :=
  advance (chainStep p H seed leaf c) (digit p cw c) (p.w - 1 - digit p cw c) (wireNode p sig c)

def foldInput (p : Profile) (H : Bytes → Bytes) (seed sig : Bytes) (leaf : Nat) (cw : Bytes) : Bytes :=
  (Adrs.tipFold p leaf).encode ++ seed ++ ((List.range p.chains).map (tip p H seed sig leaf cw)).flatten

def leafNode (p : Profile) (H : Bytes → Bytes) (seed sig : Bytes) (leaf : Nat) (cw : Bytes) : Bytes :=
  (H (foldInput p H seed sig leaf cw)).take p.nBytes

/-- The parent at `level + 1` hashes the two children in the order the leaf index gives. -/
def treeInput (p : Profile) (seed sig : Bytes) (leaf level : Nat) (cur : Bytes) : Bytes :=
  (Adrs.tree p level (leaf / 2 ^ level / 2)).encode ++ seed ++
    (if leaf / 2 ^ level % 2 = 0 then cur ++ wireSibling p sig level
     else wireSibling p sig level ++ cur)

def climb (p : Profile) (H : Bytes → Bytes) (seed sig : Bytes) (leaf : Nat) : Nat → Nat → Bytes → Bytes
  | _, 0, cur => cur
  | level, k + 1, cur =>
    climb p H seed sig leaf (level + 1) k ((H (treeInput p seed sig leaf level cur)).take p.nBytes)

def rootOf (p : Profile) (H : Bytes → Bytes) (seed sig : Bytes) (leaf : Nat) (cw : Bytes) : Bytes :=
  climb p H seed sig leaf 0 p.height (leafNode p H seed sig leaf cw)

/-- The digits `verify` requires to add up. -/
def codeword (p : Profile) (H : Bytes → Bytes) (seed root msg sig : Bytes) : List Nat :=
  digits p (codeBytes p H seed root msg sig (wireLeaf p sig))

/-- The receiver's check of a signature of the 32-byte `msg` under `(seed, root)`. -/
def verify (p : Profile) (H : Bytes → Bytes) (seed root msg sig : Bytes) : Bool :=
  seed.length == p.nBytes && root.length == p.nBytes && msg.length == 32 &&
    sig.length == p.wireBytes && decide (wireLeaf p sig < 2 ^ p.height) &&
    decide (wireCtr p sig < p.grindLimit) &&
    ((codeword p H seed root msg sig).sum == p.targetSum) &&
    (rootOf p H seed sig (wireLeaf p sig) (codeBytes p H seed root msg sig (wireLeaf p sig)) == root)

structure Accepts (p : Profile) (H : Bytes → Bytes) (seed root msg sig : Bytes) : Prop where
  seedLen : seed.length = p.nBytes
  rootLen : root.length = p.nBytes
  msgLen : msg.length = 32
  sigLen : sig.length = p.wireBytes
  leaf : wireLeaf p sig < 2 ^ p.height
  ctr : wireCtr p sig < p.grindLimit
  sum : (codeword p H seed root msg sig).sum = p.targetSum
  root : rootOf p H seed sig (wireLeaf p sig) (codeBytes p H seed root msg sig (wireLeaf p sig)) = root

theorem verify_iff (p : Profile) (H : Bytes → Bytes) (seed root msg sig : Bytes) :
    verify p H seed root msg sig = true ↔ Accepts p H seed root msg sig := by
  simp only [verify, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩
    exact ⟨a, b, c, d, e, f, g, h⟩
  · rintro ⟨a, b, c, d, e, f, g, h⟩
    exact ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩

/-! ## Cost and comparability of accepted signatures -/

private theorem steps_sum (w : Nat) (xs : List Nat) (bound : ∀ x ∈ xs, x < w) :
    (xs.map fun d => w - 1 - d).sum + xs.sum = xs.length * (w - 1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := bound x List.mem_cons_self
    have rest := ih fun y h => bound y (List.mem_cons_of_mem x h)
    rw [List.map_cons, List.sum_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- **An accepted signature costs `verifySteps` chain steps**, however its digits fall. -/
theorem exact_chain_steps (p : Profile) (H : Bytes → Bytes) (seed root msg sig : Bytes)
    (ok : verify p H seed root msg sig = true) :
    ((codeword p H seed root msg sig).map fun d => p.w - 1 - d).sum = p.verifySteps := by
  have acc := (verify_iff p H seed root msg sig).mp ok
  have e := steps_sum p.w (codeword p H seed root msg sig) (by
    intro x hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
    exact digit_lt p _ c)
  rw [codeword, digits_length, ← codeword, acc.sum] at e
  rw [Profile.verifySteps, ← e, Nat.add_sub_cancel]

/-- A position at which the first list is below the second. -/
def DigitDrop (xs ys : List Nat) : Prop :=
  ∃ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), xs[i]'hx < ys[i]'hy

private theorem eq_or_digitDrop (xs ys : List Nat) (len : xs.length = ys.length)
    (s : xs.sum ≤ ys.sum) : xs = ys ∨ DigitDrop xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .inl rfl
    | cons => cases len
  | cons x xs ih =>
    cases ys with
    | nil => cases len
    | cons y ys =>
      cases Nat.lt_or_ge x y with
      | inl h => exact .inr ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, h⟩
      | inr h =>
        rw [List.sum_cons, List.sum_cons] at s
        have le : xs.sum ≤ ys.sum := by omega
        rcases ih ys (Nat.succ.inj len) le with e | ⟨i, hx, hy, lt⟩
        · subst e
          exact .inl (congrArg (· :: xs) (by omega))
        · exact .inr ⟨i + 1, Nat.succ_lt_succ hx, Nat.succ_lt_succ hy, lt⟩

/-- Two different lists of one length and one sum: each is below the other somewhere. -/
theorem fixed_sum_incomparable {xs ys : List Nat} (len : xs.length = ys.length) (ne : xs ≠ ys)
    (sum : xs.sum = ys.sum) : DigitDrop xs ys :=
  (eq_or_digitDrop xs ys len (Nat.le_of_eq sum)).resolve_left ne

/-- The chain values one accepted signature shows never suffice for another codeword. -/
theorem accepted_codewords_incomparable (p : Profile) (H : Bytes → Bytes)
    (seed root m₁ m₂ s₁ s₂ : Bytes) (h₁ : verify p H seed root m₁ s₁ = true)
    (h₂ : verify p H seed root m₂ s₂ = true)
    (ne : codeword p H seed root m₁ s₁ ≠ codeword p H seed root m₂ s₂) :
    DigitDrop (codeword p H seed root m₁ s₁) (codeword p H seed root m₂ s₂) ∧
      DigitDrop (codeword p H seed root m₂ s₂) (codeword p H seed root m₁ s₁) := by
  have a₁ := (verify_iff p H seed root m₁ s₁).mp h₁
  have a₂ := (verify_iff p H seed root m₂ s₂).mp h₂
  exact ⟨fixed_sum_incomparable (by simp [codeword]) ne (a₁.sum.trans a₂.sum.symm),
    fixed_sum_incomparable (by simp [codeword]) (Ne.symm ne) (a₂.sum.trans a₁.sum.symm)⟩

/-! ## Two signatures on one leaf -/

/-- Two different strings with one hash. -/
def Collide (T : Bytes → Bytes) (x y : Bytes) : Prop := x ≠ y ∧ T x = T y

/-- The strings hashed along chain `c` from the node `x` shown at digit `d`. -/
def chainQueries (p : Profile) (H : Bytes → Bytes) (seed : Bytes) (leaf c d : Nat) (x : Bytes) :
    List Bytes :=
  (List.range (p.w - 1 - d)).map fun k =>
    (Adrs.chainStep p leaf c (d + k)).encode ++ seed ++ advance (chainStep p H seed leaf c) d k x

/-- The strings hashed by `climb`. -/
def climbQueries (p : Profile) (H : Bytes → Bytes) (seed sig : Bytes) (leaf : Nat) :
    Nat → Nat → Bytes → List Bytes
  | _, 0, _ => []
  | level, k + 1, cur =>
    treeInput p seed sig leaf level cur ::
      climbQueries p H seed sig leaf (level + 1) k ((H (treeInput p seed sig leaf level cur)).take p.nBytes)

/-- The strings hashed from the signed string `cw` up to the root: the chain steps, the fold of
the chain ends and the tree nodes. -/
def treeQueries (p : Profile) (H : Bytes → Bytes) (seed sig : Bytes) (leaf : Nat) (cw : Bytes) :
    List Bytes :=
  ((List.range p.chains).flatMap fun c =>
      chainQueries p H seed leaf c (digit p cw c) (wireNode p sig c)) ++
    foldInput p H seed sig leaf cw ::
      climbQueries p H seed sig leaf 0 p.height (leafNode p H seed sig leaf cw)

/-- Every string `verify` hashes down to `nBytes`: the grinding call and `treeQueries`. With the
call that binds the message they are `hashCalls` strings (`queries_length`). -/
def queries (p : Profile) (H : Bytes → Bytes) (seed root msg sig : Bytes) (leaf : Nat) : List Bytes :=
  grindInput p seed leaf (wireCtr p sig) (H (bindInput p seed root (wireSalt p sig) msg leaf)) ::
    treeQueries p H seed sig leaf (codeBytes p H seed root msg sig leaf)

theorem climbQueries_length (p : Profile) (H : Bytes → Bytes) (seed sig : Bytes) (leaf : Nat) :
    ∀ (k level : Nat) (cur : Bytes), (climbQueries p H seed sig leaf level k cur).length = k
  | 0, _, _ => rfl
  | k + 1, level, cur => by
    simp only [climbQueries, List.length_cons, climbQueries_length p H seed sig leaf k]

/-- With the call that binds the message, `queries` are the calls `Profile.meter` counts. -/
theorem queries_length (p : Profile) (H : Bytes → Bytes) (seed root msg sig : Bytes)
    (ok : verify p H seed root msg sig = true) :
    (queries p H seed root msg sig (wireLeaf p sig)).length + 1 = p.hashCalls := by
  have steps := exact_chain_steps p H seed root msg sig ok
  simp only [codeword, digits, List.map_map] at steps
  simp only [queries, treeQueries, List.length_cons, List.length_append, List.length_flatMap, chainQueries,
    List.length_map, List.length_range, climbQueries_length]
  rw [show (fun c => p.w - 1 - digit p (codeBytes p H seed root msg sig (wireLeaf p sig)) c) =
    ((fun d => p.w - 1 - d) ∘ digit p (codeBytes p H seed root msg sig (wireLeaf p sig))) from rfl,
    steps]
  simp only [Profile.hashCalls, Profile.meter]
  omega

theorem advance_add (step : Nat → Bytes → Bytes) :
    ∀ (a i b : Nat) (x : Bytes),
      advance step i (a + b) x = advance step (i + a) b (advance step i a x)
  | 0, i, b, x => by simp [advance]
  | a + 1, i, b, x => by
    rw [show a + 1 + b = (a + b) + 1 by omega, advance, advance_add step a (i + 1) b (step i x),
      advance, show i + 1 + a = i + (a + 1) by omega]

/-- Chains with one end from position `i`: the starts are equal, or some step hashed two
different strings to one value. -/
theorem advance_split (T : Bytes → Bytes) (pre : Nat → Bytes) (step : Nat → Bytes → Bytes)
    (hstep : ∀ i x, step i x = T (pre i ++ x)) :
    ∀ (k i : Nat) (a b : Bytes), advance step i k a = advance step i k b →
      a = b ∨ ∃ j, j < k ∧ Collide T (pre (i + j) ++ advance step i j a) (pre (i + j) ++ advance step i j b)
  | 0, _, _, _, h => .inl h
  | k + 1, i, a, b, h => by
    rcases advance_split T pre step hstep k (i + 1) (step i a) (step i b) h with e | ⟨j, hj, hc⟩
    · by_cases hab : a = b
      · exact .inl hab
      · refine .inr ⟨0, Nat.succ_pos k, fun he => hab (List.append_cancel_left he), ?_⟩
        rw [Nat.add_zero]
        show T (pre i ++ a) = T (pre i ++ b)
        rw [← hstep, ← hstep]
        exact e
    · refine .inr ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
      rw [show i + (j + 1) = i + 1 + j by omega]
      exact hc

/-- Two climbs of one leaf index with one top: the starts are equal, or some level hashed two
different strings to one value. -/
theorem climb_split (p : Profile) (H : Bytes → Bytes) (hH : ∀ x, (H x).length = 32)
    (seed s₁ s₂ : Bytes) (leaf : Nat) :
    ∀ (k level : Nat) (c₁ c₂ : Bytes), c₁.length = c₂.length →
      (∀ l, level ≤ l → l < level + k → (wireSibling p s₁ l).length = (wireSibling p s₂ l).length) →
      climb p H seed s₁ leaf level k c₁ = climb p H seed s₂ leaf level k c₂ →
      c₁ = c₂ ∨ ∃ x ∈ climbQueries p H seed s₁ leaf level k c₁,
        ∃ y ∈ climbQueries p H seed s₂ leaf level k c₂, Collide (fun m => (H m).take p.nBytes) x y
  | 0, _, _, _, _, _, h => .inl h
  | k + 1, level, c₁, c₂, hl, hs, h => by
    have hnext : ((H (treeInput p seed s₁ leaf level c₁)).take p.nBytes).length =
        ((H (treeInput p seed s₂ leaf level c₂)).take p.nBytes).length := by
      simp only [List.length_take, hH]
    rcases climb_split p H hH seed s₁ s₂ leaf k (level + 1) _ _ hnext
        (fun l h1 h2 => hs l (by omega) (by omega)) h with e | ⟨x, hx, y, hy, hc⟩
    · by_cases ht : treeInput p seed s₁ leaf level c₁ = treeInput p seed s₂ leaf level c₂
      · left
        have hch := List.append_cancel_left ht
        have hsib := hs level (Nat.le_refl _) (by omega)
        split at hch
        · exact (List.append_inj hch hl).1
        · exact (List.append_inj hch hsib).2
      · exact .inr ⟨_, List.mem_cons_self, _, List.mem_cons_self, ht, e⟩
    · exact .inr ⟨x, List.mem_cons_of_mem _ hx, y, List.mem_cons_of_mem _ hy, hc⟩

theorem advance_length (step : Nat → Bytes → Bytes) (n : Nat)
    (hstep : ∀ i x, (step i x).length = n) :
    ∀ (k i : Nat) (x : Bytes), x.length = n → (advance step i k x).length = n
  | 0, _, _, h => h
  | k + 1, i, x, _ => advance_length step n hstep k (i + 1) (step i x) (hstep i x)

theorem flatten_inj_of_length {n : Nat} :
    ∀ xs ys : List Bytes, xs.length = ys.length → (∀ x ∈ xs, x.length = n) →
      (∀ y ∈ ys, y.length = n) → xs.flatten = ys.flatten → xs = ys
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl
  | x :: xs, y :: ys, hl, hx, hy, h => by
    simp only [List.flatten_cons] at h
    obtain ⟨e1, e2⟩ := List.append_inj h
      ((hx x List.mem_cons_self).trans (hy y List.mem_cons_self).symm)
    rw [e1, flatten_inj_of_length xs ys (by simpa using hl)
      (fun a ha => hx a (List.mem_cons_of_mem _ ha)) (fun a ha => hy a (List.mem_cons_of_mem _ ha)) e2]

/-- A number below `w ^ k` is its `k` digits. -/
theorem eq_of_digits (w : Nat) (hw : 0 < w) :
    ∀ (k a b : Nat), a < w ^ k → b < w ^ k → (∀ c, c < k → a / w ^ c % w = b / w ^ c % w) → a = b
  | 0, a, b, ha, hb, _ => by
    simp only [Nat.pow_zero] at ha hb
    omega
  | k + 1, a, b, ha, hb, h => by
    have h0 := h 0 (Nat.succ_pos k)
    simp only [Nat.pow_zero, Nat.div_one] at h0
    rw [Nat.pow_succ] at ha hb
    have hq : a / w = b / w :=
      eq_of_digits w hw k (a / w) (b / w) ((Nat.div_lt_iff_lt_mul hw).mpr ha)
        ((Nat.div_lt_iff_lt_mul hw).mpr hb) (fun c hc => by
          have hd := h (c + 1) (Nat.succ_lt_succ hc)
          rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hd
          exact hd)
    rw [← Nat.div_add_mod a w, ← Nat.div_add_mod b w, hq, h0]

/-- Node-sized strings with the same digits are the same string. -/
theorem digits_inj (p : Profile) (a b : Bytes) (ha : a.length = p.nBytes) (hb : b.length = p.nBytes)
    (h : digits p a = digits p b) : a = b := by
  have hd := List.map_inj_left.mp h
  apply leNat_inj a b (ha.trans hb.symm)
  apply eq_of_digits p.w p.w_pos p.chains
  · rw [p.w_pow_chains, ← ha]
    exact leNat_lt a
  · rw [p.w_pow_chains, ← hb]
    exact leNat_lt b
  · exact fun c hc => hd c (List.mem_range.mpr hc)

theorem chainStep_length (p : Profile) (H : Bytes → Bytes) (hH : ∀ x, (H x).length = 32)
    (seed : Bytes) (leaf c i : Nat) (x : Bytes) : (chainStep p H seed leaf c i x).length = p.nBytes := by
  simp only [chainStep, List.length_take, hH]
  exact Nat.min_eq_left p.nBytes_le

/-- Two signed strings with different digits of one sum, under one leaf index and one root: two
different strings, one hashed on each way up, have one hash; or on some chain the second string's
digit is lower and the second node walks forward to the first. -/
theorem different_codewords (p : Profile) (H : Bytes → Bytes) (hH : ∀ x, (H x).length = 32)
    (seed s₁ s₂ : Bytes) (leaf : Nat) (w₁ w₂ : Bytes) (len₁ : s₁.length = p.wireBytes)
    (len₂ : s₂.length = p.wireBytes) (sum : (digits p w₁).sum = (digits p w₂).sum)
    (hd : digits p w₁ ≠ digits p w₂)
    (roots : rootOf p H seed s₁ leaf w₁ = rootOf p H seed s₂ leaf w₂) :
    (∃ x ∈ treeQueries p H seed s₁ leaf w₁, ∃ y ∈ treeQueries p H seed s₂ leaf w₂,
        Collide (fun m => (H m).take p.nBytes) x y) ∨
      ∃ c, c < p.chains ∧ digit p w₂ c < digit p w₁ c ∧
        advance (chainStep p H seed leaf c) (digit p w₂ c) (digit p w₁ c - digit p w₂ c)
          (wireNode p s₂ c) = wireNode p s₁ c := by
  obtain ⟨c, hc₂, hc₁, lt⟩ :=
    fixed_sum_incomparable (xs := digits p w₂) (ys := digits p w₁) (by simp) (Ne.symm hd) sum.symm
  simp only [digits, List.getElem_map, List.getElem_range] at lt
  have hc : c < p.chains := by simpa using hc₁
  have sibs : ∀ l, 0 ≤ l → l < 0 + p.height →
      (wireSibling p s₁ l).length = (wireSibling p s₂ l).length := fun l _ hl =>
    (wireSibling_length len₁ (by omega)).trans (wireSibling_length len₂ (by omega)).symm
  have hleafLen : (leafNode p H seed s₁ leaf w₁).length = (leafNode p H seed s₂ leaf w₂).length := by
    simp only [leafNode, List.length_take, hH]
  rcases climb_split p H hH seed s₁ s₂ leaf p.height 0 _ _ hleafLen sibs roots with
    e | ⟨x, hx, y, hy, hxy⟩
  · by_cases hf : foldInput p H seed s₁ leaf w₁ = foldInput p H seed s₂ leaf w₂
    · -- The chain ends agree.
      have tipLen : ∀ (s w' : Bytes), s.length = p.wireBytes →
          ∀ t ∈ (List.range p.chains).map (tip p H seed s leaf w'), t.length = p.nBytes := by
        intro s w' hs t ht
        obtain ⟨c', hc', rfl⟩ := List.mem_map.mp ht
        exact advance_length _ p.nBytes (chainStep_length p H hH seed leaf c') _ _ _
          (wireNode_length hs (List.mem_range.mp hc'))
      have tips := flatten_inj_of_length _ _ (by simp) (tipLen s₁ w₁ len₁) (tipLen s₂ w₂ len₂)
        (List.append_cancel_left hf)
      have tc := List.map_inj_left.mp tips c (List.mem_range.mpr hc)
      simp only [tip] at tc
      have d₁lt := digit_lt p w₁ c
      rw [show p.w - 1 - digit p w₂ c =
          (digit p w₁ c - digit p w₂ c) + (p.w - 1 - digit p w₁ c) by omega,
        advance_add, show digit p w₂ c + (digit p w₁ c - digit p w₂ c) = digit p w₁ c by omega] at tc
      rcases advance_split (fun m => (H m).take p.nBytes)
          (fun i => (Adrs.chainStep p leaf c i).encode ++ seed) (chainStep p H seed leaf c)
          (fun _ _ => rfl) _ _ _ _ tc with e' | ⟨j, hj, hcol⟩
      · exact .inr ⟨c, hc, lt, e'.symm⟩
      · left
        refine ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr
            ⟨c, List.mem_range.mpr hc, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩),
          _, List.mem_append_left _ (List.mem_flatMap.mpr
            ⟨c, List.mem_range.mpr hc, List.mem_map.mpr
              ⟨(digit p w₁ c - digit p w₂ c) + j, List.mem_range.mpr (by omega), ?_⟩⟩), hcol⟩
        rw [advance_add, show digit p w₂ c + (digit p w₁ c - digit p w₂ c) = digit p w₁ c by omega,
          show digit p w₂ c + (digit p w₁ c - digit p w₂ c + j) = digit p w₁ c + j by omega]
    · left
      exact ⟨_, List.mem_append_right _ List.mem_cons_self,
        _, List.mem_append_right _ List.mem_cons_self, hf, e⟩
  · left
    exact ⟨x, List.mem_append_right _ (List.mem_cons_of_mem _ hx),
      y, List.mem_append_right _ (List.mem_cons_of_mem _ hy), hxy⟩

/-- One signed string for two messages: the message bindings have one 32-byte hash, or the two
grinding calls have one `nBytes` hash. -/
theorem same_codeword (p : Profile) (H : Bytes → Bytes) (seed root m₁ m₂ : Bytes)
    (salt₁ salt₂ : Bytes) (leaf ctr₁ ctr₂ : Nat) (hs : salt₁.length = salt₂.length) (ne : m₁ ≠ m₂)
    (hw : (H (grindInput p seed leaf ctr₁ (H (bindInput p seed root salt₁ m₁ leaf)))).take p.nBytes =
      (H (grindInput p seed leaf ctr₂ (H (bindInput p seed root salt₂ m₂ leaf)))).take p.nBytes) :
    Collide H (bindInput p seed root salt₁ m₁ leaf) (bindInput p seed root salt₂ m₂ leaf) ∨
      Collide (fun m => (H m).take p.nBytes)
        (grindInput p seed leaf ctr₁ (H (bindInput p seed root salt₁ m₁ leaf)))
        (grindInput p seed leaf ctr₂ (H (bindInput p seed root salt₂ m₂ leaf))) := by
  by_cases hg : grindInput p seed leaf ctr₁ (H (bindInput p seed root salt₁ m₁ leaf)) =
      grindInput p seed leaf ctr₂ (H (bindInput p seed root salt₂ m₂ leaf))
  · left
    refine ⟨fun e => ne ?_, (List.append_inj hg (by simp)).2⟩
    exact (List.append_inj (List.append_cancel_left (List.append_cancel_left e)) hs).2
  · exact .inr ⟨hg, hw⟩

/-- **Two accepted signatures of different messages on one leaf.** One of three things is in
hand: two different message bindings with one 32-byte hash; two different strings, one hashed by
each verification, with one `nBytes` hash; or a chain `c` on which the second signature's digit is
lower and its node, walked forward by the difference, is the node the first signature shows. -/
theorem two_signatures_one_leaf (p : Profile) (H : Bytes → Bytes) (hH : ∀ x, (H x).length = 32)
    (seed root m₁ m₂ s₁ s₂ : Bytes) (ok₁ : verify p H seed root m₁ s₁ = true)
    (ok₂ : verify p H seed root m₂ s₂ = true) (same : wireLeaf p s₂ = wireLeaf p s₁)
    (ne : m₁ ≠ m₂) :
    Collide H (bindInput p seed root (wireSalt p s₁) m₁ (wireLeaf p s₁))
        (bindInput p seed root (wireSalt p s₂) m₂ (wireLeaf p s₁)) ∨
      (∃ x ∈ queries p H seed root m₁ s₁ (wireLeaf p s₁),
        ∃ y ∈ queries p H seed root m₂ s₂ (wireLeaf p s₁),
          Collide (fun m => (H m).take p.nBytes) x y) ∨
      ∃ c, c < p.chains ∧
        digit p (codeBytes p H seed root m₂ s₂ (wireLeaf p s₁)) c <
          digit p (codeBytes p H seed root m₁ s₁ (wireLeaf p s₁)) c ∧
        advance (chainStep p H seed (wireLeaf p s₁) c)
            (digit p (codeBytes p H seed root m₂ s₂ (wireLeaf p s₁)) c)
            (digit p (codeBytes p H seed root m₁ s₁ (wireLeaf p s₁)) c -
              digit p (codeBytes p H seed root m₂ s₂ (wireLeaf p s₁)) c)
            (wireNode p s₂ c) = wireNode p s₁ c := by
  have a₁ := (verify_iff p H seed root m₁ s₁).mp ok₁
  have a₂ := (verify_iff p H seed root m₂ s₂).mp ok₂
  have sum₁ := a₁.sum
  have sum₂ := a₂.sum
  have root₂ := a₂.root
  rw [codeword] at sum₁
  rw [codeword, same] at sum₂
  rw [same] at root₂
  have lw : ∀ m s, (codeBytes p H seed root m s (wireLeaf p s₁)).length = p.nBytes := by
    intro m s
    simp only [codeBytes, List.length_take, hH]
    exact Nat.min_eq_left p.nBytes_le
  by_cases hd : digits p (codeBytes p H seed root m₁ s₁ (wireLeaf p s₁)) =
      digits p (codeBytes p H seed root m₂ s₂ (wireLeaf p s₁))
  · rcases same_codeword p H seed root m₁ m₂ (wireSalt p s₁) (wireSalt p s₂) (wireLeaf p s₁)
        (wireCtr p s₁) (wireCtr p s₂)
        ((wireSalt_length a₁.sigLen).trans (wireSalt_length a₂.sigLen).symm) ne
        (digits_inj p _ _ (lw m₁ s₁) (lw m₂ s₂) hd) with h | h
    · exact .inl h
    · exact .inr (.inl ⟨_, List.mem_cons_self, _, List.mem_cons_self, h⟩)
  · rcases different_codewords p H hH seed s₁ s₂ (wireLeaf p s₁) _ _ a₁.sigLen a₂.sigLen
        (sum₁.trans sum₂.symm) hd (a₁.root.trans root₂.symm) with ⟨x, hx, y, hy, h⟩ | h
    · exact .inr (.inl ⟨x, List.mem_cons_of_mem _ hx, y, List.mem_cons_of_mem _ hy, h⟩)
    · exact .inr (.inr h)

/-! ## Keccak-256 -/

open Dsig.Emit.MlDsa (keccakF xorBytes stateByte zeroState chunks hexBytes)

/-- `msg ‖ 0x01 ‖ 0* ‖ 0x80`, a multiple of 136 bytes. -/
def keccakPad (msg : Bytes) : Bytes :=
  let fill := 136 - 1 - msg.length % 136
  if fill = 0 then msg ++ [0x81] else msg ++ [0x01] ++ List.replicate (fill - 1) 0 ++ [0x80]

/-- Keccak-256 with the original padding, as `sol_keccak256` and the EVM compute it. -/
def keccak256 (msg : Bytes) : Bytes :=
  (List.range 32).map
    (stateByte ((chunks 136 (keccakPad msg)).foldl (fun st b => keccakF (xorBytes st b)) zeroState))

@[simp] theorem keccak256_length (msg : Bytes) : (keccak256 msg).length = 32 := by
  simp [keccak256]

#guard keccak256 [] == hexBytes "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"
#guard keccak256 "abc".toUTF8.toList ==
  hexBytes "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"
-- Two blocks: 136 bytes take a whole block of padding.
#guard (keccakPad (List.replicate 136 0)).length == 272 && (keccakPad (List.replicate 135 0)).length == 136

#guard (Adrs.chainStep .ev80 5 7 258).encode == hexBytes "01010000050000000700000002010000"

/-! ## A signature made by the signer

`identity/crates/dregg-belt/tests/vectors/jorts_keccak_ev80.txt`: an `ev80` signature of leaf 5
with counter 3542, which that crate's test `the_ev80_vector_file_is_what_the_signer_makes` pins. -/

def vectorSeed : Bytes := hexBytes "10267dbfc1c7416a321853e903e4e9286c43e3dc"
def vectorRoot : Bytes := hexBytes "3bdfd06d863ac2643678856b11f3e53d208e73f1"
def vectorMessage : Bytes := hexBytes "202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f"
def vectorWire : Bytes := hexBytes (
    "05000000d60d0000260caf0bc28d0d18688e46c67635b935c231df06da01b70ee6a3effb66105a1d207215ab2358e5e7" ++
    "da823d1511cc0dd1fbedde53cd401acc87b56b579e1b4031c9629d70fd9aa7d6ef6f42d37bdc7f494504806d41fd572d" ++
    "9c5db560b825d5faa669e2df8d657131e1ff479b4b75a19957c6666e47ff0bb2b128b9693a1b53e5ee975f4891229295" ++
    "50a33f106bc4d8d1bd85f47dee0d4c69a443cfaff57abb559755d6b8d3501402a397d5dad9a6e1cc461976fb8cc7567d" ++
    "cf85b3298ab4dd6747f9de045559d1097d66e7e223d15b66ea995d693027d3be780f78202f0abd2e3642baae321fccf0" ++
    "fe48607fe3042b26facc654d130cc46924d856e2c19c92b141f1d9f17f85e2fdae92e22b8e6db1c8f360e9c63b86f3e8" ++
    "0b2e16d7804b3849f25f8b196f1cb477a360b44ef229a91119e3232158eb6dfcf1247772b1e4a1c0aae7e157eee529b2" ++
    "5abc9f81423b4eb7d34e302720dee6ddea72292eed74bb3eea6b93adf87027b61ba15baeda5ac49bde54b29803bccccb" ++
    "e8d172d3ae97f4af23aecb6eda8da60fc263e169ede657fb3196e2f7cab20391704b1309679ce6a94ebce8fec0a135fa" ++
    "9e1cb4f8d4c32c12ff895323aac680bc2cccd20db57d00c3cad5838c83ed2ad667bad8c9649bbd15d64b0d753b880bc0" ++
    "c009ffc495e221118aca2e1a7a16ba000d86ae97efbf4339a2ab7527fb1266f8eacd0672beee94c3c13cbdaa63e1175c" ++
    "8198494b5422abcfc05ab46e7cc7857ebf5da0eaccf8be397737716859f448eeb5684f9533a3536e841d39d9a1739e38" ++
    "5b364ac47c05d32c121241c17e5b475aa14d687daf87abe7b4318dd14c038c81991cde621be931bc1df108c671d241ac" ++
    "6bde8fe26ba43e6d67ff4e8f5dcedf5a3d90d9e7a11331de0c6e6dde81c0459227d33f5c07ae45057e5f6743a713108c" ++
    "b39d0547b459c5c73f3616abd1412bc17d35f6e4171ccb5e43b9130d488a0b1100cc18c61e29ad10c1c7bc5b6ee05652" ++
    "1ae773d9028fff4e77edf9477603566d809a2de181216522f7d4063935e985aeaf4656a5d2c6d3d4464eb7a20b7cb5bd" ++
    "efea2dc7a7c9bf733618b619b8e64b1c9c7cfb2da2c3df686036543b6105a14f6e09c62060adc26852032da24baece1a" ++
    "1bd5b54981483ebb66faf52a22b1bac810b95f234856ff10714bc4309fce9b8b6f33fbf95d9a8c94d96cd52310522833" ++
    "0f1f4a69")

#guard vectorWire.length == 868 && wireLeaf .ev80 vectorWire == 5 && wireCtr .ev80 vectorWire == 3542
#guard (Adrs.chainStep .ev80 5 7 9).encode == hexBytes "01010000050000000700000009000000"
-- One chain step of the signature's first node.
#guard chainStep .ev80 keccak256 vectorSeed 5 7 9 (wireNode .ev80 vectorWire 0) ==
  hexBytes "e7462f560b8365149ce1e06188acf9ee0c4f9e51"
-- The receiver accepts it, with the calls the meter counts; another message, a changed chain
-- node and a changed path node are refused.
#guard verify .ev80 keccak256 vectorSeed vectorRoot vectorMessage vectorWire
#guard (queries .ev80 keccak256 vectorSeed vectorRoot vectorMessage vectorWire 5).length + 1 == 365
#guard !verify .ev80 keccak256 vectorSeed vectorRoot (vectorMessage.set 0 0) vectorWire
#guard !verify .ev80 keccak256 vectorSeed vectorRoot vectorMessage (vectorWire.set 40 (vectorWire[40]! ^^^ 1))
#guard !verify .ev80 keccak256 vectorSeed vectorRoot vectorMessage (vectorWire.set 860 (vectorWire[860]! ^^^ 1))

/-- The reduction with Keccak-256 for `H`. -/
theorem keccak_two_signatures_one_leaf (p : Profile) (seed root m₁ m₂ s₁ s₂ : Bytes)
    (ok₁ : verify p keccak256 seed root m₁ s₁ = true) (ok₂ : verify p keccak256 seed root m₂ s₂ = true)
    (same : wireLeaf p s₂ = wireLeaf p s₁) (ne : m₁ ≠ m₂) :
    Collide keccak256 (bindInput p seed root (wireSalt p s₁) m₁ (wireLeaf p s₁))
        (bindInput p seed root (wireSalt p s₂) m₂ (wireLeaf p s₁)) ∨
      (∃ x ∈ queries p keccak256 seed root m₁ s₁ (wireLeaf p s₁),
        ∃ y ∈ queries p keccak256 seed root m₂ s₂ (wireLeaf p s₁),
          Collide (fun m => (keccak256 m).take p.nBytes) x y) ∨
      ∃ c, c < p.chains ∧
        digit p (codeBytes p keccak256 seed root m₂ s₂ (wireLeaf p s₁)) c <
          digit p (codeBytes p keccak256 seed root m₁ s₁ (wireLeaf p s₁)) c ∧
        advance (chainStep p keccak256 seed (wireLeaf p s₁) c)
            (digit p (codeBytes p keccak256 seed root m₂ s₂ (wireLeaf p s₁)) c)
            (digit p (codeBytes p keccak256 seed root m₁ s₁ (wireLeaf p s₁)) c -
              digit p (codeBytes p keccak256 seed root m₂ s₂ (wireLeaf p s₁)) c)
            (wireNode p s₂ c) = wireNode p s₁ c :=
  two_signatures_one_leaf p keccak256 keccak256_length seed root m₁ m₂ s₁ s₂ ok₁ ok₂ same ne

#assert_std_axioms
  Profile.geometry
  Profile.one_transaction_costs
  Profile.chain_step_one_block
  wire_geometry
  one_transaction_fits
  Adrs.encode_injective
  roles_disjoint
  verify_iff
  exact_chain_steps
  accepted_codewords_incomparable
  queries_length
  different_codewords
  same_codeword
  two_signatures_one_leaf
  keccak_two_signatures_one_leaf

end Dsig.Crypto.JortsKeccak
