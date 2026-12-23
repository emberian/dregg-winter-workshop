import Dsig.Compiler.SlabKeccak
import Dsig.Tactics.StdAxioms

/-!
# Folded capability attenuation as one `SlabCircuit`

One proof that a chain of delegations leads from a root capability to the one presented, each
narrower than the one before and none revoked, without showing the chain.

## Capabilities

A capability is a record of 14 words:

| words    | field                                                        |
|----------|--------------------------------------------------------------|
| `0..4`   | parent link: the first 4 words of the parent's digest        |
| `4..8`   | holder: the 256-bit party id of the holder's PQ key          |
| `8`      | budget offset                                                |
| `9`      | budget                                                       |
| `10`     | expiry era                                                   |
| `11`     | allowed-operations mask                                      |
| `12..14` | salt                                                         |

Its digest `capDigest` is the 50-byte one-block `TurboSHAKE256` (12 rounds, domain byte `0x1F`)
of `"QSAG.CAPFOLD/v1" ++ LE bytes of the 14 words`; `capId` is the first 4 words of it.

## The grant registry

Authority comes from a **grant registry**: a binary Merkle tree of depth `regDepth = 16`
(`65536` slots) whose 7-word root is the only public word of it. Leaf `s` of an admitted grant is
`leafHash s id flag`, the 50-byte digest of `"QSAG.CAPREG.LEAF/v1" ++ LE bytes of [s, id, flag]`,
with `flag = 0` while the grant stands and `1` once it is revoked; an empty slot holds 7 zero
words. An inner node is `nodeHash l r`, the digest of `"QSAG.CAPREG.NODE/v1" ++ l ++ r`. Both
messages fit one `TurboSHAKE256` block (67 and 131 bytes). A child capability enters the registry
only when its parent's holder signs it (outside this circuit, by the registrar). A hash chain
alone carries no authority (anyone can name a public digest as a parent), so the circuit binds
each hop to a registered grant instead of to a signature it could not afford to check.

## The circuit

`capFoldSlabCircuit D` folds a root capability and `D` hops. Hop `i` carries a mask word `m`
(`0` or all ones; `boolRow`). Every hop takes a grant record `g` with

1. `g`'s parent link equal to the current capability's id (`linkRow`);
2. `g`'s digest computed in-circuit (`emitTurboShake12Commit`);
3. caveat monotonicity against the current capability (`attRows`): budget, offset, end of the
   budget interval and expiry by 64-bit additions without wraparound, and the operations mask by
   `g.ops &&& ~~~cur.ops = 0`;
4. the leaf `leafHash s (capId g) 0` for a hidden slot word `s` (`zeroRow`, the leaf commitment)
   and a hidden authentication path of `regDepth` levels, each a direction mask and a 7-word
   sibling ordered by two mux rows and hashed (`lvlRows`);
5. the path's top equal to the public registry root, gated by `m` (`rootRow`);

and, when `m` is all ones, makes `g` the current capability (`muxRecRow`, `muxDgRow`). A
passthrough hop (`m = 0`) keeps the current capability and its path is checked against nothing,
so the number of active hops `k ≤ D` is hidden.

Public words, in order: the root's 50-byte digest (7 words), the leaf holder (4), the effective
offset, budget, expiry and operations mask (4), the registry root (7). No intermediate holder,
budget, digest, slot, path or hop count is public, and no grant id is.

## Soundness

* `capFoldSlabCircuit_sat_implies_validUnrevokedAttenuation`: every satisfying trace yields root
  and leaf records and `n ≤ D` with the root's digest the public root digest, a chain of `n`
  grants (`Reaches`) each linked to its parent's id, monotone in every caveat and with a
  `regDepth`-level path from its unrevoked leaf to the public registry root (`RegMember`), and the
  leaf's holder and caveats the public ones. No hash assumption.
* `capFoldSlabCircuit_sat_implies_hopAttenuation` states the same chain on the trace's own words
  (`ChainAt`): the root record is `recOf w 0`, the leaf record `recOf w D`, and every hop
  `i < D` is `HopStepAt`: with its mask word all ones, its grant record `grantOf w i` attenuates
  `recOf w i`, names its id, is admitted through hop `i`'s own slot word and path
  (`HopAdmits`), and is `recOf w (i + 1)`; with its mask word zero, `recOf w (i + 1)` is
  `recOf w i`. `ChainAt.valid` turns it into `ValidUnrevokedAttenuation`.
* `capFold_registry_sound`: if the public registry root is the root `regRootOf reg` of a registry
  `reg`, then either some hop `i < D` of the trace exhibits, in its own membership check, a
  collision between two of the hash calls of that check (`QueryCollision (regPathQueries ...)`:
  the path's node messages, the tree's node messages beside them, the hop's leaf message and the
  registry's leaf message at the slot reached) or its leaf message hashing to the empty leaf, or
  the trace's chain (`ChainAt`) has every active hop's grant record in `reg` at a slot `< 2^16`
  with flag `0`. The calls are a finite list fixed by the trace and the registry.
-/

namespace PanZk.Authmesh.CapFold

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabKeccak

set_option autoImplicit false

/-! ## Constants and word layout -/

/-- `"QSAG.CAPFOLD/v1"`. -/
def capTag : List UInt8 :=
  [0x51, 0x53, 0x41, 0x47, 0x2E, 0x43, 0x41, 0x50, 0x46, 0x4F, 0x4C, 0x44, 0x2F, 0x76, 0x31]

/-- `"QSAG.CAPREG.LEAF/v1"`. -/
def leafTag : List UInt8 :=
  [0x51, 0x53, 0x41, 0x47, 0x2E, 0x43, 0x41, 0x50, 0x52, 0x45, 0x47, 0x2E, 0x4C, 0x45, 0x41, 0x46,
    0x2F, 0x76, 0x31]

/-- `"QSAG.CAPREG.NODE/v1"`. -/
def nodeTag : List UInt8 :=
  [0x51, 0x53, 0x41, 0x47, 0x2E, 0x43, 0x41, 0x50, 0x52, 0x45, 0x47, 0x2E, 0x4E, 0x4F, 0x44, 0x45,
    0x2F, 0x76, 0x31]

/-- `TurboSHAKE256` domain byte of every digest here. -/
def capDomain : UInt8 := 0x1F

/-- Words of a capability record. -/
def recLen : Nat := 14

/-- Levels of the registry tree (`2^16` slots). -/
def regDepth : Nat := 16

/-- The registry root occupies words `0 ..< 7`, the root record `7 ..< 21`, its commitment gadget
`rootC ..< rootC + 326`. -/
def rootC : Nat := 21

/-- Width of one tree level inside a hop: mask, sibling (7), left (7), right (7), node gadget. -/
def lvlW : Nat := 348

/-- Width of one hop block. -/
def hopW : Nat := 693 + lvlW * regDepth

/-- Base word of hop `i` (0-based). -/
def hb (i : Nat) : Nat := 347 + hopW * i

def mW (i : Nat) : Nat := hb i
def gW (i j : Nat) : Nat := hb i + 1 + j
def cW (i : Nat) : Nat := hb i + 15
def sW (i : Nat) : Nat := hb i + 341
def zW (i : Nat) : Nat := hb i + 342
def lfC (i : Nat) : Nat := hb i + 343
def sbW (i : Nat) : Nat := hb i + 669
def soW (i : Nat) : Nat := hb i + 670
def geW (i : Nat) : Nat := hb i + 671
def peW (i : Nat) : Nat := hb i + 672
def slW (i : Nat) : Nat := hb i + 673
def sxW (i : Nat) : Nat := hb i + 674

/-- Base word of level `t` of hop `i`'s authentication path. -/
def lvB (i t : Nat) : Nat := hb i + 693 + lvlW * t
def bW (i t : Nat) : Nat := lvB i t
def sibW (i t k : Nat) : Nat := lvB i t + 1 + k
def lW (i t k : Nat) : Nat := lvB i t + 8 + k
def rW (i t k : Nat) : Nat := lvB i t + 15 + k
def ndC (i t : Nat) : Nat := lvB i t + 22

/-- Word `k` of the digest of the commitment gadget at `c` (`commitPubWords c`). -/
def pw (c k : Nat) : Nat := if k < 6 then c + 300 + k else c + 325

/-- Word `k` of the path digest at level `t` of hop `i`: the leaf, then each node. -/
def curW (i : Nat) : Nat → Nat → Nat
  | 0, k => pw (lfC i) k
  | t + 1, k => pw (ndC i t) k

/-- Word `j` of the current capability after `i` hops. -/
def stRec : Nat → Nat → Nat
  | 0, j => 7 + j
  | i + 1, j => hb i + 675 + j

/-- Word `j` of the current capability's id after `i` hops. -/
def stDg : Nat → Nat → Nat
  | 0, j => rootC + 300 + j
  | i + 1, j => hb i + 689 + j

/-! ## Rows -/

/-- `w x = w x >>>ₛ 63`: every bit of `x` equals its top bit. -/
def boolRow (x : Nat) : SlabAndRow :=
  SlabAndRow.eqLin (SlabLin.word x) (SlabLin.shift x (.sar 63))

def linkRow (i j : Nat) : SlabAndRow :=
  SlabAndRow.eqLin (SlabLin.word (gW i j)) (SlabLin.word (stDg i j))

def gWords (i : Nat) : List Nat := (List.range recLen).map (gW i)

/-- The revocation flag of the leaf is `0`. -/
def zeroRow (i : Nat) : SlabAndRow := SlabAndRow.eqLin (SlabLin.word (zW i)) SlabLin.zero

/-- The leaf message: slot, the grant's id, the zero flag. -/
def leafWords (i : Nat) : List Nat :=
  [sW i, cW i + 300, cW i + 301, cW i + 302, cW i + 303, zW i]

/-- `out = old ^^^ (m &&& (new ^^^ old))`. -/
def muxRow (m new old out : Nat) : SlabAndRow :=
  ⟨SlabLin.word m, (SlabLin.word new).xor (SlabLin.word old),
    (SlabLin.word out).xor (SlabLin.word old)⟩

/-- The node message: left then right child. -/
def nodeWords (i t : Nat) : List Nat :=
  (List.range 7).map (lW i t) ++ (List.range 7).map (rW i t)

/-- Level `t`: a direction mask `b`; `left = b ? sibling : cur`, `right = b ? cur : sibling`; the
next path digest is the node digest of `left ++ right`. -/
def lvlRows (i t : Nat) : List SlabAndRow :=
  [boolRow (bW i t)] ++
  ((List.range 7).map (fun k => muxRow (bW i t) (sibW i t k) (curW i t k) (lW i t k)) ++
  ((List.range 7).map (fun k => muxRow (bW i t) (curW i t k) (sibW i t k) (rW i t k)) ++
  emitTurboShake12Commit (ndC i t) nodeTag (nodeWords i t) capDomain))

/-- `m &&& (top ^^^ registryRoot) = 0`. -/
def rootRow (i k : Nat) : SlabAndRow :=
  ⟨SlabLin.word (mW i), (SlabLin.word (curW i regDepth k)).xor (SlabLin.word k), SlabLin.zero⟩

/-- `g.ops &&& ~~~cur.ops = 0`. -/
def opsRow (i : Nat) : SlabAndRow :=
  ⟨SlabLin.word (gW i 11), (SlabLin.word (stRec i 11)).not, SlabLin.zero⟩

/-- Caveat monotonicity of `g` against the current capability. -/
def attRows (i : Nat) : List SlabAndRow :=
  addNoOverflowRows (gW i 9) (sbW i) (stRec i 9) ++
  (addNoOverflowRows (stRec i 8) (soW i) (gW i 8) ++
  (addNoOverflowRows (gW i 8) (gW i 9) (geW i) ++
  (addNoOverflowRows (stRec i 8) (stRec i 9) (peW i) ++
  (addNoOverflowRows (geW i) (slW i) (peW i) ++
  (addNoOverflowRows (gW i 10) (sxW i) (stRec i 10) ++ [opsRow i])))))

def muxRecRow (i j : Nat) : SlabAndRow := muxRow (mW i) (gW i j) (stRec i j) (stRec (i + 1) j)

def muxDgRow (i j : Nat) : SlabAndRow :=
  muxRow (mW i) (cW i + 300 + j) (stDg i j) (stDg (i + 1) j)

def hopRows (i : Nat) : List SlabAndRow :=
  [boolRow (mW i)] ++
  ((List.range 4).map (linkRow i) ++
  (emitTurboShake12Commit (cW i) capTag (gWords i) capDomain ++
  ([zeroRow i] ++
  (emitTurboShake12Commit (lfC i) leafTag (leafWords i) capDomain ++
  ((List.range regDepth).flatMap (lvlRows i) ++
  ((List.range 7).map (rootRow i) ++
  (attRows i ++
  ((List.range recLen).map (muxRecRow i) ++
  (List.range 4).map (muxDgRow i)))))))))

/-! ## The circuit -/

def rootWords : List Nat := (List.range recLen).map (stRec 0)
def leafW (D : Nat) : List Nat := (List.range 4).map fun j => stRec D (4 + j)
def effW (D : Nat) : List Nat := (List.range 4).map fun j => stRec D (8 + j)
def regRootW : List Nat := List.range 7

/-- The folded attenuation circuit over a root and `D` hops. -/
def capFoldSlabCircuit (D : Nat) : SlabCircuit where
  numWords := 347 + hopW * D
  pubIoWords := commitPubWords rootC ++ leafW D ++ effW D ++ regRootW
  andRows := emitTurboShake12Commit rootC capTag rootWords capDomain ++
    (List.range D).flatMap hopRows

/-! ## Specification -/

/-- Word `k` of a record (`0` beyond its end). -/
def fld (r : List (BitVec 64)) (k : Nat) : BitVec 64 := r.getD k 0#64

def capDigest (r : List (BitVec 64)) : List (BitVec 64) :=
  turboShake256Block50 (capTag ++ r.flatMap le8) capDomain

def capId (r : List (BitVec 64)) : List (BitVec 64) := (capDigest r).take 4

def parentOf (r : List (BitVec 64)) : List (BitVec 64) := (List.range 4).map (fld r)
def holderOf (r : List (BitVec 64)) : List (BitVec 64) := (List.range 4).map fun j => fld r (4 + j)
/-- `[offset, budget, expiry, ops]`. -/
def effOf (r : List (BitVec 64)) : List (BitVec 64) := (List.range 4).map fun j => fld r (8 + j)

/-- `c` attenuates `p`: a sub-interval of `p`'s budget interval, an earlier or equal expiry and a
subset of `p`'s operations. -/
def Attenuates (p c : List (BitVec 64)) : Prop :=
  (fld c 9).toNat ≤ (fld p 9).toNat ∧
  (fld p 8).toNat ≤ (fld c 8).toNat ∧
  (fld c 8).toNat + (fld c 9).toNat ≤ (fld p 8).toNat + (fld p 9).toNat ∧
  (fld c 10).toNat ≤ (fld p 10).toNat ∧
  fld c 11 &&& ~~~ fld p 11 = 0#64

/-- The 50-byte digest of `tag ++ LE bytes of ws`. -/
def wordHash (tag : List UInt8) (ws : List (BitVec 64)) : List (BitVec 64) :=
  turboShake256Block50 (tag ++ ws.flatMap le8) capDomain

def leafHash (slot : BitVec 64) (id : List (BitVec 64)) (flag : BitVec 64) : List (BitVec 64) :=
  wordHash leafTag ([slot] ++ id ++ [flag])

def nodeHash (l r : List (BitVec 64)) : List (BitVec 64) := wordHash nodeTag (l ++ r)

/-- One level up: `b` says the current digest is the right child. -/
def climbStep (b : Bool) (sib cur : List (BitVec 64)) : List (BitVec 64) :=
  if b then nodeHash sib cur else nodeHash cur sib

/-- The root reached from `leaf` by a path listed top level first. -/
def pathRoot : List (Bool × List (BitVec 64)) → List (BitVec 64) → List (BitVec 64)
  | [], leaf => leaf
  | (b, s) :: ps, leaf => climbStep b s (pathRoot ps leaf)

/-- `id` has an unrevoked leaf under the registry root `R`. -/
def RegMember (R id : List (BitVec 64)) : Prop :=
  ∃ (slot : BitVec 64) (ps : List (Bool × List (BitVec 64))),
    ps.length = regDepth ∧ (∀ p ∈ ps, p.2.length = 7) ∧ pathRoot ps (leafHash slot id 0#64) = R

/-- `c` is a grant admitted by `Mem`, naming `p` as parent and attenuating it. -/
def GrantOk (Mem : List (BitVec 64) → Prop) (p c : List (BitVec 64)) : Prop :=
  c.length = recLen ∧ parentOf c = capId p ∧ Attenuates p c ∧ Mem (capId c)

/-- `Reaches Mem n a b`: a chain of `n` grants leads from `a` to `b`. -/
inductive Reaches (Mem : List (BitVec 64) → Prop) :
    Nat → List (BitVec 64) → List (BitVec 64) → Prop
  | refl (r : List (BitVec 64)) : Reaches Mem 0 r r
  | step {n : Nat} {a b c : List (BitVec 64)} :
      Reaches Mem n a b → GrantOk Mem b c → Reaches Mem (n + 1) a c

/-- A root with public digest `root` reaches, in at most `D` admitted attenuating grants, a leaf
held by `leaf` with caveats `eff`. -/
def ValidUnrevokedAttenuation (D : Nat) (root leaf eff : List (BitVec 64))
    (Mem : List (BitVec 64) → Prop) : Prop :=
  ∃ (r0 rk : List (BitVec 64)) (n : Nat), n ≤ D ∧ r0.length = recLen ∧ capDigest r0 = root ∧
    Reaches Mem n r0 rk ∧ holderOf rk = leaf ∧ effOf rk = eff

theorem GrantOk.mono {M M' : List (BitVec 64) → Prop} (hM : ∀ id, M id → M' id)
    {p c : List (BitVec 64)} (h : GrantOk M p c) : GrantOk M' p c :=
  ⟨h.1, h.2.1, h.2.2.1, hM _ h.2.2.2⟩

theorem Reaches.mono {M M' : List (BitVec 64) → Prop} (hM : ∀ id, M id → M' id) :
    ∀ {n a b}, Reaches M n a b → Reaches M' n a b
  | _, _, _, .refl r => .refl r
  | _, _, _, .step h ⟨h1, h2, h3, h4⟩ => .step (Reaches.mono hM h) ⟨h1, h2, h3, hM _ h4⟩

theorem ValidUnrevokedAttenuation.mono {D : Nat} {root leaf eff : List (BitVec 64)}
    {M M' : List (BitVec 64) → Prop} (hM : ∀ id, M id → M' id)
    (h : ValidUnrevokedAttenuation D root leaf eff M) :
    ValidUnrevokedAttenuation D root leaf eff M' := by
  obtain ⟨r0, rk, n, hn, hl, hd, hr, hh, he⟩ := h
  exact ⟨r0, rk, n, hn, hl, hd, hr.mono hM, hh, he⟩

/-! ## Word lemmas -/

theorem getD_map_range (f : Nat → BitVec 64) {n k : Nat} (hk : k < n) :
    ((List.range n).map f).getD k 0#64 = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem sar63_bit (x : BitVec 64) (i : Nat) (hi : i < 64) :
    ((SlabShiftOp.sar 63).eval x).getLsbD i = x.getLsbD 63 := by
  show (x.sshiftRight (min (63 : UInt8).toNat 63)).getLsbD i = x.getLsbD 63
  have hm : min (63 : UInt8).toNat 63 = 63 := rfl
  rw [hm, BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
  by_cases h0 : i = 0
  · subst h0
    rfl
  · have : ¬ (63 + i < 64) := by omega
    simp [this, hi]

theorem mask_bool {x : BitVec 64} (h : x = (SlabShiftOp.sar 63).eval x) :
    x = 0#64 ∨ x = BitVec.allOnes 64 := by
  have hb : ∀ i, i < 64 → x.getLsbD i = x.getLsbD 63 := by
    intro i hi
    have := congrArg (fun v => v.getLsbD i) h
    rw [this, sar63_bit x i hi]
  cases h63 : x.getLsbD 63
  · left
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [hb i hi, h63]
    simp
  · right
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [hb i hi, h63, BitVec.getLsbD_allOnes]
    simp [hi]

theorem boolRow_sat {w : Nat → BitVec 64} {x : Nat} (h : (boolRow x).Sat w) :
    w x = 0#64 ∨ w x = BitVec.allOnes 64 := by
  unfold boolRow at h
  rw [eqLin_sat_iff, eval_word, eval_shift] at h
  exact mask_bool h

theorem mux_one {g p s : BitVec 64}
    (h : (BitVec.allOnes 64 &&& (g ^^^ p)) ^^^ (s ^^^ p) = 0#64) : s = g := by
  rw [BitVec.allOnes_and, BitVec.xor_eq_zero_iff] at h
  have := congrArg (· ^^^ p) h
  simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using this.symm

theorem mux_zero {g p s : BitVec 64}
    (h : (0#64 &&& (g ^^^ p)) ^^^ (s ^^^ p) = 0#64) : s = p := by
  rw [BitVec.zero_and, BitVec.zero_xor, BitVec.xor_eq_zero_iff] at h
  exact h

theorem muxRow_sat_iff (w : Nat → BitVec 64) (m new old out : Nat) :
    (muxRow m new old out).Sat w ↔
      (w m &&& (w new ^^^ w old)) ^^^ (w out ^^^ w old) = 0#64 := by
  simp only [SlabAndRow.Sat, muxRow, eval_xor, eval_word]

/-- `muxRow` with a boolean mask selects `new` or keeps `old`. -/
theorem muxRow_sel {w : Nat → BitVec 64} {m new old out : Nat} (h : (muxRow m new old out).Sat w) :
    (w m = 0#64 → w out = w old) ∧ (w m = BitVec.allOnes 64 → w out = w new) := by
  rw [muxRow_sat_iff] at h
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · rw [hm] at h
    exact mux_zero h
  · rw [hm] at h
    exact mux_one h

theorem take4_commit (w : Nat → BitVec 64) (c : Nat) :
    ((commitPubWords c).map w).take 4 = (List.range 4).map fun j => w (c + 300 + j) := by
  simp [commitPubWords, List.range_succ]

theorem commitPubWords_eq (c : Nat) : commitPubWords c = (List.range 7).map (pw c) := by
  simp [commitPubWords, pw, List.range_succ]

theorem wordHash_length (tag : List UInt8) (ws : List (BitVec 64)) : (wordHash tag ws).length = 7 :=
  rfl

theorem climbStep_length (b : Bool) (s c : List (BitVec 64)) : (climbStep b s c).length = 7 := by
  cases b <;> rfl

theorem pathRoot_length (ps : List (Bool × List (BitVec 64))) (L : List (BitVec 64))
    (hL : L.length = 7) : (pathRoot ps L).length = 7 := by
  cases ps with
  | nil => exact hL
  | cons p ps => exact climbStep_length _ _ _

/-! ## Decoding a trace -/

/-- The current capability after `i` hops. -/
def recOf (w : Nat → BitVec 64) (i : Nat) : List (BitVec 64) :=
  (List.range recLen).map fun j => w (stRec i j)

/-- Its id words. -/
def dgOf (w : Nat → BitVec 64) (i : Nat) : List (BitVec 64) :=
  (List.range 4).map fun j => w (stDg i j)

/-- Hop `i`'s grant record. -/
def grantOf (w : Nat → BitVec 64) (i : Nat) : List (BitVec 64) :=
  (List.range recLen).map fun j => w (gW i j)

/-- The path digest at level `t` of hop `i`. -/
def curOf (w : Nat → BitVec 64) (i t : Nat) : List (BitVec 64) :=
  (List.range 7).map fun k => w (curW i t k)

def sibOf (w : Nat → BitVec 64) (i t : Nat) : List (BitVec 64) :=
  (List.range 7).map fun k => w (sibW i t k)

/-- The direction of a boolean mask word. -/
def bitOf (x : BitVec 64) : Bool := x.getLsbD 63

/-- Hop `i`'s path below level `t`, top level first. -/
def pathOf (w : Nat → BitVec 64) (i t : Nat) : List (Bool × List (BitVec 64)) :=
  (List.range t).reverse.map fun u => (bitOf (w (bW i u)), sibOf w i u)

theorem fld_recOf (w : Nat → BitVec 64) (i : Nat) {k : Nat} (hk : k < recLen) :
    fld (recOf w i) k = w (stRec i k) :=
  getD_map_range _ hk

theorem gWords_map (w : Nat → BitVec 64) (i : Nat) : (gWords i).map w = grantOf w i := by
  rw [gWords, List.map_map]
  rfl

theorem rootWords_map (w : Nat → BitVec 64) : rootWords.map w = recOf w 0 := by
  rw [rootWords, List.map_map]
  rfl

theorem capId_of_commit (w : Nat → BitVec 64) (c : Nat) (r : List (BitVec 64))
    (h : (commitPubWords c).map w = capDigest r) :
    capId r = (List.range 4).map fun j => w (c + 300 + j) := by
  rw [capId, ← h, take4_commit]

theorem commit_curOf_succ (w : Nat → BitVec 64) (i t : Nat) :
    (commitPubWords (ndC i t)).map w = curOf w i (t + 1) := by
  rw [commitPubWords_eq, List.map_map]
  rfl

theorem commit_curOf_zero (w : Nat → BitVec 64) (i : Nat) :
    (commitPubWords (lfC i)).map w = curOf w i 0 := by
  rw [commitPubWords_eq, List.map_map]
  rfl

/-- **One tree level.** -/
theorem level_step (w : Nat → BitVec 64) (i t : Nat) (h : ∀ r ∈ lvlRows i t, r.Sat w) :
    curOf w i (t + 1) = climbStep (bitOf (w (bW i t))) (sibOf w i t) (curOf w i t) := by
  unfold lvlRows at h
  simp only [forall_mem_append', forall_mem_singleton', forall_mem_map_range] at h
  obtain ⟨hb, hl, hr, hc⟩ := h
  have hn := turboShake12Commit_sound _ _ _ _ w hc
  rw [commit_curOf_succ] at hn
  rw [hn]
  have hnw : (nodeWords i t).map w =
      ((List.range 7).map fun k => w (lW i t k)) ++ (List.range 7).map fun k => w (rW i t k) := by
    simp only [nodeWords, List.map_append, List.map_map]
    rfl
  rw [hnw]
  rcases boolRow_sat hb with hm | hm
  · have hL : ((List.range 7).map fun k => w (lW i t k)) = curOf w i t :=
      List.map_congr_left fun k hk => (muxRow_sel (hl k (List.mem_range.1 hk))).1 hm
    have hR : ((List.range 7).map fun k => w (rW i t k)) = sibOf w i t :=
      List.map_congr_left fun k hk => (muxRow_sel (hr k (List.mem_range.1 hk))).1 hm
    rw [hL, hR, hm]
    rfl
  · have hL : ((List.range 7).map fun k => w (lW i t k)) = sibOf w i t :=
      List.map_congr_left fun k hk => (muxRow_sel (hl k (List.mem_range.1 hk))).2 hm
    have hR : ((List.range 7).map fun k => w (rW i t k)) = curOf w i t :=
      List.map_congr_left fun k hk => (muxRow_sel (hr k (List.mem_range.1 hk))).2 hm
    rw [hL, hR, hm]
    rfl

theorem cur_path (w : Nat → BitVec 64) (i : Nat)
    (h : ∀ t, t < regDepth → ∀ r ∈ lvlRows i t, r.Sat w) :
    ∀ t, t ≤ regDepth → curOf w i t = pathRoot (pathOf w i t) (curOf w i 0)
  | 0, _ => by simp [pathOf, pathRoot]
  | t + 1, ht => by
    rw [level_step w i t (h t (by omega)), cur_path w i h t (by omega)]
    simp [pathOf, List.range_succ, pathRoot]

theorem pathOf_length (w : Nat → BitVec 64) (i t : Nat) : (pathOf w i t).length = t := by
  simp [pathOf]

theorem pathOf_sib (w : Nat → BitVec 64) (i t : Nat) :
    ∀ p ∈ pathOf w i t, p.2.length = 7 := by
  intro p hp
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 hp
  simp [sibOf]

/-- Hop `i`'s grant id: the first 4 words of its commitment gadget. -/
def hopId (w : Nat → BitVec 64) (i : Nat) : List (BitVec 64) :=
  (List.range 4).map fun j => w (cW i + 300 + j)

/-- Hop `i`'s own admission of `id`: `id` is hop `i`'s grant id, and hop `i`'s slot word and
authentication path climb from `id`'s unrevoked leaf to `R`. -/
def HopAdmits (w : Nat → BitVec 64) (i : Nat) (R id : List (BitVec 64)) : Prop :=
  id = hopId w i ∧ pathRoot (pathOf w i regDepth) (leafHash (w (sW i)) id 0#64) = R

/-- `id` is admitted by a hop `i < D` of the trace `w` (`HopAdmits`). This is `RegMember` with the
slot and path named: the ones the trace holds. -/
def HopMember (w : Nat → BitVec 64) (D : Nat) (R id : List (BitVec 64)) : Prop :=
  ∃ i, i < D ∧ HopAdmits w i R id

theorem HopMember.regMember {w : Nat → BitVec 64} {D : Nat} {R id : List (BitVec 64)}
    (h : HopMember w D R id) : RegMember R id := by
  obtain ⟨i, -, -, hp⟩ := h
  exact ⟨w (sW i), pathOf w i regDepth, pathOf_length w i _, pathOf_sib w i _, hp⟩

/-! ## The chain on the trace's words -/

/-- What hop `i` of `w` does, on its own words. With its mask word all ones, its grant record
`grantOf w i` is a grant admitted by `Mem` that names `recOf w i`'s id as parent and attenuates it,
and the capability after the hop, `recOf w (i + 1)`, is that grant. With its mask word zero, the
capability after the hop is the one before it. -/
def HopStepAt (Mem : List (BitVec 64) → Prop) (w : Nat → BitVec 64) (i : Nat) : Prop :=
  (w (mW i) = BitVec.allOnes 64 ∧ GrantOk Mem (recOf w i) (grantOf w i) ∧
      recOf w (i + 1) = grantOf w i) ∨
    (w (mW i) = 0#64 ∧ recOf w (i + 1) = recOf w i)

theorem HopStepAt.mono {M M' : List (BitVec 64) → Prop} (hM : ∀ id, M id → M' id)
    {w : Nat → BitVec 64} {i : Nat} (h : HopStepAt M w i) : HopStepAt M' w i :=
  h.imp (fun ⟨hm, hg, he⟩ => ⟨hm, hg.mono hM, he⟩) id

/-- The delegation chain of `w` on its own words: the root record `recOf w 0` has digest `root`,
every hop `i < D` is `HopStepAt` under hop `i`'s admission `Mem i`, and the record `recOf w D` the
hops end in is held by `leaf` with caveats `eff`. -/
def ChainAt (D : Nat) (root leaf eff : List (BitVec 64)) (Mem : Nat → List (BitVec 64) → Prop)
    (w : Nat → BitVec 64) : Prop :=
  capDigest (recOf w 0) = root ∧ (∀ i, i < D → HopStepAt (Mem i) w i) ∧
    holderOf (recOf w D) = leaf ∧ effOf (recOf w D) = eff

theorem ChainAt.mono {D : Nat} {root leaf eff : List (BitVec 64)}
    {Mem Mem' : Nat → List (BitVec 64) → Prop} {w : Nat → BitVec 64}
    (hM : ∀ i, i < D → ∀ id, Mem i id → Mem' i id) (h : ChainAt D root leaf eff Mem w) :
    ChainAt D root leaf eff Mem' w :=
  ⟨h.1, fun i hi => (h.2.1 i hi).mono (hM i hi), h.2.2⟩

/-- The first `t` hops lead from `recOf w 0` to `recOf w t` through the grants of the active
ones. -/
theorem reaches_of_hopSteps {D : Nat} {Mem : Nat → List (BitVec 64) → Prop}
    (w : Nat → BitVec 64) :
    ∀ t, t ≤ D → (∀ i, i < t → HopStepAt (Mem i) w i) →
      ∃ n, n ≤ t ∧ Reaches (fun id => ∃ i, i < D ∧ Mem i id) n (recOf w 0) (recOf w t)
  | 0, _, _ => ⟨0, Nat.le_refl 0, .refl _⟩
  | t + 1, ht, hs => by
    obtain ⟨n, hn, hr⟩ :=
      reaches_of_hopSteps (D := D) (Mem := Mem) w t (by omega) fun i hi => hs i (by omega)
    rcases hs t (by omega) with ⟨-, hg, he⟩ | ⟨-, he⟩
    · refine ⟨n + 1, by omega, ?_⟩
      rw [he]
      exact .step hr (hg.mono fun id hm => ⟨t, by omega, hm⟩)
    · exact ⟨n, by omega, by rw [he]; exact hr⟩

/-- A chain on the trace's words is a valid unrevoked attenuation, its grants admitted by the
admission of some hop. -/
theorem ChainAt.valid {D : Nat} {root leaf eff : List (BitVec 64)}
    {Mem : Nat → List (BitVec 64) → Prop} {w : Nat → BitVec 64}
    (h : ChainAt D root leaf eff Mem w) :
    ValidUnrevokedAttenuation D root leaf eff (fun id => ∃ i, i < D ∧ Mem i id) := by
  obtain ⟨hd, hs, hh, he⟩ := h
  obtain ⟨n, hn, hr⟩ := reaches_of_hopSteps w D (Nat.le_refl _) hs
  exact ⟨recOf w 0, recOf w D, n, hn, by simp [recOf], hd, hr, hh, he⟩

/-! ## One hop -/

/-- What the rows of hop `i` say. -/
theorem hop_step (D i : Nat) (hi : i < D) (w : Nat → BitVec 64)
    (hand : ∀ r ∈ (capFoldSlabCircuit D).andRows, r.Sat w)
    (R : List (BitVec 64)) (hR : R = regRootW.map w)
    (hdg : dgOf w i = capId (recOf w i)) :
    HopStepAt (HopAdmits w i R) w i ∧ dgOf w (i + 1) = capId (recOf w (i + 1)) := by
  have hr : ∀ r ∈ hopRows i, r.Sat w := fun r hr =>
    hand r (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hr⟩))
  unfold hopRows at hr
  simp only [forall_mem_append', forall_mem_singleton', forall_mem_map_range] at hr
  obtain ⟨hmask, hlink, hcommit, hzero, hleafc, hlvl, hroot, hatt, hmuxr, hmuxd⟩ := hr
  unfold attRows at hatt
  simp only [forall_mem_append', forall_mem_singleton', addNoOverflowRows_sat_iff] at hatt
  obtain ⟨hbud, hoff, hgend, hpend, hend, hexp, hops⟩ := hatt
  -- the grant's digest
  have hgd := turboShake12Commit_sound _ _ _ _ w hcommit
  rw [gWords_map] at hgd
  have hgid : capId (grantOf w i) = (List.range 4).map fun j => w (cW i + 300 + j) :=
    capId_of_commit w _ _ hgd
  rcases boolRow_sat hmask with hm | hm
  · -- passthrough
    have hrec : recOf w (i + 1) = recOf w i :=
      List.map_congr_left fun j hj => (muxRow_sel (hmuxr j (List.mem_range.1 hj))).1 hm
    have hd : dgOf w (i + 1) = dgOf w i :=
      List.map_congr_left fun j hj => (muxRow_sel (hmuxd j (List.mem_range.1 hj))).1 hm
    exact ⟨Or.inr ⟨hm, hrec⟩, by rw [hd, hdg, hrec]⟩
  · -- an active grant
    have hrec : recOf w (i + 1) = grantOf w i :=
      List.map_congr_left fun j hj => (muxRow_sel (hmuxr j (List.mem_range.1 hj))).2 hm
    have hdg' : dgOf w (i + 1) = (List.range 4).map fun j => w (cW i + 300 + j) :=
      List.map_congr_left fun j hj => (muxRow_sel (hmuxd j (List.mem_range.1 hj))).2 hm
    have hf : ∀ k, k < recLen → fld (grantOf w i) k = w (gW i k) := fun k hk =>
      getD_map_range _ hk
    have hp : ∀ k, k < recLen → fld (recOf w i) k = w (stRec i k) := fun k hk =>
      fld_recOf w i hk
    have hg : GrantOk (HopAdmits w i R) (recOf w i) (grantOf w i) := ?_
    · exact ⟨Or.inl ⟨hm, hg, hrec⟩, by rw [hdg', hrec, hgid]⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [grantOf]
    · -- the parent link
      rw [← hdg]
      apply List.map_congr_left
      intro j hj
      have hj4 := List.mem_range.1 hj
      rw [hf j (by unfold recLen; omega)]
      have := hlink j hj4
      unfold linkRow at this
      rw [eqLin_sat_iff, eval_word, eval_word] at this
      exact this
    · -- caveat monotonicity
      unfold Attenuates
      rw [hf 9 (by decide), hf 8 (by decide), hf 10 (by decide), hf 11 (by decide),
        hp 9 (by decide), hp 8 (by decide), hp 10 (by decide), hp 11 (by decide)]
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      have := hops
      simp only [opsRow] at this
      rw [andZero_sat_iff, eval_word, eval_not, eval_word] at this
      exact this
    · -- an unrevoked leaf under the registry root
      have hz : w (zW i) = 0#64 := by
        unfold zeroRow at hzero
        rw [eqLin_sat_iff, eval_word, eval_zero] at hzero
        exact hzero
      have hl0 := turboShake12Commit_sound _ _ _ _ w hleafc
      rw [commit_curOf_zero] at hl0
      have hleaf : curOf w i 0 = leafHash (w (sW i)) (capId (grantOf w i)) 0#64 := by
        rw [hl0, hgid, leafHash, wordHash]
        simp [leafWords, List.range_succ, hz]
      have hlv : ∀ t, t < regDepth → ∀ r ∈ lvlRows i t, r.Sat w := fun t ht r hr =>
        hlvl r (List.mem_flatMap.2 ⟨t, List.mem_range.2 ht, hr⟩)
      have htop : curOf w i regDepth = R := by
        rw [hR, regRootW]
        apply List.map_congr_left
        intro k hk
        have := hroot k (List.mem_range.1 hk)
        simp only [rootRow, SlabAndRow.Sat, eval_word, eval_xor, eval_zero, BitVec.xor_zero] at this
        rw [hm, BitVec.allOnes_and, BitVec.xor_eq_zero_iff] at this
        exact this
      refine ⟨by rw [hgid]; rfl, ?_⟩
      rw [← hleaf, ← cur_path w i hlv regDepth (Nat.le_refl _), htop]

/-! ## Soundness -/

/-- Every hop of the trace is a `HopStepAt` under its own admission, and the id words after the
hops are the id of the record they end in. -/
theorem hops_chain (D : Nat) (w : Nat → BitVec 64)
    (hand : ∀ r ∈ (capFoldSlabCircuit D).andRows, r.Sat w)
    (R : List (BitVec 64)) (hR : R = regRootW.map w)
    (h0 : dgOf w 0 = capId (recOf w 0)) :
    ∀ t, t ≤ D → (∀ i, i < t → HopStepAt (HopAdmits w i R) w i) ∧ dgOf w t = capId (recOf w t)
  | 0, _ => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), h0⟩
  | t + 1, ht => by
    obtain ⟨hs, hdg⟩ := hops_chain D w hand R hR h0 t (by omega)
    obtain ⟨hst, hd⟩ := hop_step D t (by omega) w hand R hR hdg
    refine ⟨fun i hi => ?_, hd⟩
    by_cases hlt : i < t
    · exact hs i hlt
    · have he : i = t := by omega
      subst he
      exact hst

/-- **Soundness of the folded attenuation circuit, on the trace's words.** The root record is
`recOf w 0` with the public root digest, every hop `i < D` either carries the capability through
(mask word zero) or makes its own grant record `grantOf w i`, an attenuation of the capability
before it admitted through that hop's own slot word and path, the capability after it (mask word
all ones), and the record after the last hop holds the public leaf holder and caveats. -/
theorem capFoldSlabCircuit_sat_implies_hopAttenuation (D : Nat)
    (root leaf eff regRoot : List (BitVec 64))
    (hroot : root.length = 7) (hleaf : leaf.length = 4) (heff : eff.length = 4)
    (w : Nat → BitVec 64)
    (h : (capFoldSlabCircuit D).Sat (root ++ leaf ++ eff ++ regRoot) w) :
    ChainAt D root leaf eff (fun i => HopAdmits w i regRoot) w := by
  rw [sat_iff_pubIo] at h
  obtain ⟨hio, hand, -, -⟩ := h
  simp only [capFoldSlabCircuit, List.map_append] at hio
  obtain ⟨h3, hreg⟩ := List.append_inj hio (by simp [hroot, hleaf, heff, commitPubWords,
    leafW, effW])
  obtain ⟨h2, heff'⟩ := List.append_inj h3 (by simp [hroot, hleaf, commitPubWords, leafW])
  obtain ⟨hroot', hleaf'⟩ := List.append_inj h2 (by simp [hroot, commitPubWords])
  have hrootC : ∀ r ∈ emitTurboShake12Commit rootC capTag rootWords capDomain, r.Sat w :=
    fun r hr => hand r (show r ∈ (capFoldSlabCircuit D).andRows from List.mem_append_left _ hr)
  have hd0 := turboShake12Commit_sound _ _ _ _ w hrootC
  rw [rootWords_map] at hd0
  have h0 : dgOf w 0 = capId (recOf w 0) := by
    rw [capId_of_commit w _ _ hd0]
    rfl
  obtain ⟨hs, -⟩ := hops_chain D w hand regRoot hreg h0 D (Nat.le_refl _)
  refine ⟨by rw [hroot', hd0]; rfl, hs, ?_, ?_⟩
  · rw [hleaf', leafW, List.map_map]
    apply List.map_congr_left
    intro j hj
    exact fld_recOf w D (by have := List.mem_range.1 hj; unfold recLen; omega)
  · rw [heff', effW, List.map_map]
    apply List.map_congr_left
    intro j hj
    exact fld_recOf w D (by have := List.mem_range.1 hj; unfold recLen; omega)

/-- **Soundness of the folded attenuation circuit.** -/
theorem capFoldSlabCircuit_sat_implies_validUnrevokedAttenuation (D : Nat)
    (root leaf eff regRoot : List (BitVec 64))
    (hroot : root.length = 7) (hleaf : leaf.length = 4) (heff : eff.length = 4)
    (w : Nat → BitVec 64)
    (h : (capFoldSlabCircuit D).Sat (root ++ leaf ++ eff ++ regRoot) w) :
    ValidUnrevokedAttenuation D root leaf eff (RegMember regRoot) :=
  (capFoldSlabCircuit_sat_implies_hopAttenuation D root leaf eff regRoot hroot hleaf heff w h).valid.mono
    fun _ hm => HopMember.regMember hm

/-! ## The registry behind the root -/

/-- A hash call: a domain tag and a word message. -/
abbrev HashQuery := List UInt8 × List (BitVec 64)

/-- Two distinct messages under one tag with equal `wordHash`, **both drawn from the listed calls**
`qs`. The pair comes from a finite list fixed by the trace and the registry, never from the whole
message space, so this is false whenever the listed calls have pairwise distinct digests. -/
def QueryCollision (qs : List HashQuery) : Prop :=
  ∃ (tag : List UInt8) (a b : List (BitVec 64)),
    (tag, a) ∈ qs ∧ (tag, b) ∈ qs ∧ a ≠ b ∧ wordHash tag a = wordHash tag b

theorem QueryCollision.mono {qs qs' : List HashQuery} (hsub : ∀ q ∈ qs, q ∈ qs')
    (h : QueryCollision qs) : QueryCollision qs' := by
  obtain ⟨tag, a, b, ha, hb, hne, heq⟩ := h
  exact ⟨tag, a, b, hsub _ ha, hsub _ hb, hne, heq⟩

theorem QueryCollision.pair {tag : List UInt8} {a b : List (BitVec 64)} (hne : a ≠ b)
    (heq : wordHash tag a = wordHash tag b) : QueryCollision [(tag, a), (tag, b)] :=
  ⟨tag, a, b, List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..), hne, heq⟩

theorem not_queryCollision_nil : ¬ QueryCollision [] := by
  rintro ⟨_, _, _, ha, -⟩
  exact nomatch ha

/-- The leaf of an empty slot. -/
def emptyLeaf : List (BitVec 64) := List.replicate 7 0#64

/-- The registrar's tree over leaf digests `lf`: `treeNode lf k j` is node `j` of level `k`
counted from the leaves. -/
def treeNode (lf : Nat → List (BitVec 64)) : Nat → Nat → List (BitVec 64)
  | 0, j => lf j
  | k + 1, j => nodeHash (treeNode lf k (2 * j)) (treeNode lf k (2 * j + 1))

/-- The leaf index a path (top level first) leads to from node `j`. -/
def pathIdx : List (Bool × List (BitVec 64)) → Nat → Nat
  | [], j => j
  | (b, _) :: ps, j => pathIdx ps (2 * j + b.toNat)

/-- A registry: `some (id, flag)` at an admitted slot, `none` at an empty one. -/
abbrev Registry := Nat → Option (List (BitVec 64) × BitVec 64)

def regLeaf (reg : Registry) (j : Nat) : List (BitVec 64) :=
  match reg j with
  | none => emptyLeaf
  | some (id, flag) => leafHash (BitVec.ofNat 64 j) id flag

def regRootOf (reg : Registry) : List (BitVec 64) := treeNode (regLeaf reg) regDepth 0

/-- `id` is admitted at a slot of the tree and its flag is clear. -/
def InRegistry (reg : Registry) (id : List (BitVec 64)) : Prop :=
  ∃ j, j < 2 ^ regDepth ∧ reg j = some (id, 0#64)

theorem treeNode_length (lf : Nat → List (BitVec 64)) (hlf : ∀ j, (lf j).length = 7) :
    ∀ k j, (treeNode lf k j).length = 7
  | 0, j => hlf j
  | _ + 1, _ => rfl

theorem pathIdx_lt : ∀ (ps : List (Bool × List (BitVec 64))) (j : Nat),
    pathIdx ps j < (j + 1) * 2 ^ ps.length
  | [], j => by simp [pathIdx]
  | (b, _) :: ps, j => by
    have h1 := pathIdx_lt ps (2 * j + b.toNat)
    have hb := Bool.toNat_le b
    have h2 : (2 * j + b.toNat + 1) * 2 ^ ps.length ≤ (j + 1) * 2 ^ (ps.length + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ ps.length) 2, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    show pathIdx ps (2 * j + b.toNat) < (j + 1) * 2 ^ (ps.length + 1)
    omega

/-- The message a path hashes one level up from `cur`: `cur` is the right child when `b`. -/
def climbMsg (b : Bool) (sib cur : List (BitVec 64)) : List (BitVec 64) :=
  if b then sib ++ cur else cur ++ sib

theorem climbStep_eq (b : Bool) (sib cur : List (BitVec 64)) :
    climbStep b sib cur = wordHash nodeTag (climbMsg b sib cur) := by
  cases b <;> rfl

/-- The node calls of checking a path against the tree over `lf` from node `j`: at each level the
message the path hashes and the message the tree hashes at that position. -/
def pathQueries (lf : Nat → List (BitVec 64)) :
    List (Bool × List (BitVec 64)) → List (BitVec 64) → Nat → List HashQuery
  | [], _, _ => []
  | (b, s) :: ps, L, j =>
    [(nodeTag, climbMsg b s (pathRoot ps L)),
     (nodeTag, treeNode lf ps.length (2 * j) ++ treeNode lf ps.length (2 * j + 1))] ++
      pathQueries lf ps L (2 * j + b.toNat)

/-- **Path extraction.** A path whose root is node `j` of the tree either leads to the tree's
leaf at `pathIdx ps j`, or two of the node calls along that path (the path's own message and the
tree's message at the same position) collide. -/
theorem pathRoot_extract (lf : Nat → List (BitVec 64)) (hlf : ∀ j, (lf j).length = 7) :
    ∀ (ps : List (Bool × List (BitVec 64))) (L : List (BitVec 64)) (j : Nat),
      L.length = 7 → (∀ p ∈ ps, p.2.length = 7) → pathRoot ps L = treeNode lf ps.length j →
      QueryCollision (pathQueries lf ps L j) ∨ L = lf (pathIdx ps j)
  | [], L, j, _, _, h => Or.inr h
  | (b, s) :: ps, L, j, hL, hs, h => by
    have hs0 : s.length = 7 := hs _ (List.mem_cons_self ..)
    have hps : ∀ p ∈ ps, p.2.length = 7 := fun p hp => hs p (List.mem_cons_of_mem _ hp)
    have hX := pathRoot_length ps L hL
    have hT := treeNode_length lf hlf ps.length
    have h' : wordHash nodeTag (climbMsg b s (pathRoot ps L)) =
        wordHash nodeTag (treeNode lf ps.length (2 * j) ++ treeNode lf ps.length (2 * j + 1)) := by
      rw [← climbStep_eq]
      exact h
    have hhead : QueryCollision [(nodeTag, climbMsg b s (pathRoot ps L)),
        (nodeTag, treeNode lf ps.length (2 * j) ++ treeNode lf ps.length (2 * j + 1))] →
        QueryCollision (pathQueries lf ((b, s) :: ps) L j) :=
      QueryCollision.mono fun q hq => List.mem_append_left _ hq
    have htail : QueryCollision (pathQueries lf ps L (2 * j + b.toNat)) ∨
        L = lf (pathIdx ps (2 * j + b.toNat)) →
        QueryCollision (pathQueries lf ((b, s) :: ps) L j) ∨ L = lf (pathIdx ((b, s) :: ps) j) :=
      fun hr => hr.imp_left (QueryCollision.mono fun q hq => List.mem_append_right _ hq)
    by_cases heq : climbMsg b s (pathRoot ps L) =
        treeNode lf ps.length (2 * j) ++ treeNode lf ps.length (2 * j + 1)
    · cases b with
      | false =>
        have hx := (List.append_inj heq (by rw [hX, hT])).1
        exact htail (pathRoot_extract lf hlf ps L (2 * j) hL hps hx)
      | true =>
        have hx := (List.append_inj heq (by rw [hs0, hT])).2
        exact htail (pathRoot_extract lf hlf ps L (2 * j + 1) hL hps hx)
    · exact Or.inl (hhead (QueryCollision.pair heq h'))

theorem regLeaf_length (reg : Registry) (j : Nat) : (regLeaf reg j).length = 7 := by
  unfold regLeaf
  split <;> rfl

/-- The leaf message of `id` at `slot` with a clear flag. -/
def leafMsg (slot : BitVec 64) (id : List (BitVec 64)) : List (BitVec 64) := [slot] ++ id ++ [0#64]

/-- The registry's leaf message at slot `j`, if the slot is admitted. -/
def regLeafMsgs (reg : Registry) (j : Nat) : List (List (BitVec 64)) :=
  match reg j with
  | none => []
  | some (id, fl) => [[BitVec.ofNat 64 j] ++ id ++ [fl]]

/-- Every hash call of checking membership of `id` at `slot` along `ps` against the registry:
the node calls of the path and of the tree beside it, the trace's leaf message, and the registry's
leaf message at the slot the path leads to. -/
def regPathQueries (reg : Registry) (slot : BitVec 64) (id : List (BitVec 64))
    (ps : List (Bool × List (BitVec 64))) : List HashQuery :=
  pathQueries (regLeaf reg) ps (leafHash slot id 0#64) 0 ++
    ((leafTag, leafMsg slot id) :: (regLeafMsgs reg (pathIdx ps 0)).map fun m => (leafTag, m))

/-- What a path that reaches the registry root without its leaf being admitted exhibits: a
collision among the calls of that very check (`regPathQueries`), or its own leaf message hashing
to the empty leaf. -/
def RegPathEscape (reg : Registry) (slot : BitVec 64) (id : List (BitVec 64))
    (ps : List (Bool × List (BitVec 64))) : Prop :=
  QueryCollision (regPathQueries reg slot id ps) ∨ leafHash slot id 0#64 = emptyLeaf

/-- **Membership under a registrar's root.** A `regDepth`-level path from `id`'s unrevoked leaf
at `slot` to `regRootOf reg` either exhibits a collision among the calls of that check or an
empty-leaf hash of its own leaf message, or `id` is admitted in `reg` with a clear flag. -/
theorem regMember_sound (reg : Registry) (slot : BitVec 64) (id : List (BitVec 64))
    (ps : List (Bool × List (BitVec 64))) (hlen : ps.length = regDepth)
    (hs : ∀ p ∈ ps, p.2.length = 7) (hroot : pathRoot ps (leafHash slot id 0#64) = regRootOf reg) :
    RegPathEscape reg slot id ps ∨ InRegistry reg id := by
  rw [regRootOf, ← hlen] at hroot
  rcases pathRoot_extract (regLeaf reg) (regLeaf_length reg) ps _ 0 (wordHash_length _ _) hs hroot
    with hc | hl
  · exact Or.inl (Or.inl (hc.mono fun q hq => List.mem_append_left _ hq))
  · have hidx : pathIdx ps 0 < 2 ^ regDepth := by
      have := pathIdx_lt ps 0
      rw [hlen] at this
      simpa using this
    unfold regLeaf at hl
    split at hl
    · exact Or.inl (Or.inr hl)
    · rename_i id' fl hreg
      by_cases heq : [slot] ++ id ++ [0#64] = [BitVec.ofNat 64 (pathIdx ps 0)] ++ id' ++ [fl]
      · have ⟨hid, hfl⟩ := List.append_inj' heq rfl
        have hid' : id = id' := List.cons.inj hid |>.2
        have hfl' : (0#64) = fl := List.cons.inj hfl |>.1
        subst hid' hfl'
        exact Or.inr ⟨_, hidx, hreg⟩
      · refine Or.inl (Or.inl ⟨leafTag, _, _, ?_, ?_, heq, hl⟩)
        · exact List.mem_append_right _ (List.mem_cons_self ..)
        · refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
          simp [regLeafMsgs, hreg]

/-- **Soundness against a registry.** If the public registry root is the root of `reg`, a
satisfying trace `w` either has a hop `i < D` whose own membership check exhibits a collision
among its calls or an empty-leaf hash of its own leaf (`RegPathEscape` of that hop's slot, grant
id and path), or its chain on its own words (`ChainAt`) has every active hop's grant record
admitted in `reg` with its revocation flag clear. `ChainAt.valid` gives the
`ValidUnrevokedAttenuation` against `InRegistry reg`. -/
theorem capFold_registry_sound (D : Nat) (root leaf eff : List (BitVec 64)) (reg : Registry)
    (hroot : root.length = 7) (hleaf : leaf.length = 4) (heff : eff.length = 4)
    (w : Nat → BitVec 64)
    (h : (capFoldSlabCircuit D).Sat (root ++ leaf ++ eff ++ regRootOf reg) w) :
    (∃ i, i < D ∧ RegPathEscape reg (w (sW i)) (hopId w i) (pathOf w i regDepth)) ∨
      ChainAt D root leaf eff (fun _ => InRegistry reg) w := by
  have hv := capFoldSlabCircuit_sat_implies_hopAttenuation D root leaf eff
    (regRootOf reg) hroot hleaf heff w h
  by_cases hesc : ∃ i, i < D ∧ RegPathEscape reg (w (sW i)) (hopId w i) (pathOf w i regDepth)
  · exact Or.inl hesc
  refine Or.inr (hv.mono fun i hi id hm => ?_)
  obtain ⟨hid, hp⟩ := hm
  rcases regMember_sound reg (w (sW i)) id (pathOf w i regDepth) (pathOf_length w i _)
    (pathOf_sib w i _) hp with he | hin
  · subst hid
    exact absurd ⟨i, hi, he⟩ hesc
  · exact hin

/-! ## Emission -/

/-- The pinned depth. -/
def capFoldDepth : Nat := 4

/-- `SLBC` v1 bytes of `capFoldSlabCircuit capFoldDepth`. -/
def capFoldSlbc : ByteArray := encodeSlabCircuitSlbc (capFoldSlabCircuit capFoldDepth)

/-- Write the pinned circuit's `SLBC` bytes to `out`. -/
def emitMain (args : List String) : IO UInt32 := do
  match args with
  | [out] =>
    let c := capFoldSlabCircuit capFoldDepth
    IO.FS.writeBinFile out capFoldSlbc
    IO.println s!"cap-fold slbc: words {c.numWords} and-rows {c.andRows.length} reads {c.shoutReads.length} pub {c.pubIoWords.length}"
    return 0
  | _ =>
    IO.eprintln "usage: OUT.slbc"
    return 2

#assert_std_axioms capFoldSlabCircuit_sat_implies_validUnrevokedAttenuation capFold_registry_sound

end PanZk.Authmesh.CapFold
