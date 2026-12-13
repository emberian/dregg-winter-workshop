import Dsig.Compiler.SlabKeccak

/-!
# `Dsig.Crypto.QromSigAggSlabEmit` — the anonymous `(t, N)` quorum circuit as an `SLBC` v2 descriptor

`quorumCircuit t` is the word circuit behind `dsig_agg::qrom_agg::prove_anonymous_quorum_zku1`
and the lattice-wrapped quorum of `dsig_compress::qrom_agg`: `t` strictly ascending committee
members each hold a `JortsTurboShake` WOTS+C signature on the public message under a key that is
a leaf of the public committee root.

The statement is ten public words, so one descriptor serves every message, committee and `N`
for a given `t`:

| words | meaning |
|-------|---------|
| 0..3  | message (32 bytes, little-endian words) |
| 4..5  | committee domain |
| 6..7  | committee root |
| 8     | `N - 1` |
| 9     | committee level mask: bit `z` set iff level `z` of the committee tree exists |

The committee path always has `committeeLevels = 10` slots. A level whose mask bit is clear keeps
the running node unchanged, so committees of every height `1..10` share the shape.

Layout of the `numWords t` witness words:

* `0 ..< 10`: public words; word `10`: the constant `1`;
* `glueBase + r * signerWords ..`: signer `r`'s own words (indices, key, randomizer, digits,
  masks, chain values, paths, mux outputs, two ascending-order words);
* `arenaBase t + (r * permsPerSigner + p) * 325 ..`: the 13 states of permutation `p` of signer `r`.

Three uniform blocks:

* `keccakBlock t` (`t * permsPerSigner` instances): the 300 chi rows of
  `SlabKeccak.emitTurboShake12OneBlock`. `keccakBlock_sat_iff` says they hold exactly when every
  state is the round function of the previous one.
* `glueBlock t` (`t` instances): pins state 0 of every permutation to its sponge input, selects
  hash outputs, and checks the codeword, the two Merkle paths and the index range.
* `ascBlock t` (`t - 1` instances): `idx r + diff r + 1 = idx (r + 1)` without wraparound.
  `ascBlock_sat_lt` derives `idx r < idx (r + 1)`.

Proved here: the two block theorems above. Not proved here: that `SlabCircuit.Sat (quorumCircuit t)`
implies `Dsig.Crypto.QromSigAgg.QuorumWitnessValid` for the `TurboSHAKE256` instance of its
oracle. The glue rows are checked against the native verifier by the Rust witness filler
(`LoadedSlabCircuit::check_witness` on real signatures) and by its tamper tests.
-/

namespace Dsig.Crypto.QromSigAggSlab

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabKeccak

set_option autoImplicit false

/-! ## Shape constants -/

/-- WOTS+C chains. -/
def chains : Nat := 58
/-- Signature Merkle levels. -/
def sigLevels : Nat := 10
/-- Committee Merkle level slots. -/
def committeeLevels : Nat := 10
/-- Rate blocks of the leaf sponge (`960` bytes). -/
def leafBlocks : Nat := 8
/-- WOTS+C target digit sum. -/
def targetSum : Nat := 106

/-- Permutations per signer: message, chains, leaf sponge, signature path, committee leaf and path. -/
def permsPerSigner : Nat := 1 + chains * 3 + leafBlocks + sigLevels + 1 + committeeLevels

/-- Words of one permutation: 13 states of 25 limbs. -/
def permWords : Nat := 325

def numPub : Nat := 10
def pubMsg (k : Nat) : Nat := k
def pubDom (k : Nat) : Nat := 4 + k
def pubRoot (k : Nat) : Nat := 6 + k
def pubNm1 : Nat := 8
def pubLevels : Nat := 9
/-- The word fixed to `1`. -/
def oneWord : Nat := 10
/-- First signer word. -/
def glueBase : Nat := 11

/-! ## Template codes of the glue block

Code `k < 10` is public word `k`. Code `stCode p j` is limb `j` of state 0 of permutation `p`,
`outCode p j` limb `j` of its state 12. Code `localBase + k` is signer word `k`. -/

def stCode (p j : Nat) : Nat := numPub + 50 * p + j
def outCode (p j : Nat) : Nat := numPub + 50 * p + 25 + j
def localBase : Nat := numPub + 50 * permsPerSigner

/-! ## Row builder -/

structure St where
  next : Nat := 0
  perm : Nat := 0
  rows : Array SlabAndRow := #[]

abbrev M := StateM St

/-- A fresh signer word, as its template code. -/
def alloc : M Nat := modifyGet fun s => (localBase + s.next, { s with next := s.next + 1 })

def row (a b c : SlabLin) : M Unit := modify fun s => { s with rows := s.rows.push ⟨a, b, c⟩ }

/-- `lin = 0`. -/
def eqz (lin : SlabLin) : M Unit := row SlabLin.zero SlabLin.zero lin

def rows (rs : List SlabAndRow) : M Unit := modify fun s => { s with rows := s.rows ++ rs.toArray }

def W (i : Nat) : SlabLin := SlabLin.word i
def K (c : Nat) : SlabLin := SlabLin.const (BitVec.ofNat 64 c)
def srl (i k : Nat) : SlabLin := if k = 0 then W i else SlabLin.shift i (shrOp k)

/-- `out = a &&& b`. -/
def andW (a b : SlabLin) : M Nat := do
  let o ← alloc
  row a b (W o)
  pure o

/-- A word that is all ones when bit `bit` of word `src` is set and zero otherwise. -/
def bitMask (src bit : Nat) : M Nat := do
  let m ← alloc
  eqz ((W m).xor (SlabLin.shift m (.rotr64 1)))
  row ((W m).xor (srl src bit)) (K 1) SlabLin.zero
  pure m

/-- `out = if mask is all ones then t else f`, for a mask that is zero or all ones. -/
def mux (mask f t : SlabLin) : M Nat := do
  let o ← alloc
  row mask (f.xor t) ((W o).xor f)
  pure o

def mux2 (mask : SlabLin) (f t : SlabLin × SlabLin) : M (SlabLin × SlabLin) := do
  let o0 ← mux mask f.1 t.1
  let o1 ← mux mask f.2 t.2
  pure (W o0, W o1)

/-- The next permutation with state 0 pinned to `ins` (missing limbs are zero). Returns its index. -/
def permute (ins : Array SlabLin) : M Nat := do
  let p := (← get).perm
  modify fun s => { s with perm := p + 1 }
  for j in [0:25] do
    eqz ((W (stCode p j)).xor (ins.getD j SlabLin.zero))
  pure p

/-- `TurboSHAKE256` padding of a block holding `used` whole limbs: `0x1F` after the message,
`0x80` in the last rate byte. -/
def padded (st : Array SlabLin) (used : Nat) : Array SlabLin :=
  let st := st ++ Array.replicate (25 - st.size) SlabLin.zero
  let st := st.modify used (·.xor (K 0x1F))
  st.modify 16 (·.xor (K (0x80 <<< 56)))

/-- One-block `TurboSHAKE256` truncated to two limbs, over at most 16 message limbs. -/
def hash1 (msg : List SlabLin) : M (SlabLin × SlabLin) := do
  let p ← permute (padded msg.toArray msg.length)
  pure (W (outCode p 0), W (outCode p 1))

/-- The sponge over `lanes`, 17 limbs per block, truncated to two limbs. `lanes.length` is not a
multiple of 17 at the call site, so the padding lands in the last block. -/
def sponge (lanes : Array SlabLin) : M (SlabLin × SlabLin) := do
  let blocks := lanes.size / 17 + 1
  let mut st : Array SlabLin := Array.replicate 25 SlabLin.zero
  let mut out := 0
  for blk in [0:blocks] do
    for j in [0:17] do
      if h : 17 * blk + j < lanes.size then
        st := st.modify j (·.xor lanes[17 * blk + j])
    if blk + 1 = blocks then
      st := padded st (lanes.size - 17 * blk)
    let p ← permute st
    out := p
    st := (Array.range 25).map fun j => W (outCode p j)
  pure (W (outCode out 0), W (outCode out 1))

/-- One level of a Merkle path: order `(cur, sib)` by bit `z` of `idx` and hash under `key` with
node address `(idx >>> (z + 1), level z + 1, tweak)`. Returns the sibling codes' parent. -/
def merkleLevel (key : SlabLin × SlabLin) (tweak idx z : Nat) (cur : SlabLin × SlabLin) :
    M (SlabLin × SlabLin) := do
  let s0 ← alloc
  let s1 ← alloc
  let dir ← bitMask idx z
  let left ← mux2 (W dir) cur (W s0, W s1)
  let right := ((cur.1.xor (W s0)).xor left.1, (cur.2.xor (W s1)).xor left.2)
  let adrs := (srl idx (z + 1)).xor (K (((z + 1) <<< 32) ^^^ (tweak <<< 56)))
  hash1 [key.1, key.2, adrs, SlabLin.zero, left.1, left.2, right.1, right.2]

/-- Local index of the signer's committee index, the first word allocated. -/
def signerIdxLocal : Nat := 0

/-- The glue rows of one signer. -/
def signerGlue : M Unit := do
  let sidx ← alloc
  let leaf ← alloc
  let pp := (W (← alloc), W (← alloc))
  let pkRoot := (W (← alloc), W (← alloc))
  let rand := (W (← alloc), W (← alloc))
  -- `signer_idx <= N - 1`, `signer_idx < 1024`, `leaf_idx < 1024`.
  eqz (srl sidx 10)
  eqz (srl leaf 10)
  let slack ← alloc
  rows (addNoOverflowRows sidx slack pubNm1)
  -- Message digest.
  let digest ← hash1 [pp.1, pp.2, (W leaf).xor (K (12 <<< 56)), SlabLin.zero,
    W (pubMsg 0), W (pubMsg 1), W (pubMsg 2), W (pubMsg 3), rand.1, rand.2]
  let dg ← (do let a ← alloc; let b ← alloc; eqz ((W a).xor digest.1); eqz ((W b).xor digest.2); pure (a, b))
  -- The six trailing digits are zero.
  eqz (srl dg.2 52)
  -- The 58 base-4 digits, their bit masks and their sum.
  let mut masks : Array (Nat × Nat) := #[]
  let mut sum := 0
  for i in [0:chains] do
    let d ← andW (srl (if 2 * i < 64 then dg.1 else dg.2) (2 * i % 64)) (K 3)
    let lo ← bitMask d 0
    let hi ← bitMask d 1
    masks := masks.push (lo, hi)
    if i = 0 then
      sum := d
    else
      let s ← alloc
      rows (addNoOverflowRows sum d s)
      sum := s
  eqz ((W sum).xor (K targetSum))
  -- Chains: step `s` runs iff the digit is at most `s`.
  let mut lanes : Array SlabLin := #[pp.1, pp.2, (W leaf).xor (K (2 <<< 56)), SlabLin.zero]
  for i in [0:chains] do
    let (lo, hi) := masks.getD i (0, 0)
    let en0 ← andW (W lo).not (W hi).not
    let both ← andW (W lo) (W hi)
    let mut cur := (W (← alloc), W (← alloc))
    for (step, en) in [(0, W en0), (1, (W hi).not), (2, (W both).not)] do
      let adrs := (W leaf).xor (K ((1 ||| (step <<< 5)) <<< 56))
      let hashed ← hash1 [pp.1, pp.2, adrs, SlabLin.zero, cur.1, cur.2, K i, SlabLin.zero]
      cur ← mux2 en cur hashed
    lanes := (lanes.push cur.1).push cur.2
  -- Leaf sponge and the signature path up to the key's Merkle root.
  let mut node ← sponge lanes
  for z in [0:sigLevels] do
    node ← merkleLevel pp 3 leaf z node
  eqz (node.1.xor pkRoot.1)
  eqz (node.2.xor pkRoot.2)
  -- Committee leaf and path up to the public root. Level slots above the tree keep the node.
  let dom := (W (pubDom 0), W (pubDom 1))
  let mut cnode ← hash1 [dom.1, dom.2, (W sidx).xor (K (0x43 <<< 56)), SlabLin.zero,
    pkRoot.1, pkRoot.2, pp.1, pp.2]
  for z in [0:committeeLevels] do
    let parent ← merkleLevel dom 0x4E sidx z cnode
    let live ← bitMask pubLevels z
    cnode ← mux2 (W live) cnode parent
  eqz (cnode.1.xor (W (pubRoot 0)))
  eqz (cnode.2.xor (W (pubRoot 1)))
  -- Two words for the ascending-order block.
  let _ ← alloc
  let _ ← alloc

def glue : St := (signerGlue.run {}).2

/-- Words of one signer. -/
def signerWords : Nat := glue.next
/-- Local index of `diff r`. -/
def diffLocal : Nat := signerWords - 2
/-- Local index of `idx r + diff r`. -/
def stepLocal : Nat := signerWords - 1

def arenaBase (t : Nat) : Nat := glueBase + t * signerWords
def numWords (t : Nat) : Nat := arenaBase t + t * permsPerSigner * permWords

/-! ## Blocks -/

def keccakRefs (t : Nat) : List BlockRef :=
  (List.range permWords).map fun k => .affine (arenaBase t + k) permWords

def keccakBlock (t : Nat) : UniformRowBlock where
  count := t * permsPerSigner
  idxBase := 0
  refs := keccakRefs t
  templateAndRows := emitTurboShake12OneBlock 0

def glueRefs (t : Nat) : List BlockRef :=
  (List.range numPub).map (fun k => .affine k 0)
    ++ (List.range (50 * permsPerSigner)).map (fun c =>
        .affine (arenaBase t + (c / 50) * permWords + (if c % 50 < 25 then c % 50 else 275 + c % 50))
          (permsPerSigner * permWords))
    ++ (List.range signerWords).map (fun k => .affine (glueBase + k) signerWords)

def glueBlock (t : Nat) : UniformRowBlock where
  count := t
  idxBase := 0
  refs := glueRefs t
  templateAndRows := glue.rows.toList

/-- Codes: `0` is `idx r`, `1` is `idx (r + 1)`, `2` is `diff r`, `3` is `idx r + diff r`, `4` is
the word `1`. -/
def ascRefs : List BlockRef :=
  [.affine (glueBase + signerIdxLocal) signerWords,
   .affine (glueBase + signerWords + signerIdxLocal) signerWords,
   .affine (glueBase + diffLocal) signerWords,
   .affine (glueBase + stepLocal) signerWords,
   .affine oneWord 0]

def ascBlock (t : Nat) : UniformRowBlock where
  count := t - 1
  idxBase := 0
  refs := ascRefs
  templateAndRows := addNoOverflowRows 0 2 3 ++ addNoOverflowRows 3 4 1

/-- The anonymous quorum circuit for threshold `t`. -/
def quorumCircuit (t : Nat) : SlabCircuit where
  numWords := numWords t
  pubIoWords := List.range numPub
  andRows := [SlabAndRow.eqLin (W oneWord) (K 1)]
  blocks := [keccakBlock t, glueBlock t] ++ (if t ≤ 1 then [] else [ascBlock t])

/-! ## Block theorems -/

theorem keccakRefs_getElem? (t k : Nat) (hk : k < permWords) :
    (keccakRefs t)[k]? = some (.affine (arenaBase t + k) permWords) := by
  simp [keccakRefs, hk]

theorem keccakBlock_view (t r k : Nat) (hk : k < permWords) (w : Nat → BitVec 64) :
    (keccakBlock t).view r w k = w (arenaBase t + k + r * permWords) := by
  show (match (keccakRefs t)[k]? with
    | some ref => ref.value 0 r w
    | none => 0#64) = _
  rw [keccakRefs_getElem? t k hk]
  rfl

/-- **Every permutation instance is a `Keccak-p[1600, 12]` trace.** State `k + 1` of permutation
instance `r` is the round function, with round constant `rc12 k`, of its state `k`. -/
theorem keccakBlock_sat_iff (t : Nat) (tables : List ShoutTableDecl) (w : Nat → BitVec 64) :
    (keccakBlock t).Sat tables w ↔
      ∀ r, r < t * permsPerSigner → ∀ k, k < 12 → ∀ i, i < 25 →
        w (arenaBase t + (25 * (k + 1) + i) + r * permWords) =
          keccakRoundBV (rc12 k) (fun j => (keccakBlock t).view r w (25 * k + j)) i := by
  constructor
  · intro h r hr k hk i hi
    have hrows := (h r hr).1
    have hrel := (turboShake12OneBlock_sat_iff 0 ((keccakBlock t).view r w)).mp hrows k hk i hi
    rw [← keccakBlock_view t r (25 * (k + 1) + i) (by simp only [permWords]; omega) w]
    simpa using hrel
  · intro h r hr
    refine ⟨?_, by intro rd hrd; cases hrd⟩
    refine (turboShake12OneBlock_sat_iff 0 ((keccakBlock t).view r w)).mpr ?_
    intro k hk i hi
    have := h r hr k hk i hi
    rw [← keccakBlock_view t r (25 * (k + 1) + i) (by simp only [permWords]; omega) w] at this
    simpa using this

/-- **Consecutive signer indices strictly ascend.** -/
theorem ascBlock_sat_lt (t : Nat) (tables : List ShoutTableDecl) (w : Nat → BitVec 64)
    (hone : w oneWord = 1#64) (h : (ascBlock t).Sat tables w) (r : Nat) (hr : r + 1 < t) :
    (w (glueBase + signerIdxLocal + r * signerWords)).toNat <
      (w (glueBase + signerIdxLocal + (r + 1) * signerWords)).toNat := by
  have hrows := (h r (by show r < t - 1; omega)).1
  let v := (ascBlock t).view r w
  have h1 : (v 0).toNat + (v 2).toNat = (v 3).toNat :=
    addNoOverflowRows_sound (fun row hrow => hrows row (List.mem_append_left _ hrow))
  have h2 : (v 3).toNat + (v 4).toNat = (v 1).toNat :=
    addNoOverflowRows_sound (fun row hrow => hrows row (List.mem_append_right _ hrow))
  have e0 : v 0 = w (glueBase + signerIdxLocal + r * signerWords) := rfl
  have e1 : v 1 = w (glueBase + signerWords + signerIdxLocal + r * signerWords) := rfl
  have e4 : v 4 = w (oneWord + r * 0) := rfl
  rw [Nat.mul_zero, Nat.add_zero, hone] at e4
  have hidx : glueBase + signerWords + signerIdxLocal + r * signerWords =
      glueBase + signerIdxLocal + (r + 1) * signerWords := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [e0] at h1
  rw [e1, hidx] at h2
  rw [e4] at h2
  have : (1#64).toNat = 1 := rfl
  omega

/-! ## Pinned shapes -/

/-- Thresholds with a pinned descriptor. -/
def pinnedThresholds : List Nat := [1, 2, 3, 4, 8, 16]

def artifactName (t : Nat) : String := s!"qrom_anon_quorum_t{t}.slbc"

/-- The pinned quorum circuits, by file name. -/
def slbcArtifacts : List (String × ByteArray) :=
  pinnedThresholds.map fun t => (artifactName t, encodeSlabCircuitSlbc (quorumCircuit t))

end Dsig.Crypto.QromSigAggSlab
