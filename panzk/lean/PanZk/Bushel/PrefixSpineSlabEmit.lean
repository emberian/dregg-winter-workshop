import PanZk.Authmesh.CapFoldSlabEmit

/-!
# A hidden prefix-radix climb as one `SlabCircuit`

`PrefixRadixUmem` (`panzk-zkvm::prefix_umem`) hashes a branch as `nodeHash l r`, the 50-byte
one-block `TurboSHAKE256` (12 rounds, domain byte `0x1F`) of
`"PZK.UMEM.NODE/v1" ++ LE bytes of the 14 words of l and r` (each child digest as its 7 circuit
words: 6 little-endian words and the 16-bit tail). The message is 128 bytes, one rate block.

`prefixSpineSlabCircuit d` proves that one leaf of such a tree changed and nothing else did,
showing only the two roots:

* the pre-leaf and post-leaf digests (7 words each), a 4-word salt;
* `d` levels, each a hidden *active* mask `a`, a hidden *direction* mask `b` and a hidden
  7-word sibling, shared by both climbs (`lvlRows`). For each side the level orders `cur` and
  the sibling by `b`, hashes them (`emitTurboShake12Commit`), and keeps the node when `a` is all
  ones or passes `cur` through when it is zero, so a leaf at any depth `k ≤ d` uses the same
  circuit and the depth is hidden;
* the seventh word of each leaf and sibling has its upper 48 bits zero (`hiZeroRow`), so every
  hidden digest is a canonical `Dsig.Digest50`;
* a binding tag `bindHash (saltHash salt pre) post`, so a caller holding the opening can tie the
  hidden transition to another proof (the `RwTwistPage` turn that produced it) without the
  verifier learning the leaves.

Public words, in order: the pre-root (7), the post-root (7), the binding tag (7). Hidden: the
prefix bits, its length, every sibling, both leaves and the salt.

`prefixSpineSlabCircuit_sound`: every satisfying trace yields one path of `d` (active,
direction, sibling) triples and two leaves such that the path climbs the pre-leaf to the public
pre-root and the post-leaf to the public post-root, and the public tag is the binding of the
salted leaves. Both climbs read the same siblings, which is the frame rule of `UmemPcm`
(`exclusive_leaf_update_reanchored`) for a hidden prefix: every unopened subtree is the same
before and after. No hash assumption.
-/

namespace PanZk.Bushel.PrefixSpine

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabKeccak
open PanZk.Authmesh.CapFold (boolRow muxRow boolRow_sat muxRow_sel bitOf wordHash pw
  commitPubWords_eq capDomain)

set_option autoImplicit false

/-! ## Constants and word layout -/

/-- `"PZK.UMEM.NODE/v1"`. -/
def nodeTag : List UInt8 :=
  [0x50, 0x5A, 0x4B, 0x2E, 0x55, 0x4D, 0x45, 0x4D, 0x2E, 0x4E, 0x4F, 0x44, 0x45, 0x2F, 0x76, 0x31]

/-- `"PZK.UMEM.SALT/v1"`. -/
def saltTag : List UInt8 :=
  [0x50, 0x5A, 0x4B, 0x2E, 0x55, 0x4D, 0x45, 0x4D, 0x2E, 0x53, 0x41, 0x4C, 0x54, 0x2F, 0x76, 0x31]

/-- `"PZK.UMEM.BIND/v1"`. -/
def bindTag : List UInt8 :=
  [0x50, 0x5A, 0x4B, 0x2E, 0x55, 0x4D, 0x45, 0x4D, 0x2E, 0x42, 0x49, 0x4E, 0x44, 0x2F, 0x76, 0x31]

/-- Leaf word `k` of side `s` (`0` before, `1` after). -/
def leafW (s k : Nat) : Nat := 7 * s + k
def saltW (j : Nat) : Nat := 14 + j
/-- The salted pre-leaf commitment gadget. -/
def sC : Nat := 18
/-- The binding tag gadget. -/
def bC : Nat := 344
def lvBase : Nat := 670
/-- Width of one side of a level: left (7), right (7), node gadget (326), next (7). -/
def sideW : Nat := 347
/-- Width of one level: active mask, direction mask, sibling (7), two sides. -/
def lvlW : Nat := 9 + 2 * sideW

def lvB (t : Nat) : Nat := lvBase + lvlW * t
def aW (t : Nat) : Nat := lvB t
def bW (t : Nat) : Nat := lvB t + 1
def sibW (t k : Nat) : Nat := lvB t + 2 + k
def sdB (t s : Nat) : Nat := lvB t + 9 + sideW * s
def lW (t s k : Nat) : Nat := sdB t s + k
def rW (t s k : Nat) : Nat := sdB t s + 7 + k
def ndC (t s : Nat) : Nat := sdB t s + 14
def nxW (t s k : Nat) : Nat := sdB t s + 340 + k

/-- Word `k` of side `s`'s digest after `t` levels. -/
def curW (s : Nat) : Nat → Nat → Nat
  | 0, k => leafW s k
  | t + 1, k => nxW t s k

/-! ## Rows -/

/-- `w x &&& ~~~0xFFFF = 0`: the seventh word of a digest holds 16 bits. -/
def hiZeroRow (x : Nat) : SlabAndRow :=
  ⟨SlabLin.word x, SlabLin.const (~~~0xFFFF#64), SlabLin.zero⟩

def nodeWords (t s : Nat) : List Nat := (List.range 7).map (lW t s) ++ (List.range 7).map (rW t s)

/-- One side of level `t`: `left = b ? sibling : cur`, `right = b ? cur : sibling`, the node
digest of `left ++ right`, and `next = a ? node : cur`. -/
def sideRows (t s : Nat) : List SlabAndRow :=
  (List.range 7).map (fun k => muxRow (bW t) (sibW t k) (curW s t k) (lW t s k)) ++
  ((List.range 7).map (fun k => muxRow (bW t) (curW s t k) (sibW t k) (rW t s k)) ++
  (emitTurboShake12Commit (ndC t s) nodeTag (nodeWords t s) capDomain ++
  (List.range 7).map (fun k => muxRow (aW t) (pw (ndC t s) k) (curW s t k) (nxW t s k))))

def lvlRows (t : Nat) : List SlabAndRow :=
  [boolRow (aW t)] ++ ([boolRow (bW t)] ++ ([hiZeroRow (sibW t 6)] ++
    (sideRows t 0 ++ sideRows t 1)))

def saltWords : List Nat := (List.range 4).map saltW ++ (List.range 7).map (leafW 0)
def bindWords : List Nat := commitPubWords sC ++ (List.range 7).map (leafW 1)

/-- The digest words of side `s` after `d` levels. -/
def topW (s d : Nat) : List Nat := (List.range 7).map (curW s d)

/-! ## The circuit -/

def prefixSpineSlabCircuit (d : Nat) : SlabCircuit where
  numWords := lvBase + lvlW * d
  pubIoWords := topW 0 d ++ topW 1 d ++ commitPubWords bC
  andRows := [hiZeroRow (leafW 0 6)] ++ ([hiZeroRow (leafW 1 6)] ++
    (emitTurboShake12Commit sC saltTag saltWords capDomain ++
    (emitTurboShake12Commit bC bindTag bindWords capDomain ++
    (List.range d).flatMap lvlRows)))

/-! ## Specification -/

def nodeHash (l r : List (BitVec 64)) : List (BitVec 64) := wordHash nodeTag (l ++ r)

/-- One level up: inactive levels pass `cur` through; `b` says `cur` is the right child. -/
def climbStep (a b : Bool) (sib cur : List (BitVec 64)) : List (BitVec 64) :=
  if a then (if b then nodeHash sib cur else nodeHash cur sib) else cur

/-- The root reached from `leaf` by a path listed top level first. -/
def spineRoot : List (Bool × Bool × List (BitVec 64)) → List (BitVec 64) → List (BitVec 64)
  | [], leaf => leaf
  | (a, b, s) :: ps, leaf => climbStep a b s (spineRoot ps leaf)

def bindingTag (salt pre post : List (BitVec 64)) : List (BitVec 64) :=
  wordHash bindTag (wordHash saltTag (salt ++ pre) ++ post)

/-- One hidden leaf changed under `preRoot`, giving `postRoot`, with every sibling on its path
unchanged, and `bind` binds the salted pair of leaves. -/
def FramedLeafTransition (d : Nat) (preRoot postRoot bind : List (BitVec 64)) : Prop :=
  ∃ (ps : List (Bool × Bool × List (BitVec 64))) (pre post salt : List (BitVec 64)),
    ps.length = d ∧ (∀ p ∈ ps, p.2.2.length = 7) ∧ pre.length = 7 ∧ post.length = 7 ∧
    salt.length = 4 ∧ spineRoot ps pre = preRoot ∧ spineRoot ps post = postRoot ∧
    bindingTag salt pre post = bind

/-! ## Decoding a trace -/

def curOf (w : Nat → BitVec 64) (s t : Nat) : List (BitVec 64) :=
  (List.range 7).map fun k => w (curW s t k)

def sibOf (w : Nat → BitVec 64) (t : Nat) : List (BitVec 64) :=
  (List.range 7).map fun k => w (sibW t k)

/-- The path below level `t`, top level first. -/
def pathOf (w : Nat → BitVec 64) (t : Nat) : List (Bool × Bool × List (BitVec 64)) :=
  (List.range t).reverse.map fun u => (bitOf (w (aW u)), bitOf (w (bW u)), sibOf w u)

/-- **One side of one level.** -/
theorem side_step (w : Nat → BitVec 64) (t s : Nat)
    (ha : w (aW t) = 0#64 ∨ w (aW t) = BitVec.allOnes 64)
    (hb : w (bW t) = 0#64 ∨ w (bW t) = BitVec.allOnes 64)
    (h : ∀ r ∈ sideRows t s, r.Sat w) :
    curOf w s (t + 1) =
      climbStep (bitOf (w (aW t))) (bitOf (w (bW t))) (sibOf w t) (curOf w s t) := by
  unfold sideRows at h
  simp only [forall_mem_append', forall_mem_map_range] at h
  obtain ⟨hl, hr, hc, hn⟩ := h
  rcases ha with ha | ha
  · have hp : curOf w s (t + 1) = curOf w s t :=
      List.map_congr_left fun k hk => (muxRow_sel (hn k (List.mem_range.1 hk))).1 ha
    rw [hp, ha]
    rfl
  · have hnode := turboShake12Commit_sound _ _ _ _ w hc
    have hnw : (nodeWords t s).map w =
        ((List.range 7).map fun k => w (lW t s k)) ++ (List.range 7).map fun k => w (rW t s k) := by
      simp only [nodeWords, List.map_append, List.map_map]
      rfl
    have hnx : curOf w s (t + 1) = (commitPubWords (ndC t s)).map w := by
      rw [commitPubWords_eq, List.map_map]
      exact List.map_congr_left fun k hk => (muxRow_sel (hn k (List.mem_range.1 hk))).2 ha
    rw [hnx, hnode, hnw, ha]
    rcases hb with hb | hb
    · have hL : ((List.range 7).map fun k => w (lW t s k)) = curOf w s t :=
        List.map_congr_left fun k hk => (muxRow_sel (hl k (List.mem_range.1 hk))).1 hb
      have hR : ((List.range 7).map fun k => w (rW t s k)) = sibOf w t :=
        List.map_congr_left fun k hk => (muxRow_sel (hr k (List.mem_range.1 hk))).1 hb
      rw [hL, hR, hb]
      rfl
    · have hL : ((List.range 7).map fun k => w (lW t s k)) = sibOf w t :=
        List.map_congr_left fun k hk => (muxRow_sel (hl k (List.mem_range.1 hk))).2 hb
      have hR : ((List.range 7).map fun k => w (rW t s k)) = curOf w s t :=
        List.map_congr_left fun k hk => (muxRow_sel (hr k (List.mem_range.1 hk))).2 hb
      rw [hL, hR, hb]
      rfl

/-- **One level, both sides, one path step.** -/
theorem level_step (w : Nat → BitVec 64) (t : Nat) (h : ∀ r ∈ lvlRows t, r.Sat w) (s : Nat)
    (hs : s = 0 ∨ s = 1) :
    curOf w s (t + 1) =
      climbStep (bitOf (w (aW t))) (bitOf (w (bW t))) (sibOf w t) (curOf w s t) := by
  unfold lvlRows at h
  simp only [forall_mem_append', forall_mem_singleton'] at h
  obtain ⟨ha, hb, -, h0, h1⟩ := h
  rcases hs with rfl | rfl
  · exact side_step w t 0 (boolRow_sat ha) (boolRow_sat hb) h0
  · exact side_step w t 1 (boolRow_sat ha) (boolRow_sat hb) h1

theorem cur_path (w : Nat → BitVec 64) (d : Nat) (h : ∀ t, t < d → ∀ r ∈ lvlRows t, r.Sat w)
    (s : Nat) (hs : s = 0 ∨ s = 1) :
    ∀ t, t ≤ d → curOf w s t = spineRoot (pathOf w t) (curOf w s 0)
  | 0, _ => by simp [pathOf, spineRoot]
  | t + 1, ht => by
    rw [level_step w t (h t (by omega)) s hs, cur_path w d h s hs t (by omega)]
    simp [pathOf, List.range_succ, spineRoot]

theorem pathOf_length (w : Nat → BitVec 64) (t : Nat) : (pathOf w t).length = t := by
  simp [pathOf]

theorem pathOf_sib (w : Nat → BitVec 64) (t : Nat) : ∀ p ∈ pathOf w t, p.2.2.length = 7 := by
  intro p hp
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 hp
  simp [sibOf]

/-! ## Soundness -/

/-- **Soundness of the hidden prefix-spine circuit.** -/
theorem prefixSpineSlabCircuit_sound (d : Nat) (preRoot postRoot bind : List (BitVec 64))
    (hpre : preRoot.length = 7) (hpost : postRoot.length = 7) (w : Nat → BitVec 64)
    (h : (prefixSpineSlabCircuit d).Sat (preRoot ++ postRoot ++ bind) w) :
    FramedLeafTransition d preRoot postRoot bind := by
  rw [sat_iff_pubIo] at h
  obtain ⟨hio, hand, -, -⟩ := h
  simp only [prefixSpineSlabCircuit, List.map_append] at hio
  obtain ⟨h2, hbind⟩ := List.append_inj hio (by simp [hpre, hpost, topW])
  obtain ⟨hpre', hpost'⟩ := List.append_inj h2 (by simp [hpre, topW])
  have hsc : ∀ r ∈ emitTurboShake12Commit sC saltTag saltWords capDomain, r.Sat w :=
    fun r hr => hand r (show r ∈ (prefixSpineSlabCircuit d).andRows from
      List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr)))
  have hbc : ∀ r ∈ emitTurboShake12Commit bC bindTag bindWords capDomain, r.Sat w :=
    fun r hr => hand r (show r ∈ (prefixSpineSlabCircuit d).andRows from
      List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ hr))))
  have hlv : ∀ t, t < d → ∀ r ∈ lvlRows t, r.Sat w := fun t ht r hr =>
    hand r (show r ∈ (prefixSpineSlabCircuit d).andRows from
      List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_flatMap.2 ⟨t, List.mem_range.2 ht, hr⟩)))))
  have hsalt := turboShake12Commit_sound _ _ _ _ w hsc
  have hb := turboShake12Commit_sound _ _ _ _ w hbc
  have hsw : saltWords.map w = ((List.range 4).map fun j => w (saltW j)) ++ curOf w 0 0 := by
    simp only [saltWords, List.map_append, List.map_map]
    rfl
  have hbw : bindWords.map w = (commitPubWords sC).map w ++ curOf w 1 0 := by
    simp only [bindWords, List.map_append, List.map_map]
    rfl
  have htop : ∀ s, (topW s d).map w = curOf w s d := fun s => by
    rw [topW, List.map_map]
    rfl
  refine ⟨pathOf w d, curOf w 0 0, curOf w 1 0, (List.range 4).map fun j => w (saltW j),
    pathOf_length w d, pathOf_sib w d, by simp [curOf], by simp [curOf], by simp, ?_, ?_, ?_⟩
  · rw [hpre', htop, cur_path w d hlv 0 (Or.inl rfl) d (Nat.le_refl _)]
  · rw [hpost', htop, cur_path w d hlv 1 (Or.inr rfl) d (Nat.le_refl _)]
  · rw [hbind, hb, hbw, hsalt, hsw]
    rfl

/-! ## Emission -/

/-- The pinned depth: a hidden prefix of at most 4 bits (16 regions). -/
def prefixSpineDepth : Nat := 4

def prefixSpineSlbc : ByteArray := encodeSlabCircuitSlbc (prefixSpineSlabCircuit prefixSpineDepth)

/-- Write the pinned circuit's `SLBC` bytes to `out`. -/
def emitMain (args : List String) : IO UInt32 := do
  match args with
  | [out] =>
    let c := prefixSpineSlabCircuit prefixSpineDepth
    IO.FS.writeBinFile out prefixSpineSlbc
    IO.println s!"prefix-spine slbc: words {c.numWords} and-rows {c.andRows.length} pub {c.pubIoWords.length}"
    return 0
  | _ =>
    IO.eprintln "usage: OUT.slbc"
    return 2

end PanZk.Bushel.PrefixSpine
