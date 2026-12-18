import PanZk.Authmesh.OnionStampSlabEmit

/-!
# Anonymous-pool note spend (`DRGPOOL4`) as one `SlabCircuit`

A note is a pair of private 256-bit values `(seed, salt)`. One `TurboSHAKE256` call
(12 rounds, domain byte `0x1F`) over `"DRGPOOL4/NOTE/v1" ++ seed ++ salt` yields 64 output bytes:
bytes `0..32` are the leaf digest deposited into the pool, bytes `32..64` are the nullifier
revealed on spend. The pool is a 4-ary Merkle tree of depth `quadDepth = 10` (`4^10` slots) whose
node hash is `TurboSHAKE256` over `"DRGPQN1"` and the four 32-byte children (`135` bytes, one
rate block).

The spend circuit has public words `root (4) ++ nullifier (4) ++ binding (4)`. The `binding`
words occur in no row; they are bound to the proof only as public I/O.

At each level the prover supplies four children and four mask words. Every mask is `0` or
all-ones, the XOR of the four masks is all-ones, and a set mask forces its child to equal the
running digest. Hence some child equals the running digest.

## Soundness

* `hashRows_sound`: the hash gadget's last state is the one-block `TurboSHAKE256` state of the
  message `pfx ++ LE bytes of the message words`.
* `poolSpendCircuit_sat_implies_path`: a satisfying trace has
  `nf = noteNullifier (seedOf w) (saltOf w)`, and its own depth-10 path `pathOf w quadDepth`
  (the steps its masks select) climbs from `noteLeaf (seedOf w) (saltOf w)` to `root`. No hash
  assumption. `poolSpendCircuit_sat_implies_member` is the existential form.
* `poolSpendCircuit_sound`: against any pool with root `poolRoot leaves`, the trace's note has
  nullifier `nf` and its path ends at a slot `j < 4^10` where two of that path's node calls
  collide (`TraceCollision (pathQueries ...)`: the path's node messages and the tree's beside
  them), or the trace's note leaf is the empty leaf, or the slot holds that leaf.
* `member_extract`, `paths_collide_of_ne`: for an explicit path to the root at slot `idx`, a
  leaf other than the one stored at `idx` forces a collision among that path's own calls.
* `poolSpend_distinct_nullifiers_collision`: two different `(seed, salt)` openings of one leaf
  digest are a collision.

## Emission

`encodeSlabCircuitWprg` writes the AND rows in the `WPRG` v1 layout (36-byte header, row
constants, cumulative term offsets, terms). `emitMain` writes `poolSpendWprg`.
-/

namespace PanZk.Pool.PoolSpend

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabKeccak
open PanZk.Authmesh.OnionStamp (boolRow boolRow_sat)

set_option autoImplicit false

/-! ## The one-block hash gadget -/

/-- 325 rows over words `base ..< base + 325`: state 0 pinned to the padded block of
`pfx ++ LE bytes of the words msgWords`, then the 12 rounds. The output state is words
`base + 300 ..< base + 325`. -/
def hashRows (base : Nat) (pfx : List UInt8) (msgWords : List Nat) (domain : UInt8) :
    List SlabAndRow :=
  (List.range 25).map (absorbRow base pfx msgWords domain) ++ emitTurboShake12OneBlock base

/-- **Soundness of the hash gadget**: the last state is the `TurboSHAKE256` state after absorbing
and permuting the single block of `pfx ++ LE bytes of the message words`. -/
theorem hashRows_sound (base : Nat) (pfx : List UInt8) (msgWords : List Nat) (domain : UInt8)
    (w : Nat → BitVec 64) (h : ∀ r ∈ hashRows base pfx msgWords domain, r.Sat w) :
    ∀ m, m < 25 →
      w (base + 300 + m) = turboShakeOut (pfx ++ (msgWords.map w).flatMap le8) domain m := by
  unfold hashRows at h
  rw [forall_mem_append', forall_mem_map_range, turboShake12OneBlock_sat_iff] at h
  obtain ⟨h0, hr⟩ := h
  have h0' : ∀ j, j < 25 →
      w (base + j) = limbOfBytes (padBlockByte (pfx ++ (msgWords.map w).flatMap le8) domain) j :=
    fun j hj => (absorbRow_sat_iff w base pfx msgWords domain j).1 (h0 j hj)
  intro m hm
  have h3 := rounds_of_rel base w hr 12 (Nat.le_refl _) m hm
  have e : base + 25 * 12 + m = base + 300 + m := by omega
  rw [e] at h3
  exact h3.trans (keccakRounds_congr h0' 12 m hm)

/-! ## Constants and word layout -/

/-- `"DRGPOOL4/NOTE/v1"` (`16` bytes). -/
def noteTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x50, 0x4F, 0x4F, 0x4C, 0x34, 0x2F, 0x4E, 0x4F, 0x54, 0x45, 0x2F, 0x76, 0x31]

/-- `"DRGPQN1"` (`7` bytes): a node message is `7 + 128 = 135` bytes, the one-block maximum. -/
def nodeTag : List UInt8 := [0x44, 0x52, 0x47, 0x50, 0x51, 0x4E, 0x31]

/-- `TurboSHAKE256` domain separation byte. -/
def poolDomain : UInt8 := 0x1F

/-- Depth of the 4-ary pool tree (`4^10 = 1,048,576` notes). -/
def quadDepth : Nat := 10

/-- Base words:
  - `0..4`: public pool root
  - `4..8`: public nullifier
  - `8..12`: public claim binding (in no row)
  - `12..16`: private `seed`; `16..20`: private `salt`
  - `20..345`: note hash gadget
  - `345..`: `quadDepth` levels, `345` words each. -/
def ntC : Nat := 20

def noteWords : List Nat := [12, 13, 14, 15, 16, 17, 18, 19]

def lvB (t : Nat) : Nat := 345 + 345 * t

/-- Mask word of position `p` at level `t`. -/
def eW (t p : Nat) : Nat := lvB t + p

/-- Word `k` of child `p` at level `t` (`lvB t + 4 + 4 * p + k`). -/
def cW (t p k : Nat) : Nat := lvB t + 4 + (4 * p + k)

/-- Base of the node hash gadget of level `t`. -/
def ndC (t : Nat) : Nat := lvB t + 20

/-- The 16 child words of level `t`: child 0, 1, 2, 3 in order. -/
def childWords (t : Nat) : List Nat := (List.range 16).map fun i => lvB t + 4 + i

/-- Word `k` of the running digest at level `t`: the leaf at `t = 0`, then node `t - 1`. -/
def curW : Nat → Nat → Nat
  | 0, k => ntC + 300 + k
  | t + 1, k => ndC t + 300 + k

/-! ## Rows -/

/-- Nullifier word `k` (output word `4 + k` of the note hash) equals public word `4 + k`. -/
def nfRow (k : Nat) : SlabAndRow :=
  SlabAndRow.eqLin (SlabLin.word (ntC + 304 + k)) (SlabLin.word (4 + k))

/-- The four masks of level `t` XOR to all-ones. -/
def onehotRow (t : Nat) : SlabAndRow :=
  SlabAndRow.eqLin
    ((((SlabLin.word (eW t 0)).xor (SlabLin.word (eW t 1))).xor (SlabLin.word (eW t 2))).xor
      (SlabLin.word (eW t 3)))
    (SlabLin.const (BitVec.allOnes 64))

/-- `mask p &&& (child p word k ^^^ running digest word k) = 0`. -/
def selRow (t p k : Nat) : SlabAndRow :=
  ⟨SlabLin.word (eW t p), (SlabLin.word (cW t p k)).xor (SlabLin.word (curW t k)), SlabLin.zero⟩

def selRows (t : Nat) : List SlabAndRow :=
  (List.range 4).flatMap fun p => (List.range 4).map (selRow t p)

def lvlRows (t : Nat) : List SlabAndRow :=
  (List.range 4).map (fun p => boolRow (eW t p)) ++
  ([onehotRow t] ++
  (selRows t ++
  hashRows (ndC t) nodeTag (childWords t) poolDomain))

/-- Top of the path equals public root word `k`. -/
def rootRow (k : Nat) : SlabAndRow :=
  SlabAndRow.eqLin (SlabLin.word (curW quadDepth k)) (SlabLin.word k)

/-! ## The circuit -/

/-- The pool spend circuit (`3,795` words, `3,793` AND rows, `12` public words
`root ++ nullifier ++ binding`). -/
def poolSpendCircuit : SlabCircuit where
  numWords := 345 + 345 * quadDepth
  pubIoWords := List.range 12
  andRows :=
    hashRows ntC noteTag noteWords poolDomain ++
    ((List.range 4).map nfRow ++
    ((List.range quadDepth).flatMap lvlRows ++
    (List.range 4).map rootRow))

/-! ## Specification -/

/-- Word `m` of the `TurboSHAKE256` state after the single block of `tag ++ LE bytes of ws`. For
`tag.length + 8 * ws.length ≤ 135` and `m < 17` it is output word `m` of `TurboSHAKE256`. -/
def hashOut (tag : List UInt8) (ws : List (BitVec 64)) (m : Nat) : BitVec 64 :=
  turboShakeOut (tag ++ ws.flatMap le8) poolDomain m

/-- Output bytes `0..32` as 4 little-endian words. -/
def hash32Lo (tag : List UInt8) (ws : List (BitVec 64)) : List (BitVec 64) :=
  [hashOut tag ws 0, hashOut tag ws 1, hashOut tag ws 2, hashOut tag ws 3]

/-- Output bytes `32..64` as 4 little-endian words. -/
def hash32Hi (tag : List UInt8) (ws : List (BitVec 64)) : List (BitVec 64) :=
  [hashOut tag ws 4, hashOut tag ws 5, hashOut tag ws 6, hashOut tag ws 7]

/-- The leaf digest of a note. -/
def noteLeaf (seed salt : List (BitVec 64)) : List (BitVec 64) :=
  hash32Lo noteTag (seed ++ salt)

/-- The nullifier of a note. -/
def noteNullifier (seed salt : List (BitVec 64)) : List (BitVec 64) :=
  hash32Hi noteTag (seed ++ salt)

/-- The digest of a node with children `c0 c1 c2 c3`. -/
def quadNode (c0 c1 c2 c3 : List (BitVec 64)) : List (BitVec 64) :=
  hash32Lo nodeTag (c0 ++ (c1 ++ (c2 ++ c3)))

/-- One step of a path: the position `p < 4` of the running digest among the four children and
the three sibling digests in order. -/
abbrev QuadStep := Nat × List (BitVec 64) × List (BitVec 64) × List (BitVec 64)

abbrev StepWF (s : QuadStep) : Prop :=
  s.1 < 4 ∧ s.2.1.length = 4 ∧ s.2.2.1.length = 4 ∧ s.2.2.2.length = 4

/-- The parent digest: `cur` inserted at position `s.1` among the siblings. -/
def climb (s : QuadStep) (cur : List (BitVec 64)) : List (BitVec 64) :=
  if s.1 = 0 then quadNode cur s.2.1 s.2.2.1 s.2.2.2
  else if s.1 = 1 then quadNode s.2.1 cur s.2.2.1 s.2.2.2
  else if s.1 = 2 then quadNode s.2.1 s.2.2.1 cur s.2.2.2
  else quadNode s.2.1 s.2.2.1 s.2.2.2 cur

/-- Fold a path (top level first) from `leaf`. -/
def pathRoot : List QuadStep → List (BitVec 64) → List (BitVec 64)
  | [], leaf => leaf
  | s :: ps, leaf => climb s (pathRoot ps leaf)

/-- `leaf` has a depth-`quadDepth` path reaching `root`. -/
def QuadMember (root leaf : List (BitVec 64)) : Prop :=
  ∃ ps : List QuadStep,
    ps.length = quadDepth ∧ (∀ s ∈ ps, StepWF s) ∧ pathRoot ps leaf = root

/-! ## Row lemmas -/

theorem list4_congr {α : Type} {a b c d a' b' c' d' : α}
    (h0 : a = a') (h1 : b = b') (h2 : c = c') (h3 : d = d') : [a, b, c, d] = [a', b', c', d'] := by
  rw [h0, h1, h2, h3]

theorem eqWord_sat_iff (w : Nat → BitVec 64) (a b : Nat) :
    (SlabAndRow.eqLin (SlabLin.word a) (SlabLin.word b)).Sat w ↔ w a = w b := by
  rw [eqLin_sat_iff, eval_word, eval_word]

theorem onehotRow_sat_iff (w : Nat → BitVec 64) (t : Nat) :
    (onehotRow t).Sat w ↔
      w (eW t 0) ^^^ w (eW t 1) ^^^ w (eW t 2) ^^^ w (eW t 3) = BitVec.allOnes 64 := by
  unfold onehotRow
  rw [eqLin_sat_iff]
  simp only [eval_xor, eval_word, eval_const]

theorem selRow_sel {w : Nat → BitVec 64} {t p k : Nat} (h : (selRow t p k).Sat w)
    (hm : w (eW t p) = BitVec.allOnes 64) : w (cW t p k) = w (curW t k) := by
  unfold selRow at h
  rw [andZero_sat_iff] at h
  simp only [eval_xor, eval_word] at h
  rw [hm, BitVec.allOnes_and, BitVec.xor_eq_zero_iff] at h
  exact h

/-- Four masks in `{0, allOnes}` that XOR to all-ones: one of them is all-ones. -/
theorem onehot_some {a b c d : BitVec 64}
    (ha : a = 0#64 ∨ a = BitVec.allOnes 64) (hb : b = 0#64 ∨ b = BitVec.allOnes 64)
    (hc : c = 0#64 ∨ c = BitVec.allOnes 64) (hd : d = 0#64 ∨ d = BitVec.allOnes 64)
    (h : a ^^^ b ^^^ c ^^^ d = BitVec.allOnes 64) :
    a = BitVec.allOnes 64 ∨ b = BitVec.allOnes 64 ∨ c = BitVec.allOnes 64 ∨
      d = BitVec.allOnes 64 := by
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · rcases hc with hc | hc
      · rcases hd with hd | hd
        · rw [ha, hb, hc, hd] at h
          exact absurd h (by decide)
        · exact Or.inr (Or.inr (Or.inr hd))
      · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inl hb)
  · exact Or.inl ha

theorem climb_zero (a b c cur : List (BitVec 64)) :
    climb (0, a, b, c) cur = quadNode cur a b c := rfl

theorem climb_one (a b c cur : List (BitVec 64)) :
    climb (1, a, b, c) cur = quadNode a cur b c := rfl

theorem climb_two (a b c cur : List (BitVec 64)) :
    climb (2, a, b, c) cur = quadNode a b cur c := rfl

theorem climb_three (a b c cur : List (BitVec 64)) :
    climb (3, a, b, c) cur = quadNode a b c cur := rfl

/-! ## Decoding a trace -/

def curOf (w : Nat → BitVec 64) (t : Nat) : List (BitVec 64) :=
  [w (curW t 0), w (curW t 1), w (curW t 2), w (curW t 3)]

def childOf (w : Nat → BitVec 64) (t p : Nat) : List (BitVec 64) :=
  [w (cW t p 0), w (cW t p 1), w (cW t p 2), w (cW t p 3)]

def seedOf (w : Nat → BitVec 64) : List (BitVec 64) := [w 12, w 13, w 14, w 15]

def saltOf (w : Nat → BitVec 64) : List (BitVec 64) := [w 16, w 17, w 18, w 19]

theorem childWords_map (w : Nat → BitVec 64) (t : Nat) :
    (childWords t).map w =
      childOf w t 0 ++ (childOf w t 1 ++ (childOf w t 2 ++ childOf w t 3)) := rfl

/-- The node digest of level `t` is the node hash of its four children. -/
theorem level_node (w : Nat → BitVec 64) (t : Nat)
    (hc : ∀ r ∈ hashRows (ndC t) nodeTag (childWords t) poolDomain, r.Sat w) :
    curOf w (t + 1) =
      quadNode (childOf w t 0) (childOf w t 1) (childOf w t 2) (childOf w t 3) := by
  have hn := hashRows_sound _ _ _ _ w hc
  have h1 : curOf w (t + 1) = hash32Lo nodeTag ((childWords t).map w) :=
    list4_congr (hn 0 (by decide)) (hn 1 (by decide)) (hn 2 (by decide)) (hn 3 (by decide))
  exact h1.trans (congrArg (hash32Lo nodeTag) (childWords_map w t))

/-- The step the trace takes at level `t`: the position is the first set mask, the siblings are
the other three children, in order. -/
def stepOf (w : Nat → BitVec 64) (t : Nat) : QuadStep :=
  if w (eW t 0) = BitVec.allOnes 64 then (0, childOf w t 1, childOf w t 2, childOf w t 3)
  else if w (eW t 1) = BitVec.allOnes 64 then (1, childOf w t 0, childOf w t 2, childOf w t 3)
  else if w (eW t 2) = BitVec.allOnes 64 then (2, childOf w t 0, childOf w t 1, childOf w t 3)
  else (3, childOf w t 0, childOf w t 1, childOf w t 2)

/-- The trace's path over its first `t` levels, top level first. -/
def pathOf (w : Nat → BitVec 64) : Nat → List QuadStep
  | 0 => []
  | t + 1 => stepOf w t :: pathOf w t

/-- One level: the next digest is the parent of the running digest along the trace's step. -/
theorem level_step (w : Nat → BitVec 64) (t : Nat) (h : ∀ r ∈ lvlRows t, r.Sat w) :
    StepWF (stepOf w t) ∧ curOf w (t + 1) = climb (stepOf w t) (curOf w t) := by
  unfold lvlRows at h
  simp only [forall_mem_append', forall_mem_singleton', forall_mem_map_range] at h
  obtain ⟨hb, ho, hs, hc⟩ := h
  have hcur := level_node w t hc
  have hsel : ∀ p, p < 4 → ∀ k, k < 4 → (selRow t p k).Sat w := fun p hp k hk =>
    hs (selRow t p k) (List.mem_flatMap.2 ⟨p, List.mem_range.2 hp,
      List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩⟩)
  have hch : ∀ p, p < 4 → w (eW t p) = BitVec.allOnes 64 → childOf w t p = curOf w t :=
    fun p hp hm =>
      list4_congr (selRow_sel (hsel p hp 0 (by decide)) hm)
        (selRow_sel (hsel p hp 1 (by decide)) hm) (selRow_sel (hsel p hp 2 (by decide)) hm)
        (selRow_sel (hsel p hp 3 (by decide)) hm)
  have hsome := onehot_some (boolRow_sat (hb 0 (by decide))) (boolRow_sat (hb 1 (by decide)))
    (boolRow_sat (hb 2 (by decide))) (boolRow_sat (hb 3 (by decide)))
    ((onehotRow_sat_iff w t).1 ho)
  unfold stepOf
  by_cases e0 : w (eW t 0) = BitVec.allOnes 64
  · rw [ite_eq_left e0]
    refine ⟨⟨(by decide : (0 : Nat) < 4), rfl, rfl, rfl⟩, ?_⟩
    exact hcur.trans ((congrArg
      (fun c => quadNode c (childOf w t 1) (childOf w t 2) (childOf w t 3))
      (hch 0 (by decide) e0)).trans (climb_zero _ _ _ _).symm)
  rw [ite_eq_right e0]
  by_cases e1 : w (eW t 1) = BitVec.allOnes 64
  · rw [ite_eq_left e1]
    refine ⟨⟨(by decide : (1 : Nat) < 4), rfl, rfl, rfl⟩, ?_⟩
    exact hcur.trans ((congrArg
      (fun c => quadNode (childOf w t 0) c (childOf w t 2) (childOf w t 3))
      (hch 1 (by decide) e1)).trans (climb_one _ _ _ _).symm)
  rw [ite_eq_right e1]
  by_cases e2 : w (eW t 2) = BitVec.allOnes 64
  · rw [ite_eq_left e2]
    refine ⟨⟨(by decide : (2 : Nat) < 4), rfl, rfl, rfl⟩, ?_⟩
    exact hcur.trans ((congrArg
      (fun c => quadNode (childOf w t 0) (childOf w t 1) c (childOf w t 3))
      (hch 2 (by decide) e2)).trans (climb_two _ _ _ _).symm)
  rw [ite_eq_right e2]
  have e3 : w (eW t 3) = BitVec.allOnes 64 := by
    rcases hsome with h0 | h1 | h2 | h3
    · exact absurd h0 e0
    · exact absurd h1 e1
    · exact absurd h2 e2
    · exact h3
  refine ⟨⟨(by decide : (3 : Nat) < 4), rfl, rfl, rfl⟩, ?_⟩
  exact hcur.trans ((congrArg
    (fun c => quadNode (childOf w t 0) (childOf w t 1) (childOf w t 2) c)
    (hch 3 (by decide) e3)).trans (climb_three _ _ _ _).symm)

/-- The running digest of level `t` is the trace's path over its first `t` levels applied to
the leaf digest. -/
theorem cur_path (w : Nat → BitVec 64)
    (h : ∀ t, t < quadDepth → ∀ r ∈ lvlRows t, r.Sat w) :
    ∀ t, t ≤ quadDepth →
      (pathOf w t).length = t ∧ (∀ s ∈ pathOf w t, StepWF s) ∧
        curOf w t = pathRoot (pathOf w t) (curOf w 0)
  | 0, _ => ⟨rfl, (fun _ hs => by simp [pathOf] at hs), rfl⟩
  | t + 1, ht => by
    obtain ⟨hlen, hwf, hcur⟩ := cur_path w h t (by omega)
    obtain ⟨hs, hstep⟩ := level_step w t (h t (by omega))
    refine ⟨by simp [pathOf, hlen], ?_, hstep.trans (congrArg (climb (stepOf w t)) hcur)⟩
    intro s' hs'
    rcases List.mem_cons.1 hs' with e | hs'
    · rw [e]
      exact hs
    · exact hwf s' hs'

/-! ## Circuit soundness -/

/-- **Circuit soundness with the trace's note and path named (no hash assumption).** A satisfying
trace on `root ++ nf ++ binding` has `nf = noteNullifier (seedOf w) (saltOf w)`, and its own
path `pathOf w quadDepth` (the steps its masks select) climbs from
`noteLeaf (seedOf w) (saltOf w)` to `root`. -/
theorem poolSpendCircuit_sat_implies_path
    (root nf binding : List (BitVec 64))
    (hroot : root.length = 4) (hnf : nf.length = 4) (_hbinding : binding.length = 4)
    (w : Nat → BitVec 64)
    (h : poolSpendCircuit.Sat (root ++ nf ++ binding) w) :
    nf = noteNullifier (seedOf w) (saltOf w) ∧ (pathOf w quadDepth).length = quadDepth ∧
      (∀ s ∈ pathOf w quadDepth, StepWF s) ∧
      pathRoot (pathOf w quadDepth) (noteLeaf (seedOf w) (saltOf w)) = root := by
  rw [sat_iff_pubIo] at h
  obtain ⟨hio, hand, -, -⟩ := h
  have hio' : root ++ nf ++ binding =
      [w 0, w 1, w 2, w 3] ++ [w 4, w 5, w 6, w 7] ++ [w 8, w 9, w 10, w 11] := hio
  obtain ⟨hpre, -⟩ := List.append_inj hio' (by simp [hroot, hnf])
  obtain ⟨hroot_eq, hnf_eq⟩ := List.append_inj hpre hroot
  simp only [poolSpendCircuit, SlabCircuit.allAndRows, List.flatMap_nil, List.nil_append,
    forall_mem_append', forall_mem_map_range] at hand
  obtain ⟨hnote, hnfrows, hlvl, htop_rows⟩ := hand
  have hn := hashRows_sound _ _ _ _ w hnote
  have hmsg : noteWords.map w = seedOf w ++ saltOf w := rfl
  have hl0 : curOf w 0 = hash32Lo noteTag (noteWords.map w) :=
    list4_congr (hn 0 (by decide)) (hn 1 (by decide)) (hn 2 (by decide)) (hn 3 (by decide))
  have hleaf : curOf w 0 = noteLeaf (seedOf w) (saltOf w) :=
    hl0.trans (congrArg (hash32Lo noteTag) hmsg)
  have n0 : w 4 = hashOut noteTag (noteWords.map w) 4 :=
    ((eqWord_sat_iff w _ _).1 (hnfrows 0 (by decide))).symm.trans (hn 4 (by decide))
  have n1 : w 5 = hashOut noteTag (noteWords.map w) 5 :=
    ((eqWord_sat_iff w _ _).1 (hnfrows 1 (by decide))).symm.trans (hn 5 (by decide))
  have n2 : w 6 = hashOut noteTag (noteWords.map w) 6 :=
    ((eqWord_sat_iff w _ _).1 (hnfrows 2 (by decide))).symm.trans (hn 6 (by decide))
  have n3 : w 7 = hashOut noteTag (noteWords.map w) 7 :=
    ((eqWord_sat_iff w _ _).1 (hnfrows 3 (by decide))).symm.trans (hn 7 (by decide))
  have hnull : nf = noteNullifier (seedOf w) (saltOf w) :=
    hnf_eq.trans ((list4_congr n0 n1 n2 n3).trans (congrArg (hash32Hi noteTag) hmsg))
  have hlv : ∀ t, t < quadDepth → ∀ r ∈ lvlRows t, r.Sat w := fun t ht r hr =>
    hlvl r (List.mem_flatMap.2 ⟨t, List.mem_range.2 ht, hr⟩)
  have htop : curOf w quadDepth = root :=
    (list4_congr ((eqWord_sat_iff w _ _).1 (htop_rows 0 (by decide)))
      ((eqWord_sat_iff w _ _).1 (htop_rows 1 (by decide)))
      ((eqWord_sat_iff w _ _).1 (htop_rows 2 (by decide)))
      ((eqWord_sat_iff w _ _).1 (htop_rows 3 (by decide)))).trans hroot_eq.symm
  obtain ⟨hlen, hwf, hcur⟩ := cur_path w hlv quadDepth (Nat.le_refl _)
  exact ⟨hnull, hlen, hwf,
    (congrArg (pathRoot (pathOf w quadDepth)) hleaf).symm.trans (hcur.symm.trans htop)⟩

/-- **Circuit soundness (no hash assumption).** A satisfying trace on
`root ++ nf ++ binding` yields a note `(seed, salt)` whose nullifier is `nf` and whose leaf
digest has a depth-`quadDepth` path to `root`. -/
theorem poolSpendCircuit_sat_implies_member
    (root nf binding : List (BitVec 64))
    (hroot : root.length = 4) (hnf : nf.length = 4) (hbinding : binding.length = 4)
    (w : Nat → BitVec 64)
    (h : poolSpendCircuit.Sat (root ++ nf ++ binding) w) :
    ∃ seed salt : List (BitVec 64), seed.length = 4 ∧ salt.length = 4 ∧
      nf = noteNullifier seed salt ∧ QuadMember root (noteLeaf seed salt) := by
  obtain ⟨hnull, hlen, hwf, hpath⟩ :=
    poolSpendCircuit_sat_implies_path root nf binding hroot hnf hbinding w h
  exact ⟨seedOf w, saltOf w, rfl, rfl, hnull, pathOf w quadDepth, hlen, hwf, hpath⟩

/-! ## Pool soundness -/

/-- One sponge call: the domain tag and the word message it absorbs. -/
abbrev SpongeQuery := List UInt8 × List (BitVec 64)

/-- A collision of the 256-bit truncation of one-block `TurboSHAKE256` **between two of the listed
sponge calls** `qs`: two distinct word messages under one tag, each fitting one rate block, with
equal 4-word digests, both drawn from `qs`.

The pair is taken from the finite list `qs` and never from the whole message space, so the
predicate is false whenever the listed calls have pairwise distinct digests. In particular a
counting argument over the message space does not prove it (`not_traceCollision_nil`,
`not_traceCollision_singleton`). -/
def TraceCollision (qs : List SpongeQuery) : Prop :=
  ∃ (tag : List UInt8) (a b : List (BitVec 64)),
    (tag, a) ∈ qs ∧ (tag, b) ∈ qs ∧
    tag.length + 8 * a.length ≤ 135 ∧ tag.length + 8 * b.length ≤ 135 ∧
      a ≠ b ∧ hash32Lo tag a = hash32Lo tag b

theorem TraceCollision.mono {qs qs' : List SpongeQuery} (hsub : ∀ q ∈ qs, q ∈ qs')
    (h : TraceCollision qs) : TraceCollision qs' := by
  obtain ⟨tag, a, b, ha, hb, la, lb, hne, heq⟩ := h
  exact ⟨tag, a, b, hsub _ ha, hsub _ hb, la, lb, hne, heq⟩

/-- Two explicit calls under one tag with distinct messages and equal digests. -/
theorem TraceCollision.pair {tag : List UInt8} {a b : List (BitVec 64)}
    (la : tag.length + 8 * a.length ≤ 135) (lb : tag.length + 8 * b.length ≤ 135)
    (hne : a ≠ b) (heq : hash32Lo tag a = hash32Lo tag b) :
    TraceCollision [(tag, a), (tag, b)] :=
  ⟨tag, a, b, List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..), la, lb,
    hne, heq⟩

theorem not_traceCollision_nil : ¬ TraceCollision [] := by
  rintro ⟨_, _, _, ha, -⟩
  exact nomatch ha

theorem not_traceCollision_singleton (q : SpongeQuery) : ¬ TraceCollision [q] := by
  rintro ⟨tag, a, b, ha, hb, -, -, hne, -⟩
  rw [List.mem_singleton] at ha hb
  exact hne (congrArg Prod.snd (ha.trans hb.symm))

/-- A pair collision is exactly a distinct pair with equal digests: nothing else proves it. -/
theorem traceCollision_pair_iff (tag : List UInt8) (a b : List (BitVec 64)) :
    TraceCollision [(tag, a), (tag, b)] ↔
      tag.length + 8 * a.length ≤ 135 ∧ tag.length + 8 * b.length ≤ 135 ∧ a ≠ b ∧
        hash32Lo tag a = hash32Lo tag b := by
  constructor
  · rintro ⟨t, x, y, hx, hy, lx, ly, hne, heq⟩
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx hy
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact absurd rfl hne
    · exact ⟨lx, ly, hne, heq⟩
    · exact ⟨ly, lx, fun e => hne e.symm, heq.symm⟩
    · exact absurd rfl hne
  · rintro ⟨la, lb, hne, heq⟩
    exact TraceCollision.pair la lb hne heq

def emptyLeaf : List (BitVec 64) := List.replicate 4 0#64

/-- Node `j` at height `k` of the 4-ary tree over the leaves `lf`. -/
def treeNode (lf : Nat → List (BitVec 64)) : Nat → Nat → List (BitVec 64)
  | 0, j => lf j
  | k + 1, j =>
    quadNode (treeNode lf k (4 * j)) (treeNode lf k (4 * j + 1)) (treeNode lf k (4 * j + 2))
      (treeNode lf k (4 * j + 3))

/-- The leaf index a path from node `j` descends to. -/
def pathIdx : List QuadStep → Nat → Nat
  | [], j => j
  | s :: ps, j => pathIdx ps (4 * j + s.1)

/-- A pool: `some leaf` at an occupied slot, `none` at an empty slot. -/
abbrev Pool := Nat → Option (List (BitVec 64))

def poolLeaf (leaves : Pool) (j : Nat) : List (BitVec 64) :=
  match leaves j with
  | none => emptyLeaf
  | some d => d

/-- The root of the depth-`quadDepth` tree over the pool's `4 ^ quadDepth` slots. -/
def poolRoot (leaves : Pool) : List (BitVec 64) :=
  treeNode (poolLeaf leaves) quadDepth 0

theorem climb_length (s : QuadStep) (cur : List (BitVec 64)) : (climb s cur).length = 4 := by
  unfold climb
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · rfl

theorem pathRoot_length (ps : List QuadStep) (L : List (BitVec 64)) (hL : L.length = 4) :
    (pathRoot ps L).length = 4 := by
  cases ps with
  | nil => exact hL
  | cons s ps => exact climb_length _ _

theorem treeNode_length (lf : Nat → List (BitVec 64)) (hlf : ∀ j, (lf j).length = 4) :
    ∀ k j, (treeNode lf k j).length = 4
  | 0, j => hlf j
  | _ + 1, _ => rfl

theorem poolLeaf_length (leaves : Pool) (hleaves : ∀ j d, leaves j = some d → d.length = 4)
    (j : Nat) : (poolLeaf leaves j).length = 4 := by
  unfold poolLeaf
  cases hj : leaves j with
  | none => rfl
  | some d => exact hleaves j d hj

theorem pathIdx_lt : ∀ (ps : List QuadStep) (j : Nat), (∀ s ∈ ps, StepWF s) →
    pathIdx ps j < (j + 1) * 4 ^ ps.length
  | [], j, _ => by simp [pathIdx]
  | s :: ps, j, h => by
    have hs : s.1 < 4 := (h s (List.mem_cons_self ..)).1
    have h1 := pathIdx_lt ps (4 * j + s.1) (fun s' hs' => h s' (List.mem_cons_of_mem _ hs'))
    have h2 : (4 * j + s.1 + 1) * 4 ^ ps.length ≤ (j + 1) * 4 ^ (ps.length + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (4 ^ ps.length) 4, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    show pathIdx ps (4 * j + s.1) < (j + 1) * 4 ^ (ps.length + 1)
    exact Nat.lt_of_lt_of_le h1 h2

/-- The message a node call absorbs: its four children in order. -/
def nodeMsg (c0 c1 c2 c3 : List (BitVec 64)) : List (BitVec 64) := c0 ++ (c1 ++ (c2 ++ c3))

/-- The node message of one path step: `cur` inserted at position `s.1` among the siblings. -/
def climbMsg (s : QuadStep) (cur : List (BitVec 64)) : List (BitVec 64) :=
  if s.1 = 0 then nodeMsg cur s.2.1 s.2.2.1 s.2.2.2
  else if s.1 = 1 then nodeMsg s.2.1 cur s.2.2.1 s.2.2.2
  else if s.1 = 2 then nodeMsg s.2.1 s.2.2.1 cur s.2.2.2
  else nodeMsg s.2.1 s.2.2.1 s.2.2.2 cur

/-- The node calls made when a path `ps` from `L` is checked against node `j` of the tree over
`lf`: at each level, the call the path makes and the call the tree makes at the node the path
claims to reach. `2 * ps.length` calls. -/
def pathQueries (lf : Nat → List (BitVec 64)) :
    List QuadStep → List (BitVec 64) → Nat → List SpongeQuery
  | [], _, _ => []
  | s :: ps, L, j =>
    [(nodeTag, climbMsg s (pathRoot ps L)),
     (nodeTag, nodeMsg (treeNode lf ps.length (4 * j)) (treeNode lf ps.length (4 * j + 1))
       (treeNode lf ps.length (4 * j + 2)) (treeNode lf ps.length (4 * j + 3)))] ++
      pathQueries lf ps L (4 * j + s.1)

theorem pathQueries_length (lf : Nat → List (BitVec 64)) :
    ∀ (ps : List QuadStep) (L : List (BitVec 64)) (j : Nat),
      (pathQueries lf ps L j).length = 2 * ps.length
  | [], _, _ => rfl
  | s :: ps, L, j => by
    simp only [pathQueries, List.length_append, List.length_cons, List.length_nil,
      pathQueries_length lf ps L (4 * j + s.1)]
    omega

theorem node_msg_bound {a0 a1 a2 a3 : List (BitVec 64)}
    (h0 : a0.length = 4) (h1 : a1.length = 4) (h2 : a2.length = 4) (h3 : a3.length = 4) :
    nodeTag.length + 8 * (a0 ++ (a1 ++ (a2 ++ a3))).length ≤ 135 := by
  have t : nodeTag.length = 7 := rfl
  simp only [List.length_append]
  omega

/-- Equal node digests have equal children, or the two node calls collide. -/
theorem quadNode_inj_or {a0 a1 a2 a3 b0 b1 b2 b3 : List (BitVec 64)}
    (ha : a0.length = 4 ∧ a1.length = 4 ∧ a2.length = 4 ∧ a3.length = 4)
    (hb : b0.length = 4 ∧ b1.length = 4 ∧ b2.length = 4 ∧ b3.length = 4)
    (h : quadNode a0 a1 a2 a3 = quadNode b0 b1 b2 b3) :
    TraceCollision [(nodeTag, nodeMsg a0 a1 a2 a3), (nodeTag, nodeMsg b0 b1 b2 b3)] ∨
      (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3) := by
  by_cases heq : a0 ++ (a1 ++ (a2 ++ a3)) = b0 ++ (b1 ++ (b2 ++ b3))
  · obtain ⟨e0, r0⟩ := List.append_inj heq (ha.1.trans hb.1.symm)
    obtain ⟨e1, r1⟩ := List.append_inj r0 (ha.2.1.trans hb.2.1.symm)
    obtain ⟨e2, e3⟩ := List.append_inj r1 (ha.2.2.1.trans hb.2.2.1.symm)
    exact Or.inr ⟨e0, e1, e2, e3⟩
  · exact Or.inl (TraceCollision.pair
      (node_msg_bound ha.1 ha.2.1 ha.2.2.1 ha.2.2.2) (node_msg_bound hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)
      heq h)

/-- A path from `L` to node `j` of the tree ends at the leaf slot `pathIdx ps j`, or two of the
node calls of the check collide. -/
theorem pathRoot_extract (lf : Nat → List (BitVec 64)) (hlf : ∀ j, (lf j).length = 4) :
    ∀ (ps : List QuadStep) (L : List (BitVec 64)) (j : Nat),
      L.length = 4 → (∀ s ∈ ps, StepWF s) → pathRoot ps L = treeNode lf ps.length j →
      TraceCollision (pathQueries lf ps L j) ∨ L = lf (pathIdx ps j)
  | [], _, _, _, _, h => Or.inr h
  | (p, s0, s1, s2) :: ps, L, j, hL, hs, h => by
    have hwf : StepWF (p, s0, s1, s2) := hs _ (List.mem_cons_self ..)
    have hp : p < 4 := hwf.1
    have h0 : s0.length = 4 := hwf.2.1
    have h1 : s1.length = 4 := hwf.2.2.1
    have h2 : s2.length = 4 := hwf.2.2.2
    have hps : ∀ s ∈ ps, StepWF s := fun s hs' => hs s (List.mem_cons_of_mem _ hs')
    have hX := pathRoot_length ps L hL
    have hT := treeNode_length lf hlf ps.length
    have hhead : ∀ {m : List (BitVec 64)}, m = climbMsg (p, s0, s1, s2) (pathRoot ps L) →
        TraceCollision [(nodeTag, m),
          (nodeTag, nodeMsg (treeNode lf ps.length (4 * j)) (treeNode lf ps.length (4 * j + 1))
            (treeNode lf ps.length (4 * j + 2)) (treeNode lf ps.length (4 * j + 3)))] →
        TraceCollision (pathQueries lf ((p, s0, s1, s2) :: ps) L j) := fun hm hc => by
      subst hm
      exact hc.mono fun q hq => List.mem_append_left _ hq
    have htail : TraceCollision (pathQueries lf ps L (4 * j + p)) ∨
          L = lf (pathIdx ps (4 * j + p)) →
        TraceCollision (pathQueries lf ((p, s0, s1, s2) :: ps) L j) ∨
          L = lf (pathIdx ((p, s0, s1, s2) :: ps) j) := fun r =>
      r.imp (fun hc => hc.mono fun q hq => List.mem_append_right _ hq) id
    have hp' : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
    rcases hp' with rfl | rfl | rfl | rfl
    · have h' : quadNode (pathRoot ps L) s0 s1 s2 =
          quadNode (treeNode lf ps.length (4 * j)) (treeNode lf ps.length (4 * j + 1))
            (treeNode lf ps.length (4 * j + 2)) (treeNode lf ps.length (4 * j + 3)) := h
      rcases quadNode_inj_or ⟨hX, h0, h1, h2⟩ ⟨hT _, hT _, hT _, hT _⟩ h' with hc | ⟨e, -, -, -⟩
      · exact Or.inl (hhead rfl hc)
      · exact htail (pathRoot_extract lf hlf ps L (4 * j + 0) hL hps e)
    · have h' : quadNode s0 (pathRoot ps L) s1 s2 =
          quadNode (treeNode lf ps.length (4 * j)) (treeNode lf ps.length (4 * j + 1))
            (treeNode lf ps.length (4 * j + 2)) (treeNode lf ps.length (4 * j + 3)) := h
      rcases quadNode_inj_or ⟨h0, hX, h1, h2⟩ ⟨hT _, hT _, hT _, hT _⟩ h' with hc | ⟨-, e, -, -⟩
      · exact Or.inl (hhead rfl hc)
      · exact htail (pathRoot_extract lf hlf ps L (4 * j + 1) hL hps e)
    · have h' : quadNode s0 s1 (pathRoot ps L) s2 =
          quadNode (treeNode lf ps.length (4 * j)) (treeNode lf ps.length (4 * j + 1))
            (treeNode lf ps.length (4 * j + 2)) (treeNode lf ps.length (4 * j + 3)) := h
      rcases quadNode_inj_or ⟨h0, h1, hX, h2⟩ ⟨hT _, hT _, hT _, hT _⟩ h' with hc | ⟨-, -, e, -⟩
      · exact Or.inl (hhead rfl hc)
      · exact htail (pathRoot_extract lf hlf ps L (4 * j + 2) hL hps e)
    · have h' : quadNode s0 s1 s2 (pathRoot ps L) =
          quadNode (treeNode lf ps.length (4 * j)) (treeNode lf ps.length (4 * j + 1))
            (treeNode lf ps.length (4 * j + 2)) (treeNode lf ps.length (4 * j + 3)) := h
      rcases quadNode_inj_or ⟨h0, h1, h2, hX⟩ ⟨hT _, hT _, hT _, hT _⟩ h' with hc | ⟨-, -, -, e⟩
      · exact Or.inl (hhead rfl hc)
      · exact htail (pathRoot_extract lf hlf ps L (4 * j + 3) hL hps e)

/-- A depth-`d` path `ps` from `L` reaching the root of the tree over `lf` at slot `idx` either
has two colliding calls among its own `2 * d` node calls (`pathQueries lf ps L 0`), or `L` is the
leaf stored at `idx`. -/
theorem member_extract (lf : Nat → List (BitVec 64)) (hlf : ∀ j, (lf j).length = 4)
    {d : Nat} {L : List (BitVec 64)} {idx : Nat} (hL : L.length = 4)
    (ps : List QuadStep) (hlen : ps.length = d) (hwf : ∀ s ∈ ps, StepWF s)
    (hroot : pathRoot ps L = treeNode lf d 0) (hidx : pathIdx ps 0 = idx) :
    TraceCollision (pathQueries lf ps L 0) ∨ L = lf idx := by
  have hroot' : pathRoot ps L = treeNode lf ps.length 0 :=
    hroot.trans (congrArg (fun k => treeNode lf k 0) hlen.symm)
  rcases pathRoot_extract lf hlf ps L 0 hL hwf hroot' with hc | hl
  · exact Or.inl hc
  · exact Or.inr (hidx ▸ hl)

/-- If `L` is not the leaf stored at `idx`, then every depth-`d` path from `L` that reaches the
root at `idx` has two colliding calls among its own node calls. -/
theorem paths_collide_of_ne (lf : Nat → List (BitVec 64)) (hlf : ∀ j, (lf j).length = 4)
    {d : Nat} {L : List (BitVec 64)} {idx : Nat} (hL : L.length = 4) (hne : L ≠ lf idx) :
    ∀ ps : List QuadStep, ps.length = d → (∀ s ∈ ps, StepWF s) →
      pathRoot ps L = treeNode lf d 0 → pathIdx ps 0 = idx →
        TraceCollision (pathQueries lf ps L 0) :=
  fun ps hlen hwf hroot hidx =>
    (member_extract lf hlf hL ps hlen hwf hroot hidx).resolve_right hne

/-- If equal digests under one tag force equal messages among the listed calls, the list has no
`TraceCollision`. -/
theorem not_traceCollision_of_all_eq {qs : List SpongeQuery}
    (h : ∀ q₁ ∈ qs, ∀ q₂ ∈ qs, q₁.1 = q₂.1 → hash32Lo q₁.1 q₁.2 = hash32Lo q₂.1 q₂.2 →
      q₁.2 = q₂.2) : ¬ TraceCollision qs := by
  rintro ⟨tag, a, b, ha, hb, -, -, hne, heq⟩
  exact hne (h _ ha _ hb rfl heq)

/-- **Pool spend soundness.** Against any pool `leaves` with root `poolRoot leaves`, a satisfying
trace's own note `(seedOf w, saltOf w)` has nullifier `nf`, and its own path
`pathOf w quadDepth` ends at slot `pathIdx (pathOf w quadDepth) 0 < 4 ^ quadDepth`, where: two of
that path's `2 * quadDepth` node calls collide (`pathQueries`: at each level, the message the
path hashes and the message the tree hashes at that position); or the note's leaf digest is the
empty leaf; or the slot holds the note's leaf. -/
theorem poolSpendCircuit_sound (leaves : Pool)
    (hleaves : ∀ j d, leaves j = some d → d.length = 4)
    (nf binding : List (BitVec 64)) (hnf : nf.length = 4) (hbinding : binding.length = 4)
    (w : Nat → BitVec 64)
    (h : poolSpendCircuit.Sat (poolRoot leaves ++ nf ++ binding) w) :
    pathIdx (pathOf w quadDepth) 0 < 4 ^ quadDepth ∧
      nf = noteNullifier (seedOf w) (saltOf w) ∧
      (TraceCollision (pathQueries (poolLeaf leaves) (pathOf w quadDepth)
          (noteLeaf (seedOf w) (saltOf w)) 0) ∨
        noteLeaf (seedOf w) (saltOf w) = emptyLeaf ∨
        leaves (pathIdx (pathOf w quadDepth) 0) = some (noteLeaf (seedOf w) (saltOf w))) := by
  have hroot_len : (poolRoot leaves).length = 4 :=
    treeNode_length (poolLeaf leaves) (poolLeaf_length leaves hleaves) quadDepth 0
  obtain ⟨hnull, hlen, hwf, hroot⟩ :=
    poolSpendCircuit_sat_implies_path (poolRoot leaves) nf binding hroot_len hnf hbinding w h
  have hleaf_len : (noteLeaf (seedOf w) (saltOf w)).length = 4 := rfl
  have hidx : pathIdx (pathOf w quadDepth) 0 < 4 ^ quadDepth := by
    have := pathIdx_lt (pathOf w quadDepth) 0 hwf
    rw [hlen] at this
    simpa using this
  refine ⟨hidx, hnull, ?_⟩
  rcases member_extract (poolLeaf leaves) (poolLeaf_length leaves hleaves) hleaf_len
    (pathOf w quadDepth) hlen hwf hroot rfl with hc | hl
  · exact Or.inl hc
  · unfold poolLeaf at hl
    cases hj : leaves (pathIdx (pathOf w quadDepth) 0) with
    | none =>
      rw [hj] at hl
      exact Or.inr (Or.inl hl)
    | some d =>
      rw [hj] at hl
      exact Or.inr (Or.inr (congrArg some hl.symm))

/-- **One leaf, one note.** Two different `(seed, salt)` openings of the same leaf digest are a
collision between those two note calls. -/
theorem poolSpend_distinct_nullifiers_collision
    (seed₁ salt₁ seed₂ salt₂ : List (BitVec 64))
    (hs1 : seed₁.length = 4) (ht1 : salt₁.length = 4)
    (hs2 : seed₂.length = 4) (ht2 : salt₂.length = 4)
    (hleaf : noteLeaf seed₁ salt₁ = noteLeaf seed₂ salt₂)
    (hne : (seed₁, salt₁) ≠ (seed₂, salt₂)) :
    TraceCollision [(noteTag, seed₁ ++ salt₁), (noteTag, seed₂ ++ salt₂)] := by
  have hmsg : seed₁ ++ salt₁ ≠ seed₂ ++ salt₂ := by
    intro heq
    obtain ⟨e1, e2⟩ := List.append_inj heq (hs1.trans hs2.symm)
    exact hne (by rw [e1, e2])
  have t : noteTag.length = 16 := rfl
  have b1 : noteTag.length + 8 * (seed₁ ++ salt₁).length ≤ 135 := by
    simp only [List.length_append]
    omega
  have b2 : noteTag.length + 8 * (seed₂ ++ salt₂).length ≤ 135 := by
    simp only [List.length_append]
    omega
  exact TraceCollision.pair b1 b2 hmsg hleaf

/-- **One leaf, one nullifier.** Two openings of the same leaf digest with different nullifiers
are a collision between those two note calls. -/
theorem poolSpend_leaf_nullifier_unique
    (seed₁ salt₁ seed₂ salt₂ : List (BitVec 64))
    (hs1 : seed₁.length = 4) (ht1 : salt₁.length = 4)
    (hs2 : seed₂.length = 4) (ht2 : salt₂.length = 4)
    (hleaf : noteLeaf seed₁ salt₁ = noteLeaf seed₂ salt₂)
    (hnf : noteNullifier seed₁ salt₁ ≠ noteNullifier seed₂ salt₂) :
    TraceCollision [(noteTag, seed₁ ++ salt₁), (noteTag, seed₂ ++ salt₂)] :=
  poolSpend_distinct_nullifiers_collision seed₁ salt₁ seed₂ salt₂ hs1 ht1 hs2 ht2 hleaf
    (fun e => hnf (by rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2]))

/-! ## `WPRG` v1 encoding -/

/-- The linear forms of the AND rows in row order, sides `a, b, c`. -/
def wprgLins (c : SlabCircuit) : List SlabLin :=
  c.andRows.flatMap fun r => [r.a, r.b, r.c]

def wprgTotalTerms (c : SlabCircuit) : Nat :=
  (wprgLins c).foldl (fun n l => n + l.terms.length) 0

/-- Cumulative term counts after each linear form, starting from `off`. -/
def wprgOffsets : List SlabLin → Nat → List Nat
  | [], _ => []
  | l :: ls, off => (off + l.terms.length) :: wprgOffsets ls (off + l.terms.length)

def pushWprgTerm (acc : ByteArray) (t : Nat × SlabShiftOp) : ByteArray :=
  t.2.bytes.foldl ByteArray.push (pushU32LE acc t.1)

/-- `WPRG` v1 bytes (little-endian) of a circuit's `andRows`:
- `[0..4]` `"WPRG"`, then `u32`: version `1`, `numWords`, `inputWords`, `outputOffset`,
  `outputWords`, `andRows.length`, mul rows `0`, total terms (36 bytes);
- `3 * rows` `u64` constants in row order, sides `a, b, c`;
- `3 * rows + 1` `u32` cumulative term offsets starting at `0`;
- each term as `u32` word index, `u8` tag, `u8` argument (`SlabShiftOp.bytes`; an `rsm` term has
  no two-byte tag and the decoders refuse its tag `0x80`).

`mulRows`, `shoutReads` and `blocks` are not written. -/
def encodeSlabCircuitWprg (c : SlabCircuit) (inputWords outputOffset outputWords : Nat) :
    ByteArray :=
  let lins := wprgLins c
  let buf := ByteArray.mk #[0x57, 0x50, 0x52, 0x47]
  let buf := pushU32LE buf 1
  let buf := pushU32LE buf c.numWords
  let buf := pushU32LE buf inputWords
  let buf := pushU32LE buf outputOffset
  let buf := pushU32LE buf outputWords
  let buf := pushU32LE buf c.andRows.length
  let buf := pushU32LE buf 0
  let buf := pushU32LE buf (wprgTotalTerms c)
  let buf := lins.foldl (fun acc l => pushU64LE acc l.constWord) buf
  let buf := pushU32LE buf 0
  let buf := (wprgOffsets lins 0).foldl pushU32LE buf
  lins.foldl (fun acc l => l.terms.foldl pushWprgTerm acc) buf

/-! ## Emission -/

/-- `WPRG` v1 bytes of `poolSpendCircuit`: inputs are words `0..20` (public words, `seed`,
`salt`), outputs are the 12 public words at offset `0`. -/
def poolSpendWprg : ByteArray := encodeSlabCircuitWprg poolSpendCircuit 20 0 12

/-- Write the pool spend circuit's `WPRG` bytes to `out`. -/
def emitMain (args : List String) : IO UInt32 := do
  match args with
  | [out] =>
    let c := poolSpendCircuit
    IO.FS.writeBinFile out poolSpendWprg
    IO.println s!"pool-spend wprg: words {c.numWords} and-rows {c.andRows.length} total terms {wprgTotalTerms c}"
    return 0
  | _ =>
    IO.eprintln "usage: OUT.wprg"
    return 2

end PanZk.Pool.PoolSpend
