import Dsig.Compiler.SlabKeccak

/-!
# Folded capability attenuation as one `SlabCircuit`

"Capability attenuation IS incrementally verifiable computation. The verifier checks a single
proof without seeing any intermediate states." (`PYANA_DESIGN.md:20`)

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

Authority comes from a public **grant registry** of 256 capability ids. A child capability enters
the registry only when its parent's holder signs it (outside this circuit, by the registrar);
registry slot `s` is also bit `s` of the public 256-bit revocation bitmap. A hash chain alone
carries no authority (anyone can name a public digest as a parent), so the circuit binds each
hop to a registered grant instead of to a signature it could not afford to check.

## The circuit

`capFoldSlabCircuit D` folds a root capability and `D` hops. Hop `i` carries a mask word `m`
(`0` or all ones; `maskRow`). An active hop (`m` all ones) takes a grant record `g` with

1. `g`'s parent link equal to the current capability's id (`linkRow`);
2. `g`'s digest computed in-circuit (`emitTurboShake12Commit`);
3. caveat monotonicity against the current capability (`attRows`): budget, offset, end of the
   budget interval and expiry by 64-bit additions without wraparound, and the operations mask by
   `g.ops &&& ~~~cur.ops = 0`;
4. `g`'s id equal to registry entry `s` for a hidden slot `s` (`regRead`, `regRow`);
5. revocation bit `s` clear (`maskRead` of the public one-hot `slotMask` table, `revAndRow`,
   `revCondRow`);

and makes `g` the current capability (`muxRecRow`, `muxDgRow`). A passthrough hop (`m = 0`)
keeps the current capability; checks 4 and 5 are gated by `m`, so the number of active hops
`k ≤ D` is hidden.

Public words, in order: the root's 50-byte digest (7 words), the leaf holder (4), the effective
offset, budget, expiry and operations mask (4), the revocation bitmap (4), the registry (1024).
No intermediate holder, budget, digest, slot or hop count is public.

## Soundness

`capFoldSlabCircuit_sat_implies_validUnrevokedAttenuation`: every satisfying trace yields root
and leaf records and `n ≤ D` with the root's digest the public root digest, a chain of `n`
grants (`Reaches`) each linked to its parent's id, monotone in every caveat, registered and
unrevoked, and the leaf's holder and caveats the public ones. Reading a registry id as one
particular grant is the collision resistance of `TurboSHAKE256`; the theorem itself needs no
hash assumption.
-/

namespace PanZk.Authmesh.CapFold

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabKeccak

set_option autoImplicit false

/-! ## Constants and word layout -/

/-- `"QSAG.CAPFOLD/v1"`. -/
def capTag : List UInt8 :=
  [0x51, 0x53, 0x41, 0x47, 0x2E, 0x43, 0x41, 0x50, 0x46, 0x4F, 0x4C, 0x44, 0x2F, 0x76, 0x31]

/-- `TurboSHAKE256` domain byte of capability digests. -/
def capDomain : UInt8 := 0x1F

/-- Words of a capability record. -/
def recLen : Nat := 14

/-- Registry entries (`2^8`), one per revocation bit. -/
def regSlots : Nat := 256

/-- The revocation bitmap occupies words `revBase ..< revBase + 4`; the registry `0 ..< 1024`. -/
def revBase : Nat := 1024

/-- The root record occupies `1028 ..< 1042`, its commitment gadget `rootC ..< rootC + 326`. -/
def rootC : Nat := 1042

/-- Width of one hop block. -/
def hopW : Nat := 378

/-- Base word of hop `i` (0-based). -/
def hb (i : Nat) : Nat := 1368 + hopW * i

def mW (i : Nat) : Nat := hb i
def gW (i j : Nat) : Nat := hb i + 1 + j
def cW (i : Nat) : Nat := hb i + 15
def sW (i : Nat) : Nat := hb i + 341
def vW (i j : Nat) : Nat := hb i + 342 + j
def kW (i j : Nat) : Nat := hb i + 346 + j
def tW (i j : Nat) : Nat := hb i + 350 + j
def sbW (i : Nat) : Nat := hb i + 354
def soW (i : Nat) : Nat := hb i + 355
def geW (i : Nat) : Nat := hb i + 356
def peW (i : Nat) : Nat := hb i + 357
def slW (i : Nat) : Nat := hb i + 358
def sxW (i : Nat) : Nat := hb i + 359

/-- Word `j` of the current capability after `i` hops. -/
def stRec : Nat → Nat → Nat
  | 0, j => 1028 + j
  | i + 1, j => hb i + 360 + j

/-- Word `j` of the current capability's id after `i` hops. -/
def stDg : Nat → Nat → Nat
  | 0, j => rootC + 300 + j
  | i + 1, j => hb i + 374 + j

/-! ## Rows -/

/-- `w m = w m >>>ₛ 63`: every bit of the mask equals its top bit. -/
def maskRow (i : Nat) : SlabAndRow :=
  SlabAndRow.eqLin (SlabLin.word (mW i)) (SlabLin.shift (mW i) (.sar 63))

def linkRow (i j : Nat) : SlabAndRow :=
  SlabAndRow.eqLin (SlabLin.word (gW i j)) (SlabLin.word (stDg i j))

def gWords (i : Nat) : List Nat := (List.range recLen).map (gW i)

/-- `m &&& (v ^^^ id) = 0`. -/
def regRow (i j : Nat) : SlabAndRow :=
  ⟨SlabLin.word (mW i), (SlabLin.word (vW i j)).xor (SlabLin.word (cW i + 300 + j)), SlabLin.zero⟩

/-- `t = rev &&& mask`. -/
def revAndRow (i j : Nat) : SlabAndRow :=
  ⟨SlabLin.word (revBase + j), SlabLin.word (kW i j), SlabLin.word (tW i j)⟩

/-- `t &&& m = 0`. -/
def revCondRow (i j : Nat) : SlabAndRow :=
  ⟨SlabLin.word (tW i j), SlabLin.word (mW i), SlabLin.zero⟩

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

/-- `out = old ^^^ (m &&& (new ^^^ old))`. -/
def muxRow (m new old out : Nat) : SlabAndRow :=
  ⟨SlabLin.word m, (SlabLin.word new).xor (SlabLin.word old),
    (SlabLin.word out).xor (SlabLin.word old)⟩

def muxRecRow (i j : Nat) : SlabAndRow := muxRow (mW i) (gW i j) (stRec i j) (stRec (i + 1) j)

def muxDgRow (i j : Nat) : SlabAndRow :=
  muxRow (mW i) (cW i + 300 + j) (stDg i j) (stDg (i + 1) j)

def hopRows (i : Nat) : List SlabAndRow :=
  [maskRow i] ++
  ((List.range 4).map (linkRow i) ++
  (emitTurboShake12Commit (cW i) capTag (gWords i) capDomain ++
  ((List.range 4).map (regRow i) ++
  ((List.range 4).map (revAndRow i) ++
  ((List.range 4).map (revCondRow i) ++
  (attRows i ++
  ((List.range recLen).map (muxRecRow i) ++
  (List.range 4).map (muxDgRow i))))))))

/-! ## Tables and reads -/

/-- Word `j` of the one-hot mask of slot `s`: bit `s % 64` of word `s / 64`. -/
def slotMask (s j : Nat) : BitVec 64 :=
  if j = s / 64 then BitVec.twoPow 64 (s % 64) else 0#64

/-- The registry: 256 entries of 4 words at `w 0 ..< w 1024`. -/
def regTable : ShoutTableDecl := ⟨8, 4, .witnessSlice 0⟩

/-- The public one-hot slot masks. -/
def maskTable : ShoutTableDecl :=
  ⟨8, 4, .publicTable ((List.range regSlots).map fun s => (List.range 4).map (slotMask s))⟩

def regRead (i : Nat) : ShoutReadRow :=
  ⟨0, SlabLin.word (sW i), (List.range 4).map fun j => SlabLin.word (vW i j)⟩

def maskRead (i : Nat) : ShoutReadRow :=
  ⟨1, SlabLin.word (sW i), (List.range 4).map fun j => SlabLin.word (kW i j)⟩

/-! ## The circuit -/

def rootWords : List Nat := (List.range recLen).map (stRec 0)
def leafW (D : Nat) : List Nat := (List.range 4).map fun j => stRec D (4 + j)
def effW (D : Nat) : List Nat := (List.range 4).map fun j => stRec D (8 + j)
def revW : List Nat := (List.range 4).map (revBase + ·)

/-- The folded attenuation circuit over a root and `D` hops. -/
def capFoldSlabCircuit (D : Nat) : SlabCircuit where
  numWords := 1368 + hopW * D
  pubIoWords := commitPubWords rootC ++ leafW D ++ effW D ++ revW ++ List.range 1024
  andRows := emitTurboShake12Commit rootC capTag rootWords capDomain ++
    (List.range D).flatMap hopRows
  shoutTables := [regTable, maskTable]
  shoutReads := (List.range D).flatMap fun i => [regRead i, maskRead i]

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

/-- Bit `s` of the revocation bitmap. -/
def revBit (rev : List (BitVec 64)) (s : Nat) : Bool := (fld rev (s / 64)).getLsbD (s % 64)

/-- Registry entry `s`. -/
def regEntry (reg : List (BitVec 64)) (s : Nat) : List (BitVec 64) :=
  (List.range 4).map fun j => fld reg (4 * s + j)

/-- `c` is a registered, unrevoked grant naming `p` as parent and attenuating it. -/
def GrantOk (reg rev p c : List (BitVec 64)) : Prop :=
  c.length = recLen ∧ parentOf c = capId p ∧ Attenuates p c ∧
    ∃ s, s < regSlots ∧ regEntry reg s = capId c ∧ revBit rev s = false

/-- `Reaches reg rev n a b`: a chain of `n` grants leads from `a` to `b`. -/
inductive Reaches (reg rev : List (BitVec 64)) : Nat → List (BitVec 64) → List (BitVec 64) → Prop
  | refl (r : List (BitVec 64)) : Reaches reg rev 0 r r
  | step {n : Nat} {a b c : List (BitVec 64)} :
      Reaches reg rev n a b → GrantOk reg rev b c → Reaches reg rev (n + 1) a c

/-- A root with public digest `root` reaches, in at most `D` registered unrevoked attenuating
grants, a leaf held by `leaf` with caveats `eff`. -/
def ValidUnrevokedAttenuation (D : Nat) (root leaf eff rev reg : List (BitVec 64)) : Prop :=
  ∃ (r0 rk : List (BitVec 64)) (n : Nat), n ≤ D ∧ r0.length = recLen ∧ capDigest r0 = root ∧
    Reaches reg rev n r0 rk ∧ holderOf rk = leaf ∧ effOf rk = eff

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

theorem slotMask_bit {x : BitVec 64} {s : Nat} (h : x &&& slotMask s (s / 64) = 0#64) :
    x.getLsbD (s % 64) = false := by
  have := congrArg (fun v => v.getLsbD (s % 64)) h
  simp only [slotMask, ite_true] at this
  simpa [BitVec.getLsbD_and, BitVec.getLsbD_twoPow, Nat.mod_lt s (by decide : 64 > 0)] using this

theorem maskTable_entry (w : Nat → BitVec 64) {s j : Nat} (hs : s < 256) (hj : j < 4) :
    maskTable.entryWord w s j = slotMask s j := by
  simp [ShoutTableDecl.entryWord, maskTable, regSlots, List.getD_eq_getElem?_getD, hs, hj]

theorem take4_commit (w : Nat → BitVec 64) (c : Nat) :
    ((commitPubWords c).map w).take 4 = (List.range 4).map fun j => w (c + 300 + j) := by
  simp [commitPubWords, List.range_succ]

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

/-! ## One hop -/

/-- What the rows and reads of hop `i` say. -/
theorem hop_step (D i : Nat) (hi : i < D) (w : Nat → BitVec 64)
    (hand : ∀ r ∈ (capFoldSlabCircuit D).andRows, r.Sat w)
    (hrd : ∀ rd ∈ (capFoldSlabCircuit D).shoutReads, rd.Sat (capFoldSlabCircuit D).shoutTables w)
    (reg rev : List (BitVec 64))
    (hreg : reg = (List.range 1024).map w) (hrev : rev = revW.map w)
    (hdg : dgOf w i = capId (recOf w i)) :
    (recOf w (i + 1) = recOf w i ∧ dgOf w (i + 1) = dgOf w i) ∨
      (GrantOk reg rev (recOf w i) (recOf w (i + 1)) ∧
        dgOf w (i + 1) = capId (recOf w (i + 1))) := by
  have hr : ∀ r ∈ hopRows i, r.Sat w := fun r hr =>
    hand r (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hr⟩))
  have hreads : ∀ rd ∈ [regRead i, maskRead i], rd.Sat [regTable, maskTable] w := fun rd h =>
    hrd rd (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, h⟩)
  have hregRd := hreads _ (List.mem_cons_self ..)
  have hmaskRd := hreads _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  unfold hopRows at hr
  simp only [forall_mem_append', forall_mem_singleton', forall_mem_map_range] at hr
  obtain ⟨hmask, hlink, hcommit, hregc, hrevand, hrevc, hatt, hmuxr, hmuxd⟩ := hr
  unfold attRows at hatt
  simp only [forall_mem_append', forall_mem_singleton', addNoOverflowRows_sat_iff] at hatt
  obtain ⟨hbud, hoff, hgend, hpend, hend, hexp, hops⟩ := hatt
  -- the mask
  unfold maskRow at hmask
  rw [eqLin_sat_iff, eval_word, eval_shift] at hmask
  -- the registry read
  obtain ⟨d1, hd1, hl1, ha1, hv1⟩ := hregRd
  simp only [regRead, List.getElem?_cons_zero, Option.some.injEq] at hd1
  subst hd1
  simp only [regRead, eval_word, regTable] at ha1
  have hregv : ∀ j, j < 4 → w (vW i j) = w (4 * (w (sW i)).toNat + j) := by
    intro j hj
    have := hv1 j (by simp [regRead, hj])
    simp only [regRead, List.getElem_map, List.getElem_range, eval_word,
      ShoutTableDecl.entryWord, regTable] at this
    rw [this]
    congr 1
    omega
  -- the mask read
  obtain ⟨d2, hd2, hl2, ha2, hv2⟩ := hmaskRd
  simp only [maskRead, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq] at hd2
  subst hd2
  have hs : (w (sW i)).toNat < 256 := by simpa [regTable] using ha1
  have hmaskv : ∀ j, j < 4 → w (kW i j) = slotMask (w (sW i)).toNat j := by
    intro j hj
    have := hv2 j (by simp [maskRead, hj])
    simp only [maskRead, List.getElem_map, List.getElem_range, eval_word] at this
    rw [this, maskTable_entry w hs hj]
  -- the grant's digest
  have hgd := turboShake12Commit_sound _ _ _ _ w hcommit
  rw [gWords_map] at hgd
  have hgid : capId (grantOf w i) = (List.range 4).map fun j => w (cW i + 300 + j) :=
    capId_of_commit w _ _ hgd
  rcases mask_bool hmask with hm | hm
  · -- passthrough
    left
    refine ⟨?_, ?_⟩
    · apply List.map_congr_left
      intro j hj
      have := hmuxr j (List.mem_range.1 hj)
      unfold muxRecRow at this
      rw [muxRow_sat_iff, show w (mW i) = 0#64 from hm] at this
      exact mux_zero this
    · apply List.map_congr_left
      intro j hj
      have := hmuxd j (List.mem_range.1 hj)
      unfold muxDgRow at this
      rw [muxRow_sat_iff, show w (mW i) = 0#64 from hm] at this
      exact mux_zero this
  · -- an active grant
    right
    have hrec : recOf w (i + 1) = grantOf w i := by
      apply List.map_congr_left
      intro j hj
      have := hmuxr j (List.mem_range.1 hj)
      unfold muxRecRow at this
      rw [muxRow_sat_iff, show w (mW i) = BitVec.allOnes 64 from hm] at this
      exact mux_one this
    have hdg' : dgOf w (i + 1) = (List.range 4).map fun j => w (cW i + 300 + j) := by
      apply List.map_congr_left
      intro j hj
      have := hmuxd j (List.mem_range.1 hj)
      unfold muxDgRow at this
      rw [muxRow_sat_iff, show w (mW i) = BitVec.allOnes 64 from hm] at this
      exact mux_one this
    have hf : ∀ k, k < recLen → fld (recOf w (i + 1)) k = w (gW i k) := by
      intro k hk
      rw [hrec]
      exact getD_map_range _ hk
    have hp : ∀ k, k < recLen → fld (recOf w i) k = w (stRec i k) := fun k hk =>
      fld_recOf w i hk
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [recOf]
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
    · -- registered and unrevoked
      refine ⟨(w (sW i)).toNat, hs, ?_, ?_⟩
      · rw [hrec, hgid, hreg]
        apply List.map_congr_left
        intro j hj
        have hj4 := List.mem_range.1 hj
        unfold fld
        rw [getD_map_range _ (by omega), ← hregv j hj4]
        have := hregc j hj4
        simp only [regRow, SlabAndRow.Sat, eval_word, eval_xor, eval_zero, BitVec.xor_zero] at this
        rw [show w (mW i) = BitVec.allOnes 64 from hm, BitVec.allOnes_and,
          BitVec.xor_eq_zero_iff] at this
        exact this
      · have hq : (w (sW i)).toNat / 64 < 4 := by omega
        have ha := hrevand _ hq
        have hc := hrevc _ hq
        simp only [revAndRow, SlabAndRow.Sat, eval_word, BitVec.xor_eq_zero_iff] at ha
        simp only [revCondRow, SlabAndRow.Sat, eval_word, eval_zero, BitVec.xor_zero] at hc
        rw [show w (mW i) = BitVec.allOnes 64 from hm, BitVec.and_allOnes] at hc
        rw [hc, hmaskv _ hq] at ha
        unfold revBit fld
        rw [hrev, revW, List.map_map, getD_map_range _ hq]
        exact slotMask_bit ha
    · rw [hdg', hrec, hgid]

/-! ## Soundness -/

theorem hops_reach (D : Nat) (w : Nat → BitVec 64)
    (hand : ∀ r ∈ (capFoldSlabCircuit D).andRows, r.Sat w)
    (hrd : ∀ rd ∈ (capFoldSlabCircuit D).shoutReads, rd.Sat (capFoldSlabCircuit D).shoutTables w)
    (reg rev : List (BitVec 64))
    (hreg : reg = (List.range 1024).map w) (hrev : rev = revW.map w)
    (h0 : dgOf w 0 = capId (recOf w 0)) :
    ∀ i, i ≤ D → ∃ n, n ≤ i ∧ Reaches reg rev n (recOf w 0) (recOf w i) ∧
      dgOf w i = capId (recOf w i)
  | 0, _ => ⟨0, Nat.le_refl _, .refl _, h0⟩
  | i + 1, hi => by
    obtain ⟨n, hn, hreach, hdg⟩ := hops_reach D w hand hrd reg rev hreg hrev h0 i (by omega)
    rcases hop_step D i (by omega) w hand hrd reg rev hreg hrev hdg with ⟨he, hd⟩ | ⟨hg, hd⟩
    · refine ⟨n, by omega, ?_, by rw [hd, he, hdg]⟩
      rw [he]
      exact hreach
    · exact ⟨n + 1, by omega, .step hreach hg, hd⟩

theorem append_inj' {α : Type} {a b c d : List α} (h : a ++ b = c ++ d) (hl : a.length = c.length) :
    a = c ∧ b = d :=
  List.append_inj h hl

/-- **Soundness of the folded attenuation circuit.** -/
theorem capFoldSlabCircuit_sat_implies_validUnrevokedAttenuation (D : Nat)
    (root leaf eff rev reg : List (BitVec 64))
    (hroot : root.length = 7) (hleaf : leaf.length = 4) (heff : eff.length = 4)
    (hrevl : rev.length = 4) (w : Nat → BitVec 64)
    (h : (capFoldSlabCircuit D).Sat (root ++ leaf ++ eff ++ rev ++ reg) w) :
    ValidUnrevokedAttenuation D root leaf eff rev reg := by
  rw [sat_iff_pubIo] at h
  obtain ⟨hio, hand, -, hrd⟩ := h
  simp only [capFoldSlabCircuit, List.map_append] at hio
  obtain ⟨h4, hreg⟩ := append_inj' hio (by simp [hroot, hleaf, heff, hrevl, commitPubWords,
    leafW, effW, revW])
  obtain ⟨h3, hrev⟩ := append_inj' h4 (by simp [hroot, hleaf, heff, commitPubWords, leafW, effW])
  obtain ⟨h2, heff'⟩ := append_inj' h3 (by simp [hroot, hleaf, commitPubWords, leafW])
  obtain ⟨hroot', hleaf'⟩ := append_inj' h2 (by simp [hroot, commitPubWords])
  have hrootC : ∀ r ∈ emitTurboShake12Commit rootC capTag rootWords capDomain, r.Sat w :=
    fun r hr => hand r (List.mem_append_left _ hr)
  have hd0 := turboShake12Commit_sound _ _ _ _ w hrootC
  rw [rootWords_map] at hd0
  have h0 : dgOf w 0 = capId (recOf w 0) := by
    rw [capId_of_commit w _ _ hd0]
    rfl
  obtain ⟨n, hn, hreach, -⟩ :=
    hops_reach D w hand hrd reg rev (by simpa using hreg) hrev h0 D (Nat.le_refl _)
  refine ⟨recOf w 0, recOf w D, n, hn, by simp [recOf], by rw [hroot', hd0]; rfl, hreach, ?_, ?_⟩
  · rw [hleaf', leafW, List.map_map]
    apply List.map_congr_left
    intro j hj
    exact fld_recOf w D (by have := List.mem_range.1 hj; unfold recLen; omega)
  · rw [heff', effW, List.map_map]
    apply List.map_congr_left
    intro j hj
    exact fld_recOf w D (by have := List.mem_range.1 hj; unfold recLen; omega)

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

end PanZk.Authmesh.CapFold
