import PanZk.ZkLean.ZkLeanRegionsLookup

/-!
# `PanZk.ZkLean.ZkLeanRegionsLevel`: `R_5` (`check_lvl`) and the certified level table

`LvlRow` is one row of the level table as `R_5` checks it: the children are opened at strictly
smaller handles, the summary (parameter bit and value) and the hash are recomputed from theirs.
`lvlAt` and `lvlsAt` read a level and a list of levels off the table by recursion on the handle,
and `lvlTable_sound` says what the stored words mean once every row is a `LvlRow`: the hash is
`lvlHash` of the level, a clear parameter bit means there is no parameter, and then the stored
value is the level's value.
-/

namespace PanZk.ZkLean.SemVmBookSound

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean
open PanZk.ZkLean.SemVmBook

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-! ## The row -/

/-- The tag, parameter bit and value (or length) of the level record at `p`. -/
abbrev recTag (mem : Heap) (p : BitVec 64) : BitVec 64 := (mem p).1 &&& 0xFF#64
abbrev recHp (mem : Heap) (p : BitVec 64) : BitVec 64 := ((mem p).1 >>> 8) &&& 1#64
abbrev recVal (mem : Heap) (p : BitVec 64) : BitVec 64 := (mem p).1 >>> 16

/-- `maxU`. -/
abbrev maxW (a b : BitVec 64) : BitVec 64 := if a.toNat < b.toNat then b else a

/-- `h` is the hash of a level node with tag `t` and payload `w`, and `Q` holds of its block. -/
def LvlNode (H : Sponge64) (Q : Block64 → Prop) (t : BitVec 64) (w h : Hash256) : Prop :=
  Q (domLvlNode, t, w.1, w.2.1, w.2.2.1, w.2.2.2, 0#64, 0#64) ∧
  h = H (domLvlNode, t, w.1, w.2.1, w.2.2.1, w.2.2.2, 0#64, 0#64)

/-- One row of the level table: data record `D = (word, _, children, _)` and hash `h` at handle
`idx`. `Open c p` says that handle `c` opened to the record at `p`. -/
inductive LvlRow (H : Sponge64) (Q : Block64 → Prop) (Open : BitVec 64 → BitVec 64 → Prop)
    (mem : Heap) (idx : Nat) (D h : Hash256) : Prop where
  | zero (tag : D.1 &&& 0xFF#64 = 0#64) (hp : (D.1 >>> 8) &&& 1#64 = 0#64) (val : D.1 >>> 16 = 0#64)
      (node : LvlNode H Q 0#64 zeroHash256 h)
  | succ (p : BitVec 64) (tag : D.1 &&& 0xFF#64 = 1#64) (lt : (lo32 D.2.2.1).toNat < idx)
      (op : Open (lo32 D.2.2.1) p) (lvl : (recTag mem p).toNat < 5)
      (hp : (D.1 >>> 8) &&& 1#64 = recHp mem p) (val : D.1 >>> 16 = recVal mem p + 1#64)
      (node : LvlNode H Q 1#64 (readHash4 mem (p + 2#64)) h)
  | bin (im : Bool) (p q : BitVec 64) (tag : D.1 &&& 0xFF#64 = if im then 3#64 else 2#64)
      (lt₁ : (lo32 D.2.2.1).toNat < idx) (lt₂ : (hi32 D.2.2.1).toNat < idx)
      (op₁ : Open (lo32 D.2.2.1) p) (op₂ : Open (hi32 D.2.2.1) q)
      (lvl₁ : (recTag mem p).toNat < 5) (lvl₂ : (recTag mem q).toNat < 5)
      (hp : (D.1 >>> 8) &&& 1#64 = recHp mem p ||| recHp mem q)
      (val : D.1 >>> 16 = if im ∧ recVal mem q = 0#64 ∧ recHp mem q = 0#64 then 0#64
        else maxW (recVal mem p) (recVal mem q))
      (pair : Q (hashPairBlock (readHash4 mem (p + 2#64)) (readHash4 mem (q + 2#64))))
      (node : LvlNode H Q (if im then 3#64 else 2#64)
        (hashPair H (readHash4 mem (p + 2#64)) (readHash4 mem (q + 2#64))) h)
  | param (tag : D.1 &&& 0xFF#64 = 4#64) (hp : (D.1 >>> 8) &&& 1#64 = 1#64)
      (node : LvlNode H Q 4#64 (lo32 D.2.2.1, 0#64, 0#64, 0#64) h)
  | nil (tag : D.1 &&& 0xFF#64 = 5#64) (hp : (D.1 >>> 8) &&& 1#64 = 0#64) (val : D.1 >>> 16 = 0#64)
      (node : LvlNode H Q 5#64 zeroHash256 h)
  | cons (p q : BitVec 64) (tag : D.1 &&& 0xFF#64 = 6#64)
      (lt₁ : (lo32 D.2.2.1).toNat < idx) (lt₂ : (hi32 D.2.2.1).toNat < idx)
      (op₁ : Open (lo32 D.2.2.1) p) (op₂ : Open (hi32 D.2.2.1) q)
      (lvl₁ : (recTag mem p).toNat < 5) (lst₂ : recTag mem q = 5#64 ∨ recTag mem q = 6#64)
      (hp : (D.1 >>> 8) &&& 1#64 = recHp mem p ||| recHp mem q)
      (val : D.1 >>> 16 = recVal mem q + 1#64)
      (pair : Q (hashPairBlock (readHash4 mem (p + 2#64)) (readHash4 mem (q + 2#64))))
      (node : LvlNode H Q 6#64
        (hashPair H (readHash4 mem (p + 2#64)) (readHash4 mem (q + 2#64))) h)

/-- The certificate a table region returns: a cell `(data, hash)` of two records, and the row they
make at the handle in the item's header. -/
def LvlCert (H : Sponge64) (Q : Block64 → Prop) (CallOk : SRec → Prop) (mem : Heap)
    (itemPtr b ret : BitVec 64) : Prop :=
  LvlRow H Q (fun c p => Called CallOk 12#64 (lvlArg c) b p) mem (lo32 (mem itemPtr).1).toNat
    (readHash4 mem (mem ret).1) (readHash4 mem (mem ret).2)

theorem pair_block {H : Sponge64} {Q : Block64 → Prop} {a b : Hash256} {o0 o1 o2 o3 : BitVec 64}
    (h : ScopedSemSponge H Q ([a.1, a.2.1, a.2.2.1, a.2.2.2, b.1, b.2.1, b.2.2.1, b.2.2.2] ++ [o0, o1, o2, o3])) :
    Q (hashPairBlock a b) ∧ (o0, o1, o2, o3) = hashPair H a b := h

/-- **`R_5` certifies a level row.** -/
theorem zlCheckLvlSrc_eval_sound (H : Sponge64) (Q : Block64 → Prop)
    (mem : Heap) (CallOk : SRec → Prop) (itemPtr b fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlCheckLvlSrc itemPtr b fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckLvlSrc itemPtr b fuelIn [] rs).log,
      EnvLogOk mem (ScopedSemSponge H Q) CallOk qr) :
    LvlCert H Q CallOk mem itemPtr b (evalSrc zlCheckLvlSrc itemPtr b fuelIn [] rs).ret := by
  apply evalSrc_of_opsBWP0 zlCheckLvlSrc (by decide +kernel) mem (ScopedSemSponge H Q) CallOk
    itemPtr b fuelIn rs (fun ret => LvlCert H Q CallOk mem itemPtr b ret) ?_ hok hlog
  sop_bvcgen (kernel)
  sop_norm_traps
  sop_prune_wires
  zl_words
  unfold LvlCert
  rw [halloc138]
  dsimp only
  rw [readHash4_of_alloc halloc136.1 halloc136.2, readHash4_of_alloc halloc137.1 halloc137.2]
  clear hok hlog he5 he7 he14 halloc136 halloc137 halloc138
  generalize hT : (mem itemPtr).1 >>> 32 &&& 255#64 = T at *
  rcases hn1 with ((h | h) | h | h) | (h | h) | h <;> rw [h] at hT <;>
    zl_fire [h] at hhash135 hn2 hn3 he4 he6 hn8 hn9 hn10 hn11 hn12 he13
  · exact .zero hT hn11 hn12 hhash135
  · exact .succ v58 hT hn2 ⟨_, _, he4⟩ hn8 hn11 hn12 hhash135
  · obtain ⟨hq, hp⟩ := pair_block (a := readHash4 mem (v58 + 2#64)) (b := readHash4 mem (v59 + 2#64)) he13
    refine .bin false v58 v59 hT hn2 hn3 ⟨_, _, he4⟩ ⟨_, _, he6⟩ hn8 hn9 hn11
      (by simp only [Bool.false_eq_true, false_and, ↓reduceIte]; exact hn12) hq ?_
    rw [← hp]; exact hhash135
  · obtain ⟨hq, hp⟩ := pair_block (a := readHash4 mem (v58 + 2#64)) (b := readHash4 mem (v59 + 2#64)) he13
    refine .bin true v58 v59 hT hn2 hn3 ⟨_, _, he4⟩ ⟨_, _, he6⟩ hn8 hn9 hn11
      (by simp only [true_and]; exact hn12) hq ?_
    rw [← hp]; exact hhash135
  · exact .param hT hn11 hhash135
  · exact .nil hT hn11 hn12 hhash135
  · obtain ⟨hq, hp⟩ := pair_block (a := readHash4 mem (v58 + 2#64)) (b := readHash4 mem (v59 + 2#64)) he13
    refine .cons v58 v59 hT hn2 hn3 ⟨_, _, he4⟩ ⟨_, _, he6⟩ hn8 hn10 hn11 hn12 hq ?_
    rw [← hp]; exact hhash135

/-! ## The table -/

/-- Every slot of the level table is a row whose children are slots of the table. -/
def LvlTableOk (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (b : BitVec 64) : Prop :=
  ∀ i : Nat, i < nLvl mem b →
    LvlRow H Q (fun c p => c.toNat < nLvl mem b ∧ p = lvlPtr mem b c) mem i
      (readHash4 mem (lvlPtr mem b (BitVec.ofNat 64 i))) (readHash4 mem (lvlPtr mem b (BitVec.ofNat 64 i) + 2#64))

/-- The tag and the children of level slot `i`. -/
abbrev lvlTag' (mem : Heap) (b : BitVec 64) (i : Nat) : Nat := (recTag mem (lvlPtr mem b (BitVec.ofNat 64 i))).toNat
abbrev lvlC1 (mem : Heap) (b : BitVec 64) (i : Nat) : Nat :=
  (lo32 (readHash4 mem (lvlPtr mem b (BitVec.ofNat 64 i))).2.2.1).toNat
abbrev lvlC2 (mem : Heap) (b : BitVec 64) (i : Nat) : Nat :=
  (hi32 (readHash4 mem (lvlPtr mem b (BitVec.ofNat 64 i))).2.2.1).toNat

/-- The level at handle `i` (children are earlier; anything else reads as `zero`). -/
def lvlAt (mem : Heap) (b : BitVec 64) (i : Nat) : Level :=
  if lvlTag' mem b i = 1 then .succ (if lvlC1 mem b i < i then lvlAt mem b (lvlC1 mem b i) else .zero)
  else if lvlTag' mem b i = 2 then
    .max (if lvlC1 mem b i < i then lvlAt mem b (lvlC1 mem b i) else .zero)
      (if lvlC2 mem b i < i then lvlAt mem b (lvlC2 mem b i) else .zero)
  else if lvlTag' mem b i = 3 then
    .imax (if lvlC1 mem b i < i then lvlAt mem b (lvlC1 mem b i) else .zero)
      (if lvlC2 mem b i < i then lvlAt mem b (lvlC2 mem b i) else .zero)
  else if lvlTag' mem b i = 4 then .param (lvlC1 mem b i)
  else .zero
termination_by i
decreasing_by all_goals assumption

/-- The list of levels at handle `i`. -/
def lvlsAt (mem : Heap) (b : BitVec 64) (i : Nat) : List Level :=
  if lvlTag' mem b i = 6 then
    lvlAt mem b (lvlC1 mem b i) :: (if lvlC2 mem b i < i then lvlsAt mem b (lvlC2 mem b i) else [])
  else []
termination_by i
decreasing_by all_goals assumption

section Unfold
variable {mem : Heap} {b : BitVec 64} {i : Nat}

theorem lvlAt_zero (h : lvlTag' mem b i = 0) : lvlAt mem b i = .zero := by
  rw [lvlAt]; simp only [h, Nat.zero_ne_one, Nat.reduceEqDiff, ↓reduceIte]

theorem lvlAt_succ (h : lvlTag' mem b i = 1) (h1 : lvlC1 mem b i < i) :
    lvlAt mem b i = .succ (lvlAt mem b (lvlC1 mem b i)) := by
  rw [lvlAt]; simp only [h, h1, ↓reduceIte]

theorem lvlAt_max (h : lvlTag' mem b i = 2) (h1 : lvlC1 mem b i < i) (h2 : lvlC2 mem b i < i) :
    lvlAt mem b i = .max (lvlAt mem b (lvlC1 mem b i)) (lvlAt mem b (lvlC2 mem b i)) := by
  rw [lvlAt]; simp only [h, h1, h2, Nat.reduceEqDiff, ↓reduceIte]

theorem lvlAt_imax (h : lvlTag' mem b i = 3) (h1 : lvlC1 mem b i < i) (h2 : lvlC2 mem b i < i) :
    lvlAt mem b i = .imax (lvlAt mem b (lvlC1 mem b i)) (lvlAt mem b (lvlC2 mem b i)) := by
  rw [lvlAt]; simp only [h, h1, h2, Nat.reduceEqDiff, ↓reduceIte]

theorem lvlAt_param (h : lvlTag' mem b i = 4) : lvlAt mem b i = .param (lvlC1 mem b i) := by
  rw [lvlAt]; simp only [h, Nat.reduceEqDiff, ↓reduceIte]

theorem lvlsAt_nil (h : lvlTag' mem b i = 5) : lvlsAt mem b i = [] := by
  rw [lvlsAt]; simp only [h, Nat.reduceEqDiff, ↓reduceIte]

theorem lvlsAt_cons (h : lvlTag' mem b i = 6) (h2 : lvlC2 mem b i < i) :
    lvlsAt mem b i = lvlAt mem b (lvlC1 mem b i) :: lvlsAt mem b (lvlC2 mem b i) := by
  rw [lvlsAt]; simp only [h, h2, ↓reduceIte]

end Unfold

/-- What a level record at `p` with hash record at `p + 2` says of a level. -/
structure LvlDenotes (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (p : BitVec 64) (l : Level) : Prop where
  hash : readHash4 mem (p + 2#64) = lvlHash H l
  blocks : ∀ x ∈ lvlHashBlocks H l, Q x
  bounded : levelBounded64 l
  closed : recHp mem p = 0#64 → Level.params l = [] ∧ ∀ σ, Level.eval σ l = (recVal mem p).toNat

/-- What a level-list record says of a list of levels. -/
structure LvlsDenotes (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (p : BitVec 64) (ls : List Level) : Prop where
  hash : readHash4 mem (p + 2#64) = lvlListHash H ls
  blocks : ∀ x ∈ lvlListHashBlocks H ls, Q x
  bounded : ∀ l ∈ ls, levelBounded64 l
  closed : recHp mem p = 0#64 → ∀ l ∈ ls, Level.params l = []
  length : ls.length = (recVal mem p).toNat

theorem or_bit_zero {a b : BitVec 64} (h : a ||| b = 0#64) : a = 0#64 ∧ b = 0#64 :=
  (or_eq_zero_iff_and a b).mp h

theorem toNat_maxW (a b : BitVec 64) : (maxW a b).toNat = Max.max a.toNat b.toNat := by
  unfold maxW; split <;> omega

/-- A shifted word stays below `2 ^ 48`, so adding one to it does not wrap when the sum is again
a word shifted by 16. -/
theorem recVal_succ {x v : BitVec 64} (h : x >>> 16 = v + 1#64) (hv : v.toNat < 2 ^ 48) :
    (x >>> 16).toNat = v.toNat + 1 := by
  rw [h, BitVec.toNat_add]
  change (v.toNat + 1) % 2 ^ 64 = _
  omega

theorem recVal_lt (x : BitVec 64) : (x >>> 16).toNat < 2 ^ 48 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt; omega

theorem ofNat_lo32 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := bv64_ofNat_toNat x

/-- **The certified level table means what it says.** -/
theorem lvlTable_sound {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {b : BitVec 64}
    (hT : LvlTableOk H Q mem b) : ∀ i : Nat, i < nLvl mem b →
      (lvlTag' mem b i < 5 → LvlDenotes H Q mem (lvlPtr mem b (BitVec.ofNat 64 i)) (lvlAt mem b i)) ∧
      ((lvlTag' mem b i = 5 ∨ lvlTag' mem b i = 6) →
        LvlsDenotes H Q mem (lvlPtr mem b (BitVec.ofNat 64 i)) (lvlsAt mem b i)) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
  intro hi
  -- a child: its handle, its record, and what the induction gives
  have child : ∀ (c p : BitVec 64), c.toNat < i → (c.toNat < nLvl mem b ∧ p = lvlPtr mem b c) →
      ((recTag mem p).toNat < 5 → LvlDenotes H Q mem p (lvlAt mem b c.toNat)) ∧
      ((recTag mem p = 5#64 ∨ recTag mem p = 6#64) → LvlsDenotes H Q mem p (lvlsAt mem b c.toNat)) := by
    intro c p hc hp
    have h := ih c.toNat hc hp.1
    simp only [lvlTag', bv64_ofNat_toNat] at h
    rw [hp.2]
    refine ⟨h.1, fun ht => h.2 ?_⟩
    rcases ht with ht | ht <;> rw [ht] <;> decide
  have hrow := hT i hi
  generalize hp0 : lvlPtr mem b (BitVec.ofNat 64 i) = p0 at hrow ⊢
  have tagEq : ∀ t : BitVec 64, (readHash4 mem p0).1 &&& 0xFF#64 = t → lvlTag' mem b i = t.toNat := by
    intro t ht; simp only [lvlTag', hp0]; exact congrArg BitVec.toNat ht
  have c1Eq : lvlC1 mem b i = (lo32 (readHash4 mem p0).2.2.1).toNat := by simp only [lvlC1, hp0]
  have c2Eq : lvlC2 mem b i = (hi32 (readHash4 mem p0).2.2.1).toNat := by simp only [lvlC2, hp0]
  cases hrow with
  | zero tag hp val node =>
    have ht := tagEq _ tag
    have e : lvlAt mem b i = .zero := lvlAt_zero ht
    refine ⟨fun _ => ?_, fun h => by rw [ht] at h; simp at h⟩
    rw [e]
    exact ⟨node.2, by simpa [lvlHashBlocks, zeroHash256] using node.1, trivial,
      fun _ => ⟨rfl, fun σ => by simp only [Level.eval]; exact (congrArg BitVec.toNat val).symm⟩⟩
  | succ p tag lt op lvl hp val node =>
    have ht := tagEq _ tag
    have hc := (child _ p lt op).1 lvl
    have e : lvlAt mem b i = .succ (lvlAt mem b (lo32 (readHash4 mem p0).2.2.1).toNat) := by
      rw [← c1Eq]; exact lvlAt_succ ht (by rw [c1Eq]; exact lt)
    refine ⟨fun _ => ?_, fun h => by rw [ht] at h; simp at h⟩
    rw [e]
    rw [hc.hash] at node
    refine ⟨node.2, ?_, hc.bounded, fun h0 => ?_⟩
    · intro x hx
      simp only [lvlHashBlocks, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact node.1
      · exact hc.blocks x hx
    · obtain ⟨c1, c2⟩ := hc.closed (hp.symm.trans h0)
      refine ⟨c1, fun σ => ?_⟩
      simp only [Level.eval, c2 σ]
      exact (recVal_succ val (recVal_lt _)).symm
  | bin im p q tag lt₁ lt₂ op₁ op₂ lvl₁ lvl₂ hp val pair node =>
    have ht := tagEq _ tag
    have hc := (child _ p lt₁ op₁).1 lvl₁
    have hd := (child _ q lt₂ op₂).1 lvl₂
    rw [hc.hash, hd.hash] at node pair
    have hcl : (readHash4 mem p0).1 >>> 8 &&& 1#64 = 0#64 →
        (Level.params (lvlAt mem b (lo32 (readHash4 mem p0).2.2.1).toNat) = [] ∧
          Level.params (lvlAt mem b (hi32 (readHash4 mem p0).2.2.1).toNat) = []) ∧
        ∀ σ, (if im then Level.imax (lvlAt mem b (lo32 (readHash4 mem p0).2.2.1).toNat)
            (lvlAt mem b (hi32 (readHash4 mem p0).2.2.1).toNat)
          else Level.max (lvlAt mem b (lo32 (readHash4 mem p0).2.2.1).toNat)
            (lvlAt mem b (hi32 (readHash4 mem p0).2.2.1).toNat)).eval σ = ((readHash4 mem p0).1 >>> 16).toNat := by
      intro h0
      obtain ⟨h1, h2⟩ := or_bit_zero (hp.symm.trans h0)
      obtain ⟨c1, c2⟩ := hc.closed h1
      obtain ⟨d1, d2⟩ := hd.closed h2
      refine ⟨⟨c1, d1⟩, fun σ => ?_⟩
      rw [val]
      cases im
      · simp only [Bool.false_eq_true, false_and, ↓reduceIte, Level.eval, c2 σ, d2 σ, toNat_maxW]
      · by_cases hz : recVal mem q = 0#64
        · have hz' : (recVal mem q).toNat = 0 := congrArg BitVec.toNat hz
          simp only [↓reduceIte, Level.eval, c2 σ, d2 σ, hz, hz', h2, true_and]; rfl
        · have hz' : ¬ (recVal mem q).toNat = 0 := fun h => hz (BitVec.eq_of_toNat_eq h)
          simp only [↓reduceIte, Level.eval, c2 σ, d2 σ, hz, hz', false_and, and_false, toNat_maxW]
    cases im
    · have e : lvlAt mem b i = .max (lvlAt mem b (lo32 (readHash4 mem p0).2.2.1).toNat)
          (lvlAt mem b (hi32 (readHash4 mem p0).2.2.1).toNat) := by
        rw [← c1Eq, ← c2Eq]; exact lvlAt_max ht (by rw [c1Eq]; exact lt₁) (by rw [c2Eq]; exact lt₂)
      refine ⟨fun _ => ?_, fun h => by rw [ht] at h; simp at h⟩
      rw [e]
      refine ⟨node.2, ?_, ⟨hc.bounded, hd.bounded⟩, fun h0 => ?_⟩
      · intro x hx
        simp only [lvlHashBlocks, List.mem_cons, List.mem_append] at hx
        rcases hx with rfl | rfl | hx | hx
        · exact node.1
        · exact pair
        · exact hc.blocks x hx
        · exact hd.blocks x hx
      · obtain ⟨⟨c1, d1⟩, hv⟩ := hcl h0
        exact ⟨by simp only [Level.params, c1, d1, List.append_nil], hv⟩
    · have e : lvlAt mem b i = .imax (lvlAt mem b (lo32 (readHash4 mem p0).2.2.1).toNat)
          (lvlAt mem b (hi32 (readHash4 mem p0).2.2.1).toNat) := by
        rw [← c1Eq, ← c2Eq]; exact lvlAt_imax ht (by rw [c1Eq]; exact lt₁) (by rw [c2Eq]; exact lt₂)
      refine ⟨fun _ => ?_, fun h => by rw [ht] at h; simp at h⟩
      rw [e]
      refine ⟨node.2, ?_, ⟨hc.bounded, hd.bounded⟩, fun h0 => ?_⟩
      · intro x hx
        simp only [lvlHashBlocks, List.mem_cons, List.mem_append] at hx
        rcases hx with rfl | rfl | hx | hx
        · exact node.1
        · exact pair
        · exact hc.blocks x hx
        · exact hd.blocks x hx
      · obtain ⟨⟨c1, d1⟩, hv⟩ := hcl h0
        exact ⟨by simp only [Level.params, c1, d1, List.append_nil], hv⟩
  | param tag hp node =>
    have ht := tagEq _ tag
    have e : lvlAt mem b i = .param (lo32 (readHash4 mem p0).2.2.1).toNat := by
      rw [← c1Eq]; exact lvlAt_param ht
    refine ⟨fun _ => ?_, fun h => by rw [ht] at h; simp at h⟩
    rw [e]
    refine ⟨?_, ?_, (lo32 _).isLt, fun h0 => ?_⟩
    · rw [node.2]; simp only [lvlHash, bv64_ofNat_toNat]
    · intro x hx
      simp only [lvlHashBlocks, List.mem_singleton, bv64_ofNat_toNat] at hx
      rw [hx]; exact node.1
    · have h1 : (readHash4 mem p0).1 >>> 8 &&& 1#64 = 0#64 := h0
      rw [hp] at h1; exact absurd h1 (by decide)
  | nil tag hp val node =>
    have ht := tagEq _ tag
    have e : lvlsAt mem b i = [] := lvlsAt_nil ht
    refine ⟨fun h => by rw [ht] at h; simp at h, fun _ => ?_⟩
    rw [e]
    exact ⟨node.2, by simpa [lvlListHashBlocks, zeroHash256] using node.1, by simp, by simp,
      (congrArg BitVec.toNat val).symm⟩
  | cons p q tag lt₁ lt₂ op₁ op₂ lvl₁ lst₂ hp val pair node =>
    have ht := tagEq _ tag
    have hc := (child _ p lt₁ op₁).1 lvl₁
    have hd := (child _ q lt₂ op₂).2 lst₂
    rw [hc.hash, hd.hash] at node pair
    have e : lvlsAt mem b i = lvlAt mem b (lo32 (readHash4 mem p0).2.2.1).toNat ::
        lvlsAt mem b (hi32 (readHash4 mem p0).2.2.1).toNat := by
      rw [← c1Eq, ← c2Eq]; exact lvlsAt_cons ht (by rw [c2Eq]; exact lt₂)
    refine ⟨fun h => by rw [ht] at h; simp at h, fun _ => ?_⟩
    rw [e]
    refine ⟨node.2, ?_, ?_, fun h0 => ?_, ?_⟩
    · intro x hx
      simp only [lvlListHashBlocks, List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | rfl | hx | hx
      · exact node.1
      · exact pair
      · exact hc.blocks x hx
      · exact hd.blocks x hx
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hc.bounded
      · exact hd.bounded l hl
    · obtain ⟨h1, h2⟩ := or_bit_zero (hp.symm.trans h0)
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact (hc.closed h1).1
      · exact hd.closed h2 l hl
    · rw [List.length_cons, hd.length]
      exact (recVal_succ val (recVal_lt _)).symm

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zlCheckLvlSrc_eval_sound
  PanZk.ZkLean.SemVmBookSound.lvlTable_sound
