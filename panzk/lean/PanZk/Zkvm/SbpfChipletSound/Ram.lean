-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfRam
import PanZk.Zkvm.SbpfChipletSound.MemCommon

/-!
# `PanZk.Zkvm.SbpfChipletSound.Ram`: the record table holds the word machine's memory

Record `i` of the RAM table is the two cells `recBase + 2 i`. `RamAt heap cfg m₀ recBase own m`: the
records before cell `own` are linked, each touched word has one record of its own, the last value of
every touched word is that of the bytes `m`, and every other byte of `m` is that of `m₀`. `RamAt.access`: a record at `own` that names its
predecessor (`Access`) read what `m` holds, and the table with it holds any `m'` whose word there is
the record's new value.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfWordSem (Bytes Cfg readLE alignW alignW_toNat ramOk inputBase)

set_option autoImplicit false

/-- The number of a cell pair, `0` for the cell `0`. -/
def recIdx (recBase c : BitVec 64) : Nat := if c = 0#64 then 0 else (c - recBase).toNat / 2

/-- Record `i`, its address with the tag. -/
def recOf (mem : Heap) (recBase : BitVec 64) (i : Nat) : SbpfRam.Rec :=
  let c := recBase + BitVec.ofNat 64 (2 * i)
  { addr := (mem c).1
    after := (mem c).2
    prev := ((mem (c + 1#64)).1 <<< 1).toNat / 2
    next := recIdx recBase (mem (c + 1#64)).2 }

/-- The address `key` of a touched word: an aligned word all of whose bytes are mapped, or, tagged
in bit 0, the word the input ends in. -/
def KeyOk (cfg : Cfg) (key : BitVec 64) : Prop :=
  if key.getLsbD 0 then
    inputBase.toNat ≤ (alignW key).toNat ∧ key = alignW key + 1#64 ∧
      (alignW key).toNat < inputBase.toNat + cfg.inputLen.toNat ∧
      inputBase.toNat + cfg.inputLen.toNat < (alignW key).toNat + 8
  else key = alignW key ∧ ramOk cfg key 8 = true

/-- How many bytes of the word `key` are mapped. -/
def keyLen (cfg : Cfg) (key : BitVec 64) : Nat :=
  if key.getLsbD 0 then inputBase.toNat + cfg.inputLen.toNat - (alignW key).toNat else 8

/-- The word `v` is what the mapped bytes of the word `key` spell in `m`. -/
def Holds8 (cfg : Cfg) (m : Bytes) (key v : BitVec 64) : Prop :=
  ∀ k < keyLen cfg key, (v >>> (8 * k)).setWidth 8 = m (alignW key + BitVec.ofNat 64 k)

/-- The records before the cell `own` hold the bytes `m`, which are `m₀` outside the touched words. A
record pointer that has wrapped around is below `recBase`, where no access is possible. The number of
touched words is the header's (cell `9`). -/
structure RamAt (mem : Heap) (cfg : Cfg) (m₀ : Bytes) (recBase own : BitVec 64) (m : Bytes) : Prop where
  pos : 1 < recBase.toNat
  table : own.toNat < recBase.toNat ∨ ∃ nd i : Nat, nd = (mem 9#64).1.toNat ∧ nd ≤ i ∧ own.toNat = recBase.toNat + 2 * i ∧
    SbpfRam.Distinct (recOf mem recBase) nd ∧ SbpfRam.Linked (recOf mem recBase) nd i ∧
    (∀ key v, SbpfRam.mem (recOf mem recBase) i key = some v → KeyOk cfg key ∧ Holds8 cfg m key v) ∧
    ∀ a, (∀ key v, SbpfRam.mem (recOf mem recBase) i key = some v → alignW key ≠ alignW a) → m a = m₀ a

theorem recOf_at {recBase own : BitVec 64} {i : Nat} (h : own.toNat = recBase.toNat + 2 * i) :
    recBase + BitVec.ofNat 64 (2 * i) = own := by
  apply BitVec.eq_of_toNat_eq
  have := own.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- No region reaches into the next one's window. -/
structure Fits (cfg : Cfg) : Prop where
  stack : cfg.stackLen.toNat < 2 ^ 32
  gapped : cfg.gaps = true → cfg.stackLen.toNat < 2 ^ 31
  heap : cfg.heapLen.toNat < 2 ^ 32
  input : cfg.inputLen.toNat < 2 ^ 32

/-- Two touched words are the same word only under the same address. -/
theorem key_unique {cfg : Cfg} {k k' : BitVec 64} (hf : Fits cfg)
    (h : KeyOk cfg k) (h' : KeyOk cfg k') (e : alignW k = alignW k') : k = k' := by
  unfold KeyOk at h h'
  have base : inputBase.toNat = 0x400000000 := rfl
  -- A word that is mapped whole is not the one the input ends in.
  have cross : ∀ {a b : BitVec 64}, a = alignW a → ramOk cfg a 8 = true → alignW a = alignW b →
      inputBase.toNat ≤ (alignW b).toNat → (alignW b).toNat < inputBase.toNat + cfg.inputLen.toNat →
      inputBase.toNat + cfg.inputLen.toNat < (alignW b).toNat + 8 → False := by
    intro a b ha hr hab h1 h2 h3
    rw [← hab, ← ha] at h1 h2 h3
    have hs := hf.stack; have hg := hf.gapped; have hh := hf.heap
    have hs1 : SbpfWordSem.stackBase.toNat = 0x200000000 := rfl
    have hh1 : SbpfWordSem.heapBase.toNat = 0x300000000 := rfl
    have hal := a.isLt
    simp only [ramOk, SbpfWordSem.inStack, SbpfWordSem.inRegion, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      BitVec.le_def, BitVec.toNat_sub, SbpfWordSem.frameSize] at hr
    rcases hr with (hr | hr) | hr
    · split at hr
      · rename_i hgap
        have := hg hgap
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        obtain ⟨q1, ⟨q2, q3⟩, q4⟩ := hr
        replace q3 := of_decide_eq_true q3; replace q4 := of_decide_eq_true q4
        omega
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        omega
    · omega
    · omega
  by_cases b : k.getLsbD 0 = true <;> by_cases b' : k'.getLsbD 0 = true <;>
    simp only [b, b', ↓reduceIte, Bool.false_eq_true] at h h'
  · rw [h.2.1, h'.2.1, e]
  · exact (cross h'.1 h'.2 e.symm h.1 h.2.2.1 h.2.2.2).elim
  · exact (cross h.1 h.2 e h'.1 h'.2.2.1 h'.2.2.2).elim
  · rw [h.1, h'.1, e]

/-- `m'` is `m` but for the bytes of the aligned word `w`. -/
def SameBut (m m' : Bytes) (w : BitVec 64) : Prop := ∀ a, alignW a ≠ w → m' a = m a

theorem alignW_add_small (a : BitVec 64) {k : Nat} (hk : k < 8) : alignW (alignW a + BitVec.ofNat 64 k) = alignW a := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  have h := alignW_toNat a
  rw [alignW_toNat, BitVec.toNat_add, BitVec.toNat_ofNat, h]
  omega

theorem keyLen_le {cfg : Cfg} {k : BitVec 64} (h : KeyOk cfg k) : keyLen cfg k ≤ 8 := by
  unfold KeyOk at h
  unfold keyLen
  split
  · rename_i hb; rw [ite_eq_left hb] at h; omega
  · exact Nat.le_refl _

/-- **An access reads the memory, and moves the table one record on.** -/
theorem RamAt.access {mem : Heap} {cfg : Cfg} {m₀ : Bytes} {recBase own key old after : BitVec 64} {m : Bytes}
    (hf : Fits cfg)
    (hr : RamAt mem cfg m₀ recBase own m) (ha : Access mem recBase own key old after) :
    KeyOk cfg key ∧ Holds8 cfg m key old ∧
      ∀ m', SameBut m m' (alignW key) → Holds8 cfg m' key after →
        RamAt mem cfg m₀ recBase (own + 2#64) m' := by
  obtain ⟨h1, p, hp, h2, h3, h4, h5⟩ := ha
  have hpos := hr.pos
  rcases hr.table with hdead | ⟨nd, i, hnd, hi, ho, hd, hl, hm, hrest⟩
  · omega
  have hob := own.isLt
  have hbb := recBase.isLt
  -- The predecessor's number.
  generalize hq : (mem (own + 1#64)).1 <<< 1 = q at hp
  have hpn : p.toNat = recBase.toNat + q.toNat := by
    have := q.isLt
    have e := congrArg BitVec.toNat hp
    rw [BitVec.toNat_add] at e
    omega
  have hqe : q.toNat % 2 = 0 := by
    rw [← hq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have hpi : p.toNat = recBase.toNat + 2 * (q.toNat / 2) := by omega
  have hprev : (recOf mem recBase i).prev = q.toNat / 2 := by
    unfold recOf; dsimp only; rw [recOf_at ho, hq]
  have hcur : (recOf mem recBase i).addr = key ∧ (recOf mem recBase i).after = after := by
    unfold recOf; dsimp only; rw [recOf_at ho, h1]; exact ⟨rfl, rfl⟩
  have hpre : (recOf mem recBase (q.toNat / 2)).addr = key ∧ (recOf mem recBase (q.toNat / 2)).after = old ∧
      (recOf mem recBase (q.toNat / 2)).next = i := by
    unfold recOf; dsimp only; rw [recOf_at hpi, h2, h3]
    refine ⟨rfl, rfl, ?_⟩
    have hne : own ≠ 0#64 := fun e => by rw [e] at h5; exact absurd h5 (Nat.not_lt_zero _)
    unfold recIdx
    rw [ite_eq_right hne, BitVec.toNat_sub]
    omega
  have hl' : SbpfRam.Linked (recOf mem recBase) nd (i + 1) := by
    intro j hj hj'
    by_cases e : j = i
    · subst e
      rw [hprev, hcur.1]
      exact ⟨by omega, hpre.1, hpre.2.2⟩
    · exact hl j hj (by omega)
  have hold := SbpfRam.access_reads_memory hd hl' hi (Nat.lt_succ_self i)
  rw [hprev, hcur.1, hpre.2.1] at hold
  obtain ⟨k1, k2⟩ := hm key old hold
  refine ⟨k1, k2, fun m' hsame hafter => ⟨hpos, ?_⟩⟩
  have hnext : (own + 2#64).toNat = (own.toNat + 2) % 2 ^ 64 := by rw [BitVec.toNat_add]; rfl
  by_cases hwrap : own.toNat + 2 < 2 ^ 64
  case neg => exact .inl (by omega)
  refine .inr ⟨nd, i + 1, hnd, by omega, by omega, hd, hl', ?_, ?_⟩
  · intro key' v hv
    simp only [SbpfRam.mem] at hv
    split at hv
    · rename_i e
      rw [hcur.1] at e
      subst e
      rw [hcur.2, Option.some.injEq] at hv
      subst hv
      exact ⟨k1, hafter⟩
    · rename_i e
      rw [hcur.1] at e
      obtain ⟨j1, j2⟩ := hm key' v hv
      refine ⟨j1, fun k hk => ?_⟩
      have hk8 : k < 8 := Nat.lt_of_lt_of_le hk (keyLen_le j1)
      rw [j2 k hk, hsame]
      rw [alignW_add_small _ hk8]
      exact fun he => e (key_unique hf k1 j1 he.symm)
  · intro a ha
    have hkey := ha key after (by simp only [SbpfRam.mem]; rw [ite_eq_left hcur.1, hcur.2])
    rw [hsame a (fun e => hkey e.symm)]
    refine hrest a fun key' v hv => ?_
    by_cases e : key' = key
    · rw [e]; exact hkey
    · exact ha key' v (by simp only [SbpfRam.mem]; rw [hcur.1, ite_eq_right (fun h => e h.symm)]; exact hv)

/-- A read: the record's new value is its old one. -/
theorem RamAt.read {mem : Heap} {cfg : Cfg} {m₀ : Bytes} {recBase own key old : BitVec 64} {m : Bytes}
    (hf : Fits cfg)
    (hr : RamAt mem cfg m₀ recBase own m) (ha : Access mem recBase own key old old) :
    KeyOk cfg key ∧ Holds8 cfg m key old ∧ RamAt mem cfg m₀ recBase (own + 2#64) m := by
  obtain ⟨h1, h2, h3⟩ := hr.access hf ha
  exact ⟨h1, h2, h3 m (fun _ _ => rfl) h2⟩

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.RamAt.access
  PanZk.Zkvm.SbpfChipletSound.RamAt.read
