-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Cfg.Sound
import RvLift.Cfg.Received
import Dsig.Tactics.StdAxioms

/-!
# From the RV closing checks to `RvLift.Isa.Halts`

The halt theorem takes two premises about the guest trace. Showing that a run of
the six emitted regions establishes them remains a separate obligation.
1. A deterministic bijection `inv : Fin M → Fin M` mapping chronological `ops[t]` to a sorted
   table `sorted[j] = (t_j, op_j)` (`MemInvSortedOk`):
   - `inv[t] < M` and `sorted[inv[t]] = (t, ops[t])` (`rvcfg_mem_perm`);
   - `sorted` is strictly increasing in `(addr, t)`, every `addr` satisfies `e.portKey`, the first
     access to each `addr` reads `e.cell addr`, and every subsequent access reads the prior write
     (`rvcfg_mem_sorted`).
2. `checksCfgFrames book input output ops frames = true` (`rvcfg_entry`, `rvcfg_frame_loop`,
   `rvcfg_rstep`, `rvcfg_merkle`).

Here we prove:
- `imageCell_eq_elfCell`: the 8-byte OR-shift image-cell assembly matches `Elf.cell` (`Mem.read64`).
- `roSegRanges_iff_portKey`: the non-wrapping inclusive read-only segment overlap check matches
  `Elf.portKey` under `e.imageOk = true`.
- `writableDataTable_covers`: any allowed port address outside the aligned writable `.data` ranges
  has initial cell `e.cell k = 0#64`.
- `portValid_of_inv_sorted`: `MemInvSortedOk e ops sorted inv → Arx.PortValid e ops`.
- `rvcfg_closing_halts_sound`: `MemInvSortedOk` + `checksCfgFrames` → `Halts book.elf input output`.
- Four `#tooth` refuters (stale RAM read, duplicate `inv` slot, ROM write, unaligned access).
-/

namespace RvLift.Cfg.ClosingBridge

open RvLift RvLift.Isa RvLift.Cfg
open Dsig.Piop.MemCheck Dsig.Piop.MemTwist

set_option autoImplicit false

/-- Exact memory consistency predicate checked by `rvcfg_mem_perm` and `rvcfg_mem_sorted`:
`sorted` holds `(t, op)` pairs in strictly ascending `(op.key, t)` order, `inv[t]` witnesses a
left-invertible map `Fin ops.length → Fin sorted.length`, every address satisfies `e.portKey`,
the first entry of each address group reads `e.cell addr`, and each subsequent entry in the same
group reads the previous write. -/
structure MemInvSortedOk (e : Elf) (ops : List Arx.PW) (sorted : List (Nat × Arx.PW))
    (inv : List Nat) : Prop where
  lenEq : sorted.length = ops.length
  invLen : inv.length = ops.length
  perm : ∀ (t : Nat) (ht : t < ops.length),
    ∃ (hj : inv[t]'(by rw [invLen]; exact ht) < sorted.length),
      sorted[inv[t]'(by rw [invLen]; exact ht)]'hj = (t, ops[t]'ht)
  portKey : ∀ p ∈ sorted, e.portKey p.2.key = true
  firstInit : ∀ (j : Nat) (hj : j < sorted.length),
    (j = 0 ∨ ∀ hprev : j - 1 < sorted.length, (sorted[j - 1]'hprev).2.key ≠ (sorted[j]'hj).2.key) →
    (sorted[j]'hj).2.rd = e.cell (sorted[j]'hj).2.key
  step : ∀ (j : Nat) (hj : j + 1 < sorted.length),
    let a := sorted[j]'(Nat.lt_of_succ_lt hj)
    let b := sorted[j + 1]'hj
    a.2.key.toNat < b.2.key.toNat ∨
      (a.2.key = b.2.key ∧ a.1 < b.1 ∧ b.2.rd = a.2.wr)

/-! ## The sorted table contains each chronological access exactly once -/

/-- Remove one occurrence for each distinct element of a list of equal length. -/
private theorem perm_of_coverage {α : Type} [DecidableEq α] :
    ∀ (r l : List α), r.Nodup → (∀ x ∈ r, x ∈ l) → l.length = r.length → l.Perm r
  | [], l, _, _, len => by rw [List.eq_nil_of_length_eq_zero len]
  | x :: r, l, nd, cov, len => by
    obtain ⟨nx, nr⟩ := List.nodup_cons.1 nd
    have hx := cov x List.mem_cons_self
    refine (List.perm_cons_erase hx).trans (List.Perm.cons x (perm_of_coverage r _ nr (fun y hy => ?_) ?_))
    · exact (List.mem_erase_of_ne (by rintro rfl; exact nx hy)).2 (cov y (List.mem_cons_of_mem _ hy))
    · rw [List.length_erase_of_mem hx, len]; simp

/-- Match `MemTwist.accs`, which numbers accesses from one and sets the source field to zero. -/
private def toAcc (p : Nat × Arx.PW) : Access Word Word :=
  ⟨p.2.key, p.1 + 1, 0, p.2.rd, p.2.wr⟩

private theorem accs_eq_zipIdx_map : ∀ (t0 : Nat) (ops : List Arx.PW),
    accs t0 (ops.map Arx.PW.top) = (ops.zipIdx t0).map (fun p => toAcc (p.2, p.1))
  | _, [] => rfl
  | t0, o :: os => by
    simp only [List.map_cons, accs, List.zipIdx_cons, accs_eq_zipIdx_map (t0 + 1) os]
    rfl

private theorem sorted_perm_accs {e : Elf} {ops : List Arx.PW} {sorted : List (Nat × Arx.PW)}
    {inv : List Nat} (h : MemInvSortedOk e ops sorted inv) :
    (sorted.map toAcc).Perm (accs 0 (ops.map Arx.PW.top)) := by
  refine perm_of_coverage _ _ ?_ ?_ ?_
  · exact (Arx.accs_time 0 (ops.map Arx.PW.top)).imp fun {a b} ht he =>
      Nat.ne_of_lt ht (congrArg (fun x : Access Word Word => x.time) he)
  · rw [accs_eq_zipIdx_map]
    intro x hx
    obtain ⟨⟨o, t⟩, ht, rfl⟩ := List.mem_map.mp hx
    have ho : ops[t]? = some o := List.mem_zipIdx_iff_getElem?.mp ht
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp ho
    obtain ⟨hj, he⟩ := h.perm t lt
    exact List.mem_map.mpr ⟨_, List.getElem_mem hj, congrArg toAcc he⟩
  · simp [accs_eq_zipIdx_map, h.lenEq]

/-! ## Group-level `VChain` extraction from sorted `(addr, t)` -/

private theorem sorted_keys_mono {e : Elf} {ops : List Arx.PW} {sorted : List (Nat × Arx.PW)}
    {inv : List Nat} (h : MemInvSortedOk e ops sorted inv) :
    ∀ {i j : Nat} (hi : i < sorted.length) (hj : j < sorted.length),
      i ≤ j → (sorted[i]'hi).2.key.toNat ≤ (sorted[j]'hj).2.key.toNat := by
  intro i j hi hj hle
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i = j + 1
    · subst he; exact Nat.le_refl _
    · have hij : i ≤ j := by omega
      have h1 := ih (Nat.lt_of_succ_lt hj) hij
      rcases h.step j hj with hlt | ⟨heq, _, _⟩
      · omega
      · rw [← heq]; exact h1

/-- Final value of key `k` after `sorted` (last write in `sorted`, or `e.cell k` if never accessed). -/
private def finalVal (e : Elf) (sorted : List (Nat × Arx.PW)) (k : Word) : Word :=
  match (sorted.filter (fun p => p.2.key == k)).getLast? with
  | some p => p.2.wr
  | none => e.cell k

/-- Filter of a suffix of `sorted` where every entry has key `> k` is empty. -/
private theorem filter_drop_gt_nil {e : Elf} {ops : List Arx.PW} {sorted : List (Nat × Arx.PW)}
    {inv : List Nat} (h : MemInvSortedOk e ops sorted inv) (k : Word) :
    ∀ (m i : Nat), i + m = sorted.length →
      (∀ hi : i < sorted.length, k.toNat < (sorted[i]'hi).2.key.toNat) →
      (sorted.drop i).filter (fun p => p.2.key == k) = []
  | 0, i, hm, _ => by rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | m + 1, i, hm, hgt => by
    have hi : i < sorted.length := by omega
    rw [List.drop_eq_getElem_cons hi, List.filter_cons]
    have hne : (sorted[i]'hi).2.key ≠ k := fun heq => by
      have := hgt hi; rw [heq] at this; omega
    simp only [beq_iff_eq, hne, ↓reduceIte]
    exact filter_drop_gt_nil h k m (i + 1) (by omega) (fun hi1 => by
      have hm' := sorted_keys_mono h hi hi1 (Nat.le_succ i)
      have := hgt hi; omega)

/-- Build `VChain` for key `k` from a suffix starting at index `i` where `sorted[i]` is either
already past `k` or belongs to the contiguous `k`-group with current value `cur` and time bound `b`. -/
private theorem vchain_after_start {e : Elf} {ops : List Arx.PW} {sorted : List (Nat × Arx.PW)}
    {inv : List Nat} (h : MemInvSortedOk e ops sorted inv) (k : Word) :
    ∀ (m i : Nat) (_hm : i + m = sorted.length) (cur : Word) (b : Nat),
      (∀ hi : i < sorted.length, (sorted[i]'hi).2.key = k →
        cur = (sorted[i]'hi).2.rd ∧ b < (sorted[i]'hi).1 + 1) →
      (∀ hi : i < sorted.length, k.toNat ≤ (sorted[i]'hi).2.key.toNat) →
      VChain (some cur) b (((sorted.drop i).filter (fun p => p.2.key == k)).map toAcc)
        (some (match ((sorted.drop i).filter (fun p => p.2.key == k)).getLast? with
               | some p => p.2.wr
               | none => cur))
  | 0, i, hm, cur, b, _, _ => by
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | m + 1, i, hm, cur, b, hcur, hge => by
    have hi : i < sorted.length := by omega
    rw [List.drop_eq_getElem_cons hi, List.filter_cons]
    by_cases hk : (sorted[i]'hi).2.key = k
    · simp only [beq_iff_eq, hk, ↓reduceIte, List.map_cons]
      obtain ⟨hc, hb⟩ := hcur hi hk
      refine ⟨congrArg some hc, hb, ?_⟩
      have hge1 : ∀ hi1 : i + 1 < sorted.length, k.toNat ≤ (sorted[i + 1]'hi1).2.key.toNat := by
        intro hi1
        have := sorted_keys_mono h hi hi1 (Nat.le_succ i)
        rw [hk] at this; exact this
      have hcur1 : ∀ hi1 : i + 1 < sorted.length, (sorted[i + 1]'hi1).2.key = k →
          (sorted[i]'hi).2.wr = (sorted[i + 1]'hi1).2.rd ∧
            (sorted[i]'hi).1 + 1 < (sorted[i + 1]'hi1).1 + 1 := by
        intro hi1 hk1
        rcases h.step i hi1 with hlt | ⟨_, ht, hrd⟩
        · rw [hk, hk1] at hlt; omega
        · exact ⟨hrd.symm, Nat.succ_lt_succ ht⟩
      have ih := vchain_after_start h k m (i + 1) (by omega)
        (sorted[i]'hi).2.wr ((sorted[i]'hi).1 + 1) hcur1 hge1
      cases hrest : (sorted.drop (i + 1)).filter (fun p => p.2.key == k) with
      | nil => simpa only [hrest, toAcc, List.getLast?_nil, List.getLast?_singleton] using ih
      | cons x xs =>
        have hgl := List.getLast?_eq_some_getLast (List.cons_ne_nil x xs)
        simpa only [hrest, toAcc, List.getLast?_cons_cons, hgl] using ih
    · have hgt : k.toNat < (sorted[i]'hi).2.key.toNat := by
        have hle := hge hi
        have hne : (sorted[i]'hi).2.key.toNat ≠ k.toNat := fun he => hk (BitVec.eq_of_toNat_eq he)
        omega
      have hnil := filter_drop_gt_nil h k (m + 1) i hm (fun hi' => by simpa using hgt)
      rw [List.drop_eq_getElem_cons hi, List.filter_cons] at hnil
      simp only [beq_iff_eq, hk, ↓reduceIte] at hnil ⊢
      rw [hnil]; rfl

/-- Scan past all entries with key `< k`, then apply `vchain_after_start`. -/
private theorem vchain_from_any {e : Elf} {ops : List Arx.PW} {sorted : List (Nat × Arx.PW)}
    {inv : List Nat} (h : MemInvSortedOk e ops sorted inv) (k : Word) :
    ∀ (m i : Nat) (_hm : i + m = sorted.length),
      (i = 0 ∨ ∀ hprev : i - 1 < sorted.length, (sorted[i - 1]'hprev).2.key.toNat < k.toNat) →
      VChain (some (e.cell k)) 0 (((sorted.drop i).filter (fun p => p.2.key == k)).map toAcc)
        (some (match ((sorted.drop i).filter (fun p => p.2.key == k)).getLast? with
               | some p => p.2.wr
               | none => e.cell k))
  | 0, i, hm, _ => by
    rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | m + 1, i, hm, hprev => by
    have hi : i < sorted.length := by omega
    by_cases hlt : (sorted[i]'hi).2.key.toNat < k.toNat
    · rw [List.drop_eq_getElem_cons hi, List.filter_cons]
      have hne : (sorted[i]'hi).2.key ≠ k := fun he => by rw [he] at hlt; omega
      simp only [beq_iff_eq, hne, ↓reduceIte]
      exact vchain_from_any h k m (i + 1) (by omega) (.inr fun hp => by simpa using hlt)
    · have hge : ∀ hi' : i < sorted.length, k.toNat ≤ (sorted[i]'hi').2.key.toNat := fun _ => by omega
      have hcur : ∀ hi' : i < sorted.length, (sorted[i]'hi').2.key = k →
          e.cell k = (sorted[i]'hi').2.rd ∧ 0 < (sorted[i]'hi').1 + 1 := by
        intro hi' hk
        refine ⟨?_, Nat.succ_pos _⟩
        have hfirst : i = 0 ∨ ∀ hp : i - 1 < sorted.length,
            (sorted[i - 1]'hp).2.key ≠ (sorted[i]'hi').2.key := by
          rcases hprev with rfl | hp
          · exact .inl rfl
          · exact .inr fun hp' heq => by
              have := hp hp'; rw [heq, hk] at this; omega
        have := h.firstInit i hi' hfirst
        rw [hk] at this
        exact this.symm
      exact vchain_after_start h k (m + 1) i hm (e.cell k) 0 hcur hge

/-- **Deterministic `inv`/`sorted` bijection + sorted address/time chain implies `Arx.PortValid`.** -/
theorem portValid_of_inv_sorted {e : Elf} {ops : List Arx.PW} {sorted : List (Nat × Arx.PW)}
    {inv : List Nat} (h : MemInvSortedOk e ops sorted inv) :
    Arx.PortValid e ops := by
  let ks := sorted.map (·.2.key)
  refine ⟨ks, entries ks (finalVal e sorted), ?_, ?_⟩
  · intro k hk
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
    exact h.portKey p hp
  · intro k
    have hperm_k : ((sorted.filter (fun p => p.2.key == k)).map toAcc).Perm
        (accOf (accs 0 (ops.map Arx.PW.top)) k) := by
      have keyTest : (fun p : Nat × Arx.PW => p.2.key == k) =
          (fun p => decide ((toAcc p).key = k)) := by
        funext p
        apply Bool.eq_iff_iff.mpr
        rw [beq_iff_eq]
        exact ⟨fun hk => decide_eq_true hk, fun hd => of_decide_eq_true hd⟩
      have hp := (sorted_perm_accs h).filter (fun a => decide (a.key = k))
      rw [List.filter_map] at hp
      rw [keyTest]
      exact hp
    refine ⟨(sorted.filter (fun p => p.2.key == k)).map toAcc, hperm_k, ?_⟩
    rw [lookup_entries, lookup_entries]
    by_cases hmem : k ∈ ks
    · simp only [hmem, ↓reduceIte, finalVal]
      simpa using vchain_from_any h k sorted.length 0 (Nat.zero_add _) (.inl rfl)
    · simp only [hmem, ↓reduceIte]
      have hnil : sorted.filter (fun p => p.2.key == k) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp heq
        simp only [beq_iff_eq] at heq
        exact hmem (List.mem_map.mpr ⟨p, hp, heq⟩)
      rw [hnil]; rfl

/-- **End-to-end RV64IMC guest soundness for `SolanaSquared.RvCfgLeg`**:
if the memory trace satisfies `MemInvSortedOk` and the ordered `R_step` frames pass
`checksCfgFrames`, then the registered RV64IMC ELF binary halts cleanly with exit 0 and
exact output bytes `output`. -/
theorem rvcfg_closing_halts_sound {e : Elf} {book : CfgBook} {input output : List UInt8}
    {ops : List Arx.PW} {sorted : List (Nat × Arx.PW)} {inv : List Nat}
    {frames : List (Nat × Array Word)}
    (hOk : book = partitionElf e ∧ e.imageOk = true)
    (hMem : MemInvSortedOk e ops sorted inv)
    (hFrames : checksCfgFrames book input output ops frames = true) :
    Halts book.elf input output :=
  cfgCircuit_halts_sound hOk
    (cfgProofValid_of_checksCfgFrames (hOk.1 ▸ portValid_of_inv_sorted hMem) hFrames)

/-! ## Helper lemmas tying the emitted table builders to `Elf` semantics -/

/-- Little-endian 8-byte cell assembly matching `SolanaSquared.RvCfgLeg.imageCell` and Rust
`rv_cfg::image_cell`. -/
def imageCell (e : Elf) (addr : Word) : Word :=
  (List.range 8).foldl
    (fun v i => v ||| ((e.imageByte (addr + BitVec.ofNat 64 i)).zeroExtend 64 <<< (8 * i)))
    0#64

private theorem byte_shift_hit (b : BitVec 8) (s k : Nat) (hk : k < 64) (hlo : s ≤ k) (hhi : k < s + 8) :
    (b.zeroExtend 64 <<< s).getLsbD k = b.getLsbD (k - s) := by
  rw [BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
  have h1 : decide (k < 64) = true := decide_eq_true hk
  have h2 : decide (k < s) = false := decide_eq_false (by omega)
  have h3 : decide (k - s < 64) = true := decide_eq_true (by omega)
  simp only [h1, h2, h3, Bool.not_false, Bool.true_and]

private theorem byte_shift_miss (b : BitVec 8) (s k : Nat) (h : k < s ∨ s + 8 ≤ k) :
    (b.zeroExtend 64 <<< s).getLsbD k = false := by
  rw [BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
  rcases h with hlt | hge
  · have h1 : decide (k < s) = true := decide_eq_true hlt
    simp only [h1, Bool.not_true, Bool.and_false, Bool.false_and]
  · rw [BitVec.getLsbD_of_ge b (k - s) (by omega)]
    simp only [Bool.and_false]

private theorem bytes_or_eq_append (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ((((((((0#64 ||| b0.zeroExtend 64 <<< 0) ||| b1.zeroExtend 64 <<< 8) |||
      b2.zeroExtend 64 <<< 16) ||| b3.zeroExtend 64 <<< 24) |||
      b4.zeroExtend 64 <<< 32) ||| b5.zeroExtend 64 <<< 40) |||
      b6.zeroExtend 64 <<< 48) ||| b7.zeroExtend 64 <<< 56) =
    ((b7 ++ b6) ++ (b5 ++ b4)) ++ ((b3 ++ b2) ++ (b1 ++ b0)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, BitVec.getLsbD_append]
  by_cases h0 : k < 8
  · rw [byte_shift_hit b0 0 k hk (by omega) (by omega),
        byte_shift_miss b1 8 k (by omega), byte_shift_miss b2 16 k (by omega),
        byte_shift_miss b3 24 k (by omega), byte_shift_miss b4 32 k (by omega),
        byte_shift_miss b5 40 k (by omega), byte_shift_miss b6 48 k (by omega),
        byte_shift_miss b7 56 k (by omega),
        ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    simp only [Bool.false_or, Bool.or_false, Nat.sub_zero]
  by_cases h1 : k < 16
  · rw [byte_shift_miss b0 0 k (by omega), byte_shift_hit b1 8 k hk (by omega) (by omega),
        byte_shift_miss b2 16 k (by omega), byte_shift_miss b3 24 k (by omega),
        byte_shift_miss b4 32 k (by omega), byte_shift_miss b5 40 k (by omega),
        byte_shift_miss b6 48 k (by omega), byte_shift_miss b7 56 k (by omega),
        ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
    simp only [Bool.false_or, Bool.or_false]
  by_cases h2 : k < 24
  · rw [byte_shift_miss b0 0 k (by omega), byte_shift_miss b1 8 k (by omega),
        byte_shift_hit b2 16 k hk (by omega) (by omega), byte_shift_miss b3 24 k (by omega),
        byte_shift_miss b4 32 k (by omega), byte_shift_miss b5 40 k (by omega),
        byte_shift_miss b6 48 k (by omega), byte_shift_miss b7 56 k (by omega),
        ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [Bool.false_or, Bool.or_false]
  by_cases h3 : k < 32
  · rw [byte_shift_miss b0 0 k (by omega), byte_shift_miss b1 8 k (by omega),
        byte_shift_miss b2 16 k (by omega), byte_shift_hit b3 24 k hk (by omega) (by omega),
        byte_shift_miss b4 32 k (by omega), byte_shift_miss b5 40 k (by omega),
        byte_shift_miss b6 48 k (by omega), byte_shift_miss b7 56 k (by omega),
        ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [Bool.false_or, Bool.or_false, show k - (8 + 8) - 8 = k - 24 by omega]
  by_cases h4 : k < 40
  · rw [byte_shift_miss b0 0 k (by omega), byte_shift_miss b1 8 k (by omega),
        byte_shift_miss b2 16 k (by omega), byte_shift_miss b3 24 k (by omega),
        byte_shift_hit b4 32 k hk (by omega) (by omega), byte_shift_miss b5 40 k (by omega),
        byte_shift_miss b6 48 k (by omega), byte_shift_miss b7 56 k (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    simp only [Bool.false_or, Bool.or_false]
  by_cases h5 : k < 48
  · rw [byte_shift_miss b0 0 k (by omega), byte_shift_miss b1 8 k (by omega),
        byte_shift_miss b2 16 k (by omega), byte_shift_miss b3 24 k (by omega),
        byte_shift_miss b4 32 k (by omega), byte_shift_hit b5 40 k hk (by omega) (by omega),
        byte_shift_miss b6 48 k (by omega), byte_shift_miss b7 56 k (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
    simp only [Bool.false_or, Bool.or_false, show k - (8 + 8 + (8 + 8)) - 8 = k - 40 by omega]
  by_cases h6 : k < 56
  · rw [byte_shift_miss b0 0 k (by omega), byte_shift_miss b1 8 k (by omega),
        byte_shift_miss b2 16 k (by omega), byte_shift_miss b3 24 k (by omega),
        byte_shift_miss b4 32 k (by omega), byte_shift_miss b5 40 k (by omega),
        byte_shift_hit b6 48 k hk (by omega) (by omega), byte_shift_miss b7 56 k (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [Bool.false_or, Bool.or_false, show k - (8 + 8 + (8 + 8)) - (8 + 8) = k - 48 by omega]
  · rw [byte_shift_miss b0 0 k (by omega), byte_shift_miss b1 8 k (by omega),
        byte_shift_miss b2 16 k (by omega), byte_shift_miss b3 24 k (by omega),
        byte_shift_miss b4 32 k (by omega), byte_shift_miss b5 40 k (by omega),
        byte_shift_miss b6 48 k (by omega), byte_shift_hit b7 56 k hk (by omega) (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [Bool.false_or, Bool.or_false, show k - (8 + 8 + (8 + 8)) - (8 + 8) - 8 = k - 56 by omega]

/-- `imageCell e addr` equals `Elf.cell e addr` (`Mem.read64 e.imageByte addr`). -/
theorem imageCell_eq_elfCell (e : Elf) (addr : Word) : imageCell e addr = e.cell addr := by
  unfold imageCell Elf.cell Mem.read64 Mem.read32 Mem.read16
  have h0 : addr + BitVec.ofNat 64 0 = addr := by simp
  have h1 : addr + BitVec.ofNat 64 1 = addr + 1 := rfl
  have h2 : addr + BitVec.ofNat 64 2 = addr + 2 := rfl
  have h3 : addr + BitVec.ofNat 64 3 = addr + 2 + 1 := by rw [BitVec.add_assoc]; rfl
  have h4 : addr + BitVec.ofNat 64 4 = addr + 4 := rfl
  have h5 : addr + BitVec.ofNat 64 5 = addr + 4 + 1 := by rw [BitVec.add_assoc]; rfl
  have h6 : addr + BitVec.ofNat 64 6 = addr + 4 + 2 := by rw [BitVec.add_assoc]; rfl
  have h7 : addr + BitVec.ofNat 64 7 = addr + 4 + 2 + 1 := by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  show ((((((((0#64 ||| (e.imageByte (addr + BitVec.ofNat 64 0)).zeroExtend 64 <<< 0) |||
    (e.imageByte (addr + BitVec.ofNat 64 1)).zeroExtend 64 <<< 8) |||
    (e.imageByte (addr + BitVec.ofNat 64 2)).zeroExtend 64 <<< 16) |||
    (e.imageByte (addr + BitVec.ofNat 64 3)).zeroExtend 64 <<< 24) |||
    (e.imageByte (addr + BitVec.ofNat 64 4)).zeroExtend 64 <<< 32) |||
    (e.imageByte (addr + BitVec.ofNat 64 5)).zeroExtend 64 <<< 40) |||
    (e.imageByte (addr + BitVec.ofNat 64 6)).zeroExtend 64 <<< 48) |||
    (e.imageByte (addr + BitVec.ofNat 64 7)).zeroExtend 64 <<< 56) = _
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  exact bytes_or_eq_append _ _ _ _ _ _ _ _

/-- Inclusive non-empty read-only segment ranges `[lo, hiLast]` matching
`SolanaSquared.RvCfgLeg.roSegRanges`. -/
def roSegRanges (e : Elf) : List (Word × Word) :=
  (e.segments.filter fun s => (s.flags &&& Elf.PF_W == 0) && decide (0 < s.memsz.toNat)).map
    fun s => (s.vaddr.toBitVec, s.vaddr.toBitVec + s.memsz.toBitVec - 1#64)

private theorem aligned_add_toNat {k : Word} (hal : k &&& 7#64 = 0#64) {i : Nat} (hi : i < 8) :
    (k + BitVec.ofNat 64 i).toNat = k.toNat + i := by
  have hmod : k.toNat % 8 = 0 := by
    have := congrArg BitVec.toNat hal
    rw [BitVec.toNat_and, show (7#64 : Word).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at this
    simpa using this
  have hlt := k.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Under `e.imageOk = true`, the inclusive read-only segment overlap check is exact for `Elf.portKey`. -/
theorem roSegRanges_iff_portKey {e : Elf} (hok : e.imageOk = true) (k : Word) :
    e.portKey k = true ↔
      (k &&& 7#64 = 0#64 ∧
       ∀ r ∈ roSegRanges e, ¬ (k.toNat ≤ r.2.toNat ∧ r.1.toNat ≤ (k + 7#64).toNat)) := by
  have hfits : ∀ s ∈ e.segments, s.data.size ≤ s.memsz.toNat ∧ s.vaddr.toNat + s.memsz.toNat ≤ 2 ^ 64 := by
    intro s hs
    simp only [Elf.imageOk, Bool.and_eq_true, List.all_eq_true] at hok
    have := hok.1 s hs
    simp only [Segment.fits, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  have hhiLast : ∀ s ∈ e.segments, 0 < s.memsz.toNat →
      (s.vaddr.toBitVec + s.memsz.toBitVec - 1#64).toNat = s.vaddr.toNat + s.memsz.toNat - 1 := by
    intro s hs hpos
    have hf : s.vaddr.toNat + s.memsz.toNat ≤ 2 ^ 64 := (hfits s hs).2
    have hsum : (s.vaddr.toBitVec + s.memsz.toBitVec - 1#64).toNat =
        ((2 ^ 64 - 1) + (s.vaddr.toNat + s.memsz.toNat) % 2 ^ 64) % 2 ^ 64 := by
      rw [BitVec.toNat_sub, BitVec.toNat_add]
      rfl
    rw [hsum]
    by_cases htop : s.vaddr.toNat + s.memsz.toNat = 2 ^ 64
    · rw [htop]
    · rw [Nat.mod_eq_of_lt (show s.vaddr.toNat + s.memsz.toNat < 2 ^ 64 by omega)]; omega
  simp only [Elf.portKey, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hal, hall⟩
    refine ⟨hal, fun r hr ⟨h1, h2⟩ => ?_⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
    simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
    obtain ⟨hmem, hro, hpos⟩ := hs
    have hhi := hhiLast s hmem hpos
    have h7 := aligned_add_toNat hal (show 7 < 8 by decide)
    rw [hhi] at h1
    rw [h7] at h2
    have hlo : s.vaddr.toBitVec.toNat = s.vaddr.toNat := rfl
    rw [hlo] at h2
    let i := if s.vaddr.toNat ≤ k.toNat then 0 else s.vaddr.toNat - k.toNat
    have hi : i < 8 := by dsimp [i]; split <;> omega
    have hin : s.vaddr.toNat ≤ (k + BitVec.ofNat 64 i).toNat ∧
        (k + BitVec.ofNat 64 i).toNat < s.vaddr.toNat + s.memsz.toNat := by
      rw [aligned_add_toNat hal hi]; dsimp [i]; split <;> omega
    have hnone := hall i hi
    simp only [Elf.romByte, Option.isNone_iff_eq_none] at hnone
    have hany : e.segments.any (fun t => t.flags &&& Elf.PF_W == 0 && (t.byteAt (k + BitVec.ofNat 64 i)).isSome) = true := by
      rw [List.any_eq_true]
      refine ⟨s, hmem, ?_⟩
      simp only [Bool.and_eq_true, beq_iff_eq, hro, Segment.byteAt, hin, and_self, ↓reduceIte, Option.isSome_some]
    rw [hany] at hnone
    cases hnone
  · rintro ⟨hal, hdisj⟩
    refine ⟨hal, fun i hi => ?_⟩
    simp only [Elf.romByte, Option.isNone_iff_eq_none]
    by_cases hany : e.segments.any (fun t => t.flags &&& Elf.PF_W == 0 && (t.byteAt (k + BitVec.ofNat 64 i)).isSome) = true
    · obtain ⟨s, hmem, hs⟩ := List.any_eq_true.1 hany
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      obtain ⟨hro, hsome⟩ := hs
      unfold Segment.byteAt at hsome
      split at hsome
      · rename_i hrange
        have hpos : 0 < s.memsz.toNat := by omega
        have hr : (s.vaddr.toBitVec, s.vaddr.toBitVec + s.memsz.toBitVec - 1#64) ∈ roSegRanges e := by
          apply List.mem_map.2
          refine ⟨s, ?_, rfl⟩
          simp [List.mem_filter, hmem, hro, hpos]
        have hhi := hhiLast s hmem hpos
        have hiN := aligned_add_toNat hal hi
        have h7 := aligned_add_toNat hal (show 7 < 8 by decide)
        exfalso
        apply hdisj _ hr
        refine ⟨?_, ?_⟩
        · rw [hhi]; omega
        · rw [h7]; show s.vaddr.toNat ≤ k.toNat + 7; omega
      · simp at hsome
    · simp [hany]

/-- Membership in the aligned writable initialized `.data` address ranges emitted into the
`.data` Merkle table. -/
def inWritableDataRange (e : Elf) (k : Word) : Prop :=
  ∃ s ∈ e.segments, s.flags &&& Elf.PF_W ≠ 0 ∧ 0 < s.data.size ∧
    (s.vaddr.toNat / 8) * 8 ≤ k.toNat ∧ k.toNat < ((s.vaddr.toNat + s.data.size + 7) / 8) * 8

/-- Every allowed port key outside `inWritableDataRange` has initial ELF cell `0#64` (so the
writable `.data` Merkle table covers every nonzero initial RAM cell). -/
theorem writableDataTable_covers {e : Elf} (k : Word) (hpk : e.portKey k = true)
    (hout : ¬ inWritableDataRange e k) : e.cell k = 0#64 := by
  have hal : k &&& 7#64 = 0#64 := by
    simp only [Elf.portKey, Bool.and_eq_true, beq_iff_eq] at hpk; exact hpk.1
  have hmod : k.toNat % 8 = 0 := by
    have := congrArg BitVec.toNat hal
    rw [BitVec.toNat_and, show (7#64 : Word).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at this
    simpa using this
  have hbyte0 : ∀ i : Nat, i < 8 → e.imageByte (k + BitVec.ofNat 64 i) = 0#8 := by
    intro i hi
    unfold Elf.imageByte
    cases hfs : e.segments.findSome? (·.byteAt (k + BitVec.ofNat 64 i)) with
    | none => rfl
    | some b =>
      simp only [Option.getD_some]
      have hmem : ∃ s ∈ e.segments, s.byteAt (k + BitVec.ofNat 64 i) = some b :=
        List.exists_of_findSome?_eq_some hfs
      obtain ⟨s, hs, hsb⟩ := hmem
      by_cases hro : s.flags &&& Elf.PF_W = 0
      · exfalso
        simp only [Elf.portKey, Bool.and_eq_true, List.all_eq_true, List.mem_range,
          Elf.romByte, Option.isNone_iff_eq_none] at hpk
        have hnone := hpk.2 i hi
        have hany : e.segments.any (fun t => t.flags &&& Elf.PF_W == 0 && (t.byteAt (k + BitVec.ofNat 64 i)).isSome) = true :=
          List.any_eq_true.2 ⟨s, hs, by simp [hro, hsb]⟩
        rw [hany] at hnone; cases hnone
      · unfold Segment.byteAt at hsb
        split at hsb
        · rename_i hrange
          injection hsb with hb
          rw [← hb]
          split
          · rename_i ho
            exfalso
            have hiN := aligned_add_toNat hal hi
            apply hout
            refine ⟨s, hs, hro, by omega, ?_, ?_⟩ <;> omega
          · rfl
        · cases hsb
  rw [← imageCell_eq_elfCell]
  unfold imageCell
  show ((((((((0#64 ||| (e.imageByte (k + BitVec.ofNat 64 0)).zeroExtend 64 <<< 0) |||
    (e.imageByte (k + BitVec.ofNat 64 1)).zeroExtend 64 <<< 8) |||
    (e.imageByte (k + BitVec.ofNat 64 2)).zeroExtend 64 <<< 16) |||
    (e.imageByte (k + BitVec.ofNat 64 3)).zeroExtend 64 <<< 24) |||
    (e.imageByte (k + BitVec.ofNat 64 4)).zeroExtend 64 <<< 32) |||
    (e.imageByte (k + BitVec.ofNat 64 5)).zeroExtend 64 <<< 40) |||
    (e.imageByte (k + BitVec.ofNat 64 6)).zeroExtend 64 <<< 48) |||
    (e.imageByte (k + BitVec.ofNat 64 7)).zeroExtend 64 <<< 56) = 0#64
  rw [hbyte0 0 (by decide), hbyte0 1 (by decide), hbyte0 2 (by decide), hbyte0 3 (by decide),
      hbyte0 4 (by decide), hbyte0 5 (by decide), hbyte0 6 (by decide), hbyte0 7 (by decide)]
  decide

/-! ## Negative teeth -/

/-- A stale RAM read (reading `rd ≠ prev.wr` on the same address) violates `MemInvSortedOk`. -/
#tooth tooth_stale_ram_read_refused :
    ∀ (e : Elf) (ops : List Arx.PW) (t₀ t₁ : Nat) (k rd₀ wr₀ rd₁ wr₁ : Word) (inv : List Nat),
      rd₁ ≠ wr₀ →
      ¬ MemInvSortedOk e ops [(t₀, ⟨k, rd₀, wr₀⟩), (t₁, ⟨k, rd₁, wr₁⟩)] inv := by
  intro e ops t₀ t₁ k rd₀ wr₀ rd₁ wr₁ inv hne h
  have hs := h.step 0 (by simp)
  rcases hs with hlt | ⟨_, _, hrd⟩
  · exact Nat.lt_irrefl _ hlt
  · exact hne hrd

/-- A non-injective `inv` mapping two chronological indices to the same sorted slot violates `MemInvSortedOk`. -/
#tooth tooth_duplicate_inv_refused :
    ∀ (e : Elf) (o₀ o₁ : Arx.PW) (sorted : List (Nat × Arx.PW)) (slot : Nat),
      ¬ MemInvSortedOk e [o₀, o₁] sorted [slot, slot] := by
  intro e o₀ o₁ sorted slot h
  obtain ⟨hj0, he0⟩ := h.perm 0 (by simp)
  obtain ⟨hj1, he1⟩ := h.perm 1 (by simp)
  have heq : (0 : Nat) = 1 := congrArg Prod.fst (he0.symm.trans he1)
  exact Nat.zero_ne_one heq

/-- Accessing an address failing `e.portKey` (e.g. a ROM segment cell) violates `MemInvSortedOk`. -/
#tooth tooth_rom_write_refused :
    ∀ (e : Elf) (ops : List Arx.PW) (t : Nat) (o : Arx.PW) (inv : List Nat),
      e.portKey o.key = false →
      ¬ MemInvSortedOk e ops [(t, o)] inv := by
  intro e ops t o inv hbad h
  have hk := h.portKey (t, o) List.mem_cons_self
  rw [hbad] at hk
  exact Bool.false_ne_true hk

/-- Accessing an unaligned address violates `MemInvSortedOk`. -/
#tooth tooth_unaligned_ram_refused :
    ∀ (e : Elf) (ops : List Arx.PW) (t : Nat) (k rd wr : Word) (inv : List Nat),
      k &&& 7#64 ≠ 0#64 →
      ¬ MemInvSortedOk e ops [(t, ⟨k, rd, wr⟩)] inv := by
  intro e ops t k rd wr inv hbad h
  have hk := h.portKey (t, ⟨k, rd, wr⟩) List.mem_cons_self
  simp only [Elf.portKey, Bool.and_eq_true, beq_iff_eq] at hk
  exact hbad hk.1

#assert_std_axioms
  imageCell_eq_elfCell
  roSegRanges_iff_portKey
  writableDataTable_covers
  portValid_of_inv_sorted
  rvcfg_closing_halts_sound
  tooth_stale_ram_read_refused
  tooth_duplicate_inv_refused
  tooth_rom_write_refused
  tooth_unaligned_ram_refused

end RvLift.Cfg.ClosingBridge
