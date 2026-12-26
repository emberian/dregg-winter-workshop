-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TrieCircuit

/-!
# Opened paths whose key is witness words

`TrieCircuit.chainW` hashes an opened path whose branch indices are constants of the circuit,
so a circuit built from it serves one key. Here the key is four witness words `kw` (the 32
bytes of the hashed key) and the circuit is the same for every key: a level is a branch with a
fixed pattern of present children (`ks`), and which child the path takes is nibble `d` of the
key.

Per level the circuit holds all sixteen child digests as words (`stubWs sb d j`), reads the
nibble from the key (`nibW`), turns it into sixteen masks (`masksW`: all ones at the nibble,
zero elsewhere), and with one row per mask and word says that the child at the nibble is the
digest from below (`selRows`). The path after a write differs from the path before only at
that child, so its children are a second set of words `stubWs sb' d j`, each defined as the
first set's word XOR (mask AND the change of the digest below).

`chain2K_sound`: the two digests the chain returns are the digests of `TrieCircuit.build` over
the levels `levelsK` (the branches at the key's nibbles) above the two bottom nodes, with the
same stubs, which is what `get_build` and `put_build` speak about.
-/

namespace Dreggference.Evm.TrieKey
open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieKeccak Dreggference.Evm.TrieCircuit
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabKeccak
set_option autoImplicit false

/-! ## The nibbles of a key -/

/-- Nibble `d` of a byte string: the high half of byte `d / 2` when `d` is even, else the low. -/
def nibOf (bs : Raw) (d : Nat) : Nat :=
  if d % 2 = 0 then (bs.getD (d / 2) 0).toNat / 16 else (bs.getD (d / 2) 0).toNat % 16

theorem nibOf_lt (bs : Raw) (d : Nat) : nibOf bs d < 16 := by
  have h : (bs.getD (d / 2) 0).toNat < 256 := UInt8.toNat_lt _
  unfold nibOf; split <;> omega

/-- The key as nibbles. -/
def keyNibs (bs : Raw) : List Nat := (List.range (2 * bs.length)).map (nibOf bs)

/-- The word holding the nibble: byte `d / 2` of the key is byte `d / 2 % 8` of word `d / 16`. -/
def nibRow (kw : WVec 4) (d : Nat) (x : WWord) : SlabAndRow :=
  ⟨(kw.words.getD (d / 16) default).shift
      (.srl (UInt8.ofNat (8 * (d / 2 % 8) + (if d % 2 = 0 then 4 else 0)))),
    SlabLin.const 15#64, x.lin⟩

/-- A word holding nibble `d` of the key. -/
def nibW (kw : WVec 4) (d : Nat) : SlabM WWord := do
  let x ← allocPrivWord
  emitRow (nibRow kw d x)
  return x

theorem nibW_noPub (kw : WVec 4) (d : Nat) : Sym.NoPub (nibW kw d) :=
  Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ =>
    Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => Sym.NoPub.pure _

theorem shr_and15 (v : BitVec 64) (s : Nat) : ((v >>> s) &&& 15#64).toNat = v.toNat / 2 ^ s % 16 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 4

theorem nibW_sound (w : Nat → BitVec 64) (kw : WVec 4) (d : Nat) (hd : d < 64) :
    SlabSound w (nibW kw d) (fun x => x.val w = BitVec.ofNat 64 (nibOf (wordBytes w kw.indices) d)) := by
  unfold nibW
  apply (allocPrivWord_sound w).step; intro x _
  apply (emitRow_sound w _).step; intro _ hr
  apply SlabSound.pure
  obtain ⟨a0, a1, a2, a3, hk⟩ : ∃ a0 a1 a2 a3, kw.words = [a0, a1, a2, a3] := by
    have := kw.len_eq
    match kw.words, this with
    | [a0, a1, a2, a3], _ => exact ⟨a0, a1, a2, a3, rfl⟩
  have hs : 8 * (d / 2 % 8) + (if d % 2 = 0 then 4 else 0) < 64 := by split <;> omega
  have hrow : x.val w = (w (kw.words.getD (d / 16) default).idx >>>
      (8 * (d / 2 % 8) + (if d % 2 = 0 then 4 else 0))) &&& 15#64 := by
    have h := BitVec.xor_eq_zero_iff.mp hr
    simp only [nibRow, WWord.eval_lin, WWord.eval_shift, eval_const, SlabShiftOp.eval] at h
    have hu : (UInt8.ofNat (8 * (d / 2 % 8) + (if d % 2 = 0 then 4 else 0))).toNat =
        8 * (d / 2 % 8) + (if d % 2 = 0 then 4 else 0) := toNat_ofNat_lt (by omega)
    rw [hu, if_neg (by omega)] at h
    exact h.symm
  apply BitVec.eq_of_toNat_eq
  rw [hrow, shr_and15, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (nibOf_lt _ _) (by decide))]
  have hb : (wordBytes w kw.indices).getD (d / 2) 0 =
      byteOf (w (kw.words.getD (d / 16) default).idx) (d / 2 % 8) := by
    rw [wordBytes_getD w _ _ (by simp [WVec.indices, kw.len_eq]; omega)]
    congr 2
    have hq : d / 2 / 8 = d / 16 := by omega
    rw [hq]
    simp only [WVec.indices, hk]
    have : d / 16 = 0 ∨ d / 16 = 1 ∨ d / 16 = 2 ∨ d / 16 = 3 := by omega
    rcases this with h | h | h | h <;> simp [h]
  unfold nibOf
  rw [hb]
  generalize w (kw.words.getD (d / 16) default).idx = v
  have hbv : (byteOf v (d / 2 % 8)).toNat = v.toNat / 2 ^ (8 * (d / 2 % 8)) % 256 := by
    show (BitVec.ofNat 8 _).toNat = _
    rw [BitVec.toNat_ofNat]
  rw [hbv]
  split
  · rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
    generalize v.toNat / 2 ^ (8 * (d / 2 % 8)) = m
    omega
  · rw [Nat.add_zero]
    generalize v.toNat / 2 ^ (8 * (d / 2 % 8)) = m
    omega

/-! ## Masks from a nibble -/

/-- All ones when `x` holds `j`, zero otherwise. -/
def maskOf (x : WWord) (j : Nat) : SlabM SlabLin := do
  let t ← allocPrivWord
  emitRow (SlabAndRow.eqLin t.lin (x.lin.xor (SlabLin.const (BitVec.ofNat 64 j))))
  let m ← isNonZeroMaskW t
  return m.lin.not

theorem maskOf_noPub (x : WWord) (j : Nat) : Sym.NoPub (maskOf x j) :=
  Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ =>
    Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ =>
    Sym.NoPub.bind (Sym.NoPub.of (isNonZeroMaskW_pubIoRev _)) fun _ => Sym.NoPub.pure _

theorem maskOf_sound (w : Nat → BitVec 64) (x : WWord) (j : Nat) :
    SlabSound w (maskOf x j) (fun M => M.eval w =
      if x.val w = BitVec.ofNat 64 j then BitVec.allOnes 64 else 0#64) := by
  unfold maskOf
  apply (allocPrivWord_sound w).step; intro t _
  apply (emitRow_sound w _).step; intro _ hr
  apply (isNonZeroMaskW_sound w t).step; intro m hm
  apply SlabSound.pure
  rw [eqLin_sat_iff, WWord.eval_lin, eval_xor, WWord.eval_lin, eval_const] at hr
  rw [eval_not, WWord.eval_lin, hm, hr]
  by_cases h : x.val w = BitVec.ofNat 64 j
  · simp [h]
  · have : x.val w ^^^ BitVec.ofNat 64 j ≠ 0#64 := fun h0 => h (BitVec.xor_eq_zero_iff.mp h0)
    simp [h, this]

/-- The masks for `j, j + 1, ..., j + n - 1`. -/
def masksFrom (x : WWord) : Nat → Nat → SlabM (List SlabLin)
  | _, 0 => pure []
  | j, n + 1 => do
    let M ← maskOf x j
    let r ← masksFrom x (j + 1) n
    return M :: r

theorem masksFrom_noPub (x : WWord) : ∀ (j n : Nat), Sym.NoPub (masksFrom x j n)
  | _, 0 => Sym.NoPub.pure _
  | j, n + 1 => Sym.NoPub.bind (maskOf_noPub x j) fun _ =>
      Sym.NoPub.bind (masksFrom_noPub x (j + 1) n) fun _ => Sym.NoPub.pure _

theorem masksFrom_sound (w : Nat → BitVec 64) (x : WWord) : ∀ (j n : Nat),
    SlabSound w (masksFrom x j n) (fun Ms => Ms.length = n ∧ ∀ k, k < n →
      (Ms.getD k SlabLin.zero).eval w =
        if x.val w = BitVec.ofNat 64 (j + k) then BitVec.allOnes 64 else 0#64)
  | _, 0 => SlabSound.pure w _ ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | j, n + 1 => by
    unfold masksFrom
    apply (maskOf_sound w x j).step; intro M hM
    apply (masksFrom_sound w x (j + 1) n).step; intro r ⟨hl, hr⟩
    apply SlabSound.pure
    refine ⟨by simp [hl], fun k hk => ?_⟩
    cases k with
    | zero => simpa using hM
    | succ k =>
      have := hr k (by omega)
      rw [show j + 1 + k = j + (k + 1) by omega] at this
      simpa using this

/-- The sixteen masks of a nibble word. -/
def masksW (x : WWord) : SlabM (List SlabLin) := masksFrom x 0 16

/-! ## One level: the child at the nibble -/

/-- The words of child `j` at level `d` as wires. -/
def stubW (sb d j k : Nat) : WWord := ⟨sb + 64 * d + 4 * j + k⟩

/-- Rows of one level for masks `Ms`: the child at the mask is `cp` in the words at `sb` (the
path before), the words at `sb'` (the path after) are those at `sb` with `cq` in place of `cp`
at the mask, and a child the pattern leaves out is not the one at the mask. -/
def selRows (Ms : List SlabLin) (ks : List Bool) (sb sb' d : Nat) (cp cq : WVec 4) : List SlabAndRow :=
  (List.range 16).flatMap fun j =>
    ((List.range 4).flatMap fun k =>
      [⟨Ms.getD j SlabLin.zero, (stubW sb d j k).lin.xor (cp.words.getD k default).lin, SlabLin.zero⟩,
       ⟨Ms.getD j SlabLin.zero, (cp.words.getD k default).lin.xor (cq.words.getD k default).lin,
         (stubW sb' d j k).lin.xor (stubW sb d j k).lin⟩]) ++
    (if ks.getD j false then [] else [SlabAndRow.eqLin (Ms.getD j SlabLin.zero) SlabLin.zero])

theorem stubWs_map (w : Nat → BitVec 64) (sb d j : Nat) :
    (stubWs sb d j).map w = (List.range 4).map fun k => (stubW sb d j k).val w := by
  simp [stubWs, stubW, WWord.val]

theorem wordBytes_congr (w : Nat → BitVec 64) {xs ys : List Nat} (h : xs.map w = ys.map w) :
    wordBytes w xs = wordBytes w ys := by
  unfold wordBytes; rw [h]

theorem vec4_vals (w : Nat → BitVec 64) (v : WVec 4) :
    v.indices.map w = (List.range 4).map fun k => (v.words.getD k default).val w := by
  obtain ⟨a0, a1, a2, a3, hk⟩ : ∃ a0 a1 a2 a3, v.words = [a0, a1, a2, a3] := by
    have := v.len_eq
    match v.words, this with
    | [a0, a1, a2, a3], _ => exact ⟨a0, a1, a2, a3, rfl⟩
  simp [WVec.indices, hk, WWord.val, List.range, List.range.loop]

/-- What the rows of a level say when the masks are those of the nibble `i`. -/
theorem selRows_sound (w : Nat → BitVec 64) (Ms : List SlabLin) (ks : List Bool) (sb sb' d : Nat)
    (cp cq : WVec 4) (i : Nat) (hi : i < 16)
    (hM : ∀ j, j < 16 → (Ms.getD j SlabLin.zero).eval w = if i = j then BitVec.allOnes 64 else 0#64)
    (h : ∀ r ∈ selRows Ms ks sb sb' d cp cq, r.Sat w) :
    ks.getD i false = true ∧ wordBytes w (stubWs sb d i) = wordBytes w cp.indices ∧
      wordBytes w (stubWs sb' d i) = wordBytes w cq.indices ∧
      ∀ j, j < 16 → j ≠ i → wordBytes w (stubWs sb' d j) = wordBytes w (stubWs sb d j) := by
  have hpre : ∀ j, j < 16 → ∀ k, k < 4 →
      ((Ms.getD j SlabLin.zero).eval w &&& ((stubW sb d j k).val w ^^^ (cp.words.getD k default).val w)) = 0#64 := by
    intro j hj k hk
    have hr := h ⟨Ms.getD j SlabLin.zero, (stubW sb d j k).lin.xor (cp.words.getD k default).lin, SlabLin.zero⟩
      (by
        simp only [selRows, List.mem_flatMap, List.mem_range, List.mem_append]
        exact ⟨j, hj, .inl ⟨k, hk, by simp⟩⟩)
    simpa [SlabAndRow.Sat, eval_xor, eval_zero] using hr
  have hpost : ∀ j, j < 16 → ∀ k, k < 4 →
      ((Ms.getD j SlabLin.zero).eval w &&& ((cp.words.getD k default).val w ^^^ (cq.words.getD k default).val w)) ^^^
        ((stubW sb' d j k).val w ^^^ (stubW sb d j k).val w) = 0#64 := by
    intro j hj k hk
    have hr := h ⟨Ms.getD j SlabLin.zero, (cp.words.getD k default).lin.xor (cq.words.getD k default).lin,
        (stubW sb' d j k).lin.xor (stubW sb d j k).lin⟩
      (by
        simp only [selRows, List.mem_flatMap, List.mem_range, List.mem_append]
        exact ⟨j, hj, .inl ⟨k, hk, by simp⟩⟩)
    simpa [SlabAndRow.Sat, eval_xor] using hr
  have hpi : ∀ k, k < 4 → (stubW sb d i k).val w = (cp.words.getD k default).val w := by
    intro k hk
    have := hpre i hi k hk
    rw [hM i hi, if_pos rfl, BitVec.allOnes_and] at this
    exact BitVec.xor_eq_zero_iff.mp this
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases hks : ks.getD i false
    · exfalso
      have hr := h (SlabAndRow.eqLin (Ms.getD i SlabLin.zero) SlabLin.zero) (by
        simp only [selRows, List.mem_flatMap, List.mem_range, List.mem_append]
        exact ⟨i, hi, .inr (by rw [if_neg (by rw [hks]; decide)]; exact List.mem_singleton.mpr rfl)⟩)
      rw [eqLin_sat_iff, hM i hi, if_pos rfl, eval_zero] at hr
      exact absurd hr (by decide)
    · rfl
  · apply wordBytes_congr
    rw [stubWs_map, vec4_vals]
    exact List.map_congr_left fun k hk => hpi k (List.mem_range.mp hk)
  · apply wordBytes_congr
    rw [stubWs_map, vec4_vals]
    refine List.map_congr_left fun k hk => ?_
    have hk' := List.mem_range.mp hk
    have := hpost i hi k hk'
    rw [hM i hi, if_pos rfl, BitVec.allOnes_and, hpi k hk'] at this
    have h2 := BitVec.xor_eq_zero_iff.mp this
    -- cp ^^^ cq = s' ^^^ cp
    have : (stubW sb' d i k).val w = (cq.words.getD k default).val w := by
      have h3 := congrArg (· ^^^ (cp.words.getD k default).val w) h2
      simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at h3
      rw [BitVec.xor_comm, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at h3
      exact h3.symm
    exact this
  · intro j hj hji
    apply wordBytes_congr
    rw [stubWs_map, stubWs_map]
    refine List.map_congr_left fun k hk => ?_
    have := hpost j hj k (List.mem_range.mp hk)
    rw [hM j hj, if_neg (Ne.symm hji), BitVec.zero_and, BitVec.zero_xor] at this
    exact BitVec.xor_eq_zero_iff.mp this

/-! ## The levels and their segments -/

/-- The segments of a branch whose sixteen children are all taken from the words at `sb`. -/
def levelSegsK (sb d : Nat) (ks : List Bool) : List Seg :=
  listSegs (((List.range 16).flatMap fun j =>
    if ks.getD j false then hashRef (stubWs sb d j) else [.c [0x80]]) ++ [.c [0x80]])

/-- With the opened child's digest read from its own words, a level's segments do not name the
opened child. -/
theorem levelSegsK_eq (sb d i : Nat) (ks : List Bool) (hi : ks.getD i false = true) :
    levelSegsK sb d ks = levelSegs sb d (stubWs sb d i) (.branch i ks) := by
  unfold levelSegsK levelSegs
  congr 3
  funext j
  unfold kidSegs
  by_cases hj : j = i
  · subst hj; rw [if_pos hi, if_pos rfl]
  · rw [if_neg hj]

/-- The branches along the key from level `d`, one per pattern. -/
def levelsK (bs : Raw) : Nat → List (List Bool) → List Level
  | _, [] => []
  | d, ks :: rest => .branch (nibOf bs d) ks :: levelsK bs (d + 1) rest

theorem levelsK_ok (bs : Raw) : ∀ (d : Nat) (shape : List (List Bool)), (∀ ks ∈ shape, ks.length = 16) →
    ∀ l ∈ levelsK bs d shape, l.ok = true
  | _, [], _, l, hl => by cases hl
  | d, ks :: rest, h, l, hl => by
    simp only [levelsK, List.mem_cons] at hl
    rcases hl with rfl | hl
    · simp [Level.ok, nibOf_lt, h ks List.mem_cons_self]
    · exact levelsK_ok bs (d + 1) rest (fun k hk => h k (List.mem_cons_of_mem _ hk)) l hl

theorem keyOf_levelsK (bs : Raw) : ∀ (d : Nat) (shape : List (List Bool)),
    keyOf (levelsK bs d shape) = (List.range shape.length).map fun t => nibOf bs (d + t)
  | _, [] => rfl
  | d, ks :: rest => by
    simp only [levelsK, keyOf, keyOf_levelsK bs (d + 1) rest, List.length_cons, List.range_succ_eq_map,
      List.map_cons, List.map_map, Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro t _
    simp only [Function.comp]
    congr 1
    omega

/-- A branch built over the words at `sb'` is the one built over `sb` when the two hold the
same digests away from the opened child. -/
theorem build_branch_congr (w : Nat → BitVec 64) (sb sb' d i : Nat) (ks : List Bool) (c : Node)
    (h : ∀ j, j < 16 → j ≠ i → wordBytes w (stubWs sb' d j) = wordBytes w (stubWs sb d j)) :
    build w sb' d [.branch i ks] c = build w sb d [.branch i ks] c := by
  simp only [build]
  congr 1
  apply List.map_congr_left
  intro j hj
  unfold kidNode
  by_cases hji : j = i
  · simp [hji]
  · simp only [hji, ite_false, stubDig]
    rw [h j (List.mem_range.mp hj) hji]

/-! ## The chain -/

/-- The length of a branch's encoding with pattern `ks`. -/
def levelLenK (ks : List Bool) : Nat := segsLen (levelSegsK 0 0 ks)

/-- The encoding length of the node at the top of `shape` over a bottom node of length `b`. -/
def topLenK (b : Nat) : List (List Bool) → Nat
  | [] => b
  | ks :: _ => levelLenK ks

/-- Every node below the top is at least 32 bytes long, so its parent holds its digest. -/
def chainOkK (b : Nat) : List (List Bool) → Bool
  | [] => true
  | _ :: rest => decide (32 ≤ topLenK b rest) && chainOkK b rest

theorem levelSegsK_len (sb d : Nat) (ks : List Bool) : segsLen (levelSegsK sb d ks) = levelLenK ks := by
  unfold levelLenK levelSegsK
  have h := segsLen_flatMap_range (fun j => if ks.getD j false then hashRef (stubWs sb d j) else [.c [0x80]])
    (fun j => if ks.getD j false then hashRef (stubWs 0 0 j) else [.c [0x80]]) 16
    (fun j => by split <;> simp [hashRef, segsLen, Seg.len])
  simp only [listSegs, segsLen, segsLen_append, h]

/-- Digests up the levels `shape` from level `d`, before (`sb`, from `bp`) and after (`sb'`,
from `bq`) a change of the bottom node, the child taken at each level being the key's nibble. -/
def chain2K (kw : WVec 4) (sb sb' : Nat) : Nat → List (List Bool) → WVec 4 → WVec 4 → SlabM (WVec 4 × WVec 4)
  | _, [], bp, bq => pure (bp, bq)
  | d, ks :: rest, bp, bq => do
    let c ← chain2K kw sb sb' (d + 1) rest bp bq
    let x ← nibW kw d
    let Ms ← masksW x
    emitRows (selRows Ms ks sb sb' d c.1 c.2)
    let hp ← keccakLayW (segsLen (levelSegsK sb d ks)) (segLay 0 (levelSegsK sb d ks))
    let hq ← keccakLayW (segsLen (levelSegsK sb' d ks)) (segLay 0 (levelSegsK sb' d ks))
    return (hp, hq)

theorem chain2K_noPub (kw : WVec 4) (sb sb' : Nat) : ∀ (shape : List (List Bool)) (d : Nat) (bp bq : WVec 4),
    Sym.NoPub (chain2K kw sb sb' d shape bp bq)
  | [], _, _, _ => Sym.NoPub.pure _
  | ks :: rest, d, bp, bq =>
    Sym.NoPub.bind (chain2K_noPub kw sb sb' rest (d + 1) bp bq) fun _ =>
    Sym.NoPub.bind (nibW_noPub kw d) fun _ =>
    Sym.NoPub.bind (masksFrom_noPub _ 0 16) fun _ =>
    Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ =>
    Sym.NoPub.bind (Sym.NoPub.of (keccakLayW_pubIoRev _ _)) fun _ =>
    Sym.NoPub.bind (Sym.NoPub.of (keccakLayW_pubIoRev _ _)) fun _ => Sym.NoPub.pure _


theorem ofNat_eq_iff16 {a b : Nat} (ha : a < 16) (hb : b < 16) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this
  · intro h; rw [h]

/-- **The chain's two digests are those of the opened path at the key's nibbles.** Over bottom
nodes `n` (before) and `n'` (after) whose digests are `bp` and `bq`, the chain returns the digests
of `build` over the branches `levelsK` at the nibbles of the key `kw` holds, with the stubs at
`sb`, for both; and those nodes have the lengths `topLenK` gives. Who discharges the
hypotheses: the pattern facts and `chainOkK` are `decide` on the shape; the digests of the
bottom nodes come from the leaf gadget. -/
theorem chain2K_sound (w : Nat → BitVec 64) (kw : WVec 4) (sb sb' : Nat) :
    ∀ (shape : List (List Bool)) (d : Nat) (bp bq : WVec 4) (n n' : Node),
      (∀ ks ∈ shape, ks.length = 16) → d + shape.length ≤ 64 →
      n.inner = true → n'.inner = true → Digest w bp n → Digest w bq n' →
      chainOkK n.enc.length shape = true → chainOkK n'.enc.length shape = true →
      SlabSound w (chain2K kw sb sb' d shape bp bq) (fun out =>
        Digest w out.1 (build w sb d (levelsK (wordBytes w kw.indices) d shape) n) ∧
        Digest w out.2 (build w sb d (levelsK (wordBytes w kw.indices) d shape) n') ∧
        (build w sb d (levelsK (wordBytes w kw.indices) d shape) n).enc.length = topLenK n.enc.length shape ∧
        (build w sb d (levelsK (wordBytes w kw.indices) d shape) n').enc.length = topLenK n'.enc.length shape)
  | [], d, bp, bq, n, n', _, _, _, _, hb, hb', _, _ => SlabSound.pure w _ ⟨hb, hb', rfl, rfl⟩
  | ks :: rest, d, bp, bq, n, n', hsh, hd, hn, hn', hb, hb', hok, hok' => by
    simp only [chainOkK, Bool.and_eq_true, decide_eq_true_eq] at hok hok'
    simp only [List.length_cons] at hd
    unfold chain2K
    apply (chain2K_sound w kw sb sb' rest (d + 1) bp bq n n'
      (fun k hk => hsh k (List.mem_cons_of_mem _ hk)) (by omega) hn hn' hb hb' hok.2 hok'.2).step
    intro c ⟨hcp, hcq, hlp, hlq⟩
    apply (nibW_sound w kw d (by omega)).step; intro x hx
    apply (masksFrom_sound w x 0 16).step; intro Ms ⟨_, hMs⟩
    apply (emitRows_sound w _).step; intro _ hrows
    obtain ⟨i, hieq⟩ : ∃ i, i = nibOf (wordBytes w kw.indices) d := ⟨_, rfl⟩
    have hi : i < 16 := hieq ▸ nibOf_lt (wordBytes w kw.indices) d
    rw [← hieq] at hx
    have hM : ∀ j, j < 16 → (Ms.getD j SlabLin.zero).eval w = if i = j then BitVec.allOnes 64 else 0#64 := by
      intro j hj
      rw [hMs j hj, hx, Nat.zero_add]
      by_cases hij : i = j
      · simp [hij]
      · rw [if_neg hij, if_neg (fun h => hij ((ofNat_eq_iff16 hi hj).mp h))]
    obtain ⟨hks, hsp, hsq, hoth⟩ := selRows_sound w Ms ks sb sb' d c.1 c.2 i hi hM hrows
    have hci := build_inner w sb (d + 1) (levelsK (wordBytes w kw.indices) (d + 1) rest) n hn
    have hci' := build_inner w sb (d + 1) (levelsK (wordBytes w kw.indices) (d + 1) rest) n' hn'
    obtain ⟨cn, hcn⟩ : ∃ cn, cn = build w sb (d + 1) (levelsK (wordBytes w kw.indices) (d + 1) rest) n :=
      ⟨_, rfl⟩
    obtain ⟨cn', hcn'⟩ : ∃ cn', cn' = build w sb (d + 1) (levelsK (wordBytes w kw.indices) (d + 1) rest) n' :=
      ⟨_, rfl⟩
    rw [← hcn] at hcp hlp hci
    rw [← hcn'] at hcq hlq hci'
    have h32 : 32 ≤ cn.enc.length := hlp ▸ hok.1
    have h32' : 32 ≤ cn'.enc.length := hlq ▸ hok'.1
    have e1 := levelSegsK_eq sb d i ks hks
    have e2 := levelSegsK_eq sb' d i ks hks
    have he : (levelSegsK sb d ks).flatMap (Seg.eval w) = (build w sb d [.branch i ks] cn).enc := by
      rw [e1]
      exact levelSegs_eval w sb d _ (stubWs_length _ _ _) cn hci h32 (hsp.trans hcp) _
    have hokK : segsOk w 0 (levelSegsK sb d ks) := by
      rw [e1]; exact levelSegs_ok w sb d _ (stubWs_length _ _ _) _
    have he' : (levelSegsK sb' d ks).flatMap (Seg.eval w) = (build w sb d [.branch i ks] cn').enc := by
      rw [e2, ← build_branch_congr w sb sb' d i ks cn' hoth]
      exact levelSegs_eval w sb' d _ (stubWs_length _ _ _) cn' hci' h32' (hsq.trans hcq) _
    have hokK' : segsOk w 0 (levelSegsK sb' d ks) := by
      rw [e2]; exact levelSegs_ok w sb' d _ (stubWs_length _ _ _) _
    apply (keccakLayW_digest w _ hokK _ he).step; intro hp hhp
    apply (keccakLayW_digest w _ hokK' _ he').step; intro hq hhq
    apply SlabSound.pure
    simp only [levelsK]
    rw [← hieq, build_cons w sb d _ _ n, build_cons w sb d _ _ n', ← hcn, ← hcn']
    refine ⟨hhp, hhq, ?_, ?_⟩
    · rw [← he, eval_length w _ 0 hokK, levelSegsK_len]; rfl
    · rw [← he', eval_length w _ 0 hokK', levelSegsK_len]; rfl

#assert_std_axioms chain2K_sound


/-! ## The leaf's path from the key

Below `D` branches the leaf's path is the key's nibbles from `D` on, and its hex-prefix bytes
are the flag byte and the key's bytes from byte `D / 2` (even `D`), or the flag with nibble `D`
and the key's bytes from byte `D / 2 + 1` (odd `D`). `leafPathW` spells the RLP string of those
bytes as segments over the key words. -/

theorem nibOf_cons_succ (b : UInt8) (bs : Raw) (t : Nat) : nibOf (b :: bs) (t + 2) = nibOf bs t := by
  unfold nibOf
  rw [show (t + 2) % 2 = t % 2 by omega, show (t + 2) / 2 = t / 2 + 1 by omega]
  simp

theorem keyNibs_nil : keyNibs [] = [] := rfl

theorem keyNibs_cons (b : UInt8) (bs : Raw) :
    keyNibs (b :: bs) = b.toNat / 16 :: b.toNat % 16 :: keyNibs bs := by
  unfold keyNibs
  rw [show 2 * (b :: bs).length = 2 * bs.length + 1 + 1 by simp; omega, List.range_succ_eq_map,
    List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map]
  refine List.cons_eq_cons.mpr ⟨by simp [nibOf], List.cons_eq_cons.mpr ⟨by simp [nibOf], ?_⟩⟩
  exact List.map_congr_left fun t _ => nibOf_cons_succ b bs t

theorem keyNibs_length (bs : Raw) : (keyNibs bs).length = 2 * bs.length := by simp [keyNibs]

theorem keyNibs_drop : ∀ (e : Nat) (bs : Raw), (keyNibs bs).drop (2 * e) = keyNibs (bs.drop e)
  | 0, bs => by simp
  | e + 1, [] => by simp [keyNibs_nil]
  | e + 1, b :: bs => by
    rw [keyNibs_cons, show 2 * (e + 1) = 2 * e + 1 + 1 by omega, List.drop_succ_cons, List.drop_succ_cons,
      keyNibs_drop e bs, List.drop_succ_cons]

theorem packNibs_keyNibs : ∀ bs : Raw, packNibs (keyNibs bs) = bs
  | [] => rfl
  | b :: bs => by
    rw [keyNibs_cons, packNibs, packNibs_keyNibs bs, show 16 * (b.toNat / 16) + b.toNat % 16 = b.toNat by omega,
      UInt8.ofNat_toNat]

theorem hp_even (bs : Raw) (e : Nat) :
    hp ((keyNibs bs).drop (2 * e)) true = UInt8.ofNat 32 :: bs.drop e := by
  rw [keyNibs_drop]
  have hl : (keyNibs (bs.drop e)).length % 2 = 0 := by rw [keyNibs_length]; omega
  simp [hp, hl, packNibs_keyNibs]

theorem hp_odd (bs : Raw) (e : Nat) (he : e < bs.length) :
    hp ((keyNibs bs).drop (2 * e + 1)) true = UInt8.ofNat (48 + nibOf bs (2 * e + 1)) :: bs.drop (e + 1) := by
  have hd : (keyNibs bs).drop (2 * e + 1) = bs[e].toNat % 16 :: keyNibs (bs.drop (e + 1)) := by
    rw [← List.drop_drop, keyNibs_drop, List.drop_eq_getElem_cons he, keyNibs_cons]
    rfl
  have hn : nibOf bs (2 * e + 1) = bs[e].toNat % 16 := by
    unfold nibOf
    rw [if_neg (by omega), show (2 * e + 1) / 2 = e by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem he]
    rfl
  have hl : ((keyNibs (bs.drop (e + 1))).length + 1) % 2 = 1 := by
    rw [keyNibs_length]; omega
  rw [hd, hn]
  simp [hp, hl, packNibs_keyNibs]

theorem byteOf_shr (v : BitVec 64) (r t : Nat) : byteOf (v >>> (8 * r)) t = byteOf v (t + r) := by
  unfold byteOf
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add,
    show 8 * r + 8 * t = 8 * (t + r) by omega]

theorem le8_shr_take (v : BitVec 64) (r : Nat) (hr : r < 8) :
    (le8 (v >>> (8 * r))).take (8 - r) = (le8 v).drop r := by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [le8, byteOf_shr]; rfl)

theorem byteOf_small (v : BitVec 64) (j m : Nat) (hv : v.toNat < 2 ^ m) (hm : m ≤ 8 * j) : byteOf v j = 0 := by
  unfold byteOf
  rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hm))]
  rfl

theorem shr_lt (v : BitVec 64) (r : Nat) (hr : r ≤ 8) : (v >>> (8 * r)).toNat < 2 ^ (64 - 8 * r) := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
    ← Nat.pow_add, show 64 - 8 * r + 8 * r = 64 by omega]
  exact v.isLt

theorem le8_len (v : BitVec 64) : (le8 v).length = 8 := rfl

theorem wordBytes_drop (w : Nat → BitVec 64) : ∀ (ws : List Nat) (q r : Nat), q < ws.length → r < 8 →
    (wordBytes w ws).drop (8 * q + r) = (le8 (w (ws.getD q 0))).drop r ++ wordBytes w (ws.drop (q + 1))
  | [], _, _, h, _ => by simp at h
  | x :: xs, 0, r, _, hr => by
    rw [wordBytes_cons, List.drop_append_of_le_length (by rw [le8_len]; omega)]
    simp
  | x :: xs, q + 1, r, h, hr => by
    rw [wordBytes_cons, List.drop_append, List.drop_of_length_le (by rw [le8_len]; omega), List.nil_append,
      le8_len, show 8 * (q + 1) + r - 8 = 8 * q + r by omega, wordBytes_drop w xs q r (by simpa using h) hr]
    simp

theorem idx_getD (kw : WVec 4) (q : Nat) (hq : q < 4) :
    kw.indices.getD q 0 = (kw.words.getD q default).idx := by
  obtain ⟨a0, a1, a2, a3, hk⟩ : ∃ a0 a1 a2 a3, kw.words = [a0, a1, a2, a3] := by
    have := kw.len_eq
    match kw.words, this with
    | [a0, a1, a2, a3], _ => exact ⟨a0, a1, a2, a3, rfl⟩
  simp only [WVec.indices, hk]
  have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases this with h | h | h | h <;> simp [h]

/-- The key's bytes from byte `f` on: the word holding byte `f` shifted down to it, then the
whole words after it. -/
def keyRun (kw : WVec 4) (f : Nat) (mk : WWord) : List Seg :=
  [.r [mk.idx] 0 (8 - f % 8), .r (kw.indices.drop (f / 8 + 1)) 0 (8 * (3 - f / 8))]

theorem keyRun_len (kw : WVec 4) (f : Nat) (hf : f < 32) (mk : WWord) : segsLen (keyRun kw f mk) = 32 - f := by
  simp only [keyRun, segsLen, Seg.len]; omega

theorem keyRun_eval (w : Nat → BitVec 64) (kw : WVec 4) (f : Nat) (hf : f < 32) (mk : WWord)
    (hmk : mk.val w = w (kw.indices.getD (f / 8) 0) >>> (8 * (f % 8))) :
    (keyRun kw f mk).flatMap (Seg.eval w) = (wordBytes w kw.indices).drop f := by
  have hil : kw.indices.length = 4 := by simp [WVec.indices, kw.len_eq]
  have h1 : wordBytes w [mk.idx] = le8 (mk.val w) := by simp [wordBytes, WWord.val]
  have h2 : (wordBytes w (kw.indices.drop (f / 8 + 1))).length ≤ 8 * (3 - f / 8) := by
    rw [wordBytes_length, List.length_drop, hil]; omega
  simp only [keyRun, List.flatMap_cons, List.flatMap_nil, Seg.eval, List.drop_zero, List.append_nil]
  rw [h1, hmk, le8_shr_take _ _ (Nat.mod_lt _ (by decide)), List.take_of_length_le h2,
    ← wordBytes_drop w kw.indices (f / 8) (f % 8) (by rw [hil]; omega) (Nat.mod_lt _ (by decide)),
    Nat.div_add_mod]

theorem run_ok_tail (w : Nat → BitVec 64) (ws : List Nat) (pos : Nat) :
    Seg.Ok w pos (.r ws 0 (8 * ws.length)) := by
  refine ⟨Nat.zero_le _, by omega, fun j hj => ?_⟩
  rcases hj with hj | hj
  · omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [wordBytes_length]; omega)]; rfl

theorem keyRun_ok (w : Nat → BitVec 64) (kw : WVec 4) (f : Nat) (hf : f < 32) (mk : WWord)
    (hmk : mk.val w = w (kw.indices.getD (f / 8) 0) >>> (8 * (f % 8))) (pos : Nat) :
    segsOk w pos (keyRun kw f mk) := by
  have hil : kw.indices.length = 4 := by simp [WVec.indices, kw.len_eq]
  have hr : f % 8 < 8 := Nat.mod_lt _ (by decide)
  refine ⟨⟨Nat.zero_le _, by simp only [List.length_singleton]; omega, fun j hj => ?_⟩, ?_, trivial⟩
  · rcases hj with hj | hj
    · omega
    · by_cases hj8 : j < 8
      · rw [wordBytes_getD w _ _ (by simpa using hj8)]
        have : [mk.idx].getD (j / 8) 0 = mk.idx := by rw [show j / 8 = 0 by omega]; rfl
        rw [this, show w mk.idx = mk.val w from rfl, hmk, Nat.mod_eq_of_lt hj8]
        exact byteOf_small _ j _ (shr_lt _ _ (by omega)) (by omega)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [wordBytes_length]; simp; omega)]; rfl
  · have hl : (kw.indices.drop (f / 8 + 1)).length = 3 - f / 8 := by rw [List.length_drop, hil]; omega
    rw [← hl]
    exact run_ok_tail w _ _

/-- The key's bytes from byte `f` on as segments, over one new word. -/
def keyRunW (kw : WVec 4) (f : Nat) : SlabM (List Seg) := do
  let mk ← allocPrivWord
  emitRow (SlabAndRow.eqLin mk.lin ((kw.words.getD (f / 8) default).shift (.srl (UInt8.ofNat (8 * (f % 8))))))
  return keyRun kw f mk

theorem keyRunW_noPub (kw : WVec 4) (f : Nat) : Sym.NoPub (keyRunW kw f) :=
  Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ =>
    Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => Sym.NoPub.pure _

theorem keyRunW_sound (w : Nat → BitVec 64) (kw : WVec 4) (f : Nat) (hf : f < 32) :
    SlabSound w (keyRunW kw f) (fun ps => ps.flatMap (Seg.eval w) = (wordBytes w kw.indices).drop f ∧
      (∀ pos, segsOk w pos ps) ∧ segsLen ps = 32 - f) := by
  unfold keyRunW
  apply (allocPrivWord_sound w).step; intro mk _
  apply (emitRow_sound w _).step; intro _ hr
  apply SlabSound.pure
  have hmk : mk.val w = w (kw.indices.getD (f / 8) 0) >>> (8 * (f % 8)) := by
    rw [eqLin_sat_iff, WWord.eval_lin, WWord.eval_shift] at hr
    have hu : (UInt8.ofNat (8 * (f % 8))).toNat = 8 * (f % 8) := toNat_ofNat_lt (by omega)
    simp only [SlabShiftOp.eval, hu] at hr
    rw [if_neg (by omega)] at hr
    rw [hr, idx_getD kw _ (by omega)]
    rfl
  exact ⟨keyRun_eval w kw f hf mk hmk, keyRun_ok w kw f hf mk hmk, keyRun_len kw f hf mk⟩

/-- The length of the RLP string of the leaf's hex-prefix path below `D` branches. -/
def pathLen (D : Nat) : Nat := if D % 2 = 0 then 34 - D / 2 else 33 - D / 2

/-- The RLP string of the hex-prefix path of the leaf below `D` branches, as segments. -/
def leafPathW (kw : WVec 4) (D : Nat) : SlabM (List Seg) :=
  if D % 2 = 0 then do
    let ps ← keyRunW kw (D / 2)
    return .c [UInt8.ofNat (128 + (33 - D / 2)), 32] :: ps
  else do
    let x ← nibW kw D
    let hx ← allocPrivWord
    emitRow (SlabAndRow.eqLin hx.lin (x.lin.xor (SlabLin.const 48#64)))
    let ps ← keyRunW kw (D / 2 + 1)
    return .c [UInt8.ofNat (128 + (32 - D / 2))] :: .r [hx.idx] 0 1 :: ps

theorem leafPathW_noPub (kw : WVec 4) (D : Nat) : Sym.NoPub (leafPathW kw D) := by
  unfold leafPathW
  split
  · exact Sym.NoPub.bind (keyRunW_noPub _ _) fun _ => Sym.NoPub.pure _
  · exact Sym.NoPub.bind (nibW_noPub _ _) fun _ => Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ =>
      Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ =>
      Sym.NoPub.bind (keyRunW_noPub _ _) fun _ => Sym.NoPub.pure _

theorem xor48 : ∀ n, n < 16 → BitVec.ofNat 64 n ^^^ 48#64 = BitVec.ofNat 64 (48 + n) := by decide

theorem leafPathW_sound (w : Nat → BitVec 64) (kw : WVec 4) (D : Nat) (hD : D ≤ 61) :
    SlabSound w (leafPathW kw D) (fun ps =>
      ps.flatMap (Seg.eval w) = rlpBytes (hp ((keyNibs (wordBytes w kw.indices)).drop D) true) ∧
      (∀ pos, segsOk w pos ps) ∧ segsLen ps = pathLen D) := by
  have hKB : (wordBytes w kw.indices).length = 32 := by simp [wordBytes_length, WVec.indices, kw.len_eq]
  unfold leafPathW pathLen
  split
  · next hev =>
    apply (keyRunW_sound w kw (D / 2) (by omega)).step; intro ps ⟨he, hok, hl⟩
    apply SlabSound.pure
    refine ⟨?_, fun pos => ⟨trivial, hok _⟩, by simp only [segsLen, Seg.len, hl, List.length_cons, List.length_nil]; omega⟩
    have hDe : (keyNibs (wordBytes w kw.indices)).drop D = (keyNibs (wordBytes w kw.indices)).drop (2 * (D / 2)) := by
      congr 1; omega
    rw [hDe, hp_even]
    have hlen : (UInt8.ofNat 32 :: (wordBytes w kw.indices).drop (D / 2)).length = 33 - D / 2 := by
      rw [List.length_cons, List.length_drop, hKB]; omega
    rw [rlpBytes_long (by rw [hlen]; omega) (fun h => by rw [hlen] at h; omega), hlen]
    simp only [List.flatMap_cons, Seg.eval, he]
    rfl
  · next hod =>
    apply (nibW_sound w kw D (by omega)).step; intro x hx
    apply (allocPrivWord_sound w).step; intro hw _
    apply (emitRow_sound w _).step; intro _ hr
    apply (keyRunW_sound w kw (D / 2 + 1) (by omega)).step; intro ps ⟨he, hok, hl⟩
    apply SlabSound.pure
    have hi := nibOf_lt (wordBytes w kw.indices) D
    have hv : hw.val w = BitVec.ofNat 64 (48 + nibOf (wordBytes w kw.indices) D) := by
      rw [eqLin_sat_iff, WWord.eval_lin, eval_xor, WWord.eval_lin, eval_const, hx] at hr
      rw [hr, xor48 _ hi]
    have hb1 : wordBytes w [hw.idx] = le8 (hw.val w) := by simp [wordBytes, WWord.val]
    have hlt : (hw.val w).toNat < 2 ^ 8 := by
      rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    refine ⟨?_, fun pos => ⟨trivial, ⟨Nat.zero_le _, by simp, fun j hj => ?_⟩, hok _⟩,
      by simp only [segsLen, Seg.len, hl, List.length_cons, List.length_nil]; omega⟩
    · have hDo : (keyNibs (wordBytes w kw.indices)).drop D =
          (keyNibs (wordBytes w kw.indices)).drop (2 * (D / 2) + 1) := by congr 1; omega
      have hno : nibOf (wordBytes w kw.indices) (2 * (D / 2) + 1) = nibOf (wordBytes w kw.indices) D := by
        congr 1; omega
      rw [hDo, hp_odd _ _ (by rw [hKB]; omega), hno]
      have hlen : (UInt8.ofNat (48 + nibOf (wordBytes w kw.indices) D) ::
          (wordBytes w kw.indices).drop (D / 2 + 1)).length = 32 - D / 2 := by
        rw [List.length_cons, List.length_drop, hKB]; omega
      rw [rlpBytes_long (by rw [hlen]; omega) (fun h => by rw [hlen] at h; omega), hlen]
      simp only [List.flatMap_cons, Seg.eval, he, hb1, List.drop_zero]
      have : (le8 (hw.val w)).take 1 = [UInt8.ofNat (48 + nibOf (wordBytes w kw.indices) D)] := by
        show [byteOf (hw.val w) 0] = _
        unfold byteOf
        rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp
      rw [this]
      rfl
    · rcases hj with hj | hj
      · omega
      · by_cases hj8 : j < 8
        · rw [hb1]
          have : (le8 (hw.val w)).getD j 0 = byteOf (hw.val w) j := by
            have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
            rcases this with h | h | h | h | h | h | h <;> (subst h; rfl)
          rw [this]
          exact byteOf_small _ j 8 hlt (by omega)
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [wordBytes_length]; simp; omega)]; rfl

#assert_std_axioms leafPathW_sound


/-! ## The key's nibbles are Ethereum's -/

theorem nibbles_toNat : ∀ bs : Raw, (Trie.nibbles bs).map (·.toNat) = keyNibs bs
  | [] => rfl
  | b :: bs => by
    have h1 : (b >>> 4).toNat = b.toNat / 16 := by
      rw [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
    have h2 : (b &&& 15).toNat = b.toNat % 16 := by
      rw [UInt8.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 4
    rw [keyNibs_cons, ← nibbles_toNat bs]
    simp [Trie.nibbles, h1, h2]

theorem keyNibs_nibs (bs : Raw) : Nibs (keyNibs bs) := by
  intro x hx
  simp only [keyNibs, List.mem_map] at hx
  obtain ⟨d, _, rfl⟩ := hx
  exact nibOf_lt bs d

theorem keyNibs_inj {a b : Raw} (h : keyNibs a = keyNibs b) : a = b := by
  rw [← packNibs_keyNibs a, ← packNibs_keyNibs b, h]

/-- The 32 bytes of a word are the bytes the trie key hashes. -/
theorem toBytes_eq_word (x : Jaune.U256) : x.toBytes = Trie.word x.toNat := by
  apply List.ext_getElem
  · simp [Jaune.U256.length_toBytes, Trie.word]
  · intro i h1 h2
    have hi : i < 32 := by simpa [Jaune.U256.length_toBytes] using h1
    apply UInt8.toNat_inj.1
    have hL := Jaune.U256.toNat_getD_toBytes x i
    rw [if_pos hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at hL
    rw [hL]
    simp only [Trie.word, List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]
    rw [Nat.shiftRight_eq_div_pow, show 248 - 8 * i = 8 * (32 - 1 - i) by omega, Nat.pow_mul]
    show _ = (BitVec.ofNat 8 _).toNat
    rw [BitVec.toNat_ofNat]

/-- The trie key of a storage slot held as a word. -/
theorem slotKey_eq (x : Jaune.U256) : slotKey x.toNat = keyNibs (kec x.toBytes) := by
  rw [slotKey, nibbles_toNat, toBytes_eq_word]

/-! ## A storage write at a key held in words -/

/-- Keccak-256 of the bytes a list of segments spells. -/
theorem keccakLayW_bytes (w : Nat → BitVec 64) (gs : List Seg) (hok : segsOk w 0 gs) :
    SlabSound w (keccakLayW (segsLen gs) (segLay 0 gs))
      (fun out => wordBytes w out.indices = kec (gs.flatMap (Seg.eval w))) := by
  refine (keccakLayW_sound w _ _).weaken fun out h => ?_
  have := h (gs.flatMap (Seg.eval w)) (eval_length w gs 0 hok) (fun p => segLay_spells w gs hok p)
  rw [wordBytes_vals, this, KeccakBridge.keccak256Words_eq_jaune]
  rfl

/-- A leaf whose path item is the segments `ps`, holding a value of `L` minimal bytes taken from
the words `vw` (as `TrieCircuit.leafSegs`, with the path from segments). -/
def leafSegsG (ps : List Seg) (L : Nat) (vw : List Nat) : List Seg :=
  listSegs (ps ++ [.c [UInt8.ofNat (0x81 + L), UInt8.ofNat (0x80 + L)], .r vw (32 - L) L])

/-- The position of the value bytes in a leaf whose path item has `pl` bytes. -/
def leafValPosK (pl L : Nat) : Nat := (rlpHeader 192 (pl + (2 + L))).length + pl + 2

/-- The length of that leaf's encoding. -/
def leafLenK (pl L : Nat) : Nat := (rlpHeader 192 (pl + (2 + L))).length + (pl + (2 + L))

theorem leafSegsG_body_len (ps : List Seg) (L : Nat) (vw : List Nat) :
    segsLen (ps ++ [.c [UInt8.ofNat (0x81 + L), UInt8.ofNat (0x80 + L)], .r vw (32 - L) L]) =
      segsLen ps + (2 + L) := by
  simp [segsLen_append, segsLen, Seg.len]

theorem leafSegsG_ok (w : Nat → BitVec 64) (ps : List Seg) (hps : ∀ pos, segsOk w pos ps) (L : Nat)
    (vw : List Nat) (hvw : vw.length = 4) (hL : L ≤ 32)
    (hpos : 32 - L ≤ leafValPosK (segsLen ps) L)
    (hz : ∀ i, i < 32 - L → (wordBytes w vw).getD i 0 = 0) : segsOk w 0 (leafSegsG ps L vw) := by
  refine listSegs_ok w _ _ ?_
  rw [segsOk_append, leafSegsG_body_len]
  refine ⟨hps _, trivial, ⟨?_, by rw [hvw]; omega, fun j hj => ?_⟩, trivial⟩
  · simp only [Seg.len, List.length_cons, List.length_nil]
    unfold leafValPosK at hpos
    omega
  · rcases hj with hj | hj
    · exact hz j hj
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [wordBytes_length, hvw]; omega)]
      rfl

theorem leafSegsG_eval (w : Nat → BitVec 64) (ps : List Seg) (hps : ∀ pos, segsOk w pos ps) (p : List Nat)
    (hpe : ps.flatMap (Seg.eval w) = rlpBytes (hp p true)) (L : Nat) (vw : List Nat) (hvw : vw.length = 4)
    (x : Jaune.U256) (hx : wordBytes w vw = x.toBytes) (hL1 : 1 ≤ L) (hL : L ≤ 32)
    (hpos : 32 - L ≤ leafValPosK (segsLen ps) L) (hv : ValOk x.toBytes L) :
    (leafSegsG ps L vw).flatMap (Seg.eval w) = (leafNode p x.toNat).enc := by
  simp only [leafNode, Node.enc]
  refine listSegs_eval w _ _ (leafSegsG_ok w ps hps L vw hvw hL hpos (hx ▸ hv.zero)).2 _ ?_
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, Seg.eval, List.append_nil,
    List.flatten_cons, List.flatten_nil, valItem x L hL1 hL hv, hx, hpe]
  rw [List.take_of_length_le (by simp [Jaune.U256.length_toBytes]; omega)]

/-- An in-place update of one storage leaf below `shape.length` branches with the given
patterns of present children, at whatever key the key words hold; value lengths as in
`TrieCircuit.Update`. -/
structure UpdateK where
  shape : List (List Bool)
  len : Nat
  len' : Nat
  deriving Repr

def lenOkK (D L : Nat) : Bool :=
  decide (1 ≤ L) && decide (L ≤ 32) && decide (32 - L ≤ leafValPosK (pathLen D) L)

def UpdateK.ok (U : UpdateK) : Bool :=
  U.shape.all (·.length == 16) && decide (U.shape.length ≤ 61) &&
    lenOkK U.shape.length U.len && lenOkK U.shape.length U.len' &&
    chainOkK (leafLenK (pathLen U.shape.length) U.len) U.shape &&
    chainOkK (leafLenK (pathLen U.shape.length) U.len') U.shape

/-- Words `pub`: the storage root before (0-3) and after (4-7), the value before (8-11) and
after (12-15). `kw` holds the 32 bytes of the trie key; `st` the sixteen child digests of every
level before the write, 64 words per level. -/
def updateBodyK (U : UpdateK) (pub : WVec 16) (kw : WVec 4) (st : WVec (64 * U.shape.length)) :
    SlabM Unit := do
  let st' ← allocPrivVec (64 * U.shape.length)
  let sb := (st.words.headD default).idx
  let sb' := (st'.words.headD default).idx
  let ob ← Sym.wordMsgW (Sym.chunk pub.words 2)
  let nb ← Sym.wordMsgW (Sym.chunk pub.words 3)
  valCheckW U.len ob
  valCheckW U.len' nb
  let ps ← leafPathW kw U.shape.length
  let lp ← keccakLayW (segsLen (leafSegsG ps U.len (ob.map (·.idx))))
    (segLay 0 (leafSegsG ps U.len (ob.map (·.idx))))
  let lq ← keccakLayW (segsLen (leafSegsG ps U.len' (nb.map (·.idx))))
    (segLay 0 (leafSegsG ps U.len' (nb.map (·.idx))))
  let r ← chain2K kw sb sb' 0 U.shape lp lq
  emitRows (List.zipWith SlabAndRow.eqLin (r.1.words.map (·.lin)) ((pub.words.take 4).map (·.lin)))
  emitRows (List.zipWith SlabAndRow.eqLin (r.2.words.map (·.lin)) (((pub.words.drop 4).take 4).map (·.lin)))

theorem updateBodyK_noPub (U : UpdateK) (pub : WVec 16) (kw : WVec 4) (st : WVec (64 * U.shape.length)) :
    Sym.NoPub (updateBodyK U pub kw st) := by
  unfold updateBodyK
  refine Sym.NoPub.bind (Sym.NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ => ?_
  refine Sym.NoPub.bind (valCheckW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (valCheckW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (leafPathW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (keccakLayW_pubIoRev _ _)) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (keccakLayW_pubIoRev _ _)) fun _ => ?_
  refine Sym.NoPub.bind (chain2K_noPub _ _ _ _ _ _ _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => ?_
  exact Sym.NoPub.of fun _ => rfl

/-- What an accepted keyed update says: an opened path at the key the words hold, and that
neither value is zero. -/
def UpdateConclK (w : Nat → BitVec 64) (pub : List WWord) (kw : WVec 4) : Prop :=
  ∃ P P' : Node, Wf true P ∧ P.isStub = false ∧
    rootOf P = wordBytes w ((pub.take 4).map (·.idx)) ∧
    P.get (keyNibs (wordBytes w kw.indices)) =
      some (some (rlpBytes (beBytes (PanZk.Zkvm.Word256.linsVal w (Sym.chunk pub 2))))) ∧
    P.storeAll [(keyNibs (wordBytes w kw.indices), PanZk.Zkvm.Word256.linsVal w (Sym.chunk pub 3))] = some P' ∧
    rootOf P' = wordBytes w (((pub.drop 4).take 4).map (·.idx)) ∧
    PanZk.Zkvm.Word256.linsVal w (Sym.chunk pub 2) ≠ 0 ∧ PanZk.Zkvm.Word256.linsVal w (Sym.chunk pub 3) ≠ 0

/-- The opened path of a keyed storage update below the branches `shape`, at the key with bytes
`key`, holding `v`: its stub digests are the words from `sb` on. -/
def slotPathK (shape : List (List Bool)) (w : Nat → BitVec 64) (sb : Nat) (key : Raw) (v : Nat) : Node :=
  build w sb 0 (levelsK key 0 shape) (leafNode ((keyNibs key).drop shape.length) v)

/-- `UpdateConclK` with the paths named: before and after the write, the ones the witness spells
over the stub words at `sb` (`slotPathK`). -/
def UpdateConclKAt (w : Nat → BitVec 64) (shape : List (List Bool)) (pub : List WWord) (kw : WVec 4) (sb : Nat) :
    Prop :=
  ∃ P P' : Node,
    P = slotPathK shape w sb (wordBytes w kw.indices) (PanZk.Zkvm.Word256.linsVal w (Sym.chunk pub 2)) ∧
    P' = slotPathK shape w sb (wordBytes w kw.indices) (PanZk.Zkvm.Word256.linsVal w (Sym.chunk pub 3)) ∧
    Wf true P ∧ P.isStub = false ∧
    rootOf P = wordBytes w ((pub.take 4).map (·.idx)) ∧
    P.get (keyNibs (wordBytes w kw.indices)) =
      some (some (rlpBytes (beBytes (PanZk.Zkvm.Word256.linsVal w (Sym.chunk pub 2))))) ∧
    P.storeAll [(keyNibs (wordBytes w kw.indices), PanZk.Zkvm.Word256.linsVal w (Sym.chunk pub 3))] = some P' ∧
    rootOf P' = wordBytes w (((pub.drop 4).take 4).map (·.idx)) ∧
    PanZk.Zkvm.Word256.linsVal w (Sym.chunk pub 2) ≠ 0 ∧ PanZk.Zkvm.Word256.linsVal w (Sym.chunk pub 3) ≠ 0

theorem key_split (bs : Raw) (hb : bs.length = 32) (shape : List (List Bool)) (hD : shape.length ≤ 64) :
    keyOf (levelsK bs 0 shape) ++ (keyNibs bs).drop shape.length = keyNibs bs := by
  rw [keyOf_levelsK]
  have : ((List.range shape.length).map fun t => nibOf bs (0 + t)) = (keyNibs bs).take shape.length := by
    simp only [Nat.zero_add, keyNibs, ← List.map_take, List.take_range, hb]
    rw [Nat.min_eq_left (by omega)]
  rw [this, List.take_append_drop]

theorem updateBodyK_soundAt (w : Nat → BitVec 64) (U : UpdateK) (hU : U.ok = true) (pub : WVec 16)
    (kw : WVec 4) (st : WVec (64 * U.shape.length)) :
    SlabSound w (updateBodyK U pub kw st)
      (fun _ => UpdateConclKAt w U.shape pub.words kw (st.words.headD default).idx) := by
  simp only [UpdateK.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hU
  obtain ⟨⟨⟨⟨⟨hsh, hD⟩, hL⟩, hL'⟩, hc⟩, hc'⟩ := hU
  have hpl : pub.words.length = 16 := pub.len_eq
  have hch : ∀ i, i < 4 → (Sym.chunk pub.words i).length = 4 :=
    fun i hi => Sym.chunk_length _ _ (by omega)
  have hlenOk : ∀ L, lenOkK U.shape.length L = true →
      1 ≤ L ∧ L ≤ 32 ∧ 32 - L ≤ leafValPosK (pathLen U.shape.length) L := by
    intro L h; simpa [lenOkK, and_assoc] using h
  have hKB : (wordBytes w kw.indices).length = 32 := by simp [wordBytes_length, WVec.indices, kw.len_eq]
  unfold updateBodyK
  apply (allocPrivVec_sound w _).step; intro st' _
  apply (wordMsg_bytes w _ (hch 2 (by decide))).step; intro ob ⟨hob, hobx⟩
  apply (wordMsg_bytes w _ (hch 3 (by decide))).step; intro nb ⟨hnb, hnbx⟩
  generalize hx : u256Of ((Sym.chunk pub.words 2).map (·.eval w)) = x at hobx
  generalize hx' : u256Of ((Sym.chunk pub.words 3).map (·.eval w)) = x' at hnbx
  apply (valCheckW_sound w _ (hlenOk _ hL).1 (hlenOk _ hL).2.1 ob hob).step; intro _ hvo
  apply (valCheckW_sound w _ (hlenOk _ hL').1 (hlenOk _ hL').2.1 nb hnb).step; intro _ hvn
  rw [hobx] at hvo; rw [hnbx] at hvn
  apply (leafPathW_sound w kw U.shape.length hD).step; intro ps ⟨hpe, hpok, hpsl⟩
  have hvl : (ob.map (·.idx)).length = 4 := by simp [hob]
  have hvl' : (nb.map (·.idx)).length = 4 := by simp [hnb]
  have hposA : 32 - U.len ≤ leafValPosK (segsLen ps) U.len := hpsl ▸ (hlenOk _ hL).2.2
  have hposB : 32 - U.len' ≤ leafValPosK (segsLen ps) U.len' := hpsl ▸ (hlenOk _ hL').2.2
  have heA := leafSegsG_eval w ps hpok _ hpe U.len _ hvl x hobx (hlenOk _ hL).1 (hlenOk _ hL).2.1 hposA hvo
  have heB := leafSegsG_eval w ps hpok _ hpe U.len' _ hvl' x' hnbx (hlenOk _ hL').1 (hlenOk _ hL').2.1 hposB hvn
  have hokA := leafSegsG_ok w ps hpok U.len _ hvl (hlenOk _ hL).2.1 hposA (hobx ▸ hvo.zero)
  have hokB := leafSegsG_ok w ps hpok U.len' _ hvl' (hlenOk _ hL').2.1 hposB (hnbx ▸ hvn.zero)
  have hlenA : (leafNode ((keyNibs (wordBytes w kw.indices)).drop U.shape.length) x.toNat).enc.length =
      leafLenK (pathLen U.shape.length) U.len := by
    rw [← heA, eval_length w _ 0 hokA, ← hpsl]
    simp only [leafSegsG, listSegs, segsLen, Seg.len, leafSegsG_body_len, leafLenK]
  have hlenB : (leafNode ((keyNibs (wordBytes w kw.indices)).drop U.shape.length) x'.toNat).enc.length =
      leafLenK (pathLen U.shape.length) U.len' := by
    rw [← heB, eval_length w _ 0 hokB, ← hpsl]
    simp only [leafSegsG, listSegs, segsLen, Seg.len, leafSegsG_body_len, leafLenK]
  apply (keccakLayW_digest w _ hokA _ heA).step; intro lp hlp
  apply (keccakLayW_digest w _ hokB _ heB).step; intro lq hlq
  apply (chain2K_sound w kw _ _ U.shape 0 lp lq _ _ (fun ks hks => hsh ks hks) (by omega) rfl rfl hlp hlq
    (hlenA ▸ hc) (hlenB ▸ hc')).step
  intro r ⟨hrp, hrq, _, _⟩
  apply (emitRows_sound w _).step; intro _ hr1
  refine (emitRows_sound w _).weaken fun _ hr2 => ?_
  have e1 := eqRows_vals w _ _ (by simp [r.1.len_eq, hpl]) hr1
  have e2 := eqRows_vals w _ _ (by simp [r.2.len_eq, hpl]) hr2
  have hxv : PanZk.Zkvm.Word256.linsVal w (Sym.chunk pub.words 2) = x.toNat := by
    rw [← hx]; exact (holds_u256Of w _ (hch 2 (by decide))).2
  have hxv' : PanZk.Zkvm.Word256.linsVal w (Sym.chunk pub.words 3) = x'.toNat := by
    rw [← hx']; exact (holds_u256Of w _ (hch 3 (by decide))).2
  have hnib : Nibs ((keyNibs (wordBytes w kw.indices)).drop U.shape.length) :=
    fun a ha => keyNibs_nibs _ a (List.mem_of_mem_drop ha)
  have hll : ((keyNibs (wordBytes w kw.indices)).drop U.shape.length).length < 2 ^ 32 := by
    rw [List.length_drop, keyNibs_length, hKB]
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide)
  have hwf := wf_leafNode _ x.toNat hnib hll (Jaune.U256.toNat_lt x)
  have hne : x'.toNat ≠ 0 := by
    intro h0
    have := beBytes_toBytes x' U.len' (hlenOk _ hL').1 (hlenOk _ hL').2.1 hvn.zero hvn.lead
    rw [h0] at this
    have hl := congrArg List.length this
    simp [beBytes, Jaune.U256.length_toBytes] at hl
    have := (hlenOk _ hL').1; omega
  have hne0 : x.toNat ≠ 0 := by
    intro h0
    have := beBytes_toBytes x U.len (hlenOk _ hL).1 (hlenOk _ hL).2.1 hvo.zero hvo.lead
    rw [h0] at this
    have hl := congrArg List.length this
    simp [beBytes, Jaune.U256.length_toBytes] at hl
    have := (hlenOk _ hL).1; omega
  have hlv := levelsK_ok (wordBytes w kw.indices) 0 U.shape (fun ks hks => hsh ks hks)
  have hkey := key_split (wordBytes w kw.indices) hKB U.shape (by omega)
  unfold UpdateConclKAt slotPathK
  generalize (st.words.headD default).idx = sb at hrp hrq ⊢
  generalize (keyNibs (wordBytes w kw.indices)).drop U.shape.length = p at hrp hrq hwf hkey ⊢
  refine ⟨build w sb 0 (levelsK (wordBytes w kw.indices) 0 U.shape) (leafNode p x.toNat),
    build w sb 0 (levelsK (wordBytes w kw.indices) 0 U.shape) (leafNode p x'.toNat),
    by rw [hxv], by rw [hxv'], wf_build w sb _ hwf _ 0 hlv, build_not_stub w sb 0 _ _ rfl, ?_, ?_, ?_, ?_, hxv ▸ hne0, hxv' ▸ hne⟩
  · unfold Digest at hrp; unfold rootOf
    rw [← hrp, wordBytes_vals, wordBytes_idx, WVec.vals, e1]
  · rw [hxv, ← hkey, get_build w _ _ _ _ 0 hlv]
    simp [leafNode, get_leaf]
  · rw [hxv', ← hkey]
    simp only [Node.storeAll, Node.store, ite_eq_right hne]
    rw [put_build w _ _ _ (leafNode p x.toNat) (leafNode p x'.toNat)
      (by simp [leafNode, Node.put]) _ 0 hlv]
    rfl
  · unfold Digest at hrq; unfold rootOf
    rw [← hrq, wordBytes_vals, wordBytes_idx, WVec.vals, e2]

theorem updateBodyK_sound (w : Nat → BitVec 64) (U : UpdateK) (hU : U.ok = true) (pub : WVec 16)
    (kw : WVec 4) (st : WVec (64 * U.shape.length)) :
    SlabSound w (updateBodyK U pub kw st) (fun _ => UpdateConclK w pub.words kw) :=
  (updateBodyK_soundAt w U hU pub kw st).weaken fun _ ⟨P, P', _, _, h⟩ => ⟨P, P', h⟩

#assert_std_axioms updateBodyK_soundAt updateBodyK_sound

end Dreggference.Evm.TrieKey
