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

end Dreggference.Evm.TrieKey
