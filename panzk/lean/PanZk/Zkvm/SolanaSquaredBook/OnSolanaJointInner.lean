-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaJoint
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaAbsorb
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaLayout

/-!
# The joint digest in the custody span

The caller supplies the actual statement wires and the 39 context words
followed by the four words read from the records sponge. Check every input
of the five permutations at the same addresses region 23 reads. The fifth
block contains the last four context words, kept and the entire padding.
Both pointers are ordinary cell pointers.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs vs_length wd wordByte arrBytes arrBytes_getD spongeC
  cellsW sameL bwp_cellsW bwp_sameL)
open PanZk.WitnessedCall.Quorum (padWith spongeRuns_absorb_pad)
open Keep (wordBytes dgBytes dgOfBytes keccakDg)

set_option autoImplicit false

/-- Necessary placement and Flow checks on the full-width words.
The authenticated cut, actual header chains and installation are compared
independently at the receiving end. -/
def shapeM (fields : List (W .u64)) (zero : W .u64) : SemM Unit := do
  let at_ := fun i => fields.getD i zero
  let max ← constW 0xffffffffffffffff#64
  let nine ← constW 9#64
  let three ← constW 3#64
  let one ← constW 1#64
  requireLtW (at_ 0) max
  requireLeW (at_ 0) (at_ 1)
  requireLtW (at_ 1) (at_ 2)
  requireLtW (at_ 33) nine
  requireLtW (at_ 34) three
  let mode ← neZeroW (at_ 34)
  let flow ← someD ⟨at_ 35, at_ 36, at_ 37, at_ 38⟩
  requireEqW mode flow
  let coupled ← eqW (at_ 34) one
  let windows ← neZeroW (at_ 33)
  let key ← someD ⟨at_ 29, at_ 30, at_ 31, at_ 32⟩
  let installed ← windows &&w key
  let active ← coupled &&w installed
  requireEqW coupled active

/-- One unused half-cell follows the five blocks. The other 85 words
include all nine padding words. No alignment, input digest or output
pointer from the callee's return value is assumed. -/
def jointM (p out : W .u64) (statement fields : List (W .u64)) : SemM DW := do
  let tag ← constW 0x3130544e4a515353#64
  let one ← constW 1#64
  let zero ← constW 0#64
  shapeM fields zero
  let stop ← constW 0x8000000000000000#64
  let input ← cellsW p 0 43
  sameL (tag :: (statement ++ fields ++ (one :: List.replicate 7 zero ++ [stop]))) input
  let all ← constW 0xffffffffffffffff#64
  let blocks ← constW 5#64
  let region ← constW 23#64
  let _ ← callW region p blocks (List.replicate 25 zero ++ [zero, all, out])
  let last ← addKW out 44#64
  readPair last

/-- Words for the five absorb steps, including Keccak's delimiter. -/
def padded (s : Settled) (x : Opening) : List Word :=
  preimage s x ++ (1#64 :: List.replicate 7 0#64 ++ [0x8000000000000000#64])

theorem padded_size (s : Settled) (x : Opening) : (padded s x).length = 85 := by
  have := size s x
  simp only [padded, List.length_append, List.length_cons, List.length_replicate, List.length_nil]
  omega

theorem padded_bytes (s : Settled) (x : Opening) :
    (padded s x).flatMap wordBytes = padWith 1 136 (jointBytes s x) := by
  rw [padded, List.flatMap_append, ← jointBytes, padWith, joint_length]
  simp only [List.append_assoc, show ¬ 136 - 1 - 608 % 136 = 0 by decide, ↓reduceIte]
  rfl

private theorem at_byte (ws : List Word) (i : Nat) (hi : i < ws.length * 8) :
    (ws.flatMap wordBytes).getD i 0 = wordByte (ws.getD (i / 8) 0#64) (i % 8) := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
    rw [List.flatMap_cons, Keep.word_bytes]
    by_cases small : i < 8
    · rw [Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using small)]
      simp [List.getD_eq_getElem?_getD, small]
    · rw [List.length_cons] at hi
      have h := ih (i - 8) (by omega)
      rw [show i / 8 = (i - 8) / 8 + 1 by omega, show i % 8 = (i - 8) % 8 by omega]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
      simp only [List.getD_eq_getElem?_getD, List.length_map, List.length_range,
        List.getElem?_cons_succ] at h ⊢
      exact h

/-- A linear pair read also works when the final sponge stride is odd. -/
theorem pairAt_bytes (mem : Heap) (p : Word) :
    dgOfBytes (arrBytes mem p 32) = pairAt mem p := by
  suffices h : arrBytes mem p 32 = dgBytes (pairAt mem p) by rw [h, Keep.dg_roundtrip]
  apply List.ext_getElem
  · simp [MlDsaBook.arrBytes, Keep.dgBytes_length]
  intro i hi hj
  have lt : i < 32 := by simpa [MlDsaBook.arrBytes] using hi
  have words : ∀ j, j < 4 → (pairAt mem p).words.getD j 0#64 = wd mem p j := by
    intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [wd, w64, pairAt, Dg.words, List.getD_eq_getElem?_getD]
  have h := at_byte (pairAt mem p).words i (by change i < 32; exact lt)
  rw [words _ (by omega), ← arrBytes_getD _ _ _ _ lt] at h
  change (dgBytes (pairAt mem p)).getD i 0 = _ at h
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some] using h.symm

/-- A region-23 call and equality on precisely the absorbed words suffice. -/
theorem joint_of_sponge {mem : Heap} {p out ret : Word} {s : Settled} {x : Opening}
    (run : spongeC mem p 5#64 (Keep.carry out) ret)
    (input : ∀ i, i < 85 → (padded s x).getD i 0#64 = wd mem p i) :
    pairAt mem (out + 44#64) = keccakDg (jointBytes s x) := by
  rw [← pairAt_bytes, Keep.keccakDg, ← DirectoryWebChild.keccak256_eq_keccak256Sponge]
  symm
  apply congrArg dgOfBytes
  refine spongeRuns_absorb_pad (n := 5) (by decide) 1 (Keep.runs run (by decide))
    _ (by rw [joint_length]) ?_ 32 (by decide)
  intro i hi
  rw [← padded_bytes, at_byte _ _ (by rw [padded_size]; omega), input _ (by omega)]

private theorem required {a b c : Bool}
    (h : maskOf a = maskOf a &&& (maskOf b &&& maskOf c)) (ha : a = true) :
    b = true ∧ c = true := by
  subst a
  rw [maskOf_and, maskOf_and, Bool.true_and, maskOf_true] at h
  exact Bool.and_eq_true_iff.mp ((maskOf_eq_allOnes _).mp h.symm)

/-- Full-width checks, including the two packed byte fields. -/
theorem shapeM_bwp {mem : Heap} {sp : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {fields : List (W .u64)} {zero : W .u64} {x : Opening}
    (below : Below fields n) (hz : zero.id < n) (z : V zero.id = 0#64) (values : vs V fields = x.words) :
    SemBWP mem sp C V g true n es (shapeM fields zero)
      (fun _ n' _ => n ≤ n' ∧ shape x = true ∧ x.raw.toNat ≤ x.first.toNat ∧
        (x.mode = 1#64 → x.sealLog ≠ 0#64 ∧ x.encryption ≠ Dg.zero)) := by
  have idx := getD_lt below hz
  have val (j : Nat) : V (fields.getD j zero).id = x.words.getD j 0#64 :=
    (getD_v V z j).trans (congrArg (fun xs => xs.getD j 0#64) values)
  have a := idx 0
  have b := idx 1
  have c := idx 2
  have l := idx 33
  have m := idx 34
  unfold shapeM
  dsimp only
  bstep max hmax
  bstep nine h9
  bstep three h3
  bstep one h1
  bstep unused raw
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, place⟩
  replace place := place rfl
  bstep unused interval
  bstep unused log
  bstep unused mode
  bstep has hm
  bfrag sv3d_someD_bwp ⟨Nat.lt_of_lt_of_le (idx 35) (by omega), Nat.lt_of_lt_of_le (idx 36) (by omega),
    Nat.lt_of_lt_of_le (idx 37) (by omega), Nat.lt_of_lt_of_le (idx 38) (by omega)⟩ with flow hf
  bstep unused matched
  bstep coupled hc
  bstep windows hw
  bfrag sv3d_someD_bwp ⟨Nat.lt_of_lt_of_le (idx 29) (by omega), Nat.lt_of_lt_of_le (idx 30) (by omega),
    Nat.lt_of_lt_of_le (idx 31) (by omega), Nat.lt_of_lt_of_le (idx 32) (by omega)⟩ with key hk
  bstep installed hi
  bstep active ha
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).weaken ?_
  intro _ _ _ _ ⟨_, _, ok⟩
  replace ok := ok rfl
  rw [hm, hf] at matched
  rw [ha, hi, hc, hw, hk, h1] at ok
  simp only [DW.v, val, hmax, h9, h3] at matched raw place interval log mode ok
  change maskOf (decide (x.mode ≠ 0#64)) = maskOf (decide (x.flow ≠ Dg.zero)) at matched
  have iffEq := congrArg (fun w : Word => w.getLsbD 0) matched
  simp only [maskOf_getLsbD_zero, decide_eq_decide] at iffEq
  change x.raw.toNat < 18446744073709551615 at raw
  change x.sealLog.toNat < 9 at log
  change x.mode.toNat < 3 at mode
  simp only [shape, decide_eq_true_eq]
  refine ⟨by omega, ?_, place, fun coupled => ?_⟩
  · refine ⟨by omega, interval, by omega, by omega, ?_⟩
    exact ⟨fun eq => Classical.byContradiction fun ne => iffEq.mpr ne eq,
      fun eq => Classical.byContradiction fun ne => iffEq.mp ne eq⟩
  · change maskOf (decide (x.mode = 1#64)) = maskOf (decide (x.mode = 1#64)) &&&
      (maskOf (decide (x.sealLog ≠ 0#64)) &&& maskOf (decide (x.encryption ≠ Dg.zero))) at ok
    simpa only [decide_eq_true_eq] using required ok (decide_eq_true coupled)

/-- Active call. The statement and opening are read from the caller's
wires. No premise about the padded heap or the result of Keccak. -/
theorem jointM_checked {book : SemBook} {K : BookContracts book} (at23 : K 23 = spongeC)
    {mem : Heap} {sp : SpongeRel} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {p out : W .u64} {statement fields : List (W .u64)} {s : Settled} {x : Opening}
    (hp : p.id < n) (ho : out.id < n) (hs : Below statement n) (hx : Below fields n)
    (sv : vs V statement = s.words) (xv : vs V fields = x.words) :
    SemBWP mem sp (ContractCallOk K mem) V g true n es (jointM p out statement fields)
      (fun d n' _ => n ≤ n' ∧ d.Lt n' ∧ shape x = true ∧ x.raw.toNat ≤ x.first.toNat ∧
        (x.mode = 1#64 → x.sealLog ≠ 0#64 ∧ x.encryption ≠ Dg.zero) ∧
        d.v V = keccakDg (jointBytes s x)) := by
  unfold jointM
  bstep tag ht
  bstep one h1
  bstep zero h0
  refine (shapeM_bwp (MlDsaBook.Below.mono' hx (by omega)) (by omega) h0 xv).step ?_
  intro _ _ _ _ ⟨_, shapeOk, placed, coupled⟩
  bstep stop hstop
  refine (bwp_cellsW hp 43 0 (by omega)).step ?_
  intro input _ _ _ ⟨_, below, len, vals⟩
  let ws := tag :: (statement ++ fields ++ (one :: List.replicate 7 zero ++ [stop]))
  have eq : vs V ws = padded s x := by
    simp only [ws, vs, List.map_cons, List.map_append, List.map_replicate, List.map_nil,
      ht, h1, h0, hstop, padded, preimage, List.cons_append, List.append_assoc]
    unfold vs at sv xv
    rw [sv, xv]
  have count : ws.length = 85 := by rw [← vs_length (V := V), eq, padded_size]
  refine (bwp_sameL rfl ws input ?_ below).step ?_
  · intro w hw
    simp only [ws, List.append_assoc, List.cons_append, List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | a | b | rfl | ⟨_, rfl⟩ | rfl
    · omega
    · have := hs w a; omega
    · have := hx w b; omega
    all_goals omega
  intro _ _ _ _ ⟨_, same⟩
  bstep all ha
  bstep blocks hb
  bstep region hr
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).step ?_
  · intro w hw
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨_, rfl⟩ | rfl | rfl | rfl <;> omega
  intro ret _ _ _ ⟨_, _, call, _⟩
  bstep last hl
  refine (sv3d_readPair_bwp (by wlt)).weaken ?_
  intro d _ _ _ ⟨_, bd, hd⟩
  refine ⟨by omega, bd, shapeOk, placed, coupled, ?_⟩
  have run := call rfl rfl
  dsimp only at run
  rw [hr, show (23#64).toNat = 23 from rfl, at23, hb, List.map_append, List.map_replicate,
    List.map_cons, List.map_cons, h0, ha] at run
  rw [hd rfl, hl]
  apply joint_of_sponge (ret := V ret.id) run
  intro i hi
  rw [← eq, same i (by omega) (by omega), vals i (by omega)]
  simp

/-- Projection for callers interested only in the returned words. -/
theorem jointM_bwp {book : SemBook} {K : BookContracts book} (at23 : K 23 = spongeC)
    {mem : Heap} {sp : SpongeRel} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {p out : W .u64} {statement fields : List (W .u64)} {s : Settled} {x : Opening}
    (hp : p.id < n) (ho : out.id < n) (hs : Below statement n) (hx : Below fields n)
    (sv : vs V statement = s.words) (xv : vs V fields = x.words) :
    SemBWP mem sp (ContractCallOk K mem) V g true n es (jointM p out statement fields)
      (fun d n' _ => n ≤ n' ∧ d.Lt n' ∧ d.v V = keccakDg (jointBytes s x)) := by
  refine (jointM_checked at23 hp ho hs hx sv xv).weaken ?_
  exact fun _ _ _ _ ⟨le, bound, _, _, _, eq⟩ => ⟨le, bound, eq⟩

#assert_std_axioms shapeM_bwp jointM_checked padded_size padded_bytes pairAt_bytes joint_of_sponge jointM_bwp

end PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint
