-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MlDsa44Book.Refusal
import PanZk.Zkvm.MlDsaBook.Unpack
import PanZk.Zkvm.MlDsaBook.Sponge

/-!
# The signature's bytes in the arena

The registration validator checks a decoded signature in its arena.
`matchesArena44` checks the original signature bytes against that same
arena. It uses `decode44` for length, hint ordering and padding, and
compares all four rows, including every zero hint. `valid_iff_arena44`
and `valid_iff_challenge44` transport the existing verification rules.

Regions 20 and 21 check the packed 18-bit fields of z from read-only
cells. `matchesArena44_of_unpack` combines their contracts with the
challenge words and the hint check. These regions are separate from the
installed books. A mismatch with advice is not a refusal.
-/
namespace PanZk.Zkvm.MlDsa44Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.ProofFission.Book (valN Below)
open PanZk.Zkvm.SolanaSquared.Book (Word w64)
open PanZk.Zkvm.MlDsaBook
open Dsig.Emit.MlDsa (q readBits shakePad shake256)

set_option autoImplicit false
set_option maxRecDepth 4096

/-- Region id of `zFieldSrc`. -/
def cZField : Word := 20#64
/-- Region id of `zUnpackSrc`. -/
def cZUnpack : Word := 21#64

/-- `q + γ₁`: a packed `z` coefficient `γ₁ - z` is stored as `q + z`. -/
def zTop44 : Word := 8511489#64

/-- `20`: `arg1` cells from `arg0` on, each the pair `q + γ₁ - b` of the next 18 bits `b` of two
streams of nine words. Carried: what is left of the two streams. -/
def zFieldProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let zero ← constW 0#64
  let one ← constW 1#64
  let top ← constW zTop44
  let c ← consReadW p.toConsPtr
  let a₀ ← lowW 18 ⟨2⟩
  let b₀ ← lowW 18 ⟨11⟩
  let a ← top -w a₀
  let b ← top -w b₀
  requireEqW c.1 a
  requireEqW c.2 b
  let x ← shiftL 18 (carried 0 9)
  let y ← shiftL 18 (carried 9 9)
  let p' ← addKW p 1#64
  let n' ← n -w one
  let more ← neZeroW n'
  loopW cZField more p' n' (x ++ y) zero

/-- `21`: chunks of 32 cells of one polynomial of `z` at `arg1`, from the signature's words at `arg0`
(the first or the second word of that cell), the high halves 36 words further. Carried: which
word, and how many chunks are left. -/
def zUnpackProg : SemM (W .u64) := do
  let p ← arg0W
  let o ← arg1W
  let half ← carryInW 0 .mask
  let n ← carryInW 1
  let zero ← constW 0#64
  let one ← constW 1#64
  let lo ← cellsW p 0 5
  let hi ← cellsW p 18 5
  let a ← fromW half lo 9
  let b ← fromW half hi 9
  let k ← constW cZField
  let m ← constW 32#64
  let _ ← callW k o m (a ++ b)
  let up ← muxW half one zero
  let p₁ ← addKW p 4#64
  let p' ← p₁ +w up
  let o' ← addKW o 32#64
  let half' ← ~w half
  let n' ← n -w one
  let more ← neZeroW n'
  loopW cZUnpack more p' o' [⟨half'.id⟩, n'] zero

def zFieldSrc : SemSrc := SemM.regionC 20 "mldsa44_z_field" 1 18 zFieldProg
def zUnpackSrc : SemSrc := SemM.regionC 21 "mldsa44_z_unpack" 1 2 zUnpackProg

theorem zTop44_sub {a : Word} {x : Nat} (h : a.toNat = x % 2 ^ 18) :
    zTop44 - a = w64 (8511489 - x % 2 ^ 18) := by
  apply BitVec.eq_of_toNat_eq
  have hx : x % 2 ^ 18 < 2 ^ 18 := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h18 : (2 : Nat) ^ 18 = 262144 := by decide
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  rw [BitVec.toNat_sub, h]
  simp only [zTop44, w64, BitVec.toNat_ofNat]
  rw [h18] at hx ⊢
  rw [h64]
  omega

def zFieldC : RegionContract := fun mem p n cs _ =>
  n ≠ 0#64 → ∀ k, k < n.toNat →
    (mem (p + w64 k)).1 = w64 (8511489 - valN (cs.take 9) / 2 ^ (18 * k) % 2 ^ 18) ∧
    (mem (p + w64 k)).2 = w64 (8511489 - valN ((cs.drop 9).take 9) / 2 ^ (18 * k) % 2 ^ 18)

theorem zField_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (hK : K 20 = zFieldC) :
    RegionSatisfiesContract book sponge K zFieldSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [hK]
  unfold zFieldProg
  mstep p hp
  mstep n hn
  mstep zero h0
  mstep one h1
  mstep top htop
  mstep c hc
  refine (bwp_lowW (k := 18) (by decide) (by widx)).step ?_
  intro a₀ _ _ _ ⟨_, ba₀, ha₀⟩
  refine (bwp_lowW (k := 18) (by decide) (by widx)).step ?_
  intro b₀ _ _ _ ⟨_, bb₀, hb₀⟩
  mstep a hsa
  mstep b hsb
  mstep uReq1 hreq1
  mstep uReq2 hreq2
  refine (bwp_shiftL (k := 18) (by decide) (carried 0 9) (below_carried (by omega))).step ?_
  intro x _ _ _ ⟨_, bx, lx, hx⟩
  refine (bwp_shiftL (k := 18) (by decide) (carried 9 9) (below_carried (by omega))).step ?_
  intro y _ _ _ ⟨_, by_, ly, hy⟩
  mstep p' hp'
  mstep n' hn'
  mstep more hmore
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx) (fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · exact Nat.lt_of_lt_of_le (bx w hw) (by omega)
    · exact Nat.lt_of_lt_of_le (by_ w hw) (by omega)) rfl).weaken ?_
  intro _ _ _ _ ⟨_, hnext⟩ nz
  have ep : V p.id = a0 := hp.trans e0
  have en : V n.id = a1 := hn.trans e1
  have en' : V n'.id = a1 - 1#64 := by rw [hn', en, h1]
  obtain ⟨hl, hz_iff⟩ := lanes_left nz en'
  have hcar : ∀ i, i + 9 ≤ 18 → vs V (carried i 9) = (cs.drop i).take 9 := fun i hi => by
    apply list_eq_of_getD (by simp [vs, carried]; omega)
    intro j hj
    have hj9 : j < 9 := by simpa [vs, carried] using hj
    rw [vs_carried hj9, Nat.add_assoc, hvc (i + j) (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj9, List.getElem?_drop]
  intro k hk
  match k with
  | 0 =>
    dsimp only [W.toConsPtr] at hc
    have e2 : V 2 = (cs.take 9).getD 0 0#64 := by
      rw [hvc 0 (by decide)]; simp [List.getD_eq_getElem?_getD]
    have e11 : V 11 = ((cs.drop 9).take 9).getD 0 0#64 := by
      rw [hvc 9 (by decide)]; simp [List.getD_eq_getElem?_getD]
    have hA : V a.id = w64 (8511489 - valN (cs.take 9) / 2 ^ (18 * 0) % 2 ^ 18) := by
      rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, hsa, htop]
      apply zTop44_sub
      rw [ha₀]
      show (V 2).toNat % 2 ^ 18 = _
      rw [e2, valN_low_mod (cs.take 9) (k := 18) (by decide)]
    have hB : V b.id = w64 (8511489 - valN ((cs.drop 9).take 9) / 2 ^ (18 * 0) % 2 ^ 18) := by
      rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, hsb, htop]
      apply zTop44_sub
      rw [hb₀]
      show (V 11).toNat % 2 ^ 18 = _
      rw [e11, valN_low_mod ((cs.drop 9).take 9) (k := 18) (by decide)]
    rw [show a0 + w64 0 = a0 by simp [w64], ← ep, ← hc.1, ← hc.2, hreq1, hreq2, hA, hB]
    exact ⟨rfl, rfl⟩
  | k + 1 =>
    have hne0 : V n'.id ≠ 0#64 := by intro hz; have := hz_iff.1 hz; omega
    have hmT : (V more.id).getLsbD 0 = true := by
      rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact hne0
    obtain ⟨_, _, hcall⟩ := hnext hmT
    have hrec := hcall rfl
    have hr : (cZField).toNat = 20 := rfl
    rw [hr, hK] at hrec
    dsimp only at hrec
    have hres := hrec hne0 k (by omega)
    have hp'eq : V p'.id + w64 k = a0 + w64 (k + 1) := by
      rw [hp', ep, show (1#64 : Word) = w64 1 from rfl, BitVec.add_assoc, ← w64_add, Nat.add_comm 1 k]
    rw [hp'eq, vs_append] at hres
    have hlx : (vs V x).length = 9 := by rw [vs_length, lx]; rfl
    have hly : (vs V y).length = 9 := by rw [vs_length, ly]; rfl
    rw [List.take_left' hlx, List.drop_left' hlx, List.take_of_length_le (by omega),
      hx, hy, hcar 0 (by decide), hcar 9 (by decide), List.drop_zero,
      Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_add,
      show 18 + 18 * k = 18 * (k + 1) by omega] at hres
    exact hres

def zUnpackC : RegionContract := fun mem p o cs _ =>
  cs.getD 1 0#64 ≠ 0#64 → ∀ t k, t < (cs.getD 1 0#64).toNat → k < 32 →
    (mem (o + w64 (32 * t + k))).1 =
      w64 (8511489 - valN (wordsAt mem p ((if (cs.getD 0 0#64).getLsbD 0 then 1 else 0) + 9 * t) 9) /
        2 ^ (18 * k) % 2 ^ 18) ∧
    (mem (o + w64 (32 * t + k))).2 =
      w64 (8511489 - valN (wordsAt mem p ((if (cs.getD 0 0#64).getLsbD 0 then 1 else 0) + 36 + 9 * t) 9) /
        2 ^ (18 * k) % 2 ^ 18)

theorem zUnpack_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (hU : K 21 = zUnpackC) (hK : K 20 = zFieldC) :
    RegionSatisfiesContract book sponge K zUnpackSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [hU]
  unfold zUnpackProg
  mstep p hp
  mstep o ho
  mstep half hhalf
  mstep n hn
  mstep zero h0
  mstep one h1
  refine (bwp_cellsW (by widx) 5 0 (Nat.le_refl _)).step ?_
  intro lo _ _ _ ⟨_, blo, llo, hlo⟩
  refine (bwp_cellsW (by widx) 5 18 (Nat.le_refl _)).step ?_
  intro hi _ _ _ ⟨_, bhi, lhi, hhi⟩
  refine (bwp_fromW (by widx) lo 9 (Nat.le_refl _) (Below.mono' blo (by omega)) (by omega)).step ?_
  intro a _ _ _ ⟨_, ba, la, ha⟩
  refine (bwp_fromW (by widx) hi 9 (Nat.le_refl _) (Below.mono' bhi (by omega)) (by omega)).step ?_
  intro b _ _ _ ⟨_, bb, lb, hb⟩
  mstep k hk
  mstep m hm
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · exact Nat.lt_of_lt_of_le (ba w hw) (by omega)
    · exact Nat.lt_of_lt_of_le (bb w hw) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hcallF, _⟩
  mstep up hup
  mstep p₁ hp₁
  mstep p' hp'
  mstep o' ho'
  mstep half' hhalf'
  mstep n' hn'
  mstep more hmore
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> widx) rfl).weaken ?_
  intro _ _ _ _ ⟨_, hnext⟩ nz
  have ep : V p.id = a0 := hp.trans e0
  have eo : V o.id = a1 := ho.trans e1
  have eh : V half.id = cs.getD 0 0#64 := hhalf.trans (hvc 0 (by decide))
  have en : V n.id = cs.getD 1 0#64 := hn.trans (hvc 1 (by decide))
  have en' : V n'.id = cs.getD 1 0#64 - 1#64 := by rw [hn', en, h1]
  obtain ⟨hl, hz_iff⟩ := lanes_left nz en'
  intro t k ht hk32
  match t with
  | 0 =>
    rw [Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.add_zero]
    have hcf := hcallF rfl rfl
    have hr : (cZField).toNat = 20 := rfl
    rw [hk, hr, hK, eo, hm] at hcf
    dsimp only at hcf
    have hres := hcf (by decide) k hk32
    change (mem (a1 + w64 k)).1 = _ ∧ (mem (a1 + w64 k)).2 = _ at hres
    rw [show List.map (fun w => V w.id) (a ++ b) = vs V a ++ vs V b from vs_append V a b,
      List.take_left' (by rw [vs_length, la]), List.drop_left' (by rw [vs_length, la]),
      List.take_of_length_le (by rw [vs_length, lb]; exact Nat.le_refl 9)] at hres
    have haEq : vs V a = wordsAt mem a0 (if (cs.getD 0 0#64).getLsbD 0 then 1 else 0) 9 := by
      apply list_eq_of_getD (by simp [vs_length, la, wordsAt_length])
      intro i hi9
      rw [vs_length, la] at hi9
      rw [ha i hi9, hlo _ (by cases (V half.id).getLsbD 0 <;> simp <;> omega), ep, eh,
        wordsAt_getD _ _ _ _ _ hi9]
      simp only [ite_true, Nat.mul_zero, Nat.zero_add]; congr 1; omega
    have hbEq : vs V b = wordsAt mem a0 ((if (cs.getD 0 0#64).getLsbD 0 then 1 else 0) + 36) 9 := by
      apply list_eq_of_getD (by simp [vs_length, lb, wordsAt_length])
      intro i hi9
      rw [vs_length, lb] at hi9
      rw [hb i hi9, hhi _ (by cases (V half.id).getLsbD 0 <;> simp <;> omega), ep, eh,
        wordsAt_getD _ _ _ _ _ hi9]
      simp only [ite_true]; congr 1; omega
    rw [haEq, hbEq] at hres
    exact hres
  | t + 1 =>
    have hne0 : V n'.id ≠ 0#64 := by intro hz; have := hz_iff.1 hz; omega
    have hmT : (V more.id).getLsbD 0 = true := by
      rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact hne0
    obtain ⟨_, _, hcall⟩ := hnext hmT
    have hrec := hcall rfl
    have hr : (cZUnpack).toNat = 21 := rfl
    rw [hr, hU] at hrec
    dsimp only at hrec
    have hp'eq : V p'.id = a0 + w64 (4 + if (cs.getD 0 0#64).getLsbD 0 then 1 else 0) := by
      rw [hp', hp₁, hup, ep, eh, h0, h1]
      cases (cs.getD 0 0#64).getLsbD 0 <;> simp [w64, BitVec.add_assoc]
    have hnot : (V half'.id).getLsbD 0 = !(cs.getD 0 0#64).getLsbD 0 := by
      rw [hhalf', eh, BitVec.getLsbD_not]; simp
    have hres := hrec (by simpa [vs] using hne0) t k
      (by simpa [vs] using (show t < (V n'.id).toNat by omega)) hk32
    simp only [vs, List.map_cons, List.map_nil, List.getD_cons_zero,
      hnot, hp'eq, ho', eo, show (32#64 : Word) = w64 32 from rfl, BitVec.add_assoc, ← w64_add] at hres
    have hwShift : ∀ off, wordsAt mem (a0 + w64 (4 + if (cs.getD 0 0#64).getLsbD 0 then 1 else 0)) off 9 =
        wordsAt mem a0 (2 * (4 + if (cs.getD 0 0#64).getLsbD 0 then 1 else 0) + off) 9 := fun off => by
      apply list_eq_of_getD (by simp [wordsAt_length])
      intro i hi9
      rw [wordsAt_length] at hi9
      rw [wordsAt_getD _ _ _ _ _ hi9, wordsAt_getD _ _ _ _ _ hi9, wd_shift, Nat.add_assoc]
    rw [hwShift, hwShift] at hres
    rw [show 32 + (32 * t + k) = 32 * (t + 1) + k by omega] at hres
    have hidx1 : 2 * (4 + if (cs.getD 0 0#64).getLsbD 0 = true then 1 else 0) +
        ((if (!(cs.getD 0 0#64).getLsbD 0) = true then 1 else 0) + 9 * t) =
        (if (cs.getD 0 0#64).getLsbD 0 = true then 1 else 0) + 9 * (t + 1) := by
      cases (cs.getD 0 0#64).getLsbD 0 <;> simp <;> omega
    have hidx2 : 2 * (4 + if (cs.getD 0 0#64).getLsbD 0 = true then 1 else 0) +
        ((if (!(cs.getD 0 0#64).getLsbD 0) = true then 1 else 0) + 36 + 9 * t) =
        (if (cs.getD 0 0#64).getLsbD 0 = true then 1 else 0) + 36 + 9 * (t + 1) := by
      cases (cs.getD 0 0#64).getLsbD 0 <;> simp <;> omega
    rw [hidx1, hidx2] at hres
    exact hres

/-- The 18 bits that FIPS 204 packs for coefficient `j` of `z[r]`: `z44 raw r j = γ₁ - zBits44 raw r j`. -/
def zBits44 (raw : List UInt8) (r j : Nat) : Nat :=
  readBits raw.toArray (8 * ctildeBytes44 + 18 * (256 * r + j)) 18

/-- Unpacking `z[r]`, `r < 4`, of the signature `arrBytes mem s 2420` into the polynomial at `o`.
The signature's `z[r]` starts at byte `32 + 576 r`, the first word of cell `2 + 36 r`. -/
theorem unpack_z44 {mem : Heap} {s o : Word} {r : Nat} (hr : r < 4)
    (hu : zUnpackC mem (s + w64 (2 + 36 * r)) o [0#64, 4#64] 0#64) :
    ∀ j, j < 256 →
      polyVal mem o j = w64 (8511489 - zBits44 (arrBytes mem s sigBytes44) r j) ∧
      zBits44 (arrBytes mem s sigBytes44) r j < 2 ^ 18 := by
  have hall := hu (by decide)
  have h4N : ([0#64, 4#64].getD 1 0#64).toNat = 4 := rfl
  rw [h4N] at hall
  intro j hj
  unfold zBits44
  by_cases h128 : j < 128
  · have h1 := (hall (j / 32) (j % 32) (by omega) (Nat.mod_lt _ (by decide))).1
    simp only [List.getD_cons_zero, BitVec.getLsbD_zero, Bool.false_eq_true, ite_false, Nat.zero_add,
      show 32 * (j / 32) + j % 32 = j by omega] at h1
    have hrb := readBits_arrBytes_eq_valN mem s sigBytes44 (2 + 36 * r) (9 * (j / 32)) 9
      (18 * (j % 32)) 18 (by omega) (by simp only [sigBytes44]; omega)
    rw [show 64 * (2 * (2 + 36 * r) + 9 * (j / 32)) + 18 * (j % 32) =
      8 * ctildeBytes44 + 18 * (256 * r + j) by simp only [ctildeBytes44]; omega] at hrb
    rw [polyVal_lo mem o h128, h1, hrb]
    exact ⟨rfl, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  · have hj' : j - 128 < 128 := by omega
    have h2 := (hall ((j - 128) / 32) ((j - 128) % 32) (by omega) (Nat.mod_lt _ (by decide))).2
    simp only [List.getD_cons_zero, BitVec.getLsbD_zero, Bool.false_eq_true, ite_false, Nat.zero_add,
      show 32 * ((j - 128) / 32) + (j - 128) % 32 = j - 128 by omega] at h2
    have hrb := readBits_arrBytes_eq_valN mem s sigBytes44 (2 + 36 * r) (36 + 9 * ((j - 128) / 32)) 9
      (18 * ((j - 128) % 32)) 18 (by omega) (by simp only [sigBytes44]; omega)
    rw [show 64 * (2 * (2 + 36 * r) + (36 + 9 * ((j - 128) / 32))) + 18 * ((j - 128) % 32) =
      8 * ctildeBytes44 + 18 * (256 * r + ((j - 128) + 128)) by simp only [ctildeBytes44]; omega] at hrb
    rw [show j = (j - 128) + 128 by omega, polyVal_hi mem o hj', h2, hrb]
    exact ⟨rfl, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- The arena's `z` is the `z` that the signature's bytes encode. -/
theorem z_of_unpack {mem : Heap} {s b : Word}
    (hu : ∀ r, r < lCols44 →
      zUnpackC mem (s + w64 (2 + 36 * r)) (b + w64 aPoly44 + w64 (1152 * r)) [0#64, 4#64] 0#64) :
    ∀ r, r < lCols44 → ∀ j, j < 256 →
      z44 (arrBytes mem s sigBytes44) r j = (signatureAt44 mem b).z r j := by
  intro r hr j hj
  obtain ⟨hv, hlt⟩ := unpack_z44 (show r < 4 from hr) (hu r hr) j hj
  have hw : (w64 (8511489 - zBits44 (arrBytes mem s sigBytes44) r j)).toNat =
      8511489 - zBits44 (arrBytes mem s sigBytes44) r j := by
    rw [w64, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide))
  have h18 : (2 : Nat) ^ 18 = 262144 := by decide
  rw [h18] at hlt
  show (gamma1_44 : Int) - (zBits44 (arrBytes mem s sigBytes44) r j : Nat) =
    ((polyVal mem (b + w64 aPoly44 + w64 (1152 * r)) j).toNat : Int) - (q : Nat)
  rw [hv, hw]
  simp only [show gamma1_44 = 131072 from rfl, show q = 8380417 from rfl]
  omega

/-- The arena's `c_tilde` is the first 32 bytes of the signature when its four words are. -/
theorem ctilde_of_words {mem : Heap} {s b : Word}
    (same : ∀ i, i < 4 → wd mem (b + w64 aHash44) i = wd mem s i) :
    (arrBytes mem s sigBytes44).take ctildeBytes44 = (signatureAt44 mem b).ctilde := by
  have l1 : ((arrBytes mem s sigBytes44).take ctildeBytes44).length = 32 := by
    rw [List.length_take, arrBytes_length]; rfl
  have l2 : (signatureAt44 mem b).ctilde.length = 32 := arrBytes_length _ _ _
  apply List.ext_getElem (l1.trans l2.symm)
  intro i h1 _
  have hi : i < 32 := l1 ▸ h1
  rw [List.getElem_take]
  simp only [signatureAt44, arrBytes, List.getElem_map, List.getElem_range]
  rw [same (i / 8) (by omega)]

/-- Fixed fields of a successful decode. -/
theorem decoded_fields44 {raw : List UInt8} {σ : DecSig44} (dec : decode44 raw = some σ) :
    raw.length = sigBytes44 ∧ σ.ctilde = raw.take ctildeBytes44 ∧ σ.z = z44 raw := by
  unfold decode44 at dec
  split at dec
  · rename_i len
    cases h : hints44 raw with
    | none => simp [h] at dec
    | some hs =>
      simp [h] at dec
      subst σ
      exact ⟨len, rfl, rfl⟩
  · contradiction

/-- With `c_tilde` and `z` laid out by the checks above and the hints agreeing, the signature's
bytes decode to an input that the arena checks the same way (`SameInput44`). -/
theorem same_input_of_unpack {mem : Heap} {s b : Word} {σ : DecSig44}
    (dec : decode44 (arrBytes mem s sigBytes44) = some σ)
    (cWords : ∀ i, i < 4 → wd mem (b + w64 aHash44) i = wd mem s i)
    (zCells : ∀ r, r < lCols44 →
      zUnpackC mem (s + w64 (2 + 36 * r)) (b + w64 aPoly44 + w64 (1152 * r)) [0#64, 4#64] 0#64)
    (hints : ∀ r, r < kRows44 → ∀ j, j < 256 → σ.h r j = (signatureAt44 mem b).h r j) :
    SameInput44 σ (signatureAt44 mem b) := by
  have shape := (decoded_fields44 dec).2
  refine ⟨?_, ?_, hints⟩
  · rw [shape.1]; exact ctilde_of_words cWords
  · intro r hr j hj
    rw [shape.2]
    exact z_of_unpack zCells r hr j hj

/-- The two halves in each of the 128 cells are coefficients j and j + 128.
Check the whole word, including when its expected value is zero. -/
def hintCells44 (mem : Heap) (b : Word) (h : Nat → Nat → Bool) : Bool :=
  (List.range kRows44).all fun r =>
    (List.range 128).all fun j =>
      mem (b + w64 aHints44 + w64 (128 * r) + w64 j) ==
        (if h r j then 1#64 else 0#64, if h r (j + 128) then 1#64 else 0#64)

theorem hint_of_cells {mem : Heap} {b : Word} {h : Nat → Nat → Bool}
    (checked : hintCells44 mem b h = true) :
    ∀ r, r < kRows44 → ∀ j, j < 256 → h r j = (signatureAt44 mem b).h r j := by
  intro r hr j hj
  simp only [hintCells44, List.all_eq_true, List.mem_range, beq_iff_eq] at checked
  change h r j = (polyVal mem (b + w64 aHints44 + w64 (128 * r)) j).getLsbD 0
  have bit (x : Bool) : x = (if x then 1#64 else 0#64).getLsbD 0 := by cases x <;> decide
  by_cases lo : j < 128
  · rw [polyVal_lo _ _ lo, checked r hr j lo]
    exact bit (h r j)
  · have hi : j - 128 < 128 := by omega
    rw [show j = j - 128 + 128 by omega, polyVal_hi _ _ hi, checked r hr _ hi]
    exact bit (h r (j - 128 + 128))

/-- An executable check against a single signature slice. The existing
decoder checks the length, cumulative ends, increasing indices and zero
padding before any comparison with the arena. A failed match is never a
certificate refusal: the caller may just have supplied unrelated cells. -/
def matchesArena44 (mem : Heap) (b : Word) (raw : List UInt8) : Bool :=
  match decode44 raw with
  | none => false
  | some σ =>
    σ.ctilde == (signatureAt44 mem b).ctilde &&
    ((List.range lCols44).all fun r =>
      (List.range 256).all fun j => σ.z r j == (signatureAt44 mem b).z r j) &&
    hintCells44 mem b σ.h

/-- Exactly the verifier's input domain, plus the arena's canonical hint
words. In particular there is no caller-supplied decoded signature. -/
theorem matchesArena44_iff {mem : Heap} {b : Word} {raw : List UInt8} :
    matchesArena44 mem b raw = true ↔
      ∃ σ, decode44 raw = some σ ∧ SameInput44 σ (signatureAt44 mem b) ∧
        hintCells44 mem b σ.h = true := by
  unfold matchesArena44
  cases dec : decode44 raw with
  | none => simp
  | some σ =>
    simp only [Option.some.injEq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
    constructor
    · rintro ⟨⟨hc, hz⟩, hh⟩
      exact ⟨σ, rfl, ⟨hc, hz, hint_of_cells hh⟩, hh⟩
    · rintro ⟨_, rfl, same, hh⟩
      exact ⟨⟨same.challenge, same.z⟩, hh⟩

/-- Region 21 on each of the four rows supplies the entire z comparison.
The remaining checks read four words and the canonical 84-byte hint encoding. -/
theorem matchesArena44_of_unpack {mem : Heap} {s b : Word}
    (cWords : ∀ i, i < 4 → wd mem (b + w64 aHash44) i = wd mem s i)
    (zCells : ∀ r, r < lCols44 →
      zUnpackC mem (s + w64 (2 + 36 * r)) (b + w64 aPoly44 + w64 (1152 * r)) [0#64, 4#64] 0#64)
    (hints : (hints44 (arrBytes mem s sigBytes44)).any (hintCells44 mem b) = true) :
    matchesArena44 mem b (arrBytes mem s sigBytes44) = true := by
  cases hd : hints44 (arrBytes mem s sigBytes44) with
  | none => simp [hd] at hints
  | some h =>
    have hh : hintCells44 mem b h = true := by simpa [hd] using hints
    let σ : DecSig44 := ⟨(arrBytes mem s sigBytes44).take ctildeBytes44,
      z44 (arrBytes mem s sigBytes44), h⟩
    have dec : decode44 (arrBytes mem s sigBytes44) = some σ := by
      simp [decode44, arrBytes_length, hd, σ]
    exact matchesArena44_iff.mpr ⟨σ, dec, same_input_of_unpack dec cWords zCells (hint_of_cells hh), hh⟩

/-- For any formatted input, including a seat receipt, verification of
the wire bytes and verification of the checked arena agree both ways. -/
theorem valid_iff_arena44 {mem : Heap} {b : Word} {raw : List UInt8}
    (checked : matchesArena44 mem b raw = true) (pk message : List UInt8) :
    ValidBytes44 pk message raw ↔ mldsa44Decoded pk message (signatureAt44 mem b) := by
  obtain ⟨σ, dec, same, _⟩ := matchesArena44_iff.mp checked
  constructor
  · rintro ⟨other, he, ok⟩
    have := Option.some.inj (he.symm.trans dec)
    subst other
    exact same.valid ok
  · exact fun ok => ⟨σ, dec, same.symm.valid ok⟩

/-- Specialize the comparison contract to the first 32 bytes of this
raw signature. The roots and the exact padded message remain required. -/
theorem valid_iff_challenge44 {mem : Heap} {b roots ret : Word} {cs : List Word} {raw : List UInt8}
    (checked : matchesArena44 mem b raw = true)
    (ran : sig44Result false mem b roots cs ret) (table : RootsOk mem roots) (mPrime : List UInt8)
    (size : (64 + mPrime.length) / 136 + 1 = (cs.getD 0 0#64).toNat)
    (pad : ∀ i, i < 136 * (cs.getD 0 0#64).toNat →
      (shakePad 136 (shake256 (arrBytes mem b 1312) 64 ++ mPrime)).getD i 0 =
        wordByte (wd mem (b + w64 aMu44) (i / 8)) (i % 8)) :
    ValidBytes44 (arrBytes mem b 1312) mPrime raw ↔ computed44 mem b = raw.take ctildeBytes44 := by
  obtain ⟨σ, dec, same, _⟩ := matchesArena44_iff.mp checked
  rw [← (decoded_fields44 dec).2.1]
  exact valid_bytes_iff dec same ran table mPrime size pad

/- Parser fixture. Four 18-bit fields of value 2^17
encode four zero coefficients in nine bytes. Hints span both halves of
row 0, two empty rows, and the last coefficient of row 3. -/
private def sampleInput44 (indices ends : List UInt8) : List UInt8 :=
  List.replicate 32 0 ++ (List.replicate 256 [0, 0, 2, 0, 8, 0, 32, 0, 128]).flatten ++
    indices ++ List.replicate (80 - indices.length) 0 ++ ends

private def sampleHeap44 (p : Word) : Word × Word :=
  if p = w64 aHints44 then (1#64, 1#64)
  else if p = w64 (aHints44 + 511) then (0#64, 1#64)
  else if w64 aPoly44 ≤ p && p < w64 aMatrix44 then (8380417#64, 8380417#64)
  else (0#64, 0#64)

private def sampleRaw44 := sampleInput44 [0, 128, 255] [2, 2, 2, 3]

#guard matchesArena44 sampleHeap44 0#64 sampleRaw44
#guard !matchesArena44 sampleHeap44 0#64 (sampleRaw44.set 31 1)
#guard !matchesArena44 sampleHeap44 0#64 (sampleRaw44.set 2335 0)
#guard !matchesArena44 sampleHeap44 0#64 (sampleInput44 [0, 127, 255] [2, 2, 2, 3])
#guard (decode44 (sampleRaw44 ++ [0])).isNone
#guard (decode44 (sampleRaw44.take 2419)).isNone
#guard (decode44 (sampleInput44 [0, 0] [2, 2, 2, 2])).isNone
#guard (decode44 (sampleInput44 [128, 0] [2, 2, 2, 2])).isNone
#guard (decode44 (sampleInput44 [1] [1, 0, 1, 1])).isNone
#guard (decode44 (sampleInput44 [] [0, 0, 0, 81])).isNone
#guard (decode44 (sampleInput44 [1] [0, 0, 0, 0])).isNone

#assert_std_axioms zTop44_sub zField_region zUnpack_region unpack_z44 z_of_unpack ctilde_of_words
  decoded_fields44 same_input_of_unpack hint_of_cells matchesArena44_iff matchesArena44_of_unpack
  valid_iff_arena44 valid_iff_challenge44

end PanZk.Zkvm.MlDsa44Book
