-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.WitnessedCall.Quorum
import PanZk.Zkvm.MlDsaBook.Sound

/-! # The quorum verifier's shared sponge and entry loops

The signature contract is a parameter of the seat walk. A counted seat has a successful
signature call on its own pin. The walk checks distinct pins for *every* active slot.
The pin hash uses one Keccak rate block for up to three seats and two for four. -/

namespace PanZk.WitnessedCall.Quorum

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.ProofFission.Book (valN Below)
open PanZk.Zkvm.SolanaSquared.Book (Word Dg DW Comp Asked IsComp w64 recAt readD hashD readD_bwp allocD_bwp hashD_bwp)
open PanZk.Bushel.PqSmartWallet (Bytes)
open PanZk.Bushel.PqQuorumWallet (dgB dgB_inj)
open Dsig.Emit.MlDsa (q gamma1 gamma2 dBits Poly tab tab_getD ntt nttUpTo_congr ntt_eq_imp
  useHint sumRange zModQ rejNttPoly shake256 shakePad shakeAbsorb shakeSqueeze shake
  readBits keccakF zeroState xorBytes stateByte chunks)

set_option autoImplicit false
set_option maxRecDepth 4096

theorem dw_lt_mono {d : DW} {m m' : Nat} (h : d.Lt m) (hle : m ≤ m') : d.Lt m' :=
  ⟨Nat.lt_of_lt_of_le h.a hle, Nat.lt_of_lt_of_le h.b hle, Nat.lt_of_lt_of_le h.c hle, Nat.lt_of_lt_of_le h.d hle⟩

/-! ## 1. FIPS 202 domain-separated sponge (SHAKE256, SHA3-256, Keccak-256) -/

/-- Kernel-reducible ASCII bytes of a literal string (for FIPS 202 / pqtlsn domain tags). -/
def asciiBytes (s : String) : Bytes :=
  s.toList.map fun c => UInt8.ofNat c.toNat

/-- `msg ‖ dom ‖ 0* ‖ 0x80` padded to a multiple of `rate` bytes (`dom = 0x1F` SHAKE,
`0x06` SHA3, `0x01` Keccak). -/
def padWith (dom : UInt8) (rate : Nat) (msg : List UInt8) : List UInt8 :=
  let fill := rate - 1 - msg.length % rate
  if fill = 0 then msg ++ [dom ||| 0x80] else msg ++ [dom] ++ List.replicate (fill - 1) 0 ++ [0x80]

theorem padWith_shake (rate : Nat) (msg : List UInt8) :
    padWith 0x1F rate msg = shakePad rate msg := rfl

theorem padWith_length (dom : UInt8) (rate : Nat) (msg : List UInt8) (hr : 0 < rate) :
    (padWith dom rate msg).length = rate * (msg.length / rate + 1) := by
  unfold padWith
  dsimp only
  have hmod : msg.length % rate < rate := Nat.mod_lt _ hr
  have hdiv := Nat.div_add_mod msg.length rate
  split
  · rename_i h0
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [Nat.mul_add, Nat.mul_one]; omega
  · simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    rw [Nat.mul_add, Nat.mul_one]; omega

def absorbWith (dom : UInt8) (rate : Nat) (msg : List UInt8) : Array UInt64 :=
  (chunks rate (padWith dom rate msg)).foldl (fun st blk => Dsig.Emit.MlDsa.keccakF (xorBytes st blk)) zeroState

def hashWith (dom : UInt8) (rate : Nat) (msg : List UInt8) (outLen : Nat) : Bytes :=
  (shakeSqueeze rate (absorbWith dom rate msg) ((outLen + rate - 1) / rate)).take outLen

/-- FIPS 202 SHA3-256 (rate 136, domain `0x06`, 32 output bytes). -/
def sha3_256 (msg : Bytes) : Bytes := hashWith 0x06 136 msg 32

/-- Keccak-256 (rate 136, domain `0x01`, 32 output bytes, as used by pqtlsn). -/
def keccak256 (msg : Bytes) : Bytes := hashWith 0x01 136 msg 32

theorem hashWith_shake256 (msg : Bytes) (outLen : Nat) :
    hashWith 0x1F 136 msg outLen = shake256 msg outLen := rfl

theorem hashWith_length (dom : UInt8) (msg : Bytes) (outLen : Nat) (ho : outLen ≤ 136) :
    (hashWith dom 136 msg outLen).length = outLen := by
  unfold hashWith
  rw [List.length_take, shakeSqueeze_length]
  exact Nat.min_eq_left (by omega)

theorem sha3_256_length (msg : Bytes) : (sha3_256 msg).length = 32 :=
  hashWith_length 0x06 msg 32 (by decide)

theorem keccak256_length (msg : Bytes) : (keccak256 msg).length = 32 :=
  hashWith_length 0x01 msg 32 (by decide)

/-- Generalized multi-block rate-136 absorption for any domain byte `dom` (`0x1F`, `0x06`, `0x01`). -/
theorem spongeRuns_absorb_pad {mem : Heap} {p o : Word} {n : Nat} (hn : 0 < n)
    (dom : UInt8)
    (hrun : SpongeRuns mem n (fun _ => 0#64) p false true o)
    (msg : Bytes) (hblks : msg.length / 136 + 1 = n)
    (hpad : ∀ i, i < 136 * n → (padWith dom 136 msg).getD i 0 = wordByte (wd mem p (i / 8)) (i % 8)) :
    ∀ outLen, outLen ≤ 136 →
      hashWith dom 136 msg outLen = arrBytes mem (o + w64 (11 * (n - 1))) outLen := by
  obtain ⟨s, hs0, hsk⟩ := hrun
  have hplen : (padWith dom 136 msg).length = 136 * n := by
    rw [padWith_length dom 136 msg (by decide), hblks]
  have hinv : ∀ k, k ≤ n →
      stateWords (s k) = ((chunks 136 (padWith dom 136 msg)).take k).foldl
        (fun st blk => Dsig.Emit.MlDsa.keccakF (xorBytes st blk)) zeroState := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.take_zero, List.foldl_nil]
      exact (stateWords_congr hs0).trans stateWords_zero
    | succ k ih =>
      intro hk
      have hlt : k < (padWith dom 136 msg).length / 136 := by omega
      rw [foldl_chunks_take _ _ 136 _ k (by omega), ite_eq_left hlt, ← ih (by omega)]
      obtain ⟨hstep, _⟩ := hsk k (by omega)
      have hblkLen : (((padWith dom 136 msg).drop (136 * k)).take 136).length = 136 := by
        simp only [List.length_take, List.length_drop, hplen]; omega
      have hxor : xorBytes (stateWords (s k)) (((padWith dom 136 msg).drop (136 * k)).take 136) =
          stateWords (fun j => s k j ^^^ blockAt mem p false true k j) := by
        refine xorBytes_stateWords (s k) _ (fun j => blockAt mem p false true k j)
          (by rw [hblkLen]; omega) fun i hi => ?_
        rw [hblkLen]
        unfold blockAt
        by_cases h136 : i < 136
        · have hj17 : i / 8 < 17 := by omega
          simp only [h136, ite_true, hj17, decide_true, Bool.and_true, Bool.false_eq_true, ite_false,
            Nat.zero_add]
          rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h136, List.getElem?_drop,
            ← List.getD_eq_getElem?_getD, hpad (136 * k + i) (by omega),
            show (136 * k + i) / 8 = 17 * k + i / 8 by omega,
            show (136 * k + i) % 8 = i % 8 by omega]
        · have hj17 : ¬ (i / 8 < 17) := by omega
          simp only [h136, ite_false, hj17, decide_false, Bool.and_false, Bool.false_eq_true,
            wordByte_zero]
      rw [hxor, stateWords_keccakF]
      exact stateWords_congr hstep
  have habs : stateWords (s n) = absorbWith dom 136 msg := by
    have h := hinv n (Nat.le_refl n)
    rw [List.take_of_length_le (by rw [chunks_length]; omega)] at h
    exact h
  intro outLen hout
  have hlenH := hashWith_length dom msg outLen hout
  apply List.ext_getElem (by rw [hlenH, arrBytes_length])
  intro i hi1 hi2
  rw [arrBytes_length] at hi2
  have hgetL : (hashWith dom 136 msg outLen)[i]'hi1 = (hashWith dom 136 msg outLen).getD i 0 := by
    simp [List.getD_eq_getElem?_getD, hi1]
  have hgetR : (arrBytes mem (o + w64 (11 * (n - 1))) outLen)[i]'(by rw [arrBytes_length]; exact hi2) =
      (arrBytes mem (o + w64 (11 * (n - 1))) outLen).getD i 0 := by
    simp [List.getD_eq_getElem?_getD, arrBytes_length, hi2]
  rw [hgetL, hgetR, arrBytes_getD _ _ _ _ hi2]
  unfold hashWith
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi2, ← List.getD_eq_getElem?_getD]
  have hblksOut : 0 < (outLen + 136 - 1) / 136 := by omega
  have hsq := shakeSqueeze_getD 136 ((outLen + 136 - 1) / 136) (absorbWith dom 136 msg) 0 i (by omega) (by omega)
  simp only [Nat.mul_zero, Nat.zero_add, iterK] at hsq
  rw [hsq, ← habs, stateByte_stateWords (s n) i (by omega)]
  obtain ⟨_, houtK⟩ := hsk (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at houtK
  rw [houtK (i / 8) (by omega)]

/-! ## Seat walk, pin commitment and statement digest -/

private theorem bwp_different {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {gVal : Bool} {x y : DW} {n : Nat} {es : ESt}
    (hx : x.Lt n) (hy : y.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (Quorum.different x y) (fun _ n' _ =>
      n ≤ n' ∧ (gVal = true →
        (⟨V x.a.id, V x.b.id, V x.c.id, V x.d.id⟩ : Dg) ≠ ⟨V y.a.id, V y.b.id, V y.c.id, V y.d.id⟩)) := by
  obtain ⟨hxa, hxb, hxc, hxd⟩ := hx
  obtain ⟨hya, hyb, hyc, hyd⟩ := hy
  unfold Quorum.different
  mstep a ha
  mstep b hb
  mstep c hc
  mstep d hd
  mstep e he
  mstep f hf
  mstep g_ hg_
  mstep nz hnz
  refine (SemBWP.of_semWP (wp_requireW (by widx))).weaken ?_
  intro _ n' _ _ ⟨_, _, hreq⟩
  refine ⟨by omega, fun hgt heq => ?_⟩
  have hr := hreq hgt
  rw [hnz, maskOf_getLsbD_zero, decide_eq_true_eq] at hr
  have ⟨h1, h2, h3, h4⟩ := Dg.mk.inj heq
  apply hr
  rw [hg_, he, hf, ha, hb, hc, hd, h1, h2, h3, h4]
  simp

private theorem bwp_forM_different {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {gVal : Bool} (key : DW) :
    ∀ (seen : List DW) {n : Nat} {es : ESt},
      key.Lt n → (∀ d ∈ seen, d.Lt n) →
      SemBWP mem sponge CallOk V g gVal n es (seen.forM (Quorum.different key)) (fun _ n' _ =>
        n ≤ n' ∧ (gVal = true → ∀ d ∈ seen,
          (⟨V key.a.id, V key.b.id, V key.c.id, V key.d.id⟩ : Dg) ≠ ⟨V d.a.id, V d.b.id, V d.c.id, V d.d.id⟩))
  | [], _, _, _, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ _ h => nomatch h⟩
  | d :: ds, _, _, hk, hseen => by
    change SemBWP mem sponge CallOk V g gVal _ _ (do Quorum.different key d; ds.forM (Quorum.different key)) _
    refine (bwp_different hk (hseen d List.mem_cons_self)).step ?_
    intro _ n₁ _ _ ⟨hle1, hne⟩
    refine (bwp_forM_different key ds (dw_lt_mono hk hle1) (fun x hx => dw_lt_mono (hseen x (List.mem_cons_of_mem _ hx)) hle1)).weaken ?_
    intro _ n₂ _ _ ⟨hle2, hrest⟩
    refine ⟨by omega, fun hgt x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact hne hgt
    · exact hrest hgt x hx'

theorem word_eq_bytes_head (w₀ w₁ w₂ w₃ w₄ : Word)
    (h0 : w₀ = 0x6e736c7471701300#64) (h1 : w₁ = 0x656d65746174732f#64)
    (h2 : w₂ = 0x74717032762f746e#64) (h3 : w₃ = 0x746174732f6e736c#64)
    (h4 : w₄ % (BitVec.ofNat 64 (2 ^ 56)) = 0x0102746e656d65#64) :
    ((List.range 39).map fun i => wordByte ([w₀, w₁, w₂, w₃, w₄].getD (i / 8) 0#64) (i % 8)) =
      [0, 19] ++ asciiBytes "pqtlsn/statement/v2" ++ asciiBytes "pqtlsn/statement" ++ [2, 1] := by
  have h4low : ∀ k, k < 7 → wordByte w₄ k = wordByte 0x0102746e656d65#64 k := fun k hk => by
    apply uint8_eq_of_testBit; intro b hb
    rw [wordByte_testBit, wordByte_testBit, decide_eq_true hb, Bool.true_and, Bool.true_and]
    have hmod : w₄.toNat % 2 ^ 56 = (0x0102746e656d65#64 : Word).toNat := by
      have := congrArg BitVec.toNat h4
      simpa [BitVec.toNat_umod] using this
    simp only [BitVec.getLsbD]
    have hlt56 : 8 * k + b < 56 := by omega
    have htb : (w₄.toNat % 2 ^ 56).testBit (8 * k + b) = w₄.toNat.testBit (8 * k + b) := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hlt56, Bool.true_and]
    rw [← htb, hmod]
  subst h0 h1 h2 h3
  have hhead39 :
      ((List.range 39).map fun i =>
        wordByte ([0x6e736c7471701300#64, 0x656d65746174732f#64, 0x74717032762f746e#64,
          0x746174732f6e736c#64, 0x0102746e656d65#64].getD (i / 8) 0#64) (i % 8)) =
        [0, 19] ++ asciiBytes "pqtlsn/statement/v2" ++ asciiBytes "pqtlsn/statement" ++ [2, 1] := by
    decide
  rw [← hhead39]
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  have hi39 : i < 39 := by simpa using hi1
  simp only [List.getElem_map, List.getElem_range]
  by_cases h32 : i < 32
  · have : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
    rcases this with h | h | h | h <;> simp [h]
  · have hq : i / 8 = 4 := by omega
    rw [hq]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    exact h4low (i % 8) (by omega)

private theorem shiftL24_wordByte (w : List Word) (j : Nat) (_hj : j < 4) (k : Nat) (hk : k < 8) :
    wordByte (((w.getD j 0#64) >>> 24) ^^^ ((w.getD (j + 1) 0#64) <<< 40)) k =
      wordByte (w.getD (if k < 5 then j else j + 1) 0#64) (if k < 5 then k + 3 else k - 5) := by
  apply uint8_eq_of_testBit; intro b hb
  rw [wordByte_testBit, decide_eq_true hb, Bool.true_and, BitVec.getLsbD_xor,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  have hlt64 : 8 * k + b < 64 := by omega
  by_cases h5 : k < 5
  · simp only [h5, ite_true, wordByte_testBit, decide_eq_true hb, Bool.true_and,
      show 8 * k + b < 40 by omega, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.xor_false]
    congr 1; omega
  · simp only [h5, ite_false, wordByte_testBit, decide_eq_true hb, Bool.true_and,
      show ¬ (8 * k + b < 40) by omega, decide_false, Bool.not_false, hlt64, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_of_ge _ _ (by omega), Bool.false_xor]
    congr 1; omega

private theorem seatKeysDomain_bytes :
    ((List.range 16).map fun i =>
      wordByte ([0x732f6e736c747170#64, 0x7379656b2d746165#64].getD (i / 8) 0#64) (i % 8)) =
      asciiBytes "pqtlsn/seat-keys" := by decide

scoped instance : Inhabited DW := ⟨⟨⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩⟩⟩

private theorem next_cell (k : Nat) (h : k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 6) :
    (154#64 + w64 k) ^^^ 1#64 = 154#64 + w64 k + 1#64 := by
  rcases h with rfl | rfl | rfl | rfl <;> rfl

private theorem next_msg (i : Nat) :
    (128#64 + w64 (2*i)) ^^^ 1#64 = 128#64 + w64 (2*i) + 1#64 := by
  have h : w64 (2*i) = w64 i + w64 i := by rw [Nat.two_mul, w64_add]
  rw [h]
  generalize w64 i = x
  apply xor_disjoint
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_add]
  change ((128 + ((x.toNat + x.toNat) % 2 ^ 64)) % 2^64) &&& (2^1-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem bwp_seats_step {sig87C : RegionContract} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {m0 : Nat}
    {roots n zero one : W .u64} (hroots : roots.id < m0) (hn : n.id < m0) (h0 : zero.id < m0) (h1 : one.id < m0)
    (eroots : V roots.id = 0#64) (e0 : V zero.id = 0#64) (e1 : V one.id = 1#64)
    (hK : ∀ r : SRec, CallOk r → r.status = 0#64 → r.region = cSig → sig87C mem r.arg0 r.arg1 r.carry 0#64) :
    ∀ (k : Nat) (hk : k ≤ 4) (seen : List DW) (count : W .u64) {m : Nat} {es : ESt},
      m0 ≤ m → seen.length = 4 - k → count.id < m → (∀ d ∈ seen, d.Lt m) →
      (∀ idx, idx < seen.length →
        (⟨V (seen[idx]!).a.id, V (seen[idx]!).b.id, V (seen[idx]!).c.id, V (seen[idx]!).d.id⟩ : Dg) =
          ⟨wd mem (154#64 + w64 (2 * idx)) 0, wd mem (154#64 + w64 (2 * idx)) 1,
           wd mem (154#64 + w64 (2 * idx)) 2, wd mem (154#64 + w64 (2 * idx)) 3⟩) →
      SemBWP mem sponge CallOk V ⟨2⟩ true m es (Quorum.seats roots n zero one k seen count)
        (fun res m' _ =>
          m ≤ m' ∧ res.1.length = 4 ∧ res.2.id < m' ∧ (∀ d ∈ res.1, d.Lt m') ∧
          (∀ idx, idx < 4 →
            (⟨V (res.1[idx]!).a.id, V (res.1[idx]!).b.id, V (res.1[idx]!).c.id, V (res.1[idx]!).d.id⟩ : Dg) =
              ⟨wd mem (154#64 + w64 (2 * idx)) 0, wd mem (154#64 + w64 (2 * idx)) 1,
               wd mem (154#64 + w64 (2 * idx)) 2, wd mem (154#64 + w64 (2 * idx)) 3⟩) ∧
          (∀ i, 4 - k ≤ i → i < 4 → i < (V n.id).toNat → ∀ j, j < i →
            (⟨wd mem (154#64 + w64 (2 * i)) 0, wd mem (154#64 + w64 (2 * i)) 1,
              wd mem (154#64 + w64 (2 * i)) 2, wd mem (154#64 + w64 (2 * i)) 3⟩ : Dg) ≠
            ⟨wd mem (154#64 + w64 (2 * j)) 0, wd mem (154#64 + w64 (2 * j)) 1,
              wd mem (154#64 + w64 (2 * j)) 2, wd mem (154#64 + w64 (2 * j)) 3⟩) ∧
          ∃ extra : List Nat, extra.Nodup ∧
            (∀ i ∈ extra, 4 - k ≤ i ∧ i < 4 ∧ i < (V n.id).toNat ∧
              sig87C mem (mem (162#64 + w64 i)).2 0#64
                [wd mem (154#64 + w64 (2 * i)) 0, wd mem (154#64 + w64 (2 * i)) 1,
                 wd mem (154#64 + w64 (2 * i)) 2, wd mem (154#64 + w64 (2 * i)) 3] 0#64) ∧
            V res.2.id = V count.id + w64 extra.length)
  | 0, _, seen, count, m, _, _, hlen, hcnt, hseenLt, hseenEq =>
    .pure fun _ _ _ => ⟨Nat.le_refl _, hlen, hcnt, hseenLt,
      fun idx hidx => hseenEq idx (by omega),
      fun i hi1 hi2 => by omega,
      ⟨[], List.nodup_nil, (fun _ h => nomatch h), (BitVec.add_zero _).symm⟩⟩
  | k + 1, hk, seen, count, m, _, hm0, hlen, hcnt, hseenLt, hseenEq => by
    unfold Quorum.seats
    dsimp only
    let i := 3 - k
    mstep j hj
    mstep used hused
    mstep a ha
    refine (readD_bwp (by widx)).step ?_
    intro key _ _ _ ⟨_, bkey, hkey⟩
    mstep f hf
    mstep slot hslot
    mstep signed hsigned
    mstep on hon
    mstep sig hsig
    refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
    refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
      simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact Nat.lt_of_lt_of_le bkey.a (by omega)
      · exact Nat.lt_of_lt_of_le bkey.b (by omega)
      · exact Nat.lt_of_lt_of_le bkey.c (by omega)
      · exact Nat.lt_of_lt_of_le bkey.d (by omega))).weaken ?_
    intro _ _ _ _ ⟨_, _, hcallSig, _⟩
    refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
    refine (bwp_forM_different key seen (dw_lt_mono bkey (by omega))
      (fun d hd => dw_lt_mono (hseenLt d hd) (by omega))).weaken ?_
    intro _ _ _ _ ⟨_, hdiff⟩
    mstep inc hinc
    mstep next hnext
    have hkeyEq : (⟨V key.a.id, V key.b.id, V key.c.id, V key.d.id⟩ : Dg) =
        ⟨wd mem (154#64 + w64 (2 * i)) 0, wd mem (154#64 + w64 (2 * i)) 1,
         wd mem (154#64 + w64 (2 * i)) 2, wd mem (154#64 + w64 (2 * i)) 3⟩ := by
      have haVal : V a.id = 154#64 + w64 (2 * i) := by
        rw [ha, eroots, BitVec.zero_add, show (154#64 : Word) = w64 154 from rfl, ← w64_add]; rfl
      change DW.v V key = _
      rw [hkey rfl, haVal]
      unfold recAt
      rw [next_cell (2 * i) (by omega)]
      simp [wd, w64]

    refine (bwp_seats_step hroots hn h0 h1 eroots e0 e1 hK k (by omega) (seen ++ [key]) next
      (by omega) (by simp [hlen]; omega) (by widx)
      (fun d hd => by
        rcases List.mem_append.1 hd with hd' | hd'
        · exact dw_lt_mono (hseenLt d hd') (by omega)
        · rw [List.mem_singleton.1 hd']; exact dw_lt_mono bkey (by omega))
      (fun idx hidx => by
        by_cases hlt : idx < seen.length
        · have hget : (seen ++ [key])[idx]! = seen[idx]! := by
            simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hlt]
          rw [hget]; exact hseenEq idx hlt
        · have heq : idx = seen.length := by simp at hidx; omega
          have hiEq : i = seen.length := by omega
          have hget : (seen ++ [key])[idx]! = key := by
            simp [heq]
          rw [hget, heq, ← hiEq]; exact hkeyEq)).weaken ?_
    intro res m' _ _ ⟨hleR, hlenR, hcntR, hresLt, hresEq, hdiffR, extraR, hnodupR, hextraR, hsumR⟩
    have husedB : (V used.id).getLsbD 0 = decide (i < (V n.id).toNat) := by
      rw [hused, hj, maskOf_getLsbD_zero]
      have : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [this]
    have hfVal : V f.id = 162#64 + w64 i := by
      rw [hf, eroots, BitVec.zero_add, show (162#64 : Word) = w64 162 from rfl, ← w64_add]; rfl
    have honB : (V on.id).getLsbD 0 = (decide (i < (V n.id).toNat) && decide ((mem (162#64 + w64 i)).1 ≠ 0#64)) := by
      dsimp only [W.toConsPtr] at hslot
      rw [hon, BitVec.getLsbD_and, husedB, hsigned, hslot.1, hfVal, maskOf_getLsbD_zero]
    refine ⟨by omega, hlenR, hcntR, hresLt, hresEq, fun idx hlo h4 hltN j0 hj0 => ?_, ?_⟩
    · by_cases hiEq : idx = i
      · subst hiEq
        have huT : (V used.id).getLsbD 0 = true := by rw [husedB, decide_eq_true hltN]
        have hdMem : seen[j0]! ∈ seen := by
          have hjlt : j0 < seen.length := by omega
          simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hjlt]
        have hne := hdiff (by simp [huT]) (seen[j0]!) hdMem
        rw [hkeyEq, hseenEq j0 (by omega)] at hne
        exact hne
      · exact hdiffR idx (by omega) h4 hltN j0 hj0
    · by_cases honT : (V on.id).getLsbD 0 = true
      · refine ⟨i :: extraR, List.nodup_cons.2 ⟨fun hmem => by have := (hextraR i hmem).1; omega, hnodupR⟩, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx'
          · rw [honB, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at honT
            refine ⟨by omega, by omega, honT.1, ?_⟩
            have hcs := hcallSig (by simp [honB, honT.1, honT.2])
            dsimp only [W.toConsPtr] at hslot
            have hsigCall := hK _ hcs rfl hsig
            dsimp only at hsigCall
            rw [hslot.2, hfVal, eroots] at hsigCall
            have hkw : vs V key.wires =
                [wd mem (154#64 + w64 (2 * i)) 0, wd mem (154#64 + w64 (2 * i)) 1,
                 wd mem (154#64 + w64 (2 * i)) 2, wd mem (154#64 + w64 (2 * i)) 3] := by
              have ⟨ha', hb', hc', hd'⟩ := Dg.mk.inj hkeyEq
              simp [vs, DW.wires, ha', hb', hc', hd']
            unfold vs at hkw
            rw [hkw] at hsigCall
            exact hsigCall
          · have h := hextraR x hx'
            exact ⟨by omega, h.2.1, h.2.2.1, h.2.2.2⟩
        · rw [hsumR, hnext, hinc, honT, ite_eq_left rfl, e1]
          simp only [List.length_cons, show (1#64 : Word) = w64 1 from rfl, BitVec.add_assoc, ← w64_add, Nat.add_comm 1]
      · have honF : (V on.id).getLsbD 0 = false := Bool.eq_false_iff.2 honT
        refine ⟨extraR, hnodupR, fun x hx => ?_, ?_⟩
        · have h := hextraR x hx; exact ⟨by omega, h.2.1, h.2.2.1, h.2.2.2⟩
        · rw [hsumR, hnext, hinc, honF, ite_eq_right (by decide), e0, BitVec.add_zero]

private theorem bwp_mapM_loop_constW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} :
    ∀ (xs : List Word) (acc : List (W .u64)) {m : Nat} {es : ESt},
      Below acc m →
      SemBWP mem sponge CallOk V ⟨2⟩ true m es (List.mapM.loop constW xs acc) (fun out m' _ =>
        m ≤ m' ∧ Below out m' ∧ out.length = acc.length + xs.length ∧
        vs V out = vs V acc.reverse ++ xs)
  | [], acc, _, _, bacc =>
    .pure fun _ _ _ => ⟨Nat.le_refl _, fun w hw => bacc w (List.mem_reverse.1 hw), by simp, by simp [vs]⟩
  | x :: xs, acc, m, _, bacc => by
    simp only [List.mapM.loop]
    mstep w hw
    refine (bwp_mapM_loop_constW xs (w :: acc) (fun u hu => by
      rcases List.mem_cons.1 hu with rfl | hu'
      · widx
      · exact Nat.lt_of_lt_of_le (bacc u hu') (by omega))).weaken ?_
    intro out m' _ _ ⟨hle, bout, hlen, hvs⟩
    refine ⟨by omega, bout, by simp [hlen]; omega, ?_⟩
    rw [hvs, List.reverse_cons, vs_append, List.append_assoc]
    simp [vs, hw]

theorem bwp_mapM_constW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word}
    (xs : List Word) {m : Nat} {es : ESt} :
    SemBWP mem sponge CallOk V ⟨2⟩ true m es (xs.mapM constW) (fun out m' _ =>
      m ≤ m' ∧ Below out m' ∧ out.length = xs.length ∧ vs V out = xs) := by
  refine (bwp_mapM_loop_constW xs [] (fun _ h => nomatch h)).weaken ?_
  intro out m' _ _ ⟨hle, bout, hlen, hvs⟩
  exact ⟨hle, bout, by simpa using hlen, by simpa [vs] using hvs⟩

private theorem bwp_hashOneStep {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word}
    {H : Comp} {Q : Asked} (hs : IsComp H Q sponge) {roots : W .u64} (eroots : V roots.id = 0#64)
    (i : Nat) (acc : DW) {m : Nat} {es : ESt} (hr : roots.id < m) (hacc : acc.Lt m) :
    SemBWP mem sponge CallOk V ⟨2⟩ true m es
      (do
        let p ← addKW roots (BitVec.ofNat 64 (128 + 2 * i))
        let x ← readD p
        let acc ← hashD acc x
        pure (ForInStep.yield acc))
      (fun res m' _ =>
        ∃ out : DW, res = ForInStep.yield out ∧ m ≤ m' ∧ out.Lt m' ∧
          DW.v V out =
            H (DW.v V acc)
              ⟨wd mem 128#64 (4 * i), wd mem 128#64 (4 * i + 1),
               wd mem 128#64 (4 * i + 2), wd mem 128#64 (4 * i + 3)⟩) := by
  mstep p hp
  refine (readD_bwp (by widx)).step ?_
  intro x _ _ _ ⟨_, bx, hx⟩
  refine (hashD_bwp hs (dw_lt_mono hacc (by omega)) bx).step ?_
  intro out m₂ _ _ ⟨hle2, bout, hq⟩
  obtain ⟨hout, _⟩ := hq rfl
  refine .pure fun _ _ _ => ⟨out, rfl, by omega, bout, ?_⟩
  rw [hout]
  congr 1
  have hpVal : V p.id = 128#64 + w64 (2 * i) := by
    rw [hp, eroots, BitVec.zero_add, show (128#64 : Word) = w64 128 from rfl, ← w64_add]; rfl
  rw [hx rfl, hpVal]
  unfold recAt
  rw [next_msg i]
  apply Dg.ext <;> simp [wd, show 4*i % 2 = 0 by omega, show (4*i+1) % 2 = 1 by omega,
    show (4*i+2) % 2 = 0 by omega, show (4*i+3) % 2 = 1 by omega,
    show 4*i / 2 = 2*i by omega, show (4*i+1)/2 = 2*i by omega,
    show (4*i+2)/2 = 2*i+1 by omega, show (4*i+3)/2 = 2*i+1 by omega, BitVec.add_assoc, BitVec.ofNat_add, w64]

private theorem bwp_hashList {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word}
    {H : Comp} {Q : Asked} (hs : IsComp H Q sponge) {roots : W .u64} (eroots : V roots.id = 0#64) :
    ∀ (xs : List Nat) (acc : DW) {m : Nat} {es : ESt},
      roots.id < m → acc.Lt m →
      SemBWP mem sponge CallOk V ⟨2⟩ true m es
        (forIn xs acc fun i acc => do
          let p ← addKW roots (BitVec.ofNat 64 (128 + 2 * i))
          let x ← readD p
          let acc ← hashD acc x
          pure (ForInStep.yield acc))
        (fun out m' _ =>
          m ≤ m' ∧ out.Lt m' ∧
          DW.v V out =
            xs.foldl
              (fun a i => H a ⟨wd mem 128#64 (4 * i), wd mem 128#64 (4 * i + 1),
                wd mem 128#64 (4 * i + 2), wd mem 128#64 (4 * i + 3)⟩)
              (DW.v V acc))
  | [], acc, _, _, _, hacc => .pure fun _ _ _ => ⟨Nat.le_refl _, hacc, rfl⟩
  | i :: xs, acc, _, _, hr, hacc => by
    rw [List.forIn_cons]

    refine (bwp_hashOneStep hs eroots i acc hr hacc).step ?_
    intro res m₁ _ _ ⟨out, hres, hle1, bout, hout⟩
    subst hres
    dsimp only
    refine (bwp_hashList hs eroots xs out (by omega) bout).weaken ?_
    intro final m₂ _ _ ⟨hle2, bfin, hfin⟩
    exact ⟨by omega, bfin, by rw [hfin, hout]; rfl⟩

theorem bwp_hashLoop13 {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word}
    {H : Comp} {Q : Asked} (hs : IsComp H Q sponge) {roots : W .u64} (eroots : V roots.id = 0#64)
    (acc : DW) {m : Nat} {es : ESt} (hr : roots.id < m) (hacc : acc.Lt m) :
    SemBWP mem sponge CallOk V ⟨2⟩ true m es
      (forIn ([0:13] : Std.Legacy.Range) acc fun i acc => do
        let p ← addKW roots (BitVec.ofNat 64 (128 + 2 * i))
        let x ← readD p
        let acc ← hashD acc x
        pure (ForInStep.yield acc))
      (fun out m' _ =>
        m ≤ m' ∧ out.Lt m' ∧
        DW.v V out =
          (List.range 13).foldl
            (fun a i => H a ⟨wd mem 128#64 (4 * i), wd mem 128#64 (4 * i + 1),
              wd mem 128#64 (4 * i + 2), wd mem 128#64 (4 * i + 3)⟩)
            (DW.v V acc)) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hr13 : List.range' ([0:13] : Std.Legacy.Range).start ([0:13] : Std.Legacy.Range).size ([0:13] : Std.Legacy.Range).step = List.range 13 := by decide
  rw [hr13]
  exact bwp_hashList hs eroots (List.range 13) acc hr hacc

private theorem rep_sum (n x : Nat) : (List.replicate n x).sum = x * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.mul_succ, Nat.add_comm]

private theorem same_guarded {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {gVal : Bool} :
    ∀ (xs ys : List (W .u64)) {n : Nat} {es : ESt}, Below xs n → Below ys n →
    SemBWP mem sponge CallOk V g gVal n es (sameL xs ys)
      (fun _ n' _ => n ≤ n' ∧ (gVal = true → ∀ i, i < (vs V xs).length → i < (vs V ys).length →
        (vs V xs).getD i 0#64 = (vs V ys).getD i 0#64))
  | [], _, _, _, _, _ => by unfold sameL; exact .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ i h => absurd h (by simp [vs])⟩
  | _ :: _, [], _, _, _, _ => by unfold sameL; exact .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ i _ h => absurd h (by simp [vs])⟩
  | x :: xs, y :: ys, n, es, hx, hy => by
    unfold sameL
    refine (SemBWP.of_semWP (wp_requireEqW (hx x List.mem_cons_self) (hy y List.mem_cons_self))).step ?_
    intro _ n₁ _ _ ⟨l₁, _, h⟩
    refine (same_guarded xs ys (fun w m => Nat.lt_of_lt_of_le (hx w (List.mem_cons_of_mem _ m)) (by omega)) (fun w m => Nat.lt_of_lt_of_le (hy w (List.mem_cons_of_mem _ m)) (by omega))).weaken ?_
    intro _ n₂ _ _ ⟨l₂, hr⟩
    refine ⟨by omega, fun gt i hi hj => ?_⟩
    cases i with
    | zero => exact h gt
    | succ i => exact hr gt i (by simpa [vs] using hi) (by simpa [vs] using hj)

private theorem shift24 {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {gVal : Bool} :
    ∀ (l : List (W .u64)) {n : Nat} {es : ESt}, Below l n →
    SemBWP mem sponge CallOk V g gVal n es (shiftL 24 l) (fun o n' _ =>
      n ≤ n' ∧ Below o n' ∧ o.length = l.length ∧
      ∀ i, i+1 < l.length → (vs V o).getD i 0#64 =
        (((vs V l).getD i 0#64) >>> 24) ^^^ (((vs V l).getD (i+1) 0#64) <<< 40))
  | [], _, _, _ => by unfold shiftL; exact .pure fun _ _ _ => ⟨Nat.le_refl _, below_nil, rfl, by simp⟩
  | [x], n, es, hl => by
    refine (bwp_shiftL (k := 24) (by decide) [x] hl).weaken ?_
    exact fun _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, by simp⟩
  | x :: y :: l, n, es, hl => by
    unfold shiftL
    have hx := hl x (by simp)
    have hy := hl y (by simp)
    mstep a ha
    mstep b hb
    mstep w hw
    refine (shift24 (y :: l) (fun w m => Nat.lt_of_lt_of_le (hl w (List.mem_cons_of_mem _ m)) (by omega))).step ?_
    intro r _ _ _ ⟨_, br, lr, hr⟩
    refine .pure fun _ _ _ => ⟨by omega, ?_, by simp [lr], ?_⟩
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · omega
      · exact br z hz
    · intro i hi
      cases i with
      | zero => rw [show (vs V (w :: r)).getD 0 0#64 = V w.id from rfl, hw, ha, hb]; rfl
      | succ i => exact hr i (by simpa using hi)

set_option maxHeartbeats 2000000 in
theorem bwp_checkPins {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word}
    {roots n zero one : W .u64} {pins : List DW} {mW : List (W .u64)} {m0 : Nat} {es : ESt}
    (hroots : roots.id < m0) (hn : n.id < m0) (h0 : zero.id < m0) (h1 : one.id < m0)
    (eroots : V roots.id = 0#64) (e0 : V zero.id = 0#64) (e1 : V one.id = 1#64)
    (hn1 : 1 ≤ (V n.id).toNat) (hn4 : (V n.id).toNat ≤ 4)
    (hpinsLen : pins.length = 4) (hpinsLt : ∀ d ∈ pins, d.Lt m0)
    (hpinsEq : ∀ idx, idx < 4 →
      (⟨V (pins[idx]!).a.id, V (pins[idx]!).b.id, V (pins[idx]!).c.id, V (pins[idx]!).d.id⟩ : Dg) =
        ⟨wd mem (154#64 + w64 (2 * idx)) 0, wd mem (154#64 + w64 (2 * idx)) 1,
         wd mem (154#64 + w64 (2 * idx)) 2, wd mem (154#64 + w64 (2 * idx)) 3⟩)
    (bmW : Below mW m0) (lmW : mW.length = 52)
    (hmW : ∀ i, i < 52 → (vs V mW).getD i 0#64 = wd mem (0#64 + w64 128) i)
    (hK : ∀ r : SRec, CallOk r → r.status = 0#64 → r.region = cSponge → spongeC mem r.arg0 r.arg1 r.carry r.ret) :
    SemBWP mem sponge CallOk V ⟨2⟩ true m0 es (Quorum.checkPins roots n zero one pins mW) (fun _ m' _ =>
      m0 ≤ m' ∧
      keccak256 (asciiBytes "pqtlsn/seat-keys" ++
        ((List.range (V n.id).toNat).map fun i => arrBytes mem (154#64 + w64 (2 * i)) 32).flatten) =
        ((arrBytes mem 128#64 408).drop 275).take 32) := by
  unfold Quorum.checkPins
  mstep dom0 hdom0
  mstep dom1 hdom1
  mstep stop hstop
  mstep buf hbuf
  refine (bwp_cellsW (by widx) 17 0 (Nat.le_refl _)).step ?_
  intro blocksW mBlk _ _ ⟨hmBlk, bblocksW, lblocksW, hblocksW⟩
  -- Step the 4 iterations of `for i in [1:5]` one by one without `bind_assoc` over the whole loop!
  have hflatLen : ∀ (k : Nat), k ≤ 4 → ((pins.take k).flatMap DW.wires).length = 4 * k := by
    intro k hk
    rw [List.length_flatMap]
    have hconst : (pins.take k).map (fun d => d.wires.length) = List.replicate k 4 := by
      apply List.ext_getElem (by simp [hpinsLen, Nat.min_eq_left hk])
      intro idx _ _
      simp [DW.wires]
    rw [hconst, rep_sum]
  have hpinList : ∀ (k : Nat), Below ((pins.take k).flatMap DW.wires) m0 := fun k w hw => by
    simp only [List.mem_flatMap] at hw
    obtain ⟨d, hd, hdw⟩ := hw
    have hdL := hpinsLt d (List.mem_of_mem_take hd)
    simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hdw
    rcases hdw with rfl | rfl | rfl | rfl
    · exact hdL.a
    · exact hdL.b
    · exact hdL.c
    · exact hdL.d
  let pinStep (i sz zeros : Nat) (hsz : sz = if i == 4 then 34 else 17)
      (hzeros : sz - ([dom0, dom1] ++ (pins.take i).flatMap DW.wires).length - 2 = zeros)
      (hi : i ≤ 4) (cur : W .u64) {mc : Nat} {esc : ESt}
      (hmc : mBlk ≤ mc) (hcur : cur.id < mc) :
      SemBWP mem sponge CallOk V ⟨2⟩ true mc esc
        (do
          let j ← constW (BitVec.ofNat 64 i)
          let atN ← j === n
          let size := if i == 4 then 34 else 17
          let head := [dom0, dom1] ++ (pins.take i).flatMap DW.wires
          withGuard atN (sameL (blocksW.take size) (head ++ [one] ++ List.replicate (size - head.length - 2) zero ++ [stop]))
          let r ← if i == 4 then (do let two ← constW 2#64; muxW atN two one) else pure cur
          pure (ForInStep.yield r))
        (fun res m' _ =>
          ∃ r' : W .u64, res = ForInStep.yield r' ∧ mc ≤ m' ∧ r'.id < m' ∧
            (i < 4 → r' = cur) ∧
            (i = 4 → V r'.id = if (V n.id).toNat = 4 then 2#64 else 1#64) ∧
            ((V n.id).toNat = i →
              ∀ idx, idx < (vs V (blocksW.take sz)).length →
                idx < (vs V (([dom0, dom1] ++ (pins.take i).flatMap DW.wires) ++ [one] ++ List.replicate zeros zero ++ [stop])).length →
                (vs V (blocksW.take sz)).getD idx 0#64 =
                  (vs V (([dom0, dom1] ++ (pins.take i).flatMap DW.wires) ++ [one] ++ List.replicate zeros zero ++ [stop])).getD idx 0#64)) := by
    mstep j hj
    mstep atN hatN

    rw [← hsz, hzeros]
    refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
    refine (same_guarded (blocksW.take sz)
      (([dom0, dom1] ++ (pins.take i).flatMap DW.wires) ++ [one] ++ List.replicate zeros zero ++ [stop])
      (fun w hw => Below.mono' bblocksW (by omega) w (List.mem_of_mem_take hw))
      (fun w hw => by
        simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hw
        rcases hw with ((((rfl | rfl) | hw) | rfl) | ⟨_, rfl⟩) | rfl
        · widx
        · widx
        · exact Nat.lt_of_lt_of_le (hpinList i w hw) (by omega)
        all_goals widx)).weaken ?_
    intro _ _ _ _ ⟨_, hsameP⟩
    have hguardOf : (V n.id).toNat = i → (V atN.id).getLsbD 0 = true := fun hni => by
      rw [hatN, hj, maskOf_getLsbD_zero, decide_eq_true_eq]
      exact BitVec.eq_of_toNat_eq (by rw [hni, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    by_cases h4 : i = 4
    · subst h4
      simp only [beq_self_eq_true, ↓reduceIte, bind_assoc]
      mstep twoC htwoC
      mstep countW hcountW
      refine .pure fun _ _ _ => ⟨countW, rfl, by omega, by widx, fun hlt => by omega, fun _ => ?_, fun hni => hsameP (by simp [hguardOf hni])⟩
      have hat4 : (V atN.id).getLsbD 0 = decide ((V n.id).toNat = 4) := by
        rw [hatN, hj, maskOf_getLsbD_zero]
        by_cases h4' : (V n.id).toNat = 4
        · simp only [h4', decide_true, decide_eq_true_eq]
          exact BitVec.eq_of_toNat_eq (by rw [h4']; rfl)
        · simp only [h4', decide_false, decide_eq_false_iff_not]
          intro heq; exact h4' (by rw [← heq]; rfl)
      rw [hcountW, hat4, htwoC, e1]
      by_cases h4' : (V n.id).toNat = 4 <;> simp [h4']
    · have hne4 : (i == 4) = false := beq_false_of_ne h4
      simp only [hne4, ↓reduceIte, pure_bind, Bool.false_eq_true]
      refine .pure fun _ _ _ => ⟨cur, rfl, by omega, by omega, fun _ => rfl, fun h4' => absurd h4' h4, fun hni => hsameP (by simp [hguardOf hni])⟩
  refine (?_ : SemBWP mem sponge CallOk V ⟨2⟩ true _ _ _
      (fun countW m1 _ =>
        m0 ≤ m1 ∧ countW.id < m1 ∧
        V countW.id = (if (V n.id).toNat = 4 then 2#64 else 1#64) ∧
        ∀ w, w < 17 * (V countW.id).toNat →
          wd mem 166#64 w =
            if w = 0 then 0x732f6e736c747170#64
            else if w = 1 then 0x7379656b2d746165#64
            else if w < 2 + 4 * (V n.id).toNat then wd mem (154#64 + w64 (2 * ((w - 2) / 4))) ((w - 2) % 4)
            else if w = 2 + 4 * (V n.id).toNat then 1#64
            else if w = 17 * (V countW.id).toNat - 1 then 0x8000000000000000#64
            else 0#64)).step ?_
  · rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hr15 : List.range' ([1:5] : Std.Legacy.Range).start ([1:5] : Std.Legacy.Range).size ([1:5] : Std.Legacy.Range).step = [1, 2, 3, 4] := by decide
    rw [hr15]
    -- i = 1
    rw [List.forIn_cons]
    refine (pinStep 1 17 9 rfl (by simp [hflatLen 1 (by decide)]) (by decide) one (Nat.le_refl _) (by widx)).step ?_
    intro res1 _ _ _ ⟨r1, hres1, hle1, _, hr1eq, _, hsameP1⟩
    subst hres1; rw [hr1eq (by decide)]; dsimp only
    -- i = 2
    rw [List.forIn_cons]
    refine (pinStep 2 17 5 rfl (by simp [hflatLen 2 (by decide)]) (by decide) one (by omega) (by widx)).step ?_
    intro res2 _ _ _ ⟨r2, hres2, hle2, _, hr2eq, _, hsameP2⟩
    subst hres2; rw [hr2eq (by decide)]; dsimp only
    -- i = 3
    rw [List.forIn_cons]
    refine (pinStep 3 17 1 rfl (by simp [hflatLen 3 (by decide)]) (by decide) one (by omega) (by widx)).step ?_
    intro res3 _ _ _ ⟨r3, hres3, hle3, _, hr3eq, _, hsameP3⟩
    subst hres3; rw [hr3eq (by decide)]; dsimp only
    -- i = 4
    rw [List.forIn_cons]
    refine (pinStep 4 34 14 rfl (by simp [hflatLen 4 (by decide)]) (by decide) one (by omega) (by widx)).step ?_
    intro res4 _ _ _ ⟨countW, hres4, hle4, hcntLt4, _, hcntEq4, hsameP4⟩
    subst hres4; dsimp only [List.forIn_nil]
    refine .pure fun _ _ _ => ?_
    have hcntVal : V countW.id = if (V n.id).toNat = 4 then 2#64 else 1#64 := hcntEq4 rfl
    refine ⟨by omega, hcntLt4, hcntVal, ?_⟩
    have hflatAll : ∀ (k : Nat), k ≤ 4 →
        (vs V ((pins.take k).flatMap DW.wires)).length = 4 * k ∧
        ∀ idx, idx < 4 * k →
          (vs V ((pins.take k).flatMap DW.wires)).getD idx 0#64 =
            wd mem (154#64 + w64 (2 * (idx / 4))) (idx % 4) := by
      intro k; induction k with
      | zero => intro _; simp [vs]
      | succ k ih =>
        intro hk4
        have htk : pins.take (k + 1) = pins.take k ++ [pins[k]!] := by
          have hkp : k < pins.length := by omega
          rw [List.take_add_one, List.getElem?_eq_getElem hkp]
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hkp]; rfl

        rw [htk, List.flatMap_append, List.flatMap_singleton, vs_append]
        obtain ⟨hlenM, hgetM⟩ := ih (by omega)
        refine ⟨by rw [List.length_append, hlenM]; simp [vs, DW.wires]; omega, fun idx hidx => ?_⟩
        by_cases hlt : idx < 4 * k
        · rw [getD_append_l (by omega)]; exact hgetM idx hlt
        · rw [getD_append_r (by omega), hlenM]
          have ⟨ha', hb', hc', hd'⟩ := Dg.mk.inj (hpinsEq k (by omega))
          have hdiv : idx / 4 = k := by omega
          have hrem : idx - 4 * k = 0 ∨ idx - 4 * k = 1 ∨ idx - 4 * k = 2 ∨ idx - 4 * k = 3 := by omega
          rw [hdiv]
          rcases hrem with hr | hr | hr | hr
          · rw [hr, show idx % 4 = 0 by omega]; simpa [vs, DW.wires] using ha'
          · rw [hr, show idx % 4 = 1 by omega]; simpa [vs, DW.wires] using hb'
          · rw [hr, show idx % 4 = 2 by omega]; simpa [vs, DW.wires] using hc'
          · rw [hr, show idx % 4 = 3 by omega]; simpa [vs, DW.wires] using hd'
    have hbufRead : ∀ w, w < 34 → (vs V blocksW).getD w 0#64 = wd mem 166#64 w := fun w hw => by
      rw [hblocksW w hw, hbuf, eroots, BitVec.zero_add, Nat.mul_zero, Nat.zero_add]; rfl
    have checkCase (k sz zeros : Nat) (hsz : sz = 2 + 4 * k + 1 + zeros + 1)
        (hszLe : sz ≤ 34) (haEq : (V n.id).toNat = k) (hcntEq : 17 * (V countW.id).toNat = sz)
        (hsame : ∀ i, i < (vs V (blocksW.take sz)).length →
          i < (vs V (([dom0, dom1] ++ (pins.take k).flatMap DW.wires) ++ [one] ++ List.replicate zeros zero ++ [stop])).length →
          (vs V (blocksW.take sz)).getD i 0#64 =
            (vs V (([dom0, dom1] ++ (pins.take k).flatMap DW.wires) ++ [one] ++ List.replicate zeros zero ++ [stop])).getD i 0#64)
        (hk4 : k ≤ 4) :
        ∀ w, w < 17 * (V countW.id).toNat →
          wd mem 166#64 w =
            if w = 0 then 0x732f6e736c747170#64
            else if w = 1 then 0x7379656b2d746165#64
            else if w < 2 + 4 * (V n.id).toNat then wd mem (154#64 + w64 (2 * ((w - 2) / 4))) ((w - 2) % 4)
            else if w = 2 + 4 * (V n.id).toNat then 1#64
            else if w = 17 * (V countW.id).toNat - 1 then 0x8000000000000000#64
            else 0#64 := by
      intro w hw
      obtain ⟨hflLen, hflGet⟩ := hflatAll k hk4
      have hwSz : w < sz := by omega
      have hs := hsame w (by simp [vs, lblocksW]; omega) (by simp [vs, hflatLen k hk4]; omega)
      have htk : (vs V (blocksW.take sz)).getD w 0#64 = wd mem 166#64 w := by
        rw [show (vs V (blocksW.take sz)).getD w 0#64 = (vs V blocksW).getD w 0#64 by
          simp [vs, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hwSz]]
        exact hbufRead w (by omega)
      rw [← htk, hs, haEq, hcntEq]
      have hl1 : (vs V [dom0, dom1]).length = 2 := rfl
      have hl2 : (vs V ([dom0, dom1] ++ (pins.take k).flatMap DW.wires)).length = 2 + 4 * k := by
        rw [vs_append, List.length_append, hl1, hflLen]
      have hl3 : (vs V (([dom0, dom1] ++ (pins.take k).flatMap DW.wires) ++ [one])).length = 2 + 4 * k + 1 := by
        rw [vs_append, List.length_append, hl2]; rfl
      have hl4 : (vs V (([dom0, dom1] ++ (pins.take k).flatMap DW.wires) ++ [one] ++ List.replicate zeros zero)).length = 2 + 4 * k + 1 + zeros := by
        rw [vs_append, List.length_append, hl3]; simp [vs]
      by_cases h0w : w = 0
      · subst h0w; simp only [ite_true]
        repeat rw [vs_append, getD_append_l (by omega)]
        simp [vs, hdom0]
      · by_cases h1w : w = 1
        · subst h1w; simp only [show (1 : Nat) ≠ 0 by decide, ite_false, ite_true]
          repeat rw [vs_append, getD_append_l (by omega)]
          simp [vs, hdom1]
        · by_cases hpinW : w < 2 + 4 * k
          · simp only [h0w, h1w, hpinW, ite_false, ite_true]
            rw [vs_append, getD_append_l (by omega), vs_append, getD_append_l (by omega),
              vs_append, getD_append_l (by omega), vs_append, getD_append_r (by omega), hl1]
            exact hflGet (w - 2) (by omega)
          · by_cases honeW : w = 2 + 4 * k
            · subst honeW; simp only [show 2 + 4 * k ≠ 0 by omega, show 2 + 4 * k ≠ 1 by omega,
                show ¬ (2 + 4 * k < 2 + 4 * k) by omega, ite_false, ite_true]
              rw [vs_append, getD_append_l (by omega), vs_append, getD_append_l (by omega),
                vs_append, getD_append_r (by omega), hl2]; simpa [vs] using e1
            · by_cases hlast : w = sz - 1
              · subst hlast; simp only [show sz - 1 ≠ 0 by omega, show sz - 1 ≠ 1 by omega,
                  show ¬ (sz - 1 < 2 + 4 * k) by omega, show sz - 1 ≠ 2 + 4 * k by omega, ite_false, ite_true]
                rw [vs_append, getD_append_r (by omega), hl4, show sz - 1 - (2 + 4 * k + 1 + zeros) = 0 by omega]
                simpa [vs] using hstop
              · simp only [h0w, h1w, hpinW, honeW, hlast, ite_false]
                rw [vs_append, getD_append_l (by omega), vs_append, getD_append_r (by omega), hl3]
                simp [vs, List.map_replicate, e0, List.getD_eq_getElem?_getD, show w - (2 + 4 * k + 1) < zeros by omega]
    have haCases : (V n.id).toNat = 1 ∨ (V n.id).toNat = 2 ∨ (V n.id).toNat = 3 ∨ (V n.id).toNat = 4 := by omega
    rcases haCases with h1' | h2' | h3' | h4'
    · exact checkCase 1 17 9 rfl (by decide) h1' (by rw [hcntVal, h1']; decide) (hsameP1 h1') (by decide)
    · exact checkCase 2 17 5 rfl (by decide) h2' (by rw [hcntVal, h2']; decide) (hsameP2 h2') (by decide)
    · exact checkCase 3 17 1 rfl (by decide) h3' (by rw [hcntVal, h3']; decide) (hsameP3 h3') (by decide)
    · exact checkCase 4 34 14 rfl (by decide) h4' (by rw [hcntVal, h4']; decide) (hsameP4 h4') (by decide)
  intro countW m1 _ _ ⟨hle1, hcntLt, hcntVal, hBufWords⟩
  mstep destW hdestW
  mstep ksP hksP
  mstep yesP hyesP
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨_, rfl⟩ | rfl | rfl | rfl <;> widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallPinHash, _⟩
  mstep offsetW hoffsetW
  mstep lastW hlastW
  mstep elevenW helevenW
  mstep deltaW hdeltaW
  mstep atHashW hatHashW
  refine (bwp_cellsW (by widx) 2 0 (Nat.le_refl _)).step ?_
  intro gotW _ _ _ ⟨_, bgotW, lgotW, hgotW⟩
  refine (shift24 ((mW.drop 34).take 5)
    (fun w hw => Below.mono' bmW (by omega) w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))).step ?_
  intro expW _ _ _ ⟨_, bexpW, lexpW, hexpW⟩
  refine (bwp_sameL rfl gotW (expW.take 4) (Below.mono' bgotW (by omega))
    (fun w hw => bexpW w (List.mem_of_mem_take hw))).weaken ?_
  intro _ _ _ _ ⟨_, hsameHash⟩
  refine ⟨by omega, ?_⟩
  let pinMsg := asciiBytes "pqtlsn/seat-keys" ++
    ((List.range (V n.id).toNat).map fun i => arrBytes mem (154#64 + w64 (2 * i)) 32).flatten
  have hpinMsgLen : pinMsg.length = 16 + 32 * (V n.id).toNat := by
    simp only [pinMsg, List.length_append, List.length_flatten, List.map_map, Function.comp_def]
    have hsum : ((List.range (V n.id).toNat).map (fun i => (arrBytes mem (154#64 + w64 (2 * i)) 32).length)).sum = 32 * (V n.id).toNat := by
      have hconst : (List.range (V n.id).toNat).map (fun i => (arrBytes mem (154#64 + w64 (2 * i)) 32).length) = List.replicate (V n.id).toNat 32 := by
        apply List.ext_getElem (by simp)
        intro i _ _
        simp [arrBytes_length]
      rw [hconst, rep_sum]
    rw [hsum]; rfl
  have hblks : pinMsg.length / 136 + 1 = (V countW.id).toNat := by
    rw [hpinMsgLen, hcntVal]
    have : (V n.id).toNat = 1 ∨ (V n.id).toNat = 2 ∨ (V n.id).toNat = 3 ∨ (V n.id).toNat = 4 := by omega
    rcases this with h' | h' | h' | h' <;> (rw [h']; decide)
  have hPinSponge : SpongeRuns mem (V countW.id).toNat (fun _ => 0#64) 166#64 false true 184#64 := by
    have hc := hK _ (hcallPinHash rfl) rfl hksP
    dsimp only at hc
    rw [hbuf, eroots, BitVec.zero_add] at hc
    have hcntNe : V countW.id ≠ 0#64 := by rw [hcntVal]; split <;> decide
    have hrun := hc hcntNe
    have hcarry : ∀ i, i < 28 →
        (vs V (List.replicate 25 zero ++ [zero, yesP, destW])).getD i 0#64 =
          if i < 26 then 0#64 else if i = 26 then 0xFFFFFFFFFFFFFFFF#64 else 184#64 := by
      intro i hi
      by_cases h25 : i < 25
      · rw [vs_append, getD_append_l (by simp [vs]; omega)]
        simp only [vs, List.map_replicate, e0, List.getD_eq_getElem?_getD, List.getElem?_replicate, h25, show i < 26 by omega, ite_true, Option.getD_some]
      · rw [vs_append, getD_append_r (by simp [vs]; omega)]
        have : i = 25 ∨ i = 26 ∨ i = 27 := by omega
        rcases this with rfl | rfl | rfl <;> simp [vs, e0, hyesP, hdestW, eroots]
    have h25 : ((vs V (List.replicate 25 zero ++ [zero, yesP, destW])).getD 25 0#64).getLsbD 0 = false := by
      simp only [hcarry 25 (by decide), ↓reduceIte] <;> decide
    have h26 : ((vs V (List.replicate 25 zero ++ [zero, yesP, destW])).getD 26 0#64).getLsbD 0 = true := by
      rw [hcarry 26 (by decide), ite_eq_right (by decide), ite_eq_left rfl]; decide
    have h27 : (vs V (List.replicate 25 zero ++ [zero, yesP, destW])).getD 27 0#64 = 184#64 := by
      rw [hcarry 27 (by decide)]; rfl
    change SpongeRuns mem (V countW.id).toNat _ 166#64
      (((vs V (List.replicate 25 zero ++ [zero, yesP, destW])).getD 25 0#64).getLsbD 0)
      (((vs V (List.replicate 25 zero ++ [zero, yesP, destW])).getD 26 0#64).getLsbD 0)
      ((vs V (List.replicate 25 zero ++ [zero, yesP, destW])).getD 27 0#64) at hrun
    rw [h25, h26, h27] at hrun
    obtain ⟨st, hst0, hstk⟩ := hrun
    refine ⟨st, fun i hi => (hst0 i hi).trans ?_, hstk⟩
    change (vs V (List.replicate 25 zero ++ [zero, yesP, destW])).getD i 0#64 = 0#64
    rw [hcarry i (by omega)]; simp [show i < 26 by omega]
  have hpinFlatByte : ∀ k, k < 32 * (V n.id).toNat →
      (((List.range (V n.id).toNat).map fun i => arrBytes mem (154#64 + w64 (2 * i)) 32).flatten).getD k 0 =
        wordByte (wd mem (154#64 + w64 (2 * (k / 32))) ((k % 32) / 8)) (k % 8) := by
    intro k hk
    have hrec : ∀ m, ∀ k', k' < 32 * m →
        (((List.range m).map fun i => arrBytes mem (154#64 + w64 (2 * i)) 32).flatten).getD k' 0 =
          wordByte (wd mem (154#64 + w64 (2 * (k' / 32))) ((k' % 32) / 8)) (k' % 8) := by
      intro m; induction m with
      | zero => intro _ hk'; omega
      | succ m ih =>
        intro k' hk'
        rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton]
        have hlenM : (((List.range m).map fun i => arrBytes mem (154#64 + w64 (2 * i)) 32).flatten).length = 32 * m := by
          rw [List.length_flatten, List.map_map, Function.comp_def]
          have hconst : (List.range m).map (fun i => (arrBytes mem (154#64 + w64 (2 * i)) 32).length) = List.replicate m 32 := by
            apply List.ext_getElem (by simp); intro i _ _; simp [arrBytes_length]
          rw [hconst, rep_sum]
        by_cases hlt : k' < 32 * m
        · rw [Dsig.Emit.MlDsa.ByteBridge.getD_append_left _ _ _ (by omega)]; exact ih k' hlt
        · rw [Dsig.Emit.MlDsa.ByteBridge.getD_append_right_of_le _ _ _ (by omega), hlenM,
            arrBytes_getD _ _ _ _ (by omega), show k' / 32 = m by omega,
            show (k' - 32 * m) / 8 = (k' % 32) / 8 by omega, show (k' - 32 * m) % 8 = k' % 8 by omega]
    exact hrec (V n.id).toNat k hk
  have hPadPin : ∀ i, i < 136 * (V countW.id).toNat →
      (padWith 0x01 136 pinMsg).getD i 0 = wordByte (wd mem 166#64 (i / 8)) (i % 8) := by
    intro i hi
    have hpadDef : padWith 0x01 136 pinMsg =
        pinMsg ++ [0x01] ++ List.replicate (136 * (V countW.id).toNat - pinMsg.length - 2) 0 ++ [0x80] := by
      unfold padWith
      rw [hpinMsgLen, hcntVal]
      have : (V n.id).toNat = 1 ∨ (V n.id).toNat = 2 ∨ (V n.id).toNat = 3 ∨ (V n.id).toNat = 4 := by omega
      rcases this with h' | h' | h' | h' <;> (rw [h']; rfl)
    rw [hpadDef, hBufWords (i / 8) (by omega)]
    by_cases h16 : i < 16
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hpinMsgLen]; omega),
        List.getElem?_append_left (by simp [hpinMsgLen]; omega),
        List.getElem?_append_left (by simp [hpinMsgLen]; omega)]
      simp only [pinMsg]
      rw [List.getElem?_append_left (by exact h16 : i < (asciiBytes "pqtlsn/seat-keys").length),
        ← List.getD_eq_getElem?_getD]
      have hdom := congrArg (fun l => l.getD i 0) seatKeysDomain_bytes
      rw [← hdom]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h16, Option.map_some, Option.getD_some]
      have : i / 8 = 0 ∨ i / 8 = 1 := by omega
      rcases this with h' | h' <;> simp [h']
    · by_cases hmsg : i < 16 + 32 * (V n.id).toNat
      · have hwPos : i / 8 ≠ 0 ∧ i / 8 ≠ 1 ∧ i / 8 < 2 + 4 * (V n.id).toNat := by omega
        simp only [hwPos.1, hwPos.2.1, hwPos.2.2, ite_false, ite_true]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hpinMsgLen]; omega),
          List.getElem?_append_left (by simp [hpinMsgLen]; omega),
          List.getElem?_append_left (by simp [hpinMsgLen]; omega)]
        simp only [pinMsg]
        rw [List.getElem?_append_right (by exact Nat.le_of_not_lt h16 : (asciiBytes "pqtlsn/seat-keys").length ≤ i),
          show (asciiBytes "pqtlsn/seat-keys").length = 16 by decide, ← List.getD_eq_getElem?_getD,
          hpinFlatByte (i - 16) (by omega)]
        rw [show (i - 16) / 32 = (i / 8 - 2) / 4 by omega,
          show (i - 16) % 32 / 8 = (i / 8 - 2) % 4 by omega, show (i - 16) % 8 = i % 8 by omega]
      · by_cases heEnd : i = 16 + 32 * (V n.id).toNat
        · subst heEnd
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hpinMsgLen]),
            List.getElem?_append_left (by simp [hpinMsgLen]),
            List.getElem?_append_right (by simp [hpinMsgLen])]
          simp only [hpinMsgLen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
            show (16 + 32 * (V n.id).toNat) / 8 = 2 + 4 * (V n.id).toNat by omega,
            show (16 + 32 * (V n.id).toNat) % 8 = 0 by omega,
            show 2 + 4 * (V n.id).toNat ≠ 0 by omega, show 2 + 4 * (V n.id).toNat ≠ 1 by omega,
            show ¬ (2 + 4 * (V n.id).toNat < 2 + 4 * (V n.id).toNat) by omega, ite_false, ite_true]
          decide
        · by_cases hltLast : i < 136 * (V countW.id).toNat - 1
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hpinMsgLen]; omega),
              List.getElem?_append_right (by simp [hpinMsgLen]; omega)]
            simp only [List.length_append, hpinMsgLen, List.length_cons, List.length_nil]
            rw [List.getElem?_replicate, ite_eq_left (by omega), Option.getD_some]
            have hwGt : i / 8 ≠ 0 ∧ i / 8 ≠ 1 ∧ ¬ (i / 8 < 2 + 4 * (V n.id).toNat) := by omega
            simp only [hwGt.1, hwGt.2.1, hwGt.2.2, ite_false]
            by_cases hqOne : i / 8 = 2 + 4 * (V n.id).toNat
            · simp only [hqOne, ite_true]
              have : i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7 := by omega
              rcases this with h | h | h | h | h | h | h <;> rw [h] <;> decide
            · by_cases hqLast : i / 8 = 17 * (V countW.id).toNat - 1
              · simp only [hqOne, hqLast, show 17 * (V countW.id).toNat - 1 ≠ 2 + 4 * (V n.id).toNat by omega, ite_false, ite_true]
                have : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 := by omega
                rcases this with h | h | h | h | h | h | h <;> rw [h] <;> decide
              · simp only [hqOne, hqLast, ite_false, wordByte_zero]
          · have heLast : i = 136 * (V countW.id).toNat - 1 := by omega
            rw [heLast, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by simp [hpinMsgLen]; omega)]
            have hlenPre : (pinMsg ++ [0x01] ++ List.replicate (136 * (V countW.id).toNat - pinMsg.length - 2) 0).length =
                136 * (V countW.id).toNat - 1 := by simp [hpinMsgLen]; omega
            rw [hlenPre, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            have hdivLast : (136 * (V countW.id).toNat - 1) / 8 = 17 * (V countW.id).toNat - 1 := by omega
            have hmodLast : (136 * (V countW.id).toNat - 1) % 8 = 7 := by omega
            rw [hdivLast, hmodLast]
            have hne : 17 * (V countW.id).toNat - 1 ≠ 0 ∧ 17 * (V countW.id).toNat - 1 ≠ 1 ∧
                ¬ (17 * (V countW.id).toNat - 1 < 2 + 4 * (V n.id).toNat) ∧
                17 * (V countW.id).toNat - 1 ≠ 2 + 4 * (V n.id).toNat := by
              rw [hcntVal]
              have : (V n.id).toNat = 1 ∨ (V n.id).toNat = 2 ∨ (V n.id).toNat = 3 ∨ (V n.id).toNat = 4 := by omega
              rcases this with h' | h' | h' | h' <;> (rw [h']; decide)
            simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, ite_false, ite_true]
            decide
  have hKeq := spongeRuns_absorb_pad (by rw [hcntVal]; split <;> decide) 0x01 hPinSponge pinMsg hblks hPadPin 32 (by decide)
  have hatHashEq : V atHashW.id = 184#64 + w64 (11 * ((V countW.id).toNat - 1)) := by
    rw [hatHashW, hdestW, eroots, BitVec.zero_add, hdeltaW, hlastW, hoffsetW, hcntVal, e1, helevenW]
    by_cases h4' : (V n.id).toNat = 4 <;> simp [h4', w64, e0]
  rw [← hatHashEq] at hKeq
  change keccak256 pinMsg = _
  rw [keccak256, hKeq]
  apply List.ext_getElem (by simp [arrBytes_length])
  intro i hi1 hi2
  have hi32 : i < 32 := by simpa [arrBytes_length] using hi1
  simp only [arrBytes, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
  have hsameG := hsameHash (i / 8) (by omega) (by simp [vs, lexpW]; omega)
  rw [hgotW (i / 8) (by omega)] at hsameG
  have htkExp : (vs V (expW.take 4)).getD (i / 8) 0#64 = (vs V expW).getD (i / 8) 0#64 := by
    simp [vs, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show i / 8 < 4 by omega)]
  rw [htkExp] at hsameG
  have hsh := hexpW (i / 8) (by simp [lmW]; omega)
  have hsh' : (vs V expW).getD (i / 8) 0#64 =
      ((vs V ((mW.drop 34).take 5)).getD (i / 8) 0#64 >>> 24) ^^^
      ((vs V ((mW.drop 34).take 5)).getD (i / 8 + 1) 0#64 <<< 40) := by
    simpa [vs, show (24 : Nat) = 24 from rfl] using hsh
  simp only [Nat.mul_zero, Nat.zero_add, ite_true] at hsameG
  rw [hsameG, hsh', shiftL24_wordByte _ (i / 8) (by omega) (i % 8) (Nat.mod_lt _ (by decide))]
  have hmGet : ∀ u, u < 5 → (vs V ((mW.drop 34).take 5)).getD u 0#64 = wd mem 128#64 (34 + u) := fun u hu => by
    have h1' : (vs V ((mW.drop 34).take 5)).getD u 0#64 = (vs V mW).getD (34 + u) 0#64 := by
      simp [vs, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hu, List.getElem?_drop]
    rw [h1', hmW (34 + u) (by omega), BitVec.zero_add]; rfl
  by_cases h5 : i % 8 < 5
  · simp only [h5, ite_true, hmGet (i / 8) (by omega),
      show (275 + i) / 8 = 34 + i / 8 by omega, show (275 + i) % 8 = i % 8 + 3 by omega]
  · simp only [h5, ite_false, hmGet (i / 8 + 1) (by omega),
      show (275 + i) / 8 = 34 + (i / 8 + 1) by omega, show (275 + i) % 8 = i % 8 - 5 by omega]

#assert_std_axioms spongeRuns_absorb_pad bwp_seats_step bwp_hashLoop13 bwp_mapM_constW bwp_checkPins word_eq_bytes_head

end PanZk.WitnessedCall.Quorum
