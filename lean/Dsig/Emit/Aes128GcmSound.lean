import Dsig.Emit.Aes128GcmRows

/-! # Soundness of the AES-128-GCM descriptor

`aes128GcmDescriptor_sound_key`: for an assignment satisfying `aes128GcmDescriptor m` whose
public columns hold `iv`, the GHASH input of `(aad, ct)` and `tag`, the key `keyOf m pub w` read
from the witness (the round key on row `0` of `aes`) has
`aes128GcmTag (keyOf m pub w) iv aad ct = tag`, the tag of the specification in
`Dsig.Emit.Aes128GcmDescriptor`. `aes128GcmDescriptor_sound_open_key` states the same as
successful authenticated decryption. The existential forms `aes128GcmDescriptor_sound` and
`aes128GcmDescriptor_sound_open` follow; on their own they say little, since for most
`(iv, aad, ct, tag)` some key has that tag. Induction over the rows `1 .. 10` of `aes` gives
round key `r` and the two cipher states after round `r` (`rounds`); induction over the blocks and
the 128 steps of each block of `gh` gives the pair `(Z_j, V_j)` of Algorithm 1 and the GHASH
value `Y_i` (`gh_all`). The tag row combines the last GHASH value and `E_K(J0)`.

Public columns: `IvEncoded`, `XbEncoded`, `TagEncoded` (in `Dsig.Emit.Aes128GcmRows`). Row
indices stay below `2^27` for `m ≤ 2^20`, packed bytes below `2^8`, and every gate polynomial
takes values in `[-2^9, 2^9]` on bits, so each field equation is an equation over `ℤ`.
-/

namespace Dsig.Emit.Aes128Gcm

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect Dsig.Emit.RealCrypto

set_option autoImplicit false

/-! ## Byte bounds and small identities -/

theorem rcon_lt : ∀ r, rcon r < 256
  | 0 => by decide
  | _ + 1 => xtime_lt _

theorem getD_lt_of_mem {l : List Nat} (h : ∀ b ∈ l, b < 256) (i : Nat) : l.getD i 0 < 256 := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : l[i]? with
  | none => decide
  | some x => exact h x (List.mem_of_getElem? hx)

theorem mkBlock_mem_lt {f : Nat → Nat} (h : ∀ i < 16, f i < 256) : ∀ b ∈ mkBlock f, b < 256 := by
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
  exact h i (List.mem_range.mp hi)

theorem colPos_zero (i : Nat) : colPos i 0 = i := by unfold colPos; omega

theorem aesRound_length (last : Bool) (s k : List Nat) : (aesRound last s k).length = 16 :=
  mkBlock_length _

theorem mix_bit_core : ∀ t < 8, ∀ p0 q0 p1 q1 x1 x2 x3 kk : Bool,
    xorAll ([x1, x2, x3, kk] ++ (if t = 0 then [] else [xorAll [p0, p1]]) ++
      (if t = 0 ∨ t = 1 ∨ t = 3 ∨ t = 4 then [xorAll [q0, q1]] else [])) =
    ((((((t != 0 && p0) ^^ (q0 && (t == 0 || t == 1 || t == 3 || t == 4))) ^^
      (((t != 0 && p1) ^^ (q1 && (t == 0 || t == 1 || t == 3 || t == 4))) ^^ x1)) ^^ x2) ^^ x3) ^^ kk) := by
  decide +kernel

theorem ctr_bits : ∀ i < 16, 12 ≤ i → ∀ t < 8,
    ((1 >>> (8 * (15 - i))) % 256).testBit t = (i == 15 && t == 0) := by decide

theorem j0_getD (iv : List Nat) (i : Nat) (hi : i < 16) :
    (j0 iv).getD i 0 = if i < 12 then iv.getD i 0 else (1 >>> (8 * (15 - i))) % 256 := by
  unfold j0 ctrBlock
  exact mkBlock_getD _ i hi

theorem j0_lt {iv : List Nat} (hivb : ∀ b ∈ iv, b < 256) (i : Nat) : (j0 iv).getD i 0 < 256 := by
  unfold j0 ctrBlock
  refine getD_lt_of_mem (mkBlock_mem_lt fun i _ => ?_) i
  split
  · exact getD_lt_of_mem hivb i
  · exact Nat.mod_lt _ (by decide)

section

variable {m : Nat} {pub w : TableAssignment}

theorem aBlk_lt (r : Nat) (f : String) : ∀ b ∈ aBlk m pub w r f, b < 256 :=
  mkBlock_mem_lt fun _ _ => aByte_lt _ _ _

/-! ## The `aes` table -/

/-- Round key `r` is the next key of round key `r - 1`. -/
theorem key_blk (hsat : Sat (aes128GcmDescriptor m) pub w) (r : Nat) (h1 : 1 ≤ r) (h2 : r ≤ 10) :
    aBlk m pub w r "k" = nextKey (aBlk m pub w (r - 1) "k") (rcon (r - 1)) := by
  have hkp : aBlk m pub w (r - 1) "k" = aBlk m pub w r "kp" :=
    mkBlock_congr fun i hi => (chain_row hsat r h1 h2 i hi).1
  rw [hkp]
  refine eq_nextKey (mkBlock_length _) fun i hi => ?_
  have hlt : nextKeyByte (aBlk m pub w r "kp") (rcon (r - 1)) (aBlk m pub w r "k") i < 256 := by
    unfold nextKeyByte
    split
    · refine xor_lt256 (xor_lt256 (getD_lt_of_mem (aBlk_lt _ _) _) (sbox_lt _)) ?_
      split
      · exact rcon_lt _
      · decide
    · exact xor_lt256 (getD_lt_of_mem (aBlk_lt _ _) _) (getD_lt_of_mem (aBlk_lt _ _) _)
  rw [aBlk_getD _ _ _ hi]
  refine byte_ext (aByte_lt _ _ _) hlt fun t ht => ?_
  have hn : 8 * i + t < 128 := by omega
  rw [aByte_testBit _ _ _ _ ht, key_bit hsat r h1 h2 _ hn]
  unfold nextKeyByte
  by_cases hi4 : i < 4
  · have hg := ksb_row hsat r h1 h2 i hi4
    have h32 : 8 * i + t < 32 := by omega
    simp only [hi4, h32, ↓reduceIte, aBlk_getD _ _ _ hi, aBlk_getD _ _ (12 + (i + 1) % 4) (by omega),
      ← hg, Nat.testBit_xor, aByte_testBit _ _ _ _ ht]
    by_cases hi0 : i = 0
    · have h8 : 8 * i + t < 8 := by omega
      have e : (if i = 0 then rcon (r - 1) else 0) = rcon (r - 1) := by simp [hi0]
      simp only [h8, ↓reduceIte, e, xorAll, Bool.xor_false, Bool.xor_assoc]
      rw [show 8 * i + t = t by omega]
    · have h8 : ¬ 8 * i + t < 8 := by omega
      have e : (if i = 0 then rcon (r - 1) else 0) = 0 := by simp [hi0]
      simp only [h8, ↓reduceIte, e, Nat.zero_testBit, Bool.xor_false, xorAll]
  · have h8 : ¬ 8 * i + t < 8 := by omega
    have h32 : ¬ 8 * i + t < 32 := by omega
    simp only [hi4, h8, h32, ↓reduceIte, aBlk_getD _ _ _ hi, aBlk_getD _ _ (i - 4) (by omega),
      Nat.testBit_xor, aByte_testBit _ _ _ _ ht, xorAll, Bool.xor_false,
      show 8 * i + t - 32 = 8 * (i - 4) + t by omega]

/-- The committed S-box outputs of round `r` are the S-box of the state after round `r - 1`. -/
theorem state_in (hsat : Sat (aes128GcmDescriptor m) pub w) {p : String} (hp : p = "h" ∨ p = "j")
    (r : Nat) (h1 : 1 ≤ r) (h2 : r ≤ 10) (i : Nat) (hi : i < 16) :
    aByte m pub w r (p ++ "t") i = sbox (aByte m pub w (r - 1) (p ++ "o") i) := by
  obtain ⟨x, hx, hs⟩ := sb_row hsat hp r h1 h2 i hi
  have hc := chain_row hsat r h1 h2 i hi
  rw [hs]
  congr 1
  rcases hp with rfl | rfl
  · have e : (aByte m pub w (r - 1) ("h" ++ "o") i : Int) = x := hc.2.1.trans hx
    omega
  · have e : (aByte m pub w (r - 1) ("j" ++ "o") i : Int) = x := hc.2.2.trans hx
    omega

/-- The state after round `r` is the round function of the state after round `r - 1`. -/
theorem round_blk (hsat : Sat (aes128GcmDescriptor m) pub w) {p : String} (hp : p = "h" ∨ p = "j")
    (r : Nat) (h1 : 1 ≤ r) (h2 : r ≤ 10) :
    aBlk m pub w r (p ++ "o") =
      aesRound (r == 10) (aBlk m pub w (r - 1) (p ++ "o")) (aBlk m pub w r "k") := by
  have hr : r < 16 := by omega
  have hT : ∀ i < 16, ∀ q, aByte m pub w r (p ++ "t") (srIdx (colPos i q)) =
      roundIn (aBlk m pub w (r - 1) (p ++ "o")) i q := fun i _ q => by
    rw [roundIn, aBlk_getD _ _ _ (srIdx_lt _), state_in hsat hp r h1 h2 _ (srIdx_lt _)]
  show mkBlock (aByte m pub w r (p ++ "o")) = _
  refine (eq_mkBlock (aesRound_length _ _ _) fun i hi => ?_).symm
  by_cases h10 : r = 10
  · subst h10
    have e0 : sbox ((aBlk m pub w (10 - 1) (p ++ "o")).getD (srIdx i) 0) =
        aByte m pub w 10 (p ++ "t") (srIdx (colPos i 0)) := by
      rw [hT i hi 0, roundIn, colPos_zero i]
    rw [show (10 == 10) = true from rfl, aesRound_getD_last _ _ i hi, aBlk_getD _ _ _ hi, e0]
    refine byte_ext (xor_lt256 (aByte_lt _ _ _) (aByte_lt _ _ _)) (aByte_lt _ _ _) fun t ht => ?_
    simp only [Nat.testBit_xor, aByte_testBit _ _ _ _ ht]
    rw [fr_bit hsat hp i hi t ht]
    simp only [xorAll, Bool.xor_false, aByte_testBit _ _ _ _ ht]
  · have h9 : r ≤ 9 := by omega
    rw [show (r == 10) = false from beq_eq_false_iff_ne.mpr h10, aesRound_getD_mid _ _ i hi,
      ← hT i hi 0, ← hT i hi 1, ← hT i hi 2, ← hT i hi 3, aBlk_getD _ _ _ hi]
    refine byte_ext (xor_lt256 (xor_lt256 (xor_lt256 (xor_lt256 (xtime_lt _)
      (xor_lt256 (xtime_lt _) (aByte_lt _ _ _))) (aByte_lt _ _ _)) (aByte_lt _ _ _)) (aByte_lt _ _ _))
      (aByte_lt _ _ _) fun t ht => ?_
    rw [aByte_testBit _ _ _ _ ht, mc_bit hsat hp r h1 h9 i hi t ht]
    simp only [Nat.testBit_xor, xtime_testBit _ (aByte_lt _ _ _) t ht, aByte_testBit _ _ _ _ ht,
      d_bit hsat hp r hr i hi (t - 1) (by omega), d_bit hsat hp r hr i hi 7 (by decide)]
    exact (mix_bit_core t ht _ _ _ _ _ _ _ _).symm

/-- Row `0`: `ho = 0^128 ⊕ K`. -/
theorem init_h (hsat : Sat (aes128GcmDescriptor m) pub w) :
    aBlk m pub w 0 "ho" = xorBlock zeroBlock (aBlk m pub w 0 "k") := by
  show mkBlock (aByte m pub w 0 "ho") = _
  refine (eq_mkBlock (mkBlock_length _) fun i hi => ?_).symm
  rw [mkBlock_getD _ i hi, zeroBlock, mkBlock_getD _ _ hi, aBlk_getD _ _ _ hi, Nat.zero_xor]
  refine byte_ext (aByte_lt _ _ _) (aByte_lt _ _ _) fun t ht => ?_
  rw [aByte_testBit _ _ _ _ ht, aByte_testBit _ _ _ _ ht, hInit_bit hsat _ (by omega)]
  simp only [xorAll, Bool.xor_false]

/-- Row `0`: `jo = J0 ⊕ K`. -/
theorem init_j (hsat : Sat (aes128GcmDescriptor m) pub w) {iv : List Nat} (hiv : IvEncoded pub iv)
    (hivb : ∀ b ∈ iv, b < 256) :
    aBlk m pub w 0 "jo" = xorBlock (j0 iv) (aBlk m pub w 0 "k") := by
  show mkBlock (aByte m pub w 0 "jo") = _
  refine (eq_mkBlock (mkBlock_length _) fun i hi => ?_).symm
  rw [mkBlock_getD _ i hi, aBlk_getD _ _ _ hi]
  refine byte_ext (xor_lt256 (j0_lt hivb i) (aByte_lt _ _ _)) (aByte_lt _ _ _) fun t ht => ?_
  rw [Nat.testBit_xor, aByte_testBit _ _ _ _ ht, aByte_testBit _ _ _ _ ht,
    jInit_bit hsat hiv _ (by omega), j0_getD iv i hi]
  by_cases hi12 : i < 12
  · have h96 : 8 * i + t < 96 := by omega
    simp only [hi12, h96, ↓reduceIte, div8 i t ht, mod8 i t ht, xorAll, Bool.xor_false]
  · have h96 : ¬ 8 * i + t < 96 := by omega
    simp only [hi12, h96, ↓reduceIte, ctr_bits i hi (by omega) t ht]
    by_cases h120 : 8 * i + t = 120
    · have e1 : i = 15 := by omega
      have e2 : t = 0 := by omega
      subst e1; subst e2
      simp only [h120, ↓reduceIte, xorAll, Bool.xor_false]
      rfl
    · have e : (i == 15 && t == 0) = false := by
        cases h15 : i == 15 <;> cases h0 : t == 0 <;> simp_all <;> omega
      simp only [h120, ↓reduceIte, e, xorAll, Bool.xor_false, Bool.false_xor]

/-- Rows `0 .. 10` of `aes` hold the key schedule and the two encryptions under the key of row `0`. -/
theorem rounds (hsat : Sat (aes128GcmDescriptor m) pub w) {iv : List Nat} (hiv : IvEncoded pub iv)
    (hivb : ∀ b ∈ iv, b < 256) :
    ∀ r, r ≤ 10 → aBlk m pub w r "k" = roundKey (aBlk m pub w 0 "k") r ∧
      aBlk m pub w r "ho" = aesState (aBlk m pub w 0 "k") zeroBlock r ∧
      aBlk m pub w r "jo" = aesState (aBlk m pub w 0 "k") (j0 iv) r
  | 0, _ => ⟨rfl, init_h hsat, init_j hsat hiv hivb⟩
  | r + 1, h => by
    obtain ⟨hk, hh, hj⟩ := rounds hsat hiv hivb r (by omega)
    have hk' : aBlk m pub w (r + 1) "k" = roundKey (aBlk m pub w 0 "k") (r + 1) := by
      rw [key_blk hsat (r + 1) (by omega) h, Nat.add_sub_cancel, hk]; rfl
    refine ⟨hk', ?_, ?_⟩
    · have e := round_blk hsat (p := "h") (Or.inl rfl) (r + 1) (by omega) h
      rw [Nat.add_sub_cancel] at e
      rw [show aesState (aBlk m pub w 0 "k") zeroBlock (r + 1) =
          aesRound (r + 1 == 10) (aesState (aBlk m pub w 0 "k") zeroBlock r)
            (roundKey (aBlk m pub w 0 "k") (r + 1)) from rfl, ← hh, ← hk']
      exact e
    · have e := round_blk hsat (p := "j") (Or.inr rfl) (r + 1) (by omega) h
      rw [Nat.add_sub_cancel] at e
      rw [show aesState (aBlk m pub w 0 "k") (j0 iv) (r + 1) =
          aesRound (r + 1 == 10) (aesState (aBlk m pub w 0 "k") (j0 iv) r)
            (roundKey (aBlk m pub w 0 "k") (r + 1)) from rfl, ← hj, ← hk']
      exact e

/-! ## The `gh` table -/

variable (m pub w) in
/-- `H`, read from row `10` of `aes`. -/
abbrev hkey : List Nat := aBlk m pub w 10 "ho"

variable (m pub w) in
/-- The multiplier `X_(i+1) ⊕ Y_i` of block `i`, in GCM bits. -/
def xin (xs : List Nat) (i : Nat) : List Bool :=
  blockBits (xorBlock (ghashY (hkey m pub w) xs i) (blockAt xs i))

variable (m pub w) in
/-- Row `128 i + j` holds step `j` of Algorithm 1 for block `i`, and `Y_i` rotated by `j`. -/
def GState (xs : List Nat) (i j : Nat) : Prop :=
  ∀ k < 128,
    gb m pub w (128 * i + j) (bitCol "zp" k) = (gfState (xin m pub w xs i) (blockBits (hkey m pub w)) j).1.getD k false ∧
    gb m pub w (128 * i + j) (bitCol "v" k) = (gfState (xin m pub w xs i) (blockBits (hkey m pub w)) j).2.getD k false ∧
    gb m pub w (128 * i + j) (bitCol "w" k) = (blockBits (ghashY (hkey m pub w) xs i)).getD ((k + j) % 128) false

theorem znew_spec {xs : List Nat} {i j : Nat} (hj : j < 128) (hG : GState m pub w xs i j)
    (k : Nat) (hk : k < 128) :
    znew m pub w (128 * i + j) ((blockBits (blockAt xs i)).getD j false) k =
      (gfState (xin m pub w xs i) (blockBits (hkey m pub w)) (j + 1)).1.getD k false := by
  unfold znew
  rw [(hG k hk).1, (hG k hk).2.1, (hG 0 (by decide)).2.2, gfState_succ, gfAdd_getD _ _ _ k hk,
    show (0 + j) % 128 = j by omega, xin, blockBits_xorBlock _ _ j hj]

theorem vnew_spec {xs : List Nat} {i j : Nat} (hG : GState m pub w xs i j) (k : Nat) (hk : k < 128) :
    vnew m pub w (128 * i + j) k =
      (gfState (xin m pub w xs i) (blockBits (hkey m pub w)) (j + 1)).2.getD k false := by
  unfold vnew
  rw [gfState_succ, gfShift_getD _ k hk, (hG (k - 1) (by omega)).2.1, (hG 127 (by decide)).2.1]

theorem block_step (hsat : Sat (aes128GcmDescriptor m) pub w) (hm1 : 1 ≤ m) (hm : m ≤ 2 ^ 20)
    {xs : List Nat} (hxb : XbEncoded m pub xs) {i : Nat} (hi : i < m) {j : Nat} (hj : j + 1 < 128)
    (hG : GState m pub w xs i j) : GState m pub w xs i (j + 1) := by
  intro k hk
  have hr : 128 * i + (j + 1) < 128 * m := by omega
  have hmid : (128 * i + (j + 1)) % 128 ≠ 0 := by omega
  have hprev : 128 * i + (j + 1) - 1 = 128 * i + j := by omega
  have hx : zg m pub w (128 * i + (j + 1) - 1) "xb" = bi ((blockBits (blockAt xs i)).getD j false) := by
    rw [hprev]; exact zg_xb hxb i hi j (by omega)
  obtain ⟨hz, hv, hw⟩ := ghChain_row hsat hm1 hm (128 * i + (j + 1)) hr hmid hx k hk
  rw [hprev] at hz hv hw
  refine ⟨hz.trans (znew_spec (by omega) hG k hk), hv.trans (vnew_spec hG k hk), ?_⟩
  rw [hw, (hG ((k + 1) % 128) (Nat.mod_lt _ (by decide))).2.2]
  congr 1
  omega

theorem block_run (hsat : Sat (aes128GcmDescriptor m) pub w) (hm1 : 1 ≤ m) (hm : m ≤ 2 ^ 20)
    {xs : List Nat} (hxb : XbEncoded m pub xs) {i : Nat} (hi : i < m) (h0 : GState m pub w xs i 0) :
    ∀ j, j < 128 → GState m pub w xs i j
  | 0, _ => h0
  | j + 1, hj => block_step hsat hm1 hm hxb hi hj (block_run hsat hm1 hm hxb hi h0 j (by omega))

theorem block_start (hsat : Sat (aes128GcmDescriptor m) pub w) (hm1 : 1 ≤ m) (hm : m ≤ 2 ^ 20)
    {xs : List Nat} (hxb : XbEncoded m pub xs) {i : Nat} (hi : i < m)
    (hprev : i = 0 ∨ ∃ i', i = i' + 1 ∧ GState m pub w xs i' 127) : GState m pub w xs i 0 := by
  intro k hk
  have hr : 128 * i + 0 < 128 * m := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [zp0_row hsat hm1 _ hr (by omega) k hk]
    exact (replicate_getD 128 k).symm
  · rw [ghH_row hsat hm1 hm _ hr (by omega) k hk]
    show _ = (blockBits (aBlk m pub w 10 "ho")).getD k false
    rw [blockBits_getD _ k hk, aBlk_getD _ _ _ (by omega)]
  · rcases hprev with rfl | ⟨i', rfl, hG⟩
    · rw [w0_row hsat hm1 k hk, show (k + 0) % 128 = k by omega]
      exact (blockBits_zeroBlock k hk).symm
    · have hx : zg m pub w (128 * (i' + 1) + 0 - 1) "xb" =
          bi ((blockBits (blockAt xs i')).getD 127 false) := by
        rw [show 128 * (i' + 1) + 0 - 1 = 128 * i' + 127 by omega]
        exact zg_xb hxb i' (by omega) 127 (by decide)
      rw [ghNext_row hsat hm1 hm _ (by omega) hr (by omega) hx k hk,
        show 128 * (i' + 1) + 0 - 1 = 128 * i' + 127 by omega, znew_spec (by decide) hG k hk,
        show (k + 0) % 128 = k by omega, ghashY_succ, blockBits_bitsBlock _ k hk]
      rfl

/-- Every row `128 i + j`, `i < m`, holds step `j` of Algorithm 1 for block `i`. -/
theorem gh_all (hsat : Sat (aes128GcmDescriptor m) pub w) (hm1 : 1 ≤ m) (hm : m ≤ 2 ^ 20)
    {xs : List Nat} (hxb : XbEncoded m pub xs) : ∀ i, i < m → ∀ j, j < 128 → GState m pub w xs i j
  | 0, hi => block_run hsat hm1 hm hxb hi (block_start hsat hm1 hm hxb hi (Or.inl rfl))
  | i + 1, hi => block_run hsat hm1 hm hxb hi (block_start hsat hm1 hm hxb hi
      (Or.inr ⟨i, rfl, gh_all hsat hm1 hm hxb i (by omega) 127 (by decide)⟩))

/-- Row `11` of `aes` holds `Y_m = GHASH_H(X)` in `ht`. -/
theorem ht_bytes (hsat : Sat (aes128GcmDescriptor m) pub w) (hm1 : 1 ≤ m) (hm : m ≤ 2 ^ 20)
    {xs : List Nat} (hxb : XbEncoded m pub xs) (b : Nat) (hb : b < 16) :
    aByte m pub w 11 "ht" b = (ghashY (hkey m pub w) xs m).getD b 0 := by
  have hG := gh_all hsat hm1 hm hxb (m - 1) (by omega) 127 (by decide)
  have hrow : 128 * (m - 1) + 127 = 128 * m - 1 := by omega
  have hR : 128 * (m - 1) + 127 < 1 <<< ghLog m := Nat.lt_of_lt_of_le (by omega) (ghRows_ge m hm1)
  have hz := z_row hsat _ hR (zg_xb hxb (m - 1) (by omega) 127 (by decide)) b hb
  have hf := finS_row hsat hm1 hm b hb
  rw [← hrow, hz] at hf
  have hm' : ghashY (hkey m pub w) xs m = ghashY (hkey m pub w) xs ((m - 1) + 1) := by
    rw [Nat.sub_add_cancel hm1]
  rw [hm', ghashY_succ, bitsBlock_getD _ _ hb, ← byte_int_eq (byteVal_lt _) (aByte_lt _ _ _) (congrArg ofInt hf)]
  exact byteVal_congr fun t ht => znew_spec (by decide) hG _ (by omega)

end

/-! ## Soundness -/

/-- The key a witness commits to: the bytes of the round key `k` on row `0` of `aes`. -/
def keyOf (m : Nat) (pub w : TableAssignment) : List Nat := aBlk m pub w 0 "k"

theorem keyOf_length (m : Nat) (pub w : TableAssignment) : (keyOf m pub w).length = 16 :=
  mkBlock_length _

theorem keyOf_lt (m : Nat) (pub w : TableAssignment) : ∀ b ∈ keyOf m pub w, b < 256 :=
  aBlk_lt 0 "k"

/-- **Soundness for a GHASH input.** For a satisfying assignment of `aes128GcmDescriptor m` whose
public columns hold `iv`, the `m`-block GHASH input `xs` and `tag`, the committed key
`keyOf m pub w` gives `xs` the tag `tag`. -/
theorem gcmTagOfInput_sound_key (m : Nat) (hm1 : 1 ≤ m) (hm : m ≤ 2 ^ 20) (pub w : TableAssignment)
    (iv xs tag : List Nat) (hxs : xs.length = 16 * m) (hivb : ∀ b ∈ iv, b < 256)
    (htag : tag.length = 16) (htagb : ∀ b ∈ tag, b < 256)
    (hiv : IvEncoded pub iv) (hxb : XbEncoded m pub xs) (htg : TagEncoded pub tag)
    (hsat : Sat (aes128GcmDescriptor m) pub w) :
    gcmTagOfInput (keyOf m pub w) iv xs = tag := by
  obtain ⟨_, hh10, hj10⟩ := rounds hsat hiv hivb 10 (Nat.le_refl _)
  unfold keyOf gcmTagOfInput
  simp only [aesEncrypt]
  rw [hxs, show 16 * m / 16 = m by omega, ← hh10, ← hj10]
  refine (eq_mkBlock htag fun i hi => ?_).symm
  rw [tag_byte hsat htg htagb i hi, ht_bytes hsat hm1 hm hxb i hi, ← finE_row hsat i hi,
    ← aBlk_getD 10 "jo" i hi]

theorem gcmTagOfInput_sound (m : Nat) (hm1 : 1 ≤ m) (hm : m ≤ 2 ^ 20) (pub w : TableAssignment)
    (iv xs tag : List Nat) (hxs : xs.length = 16 * m) (hivb : ∀ b ∈ iv, b < 256)
    (htag : tag.length = 16) (htagb : ∀ b ∈ tag, b < 256)
    (hiv : IvEncoded pub iv) (hxb : XbEncoded m pub xs) (htg : TagEncoded pub tag)
    (hsat : Sat (aes128GcmDescriptor m) pub w) :
    ∃ key : List Nat, key.length = 16 ∧ (∀ b ∈ key, b < 256) ∧ gcmTagOfInput key iv xs = tag :=
  ⟨keyOf m pub w, keyOf_length m pub w, keyOf_lt m pub w,
    gcmTagOfInput_sound_key m hm1 hm pub w iv xs tag hxs hivb htag htagb hiv hxb htg hsat⟩

/-- **Soundness of `aes128GcmDescriptor`.** For a satisfying assignment whose public columns hold
`iv`, the GHASH input of `(aad, ct)` (of `m` blocks) and `tag`, the committed key
`keyOf m pub w` gives `(iv, aad, ct)` the AES-128-GCM tag `tag`. -/
theorem aes128GcmDescriptor_sound_key (m : Nat) (hm1 : 1 ≤ m) (hm : m ≤ 2 ^ 20)
    (pub w : TableAssignment) (iv aad ct tag : List Nat) (hlen : (ghashInput aad ct).length = 16 * m)
    (hivb : ∀ b ∈ iv, b < 256) (htag : tag.length = 16) (htagb : ∀ b ∈ tag, b < 256)
    (hiv : IvEncoded pub iv) (hxb : XbEncoded m pub (ghashInput aad ct)) (htg : TagEncoded pub tag)
    (hsat : Sat (aes128GcmDescriptor m) pub w) :
    aes128GcmTag (keyOf m pub w) iv aad ct = tag :=
  gcmTagOfInput_sound_key m hm1 hm pub w iv (ghashInput aad ct) tag hlen hivb htag htagb hiv hxb
    htg hsat

/-- **Soundness as decryption.** Under the same hypotheses the committed key `keyOf m pub w`
opens `(iv, aad, ct, tag)` under SP 800-38D §7.2, to the plaintext `gctr (keyOf m pub w) iv ct`. -/
theorem aes128GcmDescriptor_sound_open_key (m : Nat) (hm1 : 1 ≤ m) (hm : m ≤ 2 ^ 20)
    (pub w : TableAssignment) (iv aad ct tag : List Nat) (hlen : (ghashInput aad ct).length = 16 * m)
    (hivb : ∀ b ∈ iv, b < 256) (htag : tag.length = 16) (htagb : ∀ b ∈ tag, b < 256)
    (hiv : IvEncoded pub iv) (hxb : XbEncoded m pub (ghashInput aad ct)) (htg : TagEncoded pub tag)
    (hsat : Sat (aes128GcmDescriptor m) pub w) :
    aes128GcmOpen (keyOf m pub w) iv aad ct tag = some (gctr (keyOf m pub w) iv ct) := by
  simp [aes128GcmOpen,
    aes128GcmDescriptor_sound_key m hm1 hm pub w iv aad ct tag hlen hivb htag htagb hiv hxb htg hsat]

theorem aes128GcmDescriptor_sound (m : Nat) (hm1 : 1 ≤ m) (hm : m ≤ 2 ^ 20) (pub w : TableAssignment)
    (iv aad ct tag : List Nat) (hlen : (ghashInput aad ct).length = 16 * m)
    (hivb : ∀ b ∈ iv, b < 256) (htag : tag.length = 16) (htagb : ∀ b ∈ tag, b < 256)
    (hiv : IvEncoded pub iv) (hxb : XbEncoded m pub (ghashInput aad ct)) (htg : TagEncoded pub tag)
    (hsat : Sat (aes128GcmDescriptor m) pub w) :
    ∃ key : List Nat, key.length = 16 ∧ (∀ b ∈ key, b < 256) ∧ aes128GcmTag key iv aad ct = tag :=
  ⟨keyOf m pub w, keyOf_length m pub w, keyOf_lt m pub w,
    aes128GcmDescriptor_sound_key m hm1 hm pub w iv aad ct tag hlen hivb htag htagb hiv hxb htg hsat⟩

theorem aes128GcmDescriptor_sound_open (m : Nat) (hm1 : 1 ≤ m) (hm : m ≤ 2 ^ 20)
    (pub w : TableAssignment) (iv aad ct tag : List Nat) (hlen : (ghashInput aad ct).length = 16 * m)
    (hivb : ∀ b ∈ iv, b < 256) (htag : tag.length = 16) (htagb : ∀ b ∈ tag, b < 256)
    (hiv : IvEncoded pub iv) (hxb : XbEncoded m pub (ghashInput aad ct)) (htg : TagEncoded pub tag)
    (hsat : Sat (aes128GcmDescriptor m) pub w) :
    ∃ key : List Nat, key.length = 16 ∧ (∀ b ∈ key, b < 256) ∧
      aes128GcmOpen key iv aad ct tag = some (gctr key iv ct) :=
  ⟨keyOf m pub w, keyOf_length m pub w, keyOf_lt m pub w,
    aes128GcmDescriptor_sound_open_key m hm1 hm pub w iv aad ct tag hlen hivb htag htagb hiv hxb
      htg hsat⟩

end Dsig.Emit.Aes128Gcm
