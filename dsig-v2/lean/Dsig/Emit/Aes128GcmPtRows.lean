import Dsig.Emit.Aes128GcmPtSound

/-! # Row facts of the `ctr`, `rk` and `csb` tables

What `Sat (aes128GcmPtDescriptor m n) pub w` says about single rows of the tables the plaintext
descriptor adds, over `ℤ`, in the style of `Dsig.Emit.Aes128GcmRows`: the bit columns of `ctr` hold
bits, its gates fix bits and bytes, and its pulls hand a row the round key of `aes`, the state of
the row before it and S-box outputs. Rows of block `c` are `16 c + r`.

The public cells of `ctr` that constraints read are fixed by `CtrIvEncoded` (the IV, on rows
`16 c`), `CtEncoded` (ciphertext bytes and their presence mask, on rows `16 c + 10`) and
`DiscEncoded` (the disclosed plaintext bytes and their mask, on rows `16 c + 10`); every other
public cell of `ctr` is read only under a zero selector.
-/

namespace Dsig.Emit.Aes128Gcm

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect Dsig.Emit.RealCrypto

set_option autoImplicit false

/-! ## Size of `ctr` -/

theorem cRows_eq (n : Nat) : 1 <<< cLog n = 2 ^ cLog n := Nat.one_shiftLeft _

theorem cRows_ge (n : Nat) : 16 * n ≤ 1 <<< cLog n := by
  rw [cRows_eq, cLog]
  have := Nat.lt_log2_self (n := 16 * n - 1)
  omega

theorem cRows_le (n : Nat) (hn : n ≤ 2 ^ 20) : 1 <<< cLog n ≤ 2 ^ 24 := by
  rw [cRows_eq, cLog]
  by_cases h0 : 16 * n - 1 = 0
  · rw [h0]; decide
  · have hlt : (16 * n - 1).log2 < 24 := (Nat.log2_lt h0).mpr (by
      have : 2 ^ 20 * 16 = 2 ^ 24 := by decide
      omega)
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cRows_p61 (n : Nat) (hn : n ≤ 2 ^ 20) : 1 <<< cLog n < p61 :=
  Nat.lt_of_le_of_lt (cRows_le n hn) (by decide)

theorem blk_div (c r : Nat) (hr : r < 16) : (16 * c + r) / 16 = c := by omega
theorem blk_mod (c r : Nat) (hr : r < 16) : (16 * c + r) % 16 = r := by omega

theorem blk_lt {n c r : Nat} (hc : c < n) (hr : r < 16) : 16 * c + r < 1 <<< cLog n :=
  Nat.lt_of_lt_of_le (by omega) (cRows_ge n)

/-! ## Column lookups -/

/-- The columns of `ctr` whose values depend on `n`. -/
def ctrHead (n : Nat) : List EmitColumn :=
  let T := 1 <<< cLog n
  let blk := fun (p : Nat → Bool) => mask T fun r => r / 16 < n && p (r % 16)
  [.preprocessedIndex "idx",
   .preprocessedValues "rr" ((List.range T).map fun r => if r / 16 < n ∧ r % 16 ≤ 10 then r % 16 else 0),
   .preprocessedValues "ci" (blk (· == 0)),
   .preprocessedValues "rnd" (blk fun r => 1 ≤ r && r ≤ 10),
   .preprocessedValues "mc" (blk fun r => 1 ≤ r && r ≤ 9),
   .preprocessedValues "fr" (blk (· == 10)),
   .preprocessedValues "act" (blk (· ≤ 10))] ++
  ((List.range 32).map fun j => .preprocessedValues (bitCol "cc" (96 + j)) (ccVals n T (96 + j)))

/-- The columns of `ctr` that do not depend on `n`. -/
def ctrTail : List EmitColumn :=
  (List.range 96).map (fun i => .pubCol (bitCol "iv" i)) ++
  (["cx", "cm", "dm", "dp"].flatMap fun f => (List.range 16).map fun i => .pubCol (bitCol f i)) ++
  ctrBitCols.map .committed ++
  (List.range 16).map (fun i => .committed (bitCol "es" i)) ++
  [.committed "mch"]

theorem ctrColumns_split (n : Nat) : ctrColumns n = ctrHead n ++ ctrTail := by
  simp only [ctrColumns, ctrHead, ctrTail, List.append_assoc]

def ctrHeadNames : List String :=
  ["idx", "rr", "ci", "rnd", "mc", "fr", "act"] ++ (List.range 32).map fun j => bitCol "cc" (96 + j)

theorem ctrHead_names (n : Nat) : (ctrHead n).map EmitColumn.name = ctrHeadNames := by
  simp only [ctrHead, ctrHeadNames, List.map_append, List.map_cons, List.map_nil, List.map_map]
  rfl

theorem find_append_none {l1 l2 : List EmitColumn} {c : String} (h : c ∉ l1.map EmitColumn.name) :
    (l1 ++ l2).find? (fun x => x.name == c) = l2.find? (fun x => x.name == c) := by
  have h1 : l1.find? (fun x => x.name == c) = none := by
    rw [List.find?_eq_none]
    intro x hx he
    exact h (List.mem_map.mpr ⟨x, hx, beq_iff_eq.mp he⟩)
  rw [List.find?_append, h1, Option.none_or]

set_option maxRecDepth 100000 in
theorem tail_iv : ∀ k < 96,
    ctrTail.find? (fun x => x.name == bitCol "iv" k) = some (.pubCol (bitCol "iv" k)) ∧
      bitCol "iv" k ∉ ctrHeadNames := by decide +kernel

set_option maxRecDepth 100000 in
theorem tail_pub : ∀ f ∈ ["cx", "cm", "dm", "dp"], ∀ i < 16,
    ctrTail.find? (fun x => x.name == bitCol f i) = some (.pubCol (bitCol f i)) ∧
      bitCol f i ∉ ctrHeadNames := by decide +kernel

theorem ctrCol_iv (n k : Nat) (hk : k < 96) :
    (ctrTable n).columns.find? (fun x => x.name == bitCol "iv" k) = some (.pubCol (bitCol "iv" k)) := by
  show (ctrColumns n).find? _ = _
  rw [ctrColumns_split, find_append_none (by rw [ctrHead_names]; exact (tail_iv k hk).2)]
  exact (tail_iv k hk).1

theorem ctrCol_pub (n : Nat) {f : String} (hf : f ∈ ["cx", "cm", "dm", "dp"]) (i : Nat) (hi : i < 16) :
    (ctrTable n).columns.find? (fun x => x.name == bitCol f i) = some (.pubCol (bitCol f i)) := by
  show (ctrColumns n).find? _ = _
  rw [ctrColumns_split, find_append_none (by rw [ctrHead_names]; exact (tail_pub f hf i hi).2)]
  exact (tail_pub f hf i hi).1

theorem ctrCol_idx (n : Nat) :
    (ctrTable n).columns.find? (fun x => x.name == "idx") = some (.preprocessedIndex "idx") := rfl
theorem ctrCol_rr (n : Nat) : (ctrTable n).columns.find? (fun x => x.name == "rr") =
    some (.preprocessedValues "rr"
      ((List.range (1 <<< cLog n)).map fun r => if r / 16 < n ∧ r % 16 ≤ 10 then r % 16 else 0)) := rfl
theorem ctrCol_ci (n : Nat) : (ctrTable n).columns.find? (fun x => x.name == "ci") =
    some (.preprocessedValues "ci" (mask (1 <<< cLog n) fun r => r / 16 < n && r % 16 == 0)) := rfl
theorem ctrCol_rnd (n : Nat) : (ctrTable n).columns.find? (fun x => x.name == "rnd") =
    some (.preprocessedValues "rnd"
      (mask (1 <<< cLog n) fun r => r / 16 < n && (1 ≤ r % 16 && r % 16 ≤ 10))) := rfl
theorem ctrCol_mc (n : Nat) : (ctrTable n).columns.find? (fun x => x.name == "mc") =
    some (.preprocessedValues "mc"
      (mask (1 <<< cLog n) fun r => r / 16 < n && (1 ≤ r % 16 && r % 16 ≤ 9))) := rfl
theorem ctrCol_fr (n : Nat) : (ctrTable n).columns.find? (fun x => x.name == "fr") =
    some (.preprocessedValues "fr" (mask (1 <<< cLog n) fun r => r / 16 < n && r % 16 == 10)) := rfl
theorem ctrCol_act (n : Nat) : (ctrTable n).columns.find? (fun x => x.name == "act") =
    some (.preprocessedValues "act" (mask (1 <<< cLog n) fun r => r / 16 < n && r % 16 ≤ 10)) := rfl

theorem ctrCol_cc (n : Nat) : ∀ j, j < 32 → (ctrTable n).columns.find? (fun x => x.name == bitCol "cc" (96 + j)) =
    some (.preprocessedValues (bitCol "cc" (96 + j)) (ccVals n (1 <<< cLog n) (96 + j)))
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | 16, _ => rfl
  | 17, _ => rfl
  | 18, _ => rfl
  | 19, _ => rfl
  | 20, _ => rfl
  | 21, _ => rfl
  | 22, _ => rfl
  | 23, _ => rfl
  | 24, _ => rfl
  | 25, _ => rfl
  | 26, _ => rfl
  | 27, _ => rfl
  | 28, _ => rfl
  | 29, _ => rfl
  | 30, _ => rfl
  | 31, _ => rfl
  | _ + 32, h => absurd h (by omega)

theorem rkCol_idx : rkTable.columns.find? (fun x => x.name == "idx") = some (.preprocessedIndex "idx") := rfl
theorem csbCol_x : csbTable.columns.find? (fun x => x.name == "x") = some (.preprocessedIndex "x") := rfl
theorem csbCol_s : csbTable.columns.find? (fun x => x.name == "s") =
    some (.preprocessedValues "s" sboxTable) := rfl

theorem findPt_aes (m n : Nat) :
    (aes128GcmPtDescriptor m n).tables.find? (fun t => t.name == "aes") = some aesTable := rfl
theorem findPt_rk (m n : Nat) :
    (aes128GcmPtDescriptor m n).tables.find? (fun t => t.name == "rk") = some rkTable := rfl
theorem findPt_csb (m n : Nat) :
    (aes128GcmPtDescriptor m n).tables.find? (fun t => t.name == "csb") = some csbTable := rfl
theorem findPt_ctr (m n : Nat) :
    (aes128GcmPtDescriptor m n).tables.find? (fun t => t.name == "ctr") = some (ctrTable n) := rfl

/-! ## The tables over the integers -/

section Tables

variable (m n : Nat) (pub w : TableAssignment)

/-- Row `r` of `ctr` over the integers. -/
abbrev zc (r : Nat) : String → Int := rowZ (d := aes128GcmPtDescriptor m n) pub w (ctrTable n) r
/-- Row `r` of `rk`. -/
abbrev zk (r : Nat) : String → Int := rowZ (d := aes128GcmPtDescriptor m n) pub w rkTable r
/-- Row `r` of `csb`. -/
abbrev zx (r : Nat) : String → Int := rowZ (d := aes128GcmPtDescriptor m n) pub w csbTable r

theorem zc_sel {s : String} {q : Nat → Bool}
    (hcol : (ctrTable n).columns.find? (fun x => x.name == s) =
      some (.preprocessedValues s (mask (1 <<< cLog n) fun R => R / 16 < n && q (R % 16))))
    {c r : Nat} (hc : c < n) (hr : r < 16) (hq : q r = true) : zc m n pub w (16 * c + r) s = 1 := by
  rw [zc, rowZ_mask pub w hcol (blk_lt hc hr)]
  simp [blk_div c r hr, blk_mod c r hr, hc, hq]

theorem zc_ci {c : Nat} (hc : c < n) : zc m n pub w (16 * c + 0) "ci" = 1 :=
  zc_sel m n pub w (q := (· == 0)) (ctrCol_ci n) hc (by decide) rfl

theorem zc_rnd {c r : Nat} (hc : c < n) (h1 : 1 ≤ r) (h2 : r ≤ 10) : zc m n pub w (16 * c + r) "rnd" = 1 :=
  zc_sel m n pub w (q := fun r => 1 ≤ r && r ≤ 10) (ctrCol_rnd n) hc (by omega) (by simp [h1, h2])

theorem zc_mc {c r : Nat} (hc : c < n) (h1 : 1 ≤ r) (h2 : r ≤ 9) : zc m n pub w (16 * c + r) "mc" = 1 :=
  zc_sel m n pub w (q := fun r => 1 ≤ r && r ≤ 9) (ctrCol_mc n) hc (by omega) (by simp [h1, h2])

theorem zc_fr {c : Nat} (hc : c < n) : zc m n pub w (16 * c + 10) "fr" = 1 :=
  zc_sel m n pub w (q := (· == 10)) (ctrCol_fr n) hc (by decide) rfl

theorem zc_act {c r : Nat} (hc : c < n) (hr : r ≤ 10) : zc m n pub w (16 * c + r) "act" = 1 :=
  zc_sel m n pub w (q := (· ≤ 10)) (ctrCol_act n) hc (by omega) (by simp [hr])

theorem zc_idx (hn : n ≤ 2 ^ 20) (r : Nat) (hr : r < 1 <<< cLog n) : zc m n pub w r "idx" = (r : Int) :=
  rowZ_index pub w (ctrCol_idx n) (Nat.lt_trans (Nat.lt_of_lt_of_le hr (cRows_le n hn)) (by decide))

theorem zc_rr {c r : Nat} (hc : c < n) (hr : r ≤ 10) : zc m n pub w (16 * c + r) "rr" = (r : Int) := by
  have hR := blk_lt hc (show r < 16 by omega)
  have h : evalEmitColAt (d := aes128GcmPtDescriptor m n) pub w (ctrTable n) (16 * c + r) "rr" =
      Fp61.ofNat r := by
    unfold evalEmitColAt; rw [ctrCol_rr n]
    simp [hR, blk_div c r (by omega), blk_mod c r (by omega), hc, hr]
  exact rowZ_of_eq h (by unfold p61; omega)

theorem ccVals_get {c : Nat} (hc : c < n) (k : Nat) :
    (ccVals n (1 <<< cLog n) k)[16 * c + 0]?.getD 0 =
      (((ctrBlock [] (c + 2)).getD (k / 8) 0).testBit (k % 8)).toNat := by
  have hR : 16 * c < 1 <<< cLog n := by have := blk_lt hc (show 0 < 16 by decide); omega
  simp [ccVals, hR, hc, Nat.mul_mod_right, Nat.mul_div_cancel_left c (show 0 < 16 by decide)]

theorem zc_cc {c : Nat} (hc : c < n) (k : Nat) (hk1 : 96 ≤ k) (hk : k < 128) :
    zc m n pub w (16 * c + 0) (bitCol "cc" k) = bi (((ctrBlock [] (c + 2)).getD (k / 8) 0).testBit (k % 8)) := by
  have hcol := ctrCol_cc n (k - 96) (by omega)
  rw [show 96 + (k - 96) = k by omega] at hcol
  have h : evalEmitColAt (d := aes128GcmPtDescriptor m n) pub w (ctrTable n) (16 * c + 0) (bitCol "cc" k) =
      Fp61.ofNat (((ctrBlock [] (c + 2)).getD (k / 8) 0).testBit (k % 8)).toNat := by
    unfold evalEmitColAt; rw [hcol]; simp only [ccVals_get n hc k]
  rw [zc, rowZ_of_eq h (by cases ((ctrBlock [] (c + 2)).getD (k / 8) 0).testBit (k % 8) <;> decide)]
  rfl

theorem zk_idx (j : Nat) (hj : j < 16) : zk m n pub w j "idx" = (j : Int) :=
  rowZ_index pub w rkCol_idx (by omega)

theorem zx_x (j : Nat) (hj : j < 256) : zx m n pub w j "x" = (j : Int) :=
  rowZ_index pub w csbCol_x (by omega)

theorem zx_s (j : Nat) (hj : j < 256) : zx m n pub w j "s" = (sbox j : Int) := by
  have h : evalEmitColAt (d := aes128GcmPtDescriptor m n) pub w csbTable j "s" = Fp61.ofNat (sbox j) := by
    unfold evalEmitColAt; rw [csbCol_s]; dsimp only; rw [sboxTable_getD j hj]
  exact rowZ_of_eq h (Nat.lt_trans (sbox_lt j) (by decide))

theorem zc_pub {f : String} (hf : f ∈ ["cx", "cm", "dm", "dp"]) (i : Nat) (hi : i < 16) (r : Nat) :
    evalEmitColAt (d := aes128GcmPtDescriptor m n) pub w (ctrTable n) r (bitCol f i) = pub "ctr" (bitCol f i) r :=
  rowZ_pub pub w (ctrCol_pub n hf i hi)

end Tables

/-! ## Public columns of `ctr` -/

/-- The public IV on row `16 c` of every block: bit `k % 8` of byte `k / 8`. -/
def CtrIvEncoded (n : Nat) (pub : TableAssignment) (iv : List Nat) : Prop :=
  ∀ c < n, ∀ k < 96,
    pub "ctr" (bitCol "iv" k) (16 * c + 0) = Fp61.ofNat ((iv.getD (k / 8) 0).testBit (k % 8)).toNat

/-- The ciphertext on row `16 c + 10`: byte `i` of block `c` and `1` exactly where it exists. -/
def CtEncoded (n : Nat) (pub : TableAssignment) (ct : List Nat) : Prop :=
  ∀ c < n, ∀ i < 16,
    pub "ctr" (bitCol "cx" i) (16 * c + 10) = Fp61.ofNat (ct.getD (16 * c + i) 0) ∧
    pub "ctr" (bitCol "cm" i) (16 * c + 10) = Fp61.ofNat (if 16 * c + i < ct.length then 1 else 0)

/-- The disclosure on row `16 c + 10`: `disc[16 c + i] = some v` discloses plaintext byte
`16 c + i` as `v`; `dm` marks it and `dp` carries `v`. -/
def DiscEncoded (n : Nat) (pub : TableAssignment) (disc : List (Option Nat)) : Prop :=
  ∀ c < n, ∀ i < 16,
    pub "ctr" (bitCol "dm" i) (16 * c + 10) =
      Fp61.ofNat (if (disc.getD (16 * c + i) none).isSome then 1 else 0) ∧
    pub "ctr" (bitCol "dp" i) (16 * c + 10) = Fp61.ofNat ((disc.getD (16 * c + i) none).getD 0)

/-! ## Gates, bits and pulls -/

section Facts

variable {m n : Nat} {pub w : TableAssignment}

theorem ctrGate_row (hsat : Sat (aes128GcmPtDescriptor m n) pub w) {g : EmitPolyGate}
    (hg : g ∈ ctrGates) (ht : g.table = "ctr") (r : Nat) (hr : r < 1 <<< cLog n) :
    evalZ (zc m n pub w r) g.expr % (p61 : Int) = 0 :=
  polyGate_rowZ (t := ctrTable n) (by rw [ht]; exact findPt_ctr m n)
    (hsat.1 g (List.mem_append_right _ hg)) r hr

theorem mem_ctrBitCols {f : String} (hf : f ∈ ctrBitFams) {k : Nat} (hk : k < 128) :
    bitCol f k ∈ ctrBitCols :=
  List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩⟩

theorem mem_ctrGates_bool {c : String} (hc : c ∈ ctrBitCols) : mkBoolGate s!"cb_{c}" ctrT c ∈ ctrGates :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)))))

theorem mem_ctrGates_init {k : Nat} (hk : k < 128) : ctrInitGate k ∈ ctrGates :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)))))

theorem mem_ctrGates_round {g : EmitPolyGate} (hg : g ∈ ctrRoundGates) : g ∈ ctrGates :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hg)))

theorem mem_ctrGates_ct {i : Nat} (hi : i < 16) : ctrCtGate i ∈ ctrGates :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))

theorem mem_ctrGates_dp {i : Nat} (hi : i < 16) : ctrDpGate i ∈ ctrGates :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))

theorem mem_ctrGates_dx {i : Nat} (hi : i < 16) : ctrDxGate i ∈ ctrGates :=
  List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

theorem zc_bit (hsat : Sat (aes128GcmPtDescriptor m n) pub w) {c : String} (hc : c ∈ ctrBitCols)
    (r : Nat) (hr : r < 1 <<< cLog n) : zc m n pub w r c = 0 ∨ zc m n pub w r c = 1 :=
  bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _)
    (ctrGate_row hsat (mem_ctrGates_bool hc) rfl r hr)

/-- The bit a bit column of `ctr` holds on row `r`. -/
def cb (m n : Nat) (pub w : TableAssignment) (r : Nat) (c : String) : Bool := decide (zc m n pub w r c = 1)

/-- Byte `i` of the bit family `f` on row `r` of `ctr`. -/
def cByte (m n : Nat) (pub w : TableAssignment) (r : Nat) (f : String) (i : Nat) : Nat :=
  byteVal fun t => cb m n pub w r (bitCol f (8 * i + t))

/-- The block of the bit family `f` on row `r` of `ctr`. -/
def cBlk (m n : Nat) (pub w : TableAssignment) (r : Nat) (f : String) : List Nat := mkBlock (cByte m n pub w r f)

theorem cByte_lt (r : Nat) (f : String) (i : Nat) : cByte m n pub w r f i < 256 := byteVal_lt _

theorem cByte_testBit (r : Nat) (f : String) (i t : Nat) (ht : t < 8) :
    (cByte m n pub w r f i).testBit t = cb m n pub w r (bitCol f (8 * i + t)) := testBit_byteVal _ t ht

theorem cBlk_getD (r : Nat) (f : String) (i : Nat) (hi : i < 16) :
    (cBlk m n pub w r f).getD i 0 = cByte m n pub w r f i := mkBlock_getD _ i hi

theorem cBlk_lt (r : Nat) (f : String) : ∀ b ∈ cBlk m n pub w r f, b < 256 := by
  intro b hb
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
  exact cByte_lt _ _ _

theorem zc_cb (hsat : Sat (aes128GcmPtDescriptor m n) pub w) {c : String} (hc : c ∈ ctrBitCols)
    (r : Nat) (hr : r < 1 <<< cLog n) : zc m n pub w r c = bi (cb m n pub w r c) :=
  eq_bi (zc_bit hsat hc r hr)

theorem evalZ_cBit (hsat : Sat (aes128GcmPtDescriptor m n) pub w) {f : String} (hf : f ∈ ctrBitFams)
    {k : Nat} (hk : k < 128) (r : Nat) (hr : r < 1 <<< cLog n) :
    evalZ (zc m n pub w r) (bitE f k) = bi (cb m n pub w r (bitCol f k)) := by
  rw [evalZ_bitE]; exact zc_cb hsat (mem_ctrBitCols hf hk) r hr

theorem evalZ_cPack (hsat : Sat (aes128GcmPtDescriptor m n) pub w) {f : String} (hf : f ∈ ctrBitFams)
    {i : Nat} (hi : i < 16) (r : Nat) (hr : r < 1 <<< cLog n) :
    evalZ (zc m n pub w r) (packLE f i) = (cByte m n pub w r f i : Int) :=
  evalZ_packLE _ f i _ fun t ht => zc_cb hsat (mem_ctrBitCols hf (by omega)) r hr

theorem zc_lt (r : Nat) (c : String) : 0 ≤ zc m n pub w r c ∧ zc m n pub w r c < 2287828610704211969 :=
  ⟨rowZ_nonneg _ _ _ _ _, rowZ_lt _ _ _ _ _⟩

theorem zk_lt (r : Nat) (c : String) : 0 ≤ zk m n pub w r c ∧ zk m n pub w r c < 2287828610704211969 :=
  ⟨rowZ_nonneg _ _ _ _ _, rowZ_lt _ _ _ _ _⟩

theorem e_t : ("e" ++ "t" : String) = "et" := rfl
theorem e_d : ("e" ++ "d" : String) = "ed" := rfl
theorem e_o : ("e" ++ "o" : String) = "eo" := rfl

/-- Bit `t` of the S-box output at the ShiftRows position `q` rows below byte `i`. -/
theorem evalZ_cColBit (hsat : Sat (aes128GcmPtDescriptor m n) pub w) (i q t : Nat) (ht : t < 8) (r : Nat)
    (hr : r < 1 <<< cLog n) :
    evalZ (zc m n pub w r) (colBit "e" i q t) = bi ((cByte m n pub w r "et" (srIdx (colPos i q))).testBit t) := by
  rw [colBit, evalZ_bitE, cByte_testBit _ _ _ _ ht, e_t]
  exact zc_cb hsat (mem_ctrBitCols (f := "et") (by decide) (by have := srIdx_lt (colPos i q); omega)) r hr

/-- `ed = a_0 ⊕ a_1`, on every row. -/
theorem cd_bit (hsat : Sat (aes128GcmPtDescriptor m n) pub w) (r : Nat) (hr : r < 1 <<< cLog n)
    (i : Nat) (hi : i < 16) (t : Nat) (ht : t < 8) :
    cb m n pub w r (bitCol "ed" (8 * i + t)) =
      xorAll [(cByte m n pub w r "et" (srIdx (colPos i 0))).testBit t,
        (cByte m n pub w r "et" (srIdx (colPos i 1))).testBit t] := by
  have hg : { dGate "e" (8 * i + t) with name := s!"e_d{8 * i + t}", table := ctrT } ∈ ctrRoundGates :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨8 * i + t, List.mem_range.mpr (by omega), rfl⟩))
  have h : evalZ (zc m n pub w r) (dGate "e" (8 * i + t)).expr % (p61 : Int) = 0 :=
    ctrGate_row hsat (mem_ctrGates_round hg) rfl r hr
  simp only [dGate, div8 i t ht, mod8 i t ht, e_d] at h
  exact xorEq_bits _ (evalZ_cBit hsat (f := "ed") (by decide) (by omega) r hr)
    (.cons (evalZ_cColBit hsat i 0 t ht r hr) (.cons (evalZ_cColBit hsat i 1 t ht r hr) .nil)) h

/-- `eo = xtime(ed) ⊕ a_1 ⊕ a_2 ⊕ a_3 ⊕ k` on rounds `1 .. 9`. -/
theorem cmc_bit (hsat : Sat (aes128GcmPtDescriptor m n) pub w) {c r : Nat} (hc : c < n) (h1 : 1 ≤ r)
    (h2 : r ≤ 9) (i : Nat) (hi : i < 16) (t : Nat) (ht : t < 8) :
    cb m n pub w (16 * c + r) (bitCol "eo" (8 * i + t)) =
      xorAll ([(cByte m n pub w (16 * c + r) "et" (srIdx (colPos i 1))).testBit t,
          (cByte m n pub w (16 * c + r) "et" (srIdx (colPos i 2))).testBit t,
          (cByte m n pub w (16 * c + r) "et" (srIdx (colPos i 3))).testBit t,
          cb m n pub w (16 * c + r) (bitCol "k" (8 * i + t))] ++
        (if t = 0 then [] else [cb m n pub w (16 * c + r) (bitCol "ed" (8 * i + (t - 1)))]) ++
        (if t = 0 ∨ t = 1 ∨ t = 3 ∨ t = 4 then [cb m n pub w (16 * c + r) (bitCol "ed" (8 * i + 7))]
          else [])) := by
  have hR := blk_lt hc (show r < 16 by omega)
  have hg : { mcGate "e" (8 * i + t) with name := s!"e_mc{8 * i + t}", table := ctrT } ∈ ctrRoundGates :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨8 * i + t, List.mem_range.mpr (by omega), rfl⟩))
  have h : evalZ (zc m n pub w (16 * c + r)) (mcGate "e" (8 * i + t)).expr % (p61 : Int) = 0 :=
    ctrGate_row hsat (mem_ctrGates_round hg) rfl _ hR
  simp only [mcGate, mixIns, div8 i t ht, mod8 i t ht, e_d, e_o] at h
  have base := BitsAre.cons (evalZ_cColBit hsat i 1 t ht _ hR)
    (.cons (evalZ_cColBit hsat i 2 t ht _ hR) (.cons (evalZ_cColBit hsat i 3 t ht _ hR)
      (.cons (evalZ_cBit hsat (f := "k") (by decide) (k := 8 * i + t) (by omega) _ hR) .nil)))
  have dlo : t ≠ 0 → evalZ (zc m n pub w (16 * c + r)) (bitE "ed" (8 * i + (t - 1))) =
      bi (cb m n pub w (16 * c + r) (bitCol "ed" (8 * i + (t - 1)))) := fun _ =>
    evalZ_cBit hsat (f := "ed") (by decide) (by omega) _ hR
  have dhi := evalZ_cBit hsat (f := "ed") (by decide) (k := 8 * i + 7) (by omega) _ hR
  refine sel_xorEq_bits _ (zc_mc m n pub w hc h1 h2) (evalZ_cBit hsat (f := "eo") (by decide) (by omega) _ hR) ?_ h
  apply BitsAre.append (BitsAre.append base ?_) ?_
  · by_cases h0 : t = 0
    · simp only [h0, ↓reduceIte]; exact .nil
    · have hsub : 8 * i + t - 1 = 8 * i + (t - 1) := by omega
      simp only [h0, ↓reduceIte, hsub]; exact .cons (dlo h0) .nil
  · by_cases hc' : t = 0 ∨ t = 1 ∨ t = 3 ∨ t = 4
    · simp only [hc', ↓reduceIte]; exact .cons dhi .nil
    · simp only [hc', ↓reduceIte]; exact .nil

/-- `eo = a_0 ⊕ k` on round `10`. -/
theorem cfr_bit (hsat : Sat (aes128GcmPtDescriptor m n) pub w) {c : Nat} (hc : c < n)
    (i : Nat) (hi : i < 16) (t : Nat) (ht : t < 8) :
    cb m n pub w (16 * c + 10) (bitCol "eo" (8 * i + t)) =
      xorAll [(cByte m n pub w (16 * c + 10) "et" (srIdx (colPos i 0))).testBit t,
        cb m n pub w (16 * c + 10) (bitCol "k" (8 * i + t))] := by
  have hR := blk_lt hc (show 10 < 16 by decide)
  have hg : { frGate "e" (8 * i + t) with name := s!"e_fr{8 * i + t}", table := ctrT } ∈ ctrRoundGates :=
    List.mem_append_right _ (List.mem_map.mpr ⟨8 * i + t, List.mem_range.mpr (by omega), rfl⟩)
  have h : evalZ (zc m n pub w (16 * c + 10)) (frGate "e" (8 * i + t)).expr % (p61 : Int) = 0 :=
    ctrGate_row hsat (mem_ctrGates_round hg) rfl _ hR
  simp only [frGate, div8 i t ht, mod8 i t ht, e_o] at h
  exact sel_xorEq_bits _ (zc_fr m n pub w hc) (evalZ_cBit hsat (f := "eo") (by decide) (by omega) _ hR)
    (.cons (evalZ_cColBit hsat i 0 t ht _ hR)
      (.cons (evalZ_cBit hsat (f := "k") (by decide) (k := 8 * i + t) (by omega) _ hR) .nil)) h

theorem zc_iv {iv : List Nat} (hiv : CtrIvEncoded n pub iv) {c : Nat} (hc : c < n) (k : Nat) (hk : k < 96) :
    zc m n pub w (16 * c + 0) (bitCol "iv" k) = bi ((iv.getD (k / 8) 0).testBit (k % 8)) := by
  have h : evalEmitColAt (d := aes128GcmPtDescriptor m n) pub w (ctrTable n) (16 * c + 0) (bitCol "iv" k) =
      Fp61.ofNat ((iv.getD (k / 8) 0).testBit (k % 8)).toNat := by
    rw [rowZ_pub pub w (ctrCol_iv n k hk)]; exact hiv c hc k hk
  rw [zc, rowZ_of_eq h (by cases (iv.getD (k / 8) 0).testBit (k % 8) <;> decide)]
  rfl

/-- `eo = ctrBlock iv (c + 2) ⊕ k` on row `16 c`, bit by bit. -/
theorem cinit_bit (hsat : Sat (aes128GcmPtDescriptor m n) pub w) {iv : List Nat} (hiv : CtrIvEncoded n pub iv)
    {c : Nat} (hc : c < n) (k : Nat) (hk : k < 128) :
    cb m n pub w (16 * c + 0) (bitCol "eo" k) =
      if k < 96 then xorAll [(iv.getD (k / 8) 0).testBit (k % 8), cb m n pub w (16 * c + 0) (bitCol "k" k)]
      else xorAll [((ctrBlock [] (c + 2)).getD (k / 8) 0).testBit (k % 8),
        cb m n pub w (16 * c + 0) (bitCol "k" k)] := by
  have hR := blk_lt hc (show 0 < 16 by decide)
  have h := ctrGate_row hsat (mem_ctrGates_init hk) rfl _ hR
  have hkb := evalZ_cBit hsat (f := "k") (by decide) hk _ hR
  have heo := evalZ_cBit hsat (f := "eo") (by decide) hk _ hR
  have hci := zc_ci m n pub w hc
  simp only [ctrInitGate] at h
  by_cases h96 : k < 96
  · simp only [ctrInIns, h96, ↓reduceIte] at h ⊢
    have hivb : evalZ (zc m n pub w (16 * c + 0)) (bitE "iv" k) = bi ((iv.getD (k / 8) 0).testBit (k % 8)) := by
      rw [evalZ_bitE]; exact zc_iv hiv hc k h96
    exact sel_xorEq_bits _ hci heo (.cons hivb (.cons hkb .nil)) h
  · simp only [ctrInIns, h96, ↓reduceIte] at h ⊢
    have hcc : evalZ (zc m n pub w (16 * c + 0)) (bitE "cc" k) =
        bi (((ctrBlock [] (c + 2)).getD (k / 8) 0).testBit (k % 8)) := by
      rw [evalZ_bitE]; exact zc_cc m n pub w hc k (by omega) hk
    exact sel_xorEq_bits _ hci heo (.cons hcc (.cons hkb .nil)) h

/-- Byte `i` of the ciphertext, where it exists, is plaintext XOR state on row `16 c + 10`. -/
theorem ct_byte (hsat : Sat (aes128GcmPtDescriptor m n) pub w) {ct : List Nat} (hcx : CtEncoded n pub ct)
    (hctb : ∀ b ∈ ct, b < 256) {c : Nat} (hc : c < n) (i : Nat) (hi : i < 16) (hlen : 16 * c + i < ct.length) :
    ct.getD (16 * c + i) 0 = cByte m n pub w (16 * c + 10) "pt" i ^^^ cByte m n pub w (16 * c + 10) "eo" i := by
  have hR := blk_lt hc (show 10 < 16 by decide)
  have h := ctrGate_row hsat (mem_ctrGates_ct hi) rfl _ hR
  have hlt : ct.getD (16 * c + i) 0 < 256 := by
    rw [List.getD_eq_getElem?_getD]
    cases hx : ct[16 * c + i]? with
    | none => decide
    | some x => exact hctb x (List.mem_of_getElem? hx)
  have hcxz : zc m n pub w (16 * c + 10) (bitCol "cx" i) = (ct.getD (16 * c + i) 0 : Int) := by
    have e : evalEmitColAt (d := aes128GcmPtDescriptor m n) pub w (ctrTable n) (16 * c + 10) (bitCol "cx" i) =
        Fp61.ofNat (ct.getD (16 * c + i) 0) := by
      rw [zc_pub m n pub w (f := "cx") (by decide) i hi]; exact (hcx c hc i hi).1
    exact rowZ_of_eq e (by unfold p61; omega)
  have hcmz : zc m n pub w (16 * c + 10) (bitCol "cm" i) = 1 := by
    have e : evalEmitColAt (d := aes128GcmPtDescriptor m n) pub w (ctrTable n) (16 * c + 10) (bitCol "cm" i) =
        Fp61.ofNat 1 := by
      rw [zc_pub m n pub w (f := "cm") (by decide) i hi, (hcx c hc i hi).2]; simp only [hlen, ↓reduceIte]
    exact rowZ_of_eq e (by decide)
  simp only [ctrCtGate, evalZ_sel, zc_fr m n pub w hc, Int.one_mul, evalZ, evalZMul, hcmz, hcxz,
    Int.mul_one] at h
  rw [evalZ_byteLE (zc m n pub w (16 * c + 10)) _
    (fun t => cb m n pub w (16 * c + 10) (bitCol "pt" (8 * i + t)) ^^ cb m n pub w (16 * c + 10) (bitCol "eo" (8 * i + t)))
    (fun t ht => evalZ_xor2E _ (evalZ_cBit hsat (f := "pt") (by decide) (by omega) _ hR)
      (evalZ_cBit hsat (f := "eo") (by decide) (by omega) _ hR))] at h
  have hb := byteVal_lt (fun t => cb m n pub w (16 * c + 10) (bitCol "pt" (8 * i + t)) ^^
    cb m n pub w (16 * c + 10) (bitCol "eo" (8 * i + t)))
  rw [p61_cast] at h
  have e : ct.getD (16 * c + i) 0 = byteVal (fun t => cb m n pub w (16 * c + 10) (bitCol "pt" (8 * i + t)) ^^
      cb m n pub w (16 * c + 10) (bitCol "eo" (8 * i + t))) := by omega
  rw [e]
  exact (eq_byteVal (xor_lt256 (cByte_lt _ _ _) (cByte_lt _ _ _)) fun t ht => by
    rw [Nat.testBit_xor, cByte_testBit _ _ _ _ ht, cByte_testBit _ _ _ _ ht]).symm

/-- A disclosed byte is the committed plaintext byte on row `16 c + 10`. -/
theorem dp_byte (hsat : Sat (aes128GcmPtDescriptor m n) pub w) {disc : List (Option Nat)}
    (hd : DiscEncoded n pub disc) {c : Nat} (hc : c < n) (i : Nat) (hi : i < 16) {v : Nat}
    (hv : disc.getD (16 * c + i) none = some v) (hv256 : v < 256) :
    v = cByte m n pub w (16 * c + 10) "pt" i := by
  have hR := blk_lt hc (show 10 < 16 by decide)
  have h := ctrGate_row hsat (mem_ctrGates_dp hi) rfl _ hR
  have hdpz : zc m n pub w (16 * c + 10) (bitCol "dp" i) = (v : Int) := by
    have e : evalEmitColAt (d := aes128GcmPtDescriptor m n) pub w (ctrTable n) (16 * c + 10) (bitCol "dp" i) =
        Fp61.ofNat v := by
      rw [zc_pub m n pub w (f := "dp") (by decide) i hi, (hd c hc i hi).2, hv]; rfl
    exact rowZ_of_eq e (by unfold p61; omega)
  have hdmz : zc m n pub w (16 * c + 10) (bitCol "dm" i) = 1 := by
    have e : evalEmitColAt (d := aes128GcmPtDescriptor m n) pub w (ctrTable n) (16 * c + 10) (bitCol "dm" i) =
        Fp61.ofNat 1 := by
      rw [zc_pub m n pub w (f := "dm") (by decide) i hi, (hd c hc i hi).1, hv]; rfl
    exact rowZ_of_eq e (by decide)
  simp only [ctrDpGate, evalZ_sel, zc_fr m n pub w hc, Int.one_mul, evalZ, evalZMul, hdmz, hdpz,
    Int.mul_one, evalZ_cPack hsat (f := "pt") (by decide) hi _ hR, p61_cast] at h
  have := cByte_lt (m := m) (n := n) (pub := pub) (w := w) (16 * c + 10) "pt" i
  omega

/-- A disclosed position of block `c` is a position of the ciphertext (`c_dx`). -/
theorem disc_in_ct (hsat : Sat (aes128GcmPtDescriptor m n) pub w) {ct : List Nat} (hcx : CtEncoded n pub ct)
    {disc : List (Option Nat)} (hd : DiscEncoded n pub disc) {c : Nat} (hc : c < n) (i : Nat) (hi : i < 16)
    {v : Nat} (hv : disc.getD (16 * c + i) none = some v) : 16 * c + i < ct.length := by
  have hR := blk_lt hc (show 10 < 16 by decide)
  have h := ctrGate_row hsat (mem_ctrGates_dx hi) rfl _ hR
  have hdmz : zc m n pub w (16 * c + 10) (bitCol "dm" i) = 1 := by
    have e : evalEmitColAt (d := aes128GcmPtDescriptor m n) pub w (ctrTable n) (16 * c + 10) (bitCol "dm" i) =
        Fp61.ofNat 1 := by
      rw [zc_pub m n pub w (f := "dm") (by decide) i hi, (hd c hc i hi).1, hv]; rfl
    exact rowZ_of_eq e (by decide)
  by_cases hlen : 16 * c + i < ct.length
  · exact hlen
  · have hcmz : zc m n pub w (16 * c + 10) (bitCol "cm" i) = 0 := by
      have e : evalEmitColAt (d := aes128GcmPtDescriptor m n) pub w (ctrTable n) (16 * c + 10) (bitCol "cm" i) =
          Fp61.ofNat 0 := by
        rw [zc_pub m n pub w (f := "cm") (by decide) i hi, (hcx c hc i hi).2]; simp only [hlen, ↓reduceIte]
      exact rowZ_of_eq e (by decide)
    simp only [ctrDxGate, evalZ_sel, zc_fr m n pub w hc, Int.one_mul, evalZ, evalZMul, hdmz, hcmz,
      p61_cast] at h
    omega

/-! ### Pulls -/

theorem pull_row_d {d : CanonicalDescriptor} (hsat : Sat d pub w) {p : EmitLogUpPull}
    (hp : p ∈ d.logupPulls) {src tgt : EmitTable}
    (hs : d.tables.find? (fun t => t.name == p.source) = some src)
    (ht : d.tables.find? (fun t => t.name == p.target) = some tgt)
    (hlt : 1 <<< src.logRows < p61) (r : Nat) (hr : r < 1 <<< src.logRows)
    (hsel : evalZ (rowZ (d := d) pub w src r) p.selector = 1)
    (hOne : p.extraSources = [] := by rfl) :
    ∃ j < 1 <<< tgt.logRows,
      p.targetTuple.map (fun e => ofInt (evalZ (rowZ (d := d) pub w tgt j) e)) =
        p.sourceTuple.map (fun e => ofInt (evalZ (rowZ (d := d) pub w src r) e)) := by
  have hact : evalEmitExpr (evalEmitColAt (d := d) pub w src r) p.selector = Fp61.ofNat 1 := by
    rw [evalEmitExpr_row, hsel]; exact (ofNat_eq_ofInt 1).symm
  obtain ⟨j, hj, he, _⟩ := logupPullSat_sound_row hs ht hlt (hsat.2.1 p hp) r hr hact hOne
  rw [evalEmitTuple_row, evalEmitTuple_row] at he
  exact ⟨j, hj, he⟩

/-- Every pull of the GCTR half has one source term. -/
theorem ctrPulls_one_source : ∀ p ∈ ctrPulls, p.extraSources = [] := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> rfl
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    rfl

theorem mem_ptPull {p : EmitLogUpPull} (h : p ∈ ctrPulls) : p ∈ (aes128GcmPtDescriptor m n).logupPulls :=
  List.mem_append_right _ h

theorem mem_ctrPulls_sb {i : Nat} (hi : i < 16) : ctrSbPull i ∈ ctrPulls :=
  List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

/-- Row `r ≤ 10` of `rk` holds round key `r` of `aes`. -/
theorem rk_row (hsat : Sat (aes128GcmPtDescriptor m n) pub w) (r : Nat) (hr : r ≤ 10) (i : Nat) (hi : i < 16) :
    zk m n pub w r (bitCol "rk" i) = (aByte m pub w r "k" i : Int) := by
  have hb := sat_base hsat
  have key : ∀ p ∈ ctrPulls, p.source = "aes" → p.target = "rk" → p.selector = .col (if r = 0 then "r0" else "rnd") →
      p.sourceTuple = .col "idx" :: bytesOf (packLE "k") → p.targetTuple = rkTuple →
      zk m n pub w r (bitCol "rk" i) = (aByte m pub w r "k" i : Int) := by
    intro p hp hps hpt hpsel hpst hptt
    obtain ⟨j, hj, he⟩ := pull_row_d hsat (mem_ptPull hp) (by rw [hps]; exact findPt_aes m n)
      (by rw [hpt]; exact findPt_rk m n) (by decide) r (by show r < 16; omega) (by
        rw [hpsel, evalZ_col]
        by_cases h0 : r = 0
        · subst h0; exact za_r0 m pub w
        · simp only [h0, ↓reduceIte]; exact za_rnd m pub w r (by omega) (by omega) hr)
      (ctrPulls_one_source p hp)
    have hj' : j < 16 := hj
    rw [hpst, hptt] at he
    have he' : ((EmitExpr.col "idx" :: bytesOf (byteE "rk")).map fun e => ofInt (evalZ (zk m n pub w j) e)) =
        (EmitExpr.col "idx" :: bytesOf (packLE "k")).map fun e => ofInt (evalZ (za m pub w r) e) := he
    obtain ⟨h0, hbs⟩ := tuple_bytes1 he'
    simp only [evalZ, zk_idx m n pub w j hj', za_idx m pub w r (by omega)] at h0
    have hjr : j = r := by
      have := ofInt_inj h0 (by omega) (by omega) (by omega) (by omega)
      omega
    subst hjr
    have e := hbs i hi
    simp only [evalZ_byteE, evalZ_aPack hb (f := "k") (by decide) hi j (by omega)] at e
    have l1 := aByte_lt (m := m) (pub := pub) (w := w) j "k" i
    have l2 := zk_lt (m := m) (n := n) (pub := pub) (w := w) j (bitCol "rk" i)
    exact ofInt_inj e l2.1 l2.2 (by omega) (by omega)
  by_cases h0 : r = 0
  · exact key rkFromKey (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl rfl
      (by simp only [h0, ↓reduceIte]; rfl) rfl rfl
  · exact key rkFromRounds (List.mem_append_left _ List.mem_cons_self) rfl rfl (by simp only [h0, ↓reduceIte]; rfl) rfl rfl

/-- `ctr_k`: the key of row `16 c + r` (`r ≤ 10`) is round key `r` of `aes`. -/
theorem ckey_row (hsat : Sat (aes128GcmPtDescriptor m n) pub w) (hn : n ≤ 2 ^ 20) {c r : Nat} (hc : c < n)
    (hr : r ≤ 10) (i : Nat) (hi : i < 16) :
    cByte m n pub w (16 * c + r) "k" i = aByte m pub w r "k" i := by
  have hR := blk_lt hc (show r < 16 by omega)
  obtain ⟨j, hj, he⟩ := pull_row_d hsat (p := ctrKey)
    (mem_ptPull (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    (findPt_ctr m n) (findPt_rk m n) (cRows_p61 n hn) _ hR (by
      rw [show ctrKey.selector = .col "act" from rfl, evalZ_col]; exact zc_act m n pub w hc hr)
  have hj' : j < 16 := hj
  have he' : ((EmitExpr.col "idx" :: bytesOf (byteE "rk")).map fun e => ofInt (evalZ (zk m n pub w j) e)) =
      (EmitExpr.col "rr" :: bytesOf (packLE "k")).map fun e => ofInt (evalZ (zc m n pub w (16 * c + r)) e) := he
  obtain ⟨h0, hbs⟩ := tuple_bytes1 he'
  simp only [evalZ, zk_idx m n pub w j hj', zc_rr m n pub w hc hr] at h0
  have hjr : j = r := by
    have := ofInt_inj h0 (by omega) (by omega) (by omega) (by omega)
    omega
  subst hjr
  have e := hbs i hi
  simp only [evalZ_byteE, evalZ_cPack hsat (f := "k") (by decide) hi _ hR, rk_row hsat j hr i hi] at e
  exact byte_int_eq (aByte_lt _ _ _) (cByte_lt _ _ _) e |>.symm

/-- `ctr_chain`: row `16 c + r` (`r = 1 .. 10`) reads the state row `16 c + r - 1` left. -/
theorem cchain_row (hsat : Sat (aes128GcmPtDescriptor m n) pub w) (hn : n ≤ 2 ^ 20) {c r : Nat} (hc : c < n)
    (h1 : 1 ≤ r) (h2 : r ≤ 10) (i : Nat) (hi : i < 16) :
    (cByte m n pub w (16 * c + (r - 1)) "eo" i : Int) = zc m n pub w (16 * c + r) (bitCol "es" i) := by
  have hR := blk_lt hc (show r < 16 by omega)
  have hR1 := blk_lt hc (show r - 1 < 16 by omega)
  obtain ⟨j, hj, he⟩ := pull_row_d hsat (p := ctrChain)
    (mem_ptPull (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))))
    (findPt_ctr m n) (findPt_ctr m n) (cRows_p61 n hn) _ hR (by
      rw [show ctrChain.selector = .col "rnd" from rfl, evalZ_col]; exact zc_rnd m n pub w hc h1 h2)
  have he' : ((EmitExpr.col "idx" :: bytesOf (packLE "eo")).map fun e => ofInt (evalZ (zc m n pub w j) e)) =
      (prevIdx :: bytesOf (byteE "es")).map fun e => ofInt (evalZ (zc m n pub w (16 * c + r)) e) := he
  obtain ⟨h0, hbs⟩ := tuple_bytes1 he'
  simp only [prevIdx, evalZ, zc_idx m n pub w hn j hj, zc_idx m n pub w hn _ hR] at h0
  have l1 := Nat.lt_of_lt_of_le hj (cRows_le n hn)
  have l2 := Nat.lt_of_lt_of_le hR (cRows_le n hn)
  have h24 : (2 : Nat) ^ 24 < 2287828610704211969 := by decide
  have hjr : j = 16 * c + (r - 1) := by
    have := ofInt_inj h0 (by omega) (by omega) (by omega) (by omega)
    omega
  subst hjr
  have e := hbs i hi
  simp only [evalZ_byteE, evalZ_cPack hsat (f := "eo") (by decide) hi _ hR1] at e
  have l3 := cByte_lt (m := m) (n := n) (pub := pub) (w := w) (16 * c + (r - 1)) "eo" i
  have l4 := zc_lt (m := m) (n := n) (pub := pub) (w := w) (16 * c + r) (bitCol "es" i)
  exact ofInt_inj e (by omega) (by omega) l4.1 l4.2

/-- The S-box pulls `sb_e`: on rounds `1 .. 10`, `et_i = sbox(es_i)`. -/
theorem csb_row (hsat : Sat (aes128GcmPtDescriptor m n) pub w) (hn : n ≤ 2 ^ 20) {c r : Nat} (hc : c < n)
    (h1 : 1 ≤ r) (h2 : r ≤ 10) (i : Nat) (hi : i < 16) :
    ∃ x : Nat, zc m n pub w (16 * c + r) (bitCol "es" i) = (x : Int) ∧
      cByte m n pub w (16 * c + r) "et" i = sbox x := by
  have hR := blk_lt hc (show r < 16 by omega)
  obtain ⟨j, hj, he⟩ := pull_row_d hsat (p := ctrSbPull i) (mem_ptPull (mem_ctrPulls_sb hi))
    (findPt_ctr m n) (findPt_csb m n) (cRows_p61 n hn) _ hR (by
      rw [show (ctrSbPull i).selector = .col "rnd" from rfl, evalZ_col]; exact zc_rnd m n pub w hc h1 h2)
  have hj' : j < 256 := hj
  have he' : ([EmitExpr.col "x", .col "s"].map fun e => ofInt (evalZ (zx m n pub w j) e)) =
      [EmitExpr.col (bitCol "es" i), packLE "et" i].map
        fun e => ofInt (evalZ (zc m n pub w (16 * c + r)) e) := he
  simp only [List.map_cons, List.map_nil, List.cons.injEq, evalZ_col, zx_x m n pub w j hj',
    zx_s m n pub w j hj', evalZ_cPack hsat (f := "et") (by decide) hi _ hR] at he'
  obtain ⟨hx, hs, -⟩ := he'
  refine ⟨j, ?_, byte_int_eq (cByte_lt _ _ _) (sbox_lt j) hs.symm⟩
  have := zc_lt (m := m) (n := n) (pub := pub) (w := w) (16 * c + r) (bitCol "es" i)
  exact (ofInt_inj hx (by omega) (by omega) (by omega) (by omega)).symm

end Facts

end Dsig.Emit.Aes128Gcm
