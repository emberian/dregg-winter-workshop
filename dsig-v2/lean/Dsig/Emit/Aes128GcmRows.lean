import Dsig.Emit.Aes128GcmBits
import Dsig.Ir.IntReflect

/-! # Row facts of a satisfying `aes128GcmDescriptor` assignment

What `Sat (aes128GcmDescriptor m) pub w` says about single rows, over `ℤ`: bit columns hold bits,
each XOR gate fixes its output bit (`xorEq_sound`), and each LogUp pull hands a row the tuple of
some target row, read back as equalities of small integers.
-/

namespace Dsig.Emit.Aes128Gcm

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect Dsig.Emit.RealCrypto

set_option autoImplicit false

/-! ## Bits as integers -/

/-- A bit as an integer. -/
def bi (b : Bool) : Int := (b.toNat : Int)

theorem bi_false : bi false = 0 := rfl
theorem bi_true : bi true = 1 := rfl

theorem eq_bi {z : Int} (h : z = 0 ∨ z = 1) : z = bi (decide (z = 1)) := by
  rcases h with h | h <;> subst h <;> rfl

def xorAll : List Bool → Bool
  | [] => false
  | b :: bs => b ^^ xorAll bs

theorem byteVal_int (f : Nat → Bool) :
    ((byteVal f : Nat) : Int) = bi (f 0) + 2 * bi (f 1) + 4 * bi (f 2) + 8 * bi (f 3) +
      16 * bi (f 4) + 32 * bi (f 5) + 64 * bi (f 6) + 128 * bi (f 7) := by
  rw [byteVal_eq]; simp only [bi]; omega

theorem ofInt_inj {a b : Int} (h : ofInt a = ofInt b) (ha0 : 0 ≤ a) (ha : a < 2287828610704211969)
    (hb0 : 0 ≤ b) (hb : b < 2287828610704211969) : a = b :=
  eq_of_emod_eq ((ofInt_eq_iff a b).mp h) (by omega) (by omega)

/-! ## Integer evaluation of the expression helpers -/

section Eval

variable (env : String → Int)

theorem evalZ_col (c : String) : evalZ env (.col c) = env c := by rw [evalZ]

theorem evalZ_bitE (w : String) (n : Nat) : evalZ env (bitE w n) = env (bitCol w n) := by
  rw [bitE, evalZ]

theorem evalZ_byteE (w : String) (n : Nat) : evalZ env (byteE w n) = env (bitCol w n) := by
  rw [byteE, evalZ]

theorem evalZ_sgnE (e : EmitExpr) : evalZ env (sgnE e) = 1 - 2 * evalZ env e := by
  simp only [sgnE, evalZ, evalZMul]
  omega

theorem evalZ_sel (s : String) (e : EmitExpr) : evalZ env (sel s e) = env s * evalZ env e := by
  simp only [sel, evalZ, evalZMul, Int.mul_one]

theorem evalZ_xor2E {x y : EmitExpr} {a b : Bool} (hx : evalZ env x = bi a)
    (hy : evalZ env y = bi b) : evalZ env (xor2E x y) = bi (a ^^ b) := by
  simp only [xor2E, evalZ, evalZAdd, evalZMul, hx, hy]
  cases a <;> cases b <;> decide

theorem evalZ_and {x y : EmitExpr} {a b : Bool} (hx : evalZ env x = bi a)
    (hy : evalZ env y = bi b) : evalZ env (.mul [x, y]) = bi (a && b) := by
  simp only [evalZ, evalZMul, hx, hy]
  cases a <;> cases b <;> decide

theorem evalZ_byteLE (g : Nat → EmitExpr) (b : Nat → Bool) (h : ∀ t < 8, evalZ env (g t) = bi (b t)) :
    evalZ env (byteLE g) = ((byteVal b : Nat) : Int) := by
  rw [byteVal_int, ← h 0 (by decide), ← h 1 (by decide), ← h 2 (by decide), ← h 3 (by decide),
    ← h 4 (by decide), ← h 5 (by decide), ← h 6 (by decide), ← h 7 (by decide)]
  simp only [byteLE, range8, List.map_cons, List.map_nil, scaled, evalZ, evalZAdd, evalZMul,
    ↓reduceIte, Nat.reducePow, Nat.succ_ne_zero, Int.mul_one]
  omega

theorem evalZ_packLE (f : String) (i : Nat) (b : Nat → Bool)
    (h : ∀ t < 8, env (bitCol f (8 * i + t)) = bi (b t)) :
    evalZ env (packLE f i) = ((byteVal b : Nat) : Int) :=
  evalZ_byteLE env _ b fun t ht => by rw [evalZ_bitE]; exact h t ht

theorem evalZ_packBE (f : String) (i : Nat) (b : Nat → Bool)
    (h : ∀ t < 8, env (bitCol f (8 * i + (7 - t))) = bi (b t)) :
    evalZ env (packBE f i) = ((byteVal b : Nat) : Int) :=
  evalZ_byteLE env _ b fun t ht => by rw [evalZ_bitE]; exact h t ht

theorem evalZ_prodE (xs : List EmitExpr) : evalZ env (prodE xs) = evalZMul env xs := by
  unfold prodE
  split
  · simp only [evalZMul, Int.mul_one]
  · rw [evalZ]

/-- The bits a list of bit-valued expressions takes. -/
def bitsOf (l : List EmitExpr) : List Bool := l.map fun e => decide (evalZ env e = 1)

theorem evalZMul_sgn (l : List EmitExpr) (hl : ∀ e ∈ l, evalZ env e = 0 ∨ evalZ env e = 1) :
    evalZMul env (l.map sgnE) = 1 - 2 * bi (xorAll (bitsOf env l)) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have he := hl e List.mem_cons_self
    have ih' := ih fun e' he' => hl e' (List.mem_cons_of_mem _ he')
    rw [List.map_cons, evalZMul, evalZ_sgnE, ih']
    simp only [bitsOf, List.map_cons, xorAll]
    generalize xorAll (List.map (fun e => decide (evalZ env e = 1)) l) = X
    rcases he with h | h <;> rw [h] <;> cases X <;> decide

/-- A satisfied XOR gate on bits fixes its output bit. -/
theorem xorEq_sound (out : EmitExpr) (l : List EmitExpr)
    (hl : ∀ e ∈ l, evalZ env e = 0 ∨ evalZ env e = 1)
    (ho : evalZ env out = 0 ∨ evalZ env out = 1)
    (h : evalZ env (xorEq out l) % (p61 : Int) = 0) :
    evalZ env out = bi (xorAll (bitsOf env l)) := by
  rw [xorEq, evalZ, evalZ_sgnE, evalZ_prodE, evalZMul_sgn env l hl, p61_cast] at h
  generalize xorAll (bitsOf env l) = X at h ⊢
  rcases ho with h1 | h1 <;> rw [h1] at h ⊢ <;> cases X <;> simp only [bi_false, bi_true] at h ⊢ <;>
    omega

theorem sel_xorEq_sound (s : String) (out : EmitExpr) (l : List EmitExpr) (hs : env s = 1)
    (hl : ∀ e ∈ l, evalZ env e = 0 ∨ evalZ env e = 1)
    (ho : evalZ env out = 0 ∨ evalZ env out = 1)
    (h : evalZ env (sel s (xorEq out l)) % (p61 : Int) = 0) :
    evalZ env out = bi (xorAll (bitsOf env l)) := by
  rw [evalZ_sel, hs, Int.one_mul] at h
  exact xorEq_sound env out l hl ho h

end Eval

/-! ## The tables -/

section Tables

variable (m : Nat) (pub w : TableAssignment)

/-- Row `r` of `aes` over the integers. -/
abbrev za (r : Nat) : String → Int := rowZ (d := aes128GcmDescriptor m) pub w aesTable r
/-- Row `r` of `sbox`. -/
abbrev zs (r : Nat) : String → Int := rowZ (d := aes128GcmDescriptor m) pub w sbTable r
/-- Row `r` of `gh`. -/
abbrev zg (r : Nat) : String → Int := rowZ (d := aes128GcmDescriptor m) pub w (ghTable m) r

theorem find_aes : (aes128GcmDescriptor m).tables.find? (fun t => t.name == "aes") = some aesTable :=
  rfl
theorem find_sb : (aes128GcmDescriptor m).tables.find? (fun t => t.name == "sbox") = some sbTable :=
  rfl
theorem find_gh : (aes128GcmDescriptor m).tables.find? (fun t => t.name == "gh") = some (ghTable m) :=
  rfl

theorem rowZ_of_eq {d : CanonicalDescriptor} {pub w : TableAssignment} {t : EmitTable} {r : Nat}
    {c : String} {n : Nat} (h : evalEmitColAt (d := d) pub w t r c = Fp61.ofNat n) (hn : n < p61) :
    rowZ (d := d) pub w t r c = (n : Int) := by
  unfold rowZ
  rw [h]
  show ((n % p61 : Nat) : Int) = _
  rw [Nat.mod_eq_of_lt hn]

theorem p61_gt : 2 ^ 40 < p61 := by decide

theorem mask_get (T : Nat) (p : Nat → Bool) (r : Nat) (hr : r < T) :
    (mask T p)[r]?.getD 0 = if p r then 1 else 0 := by
  simp [mask, hr]

theorem rowZ_mask {d : CanonicalDescriptor} {t : EmitTable} {r T : Nat} {c : String}
    {p : Nat → Bool} (hc : t.columns.find? (fun x => x.name == c) = some (.preprocessedValues c (mask T p)))
    (hr : r < T) : rowZ (d := d) pub w t r c = if p r then 1 else 0 := by
  have h : evalEmitColAt (d := d) pub w t r c = Fp61.ofNat (if p r then 1 else 0) := by
    unfold evalEmitColAt; rw [hc]; simp only [mask_get T p r hr]
  rw [rowZ_of_eq h (by split <;> decide)]
  split <;> rfl

theorem rowZ_index {d : CanonicalDescriptor} {t : EmitTable} {r : Nat} {c : String}
    (hc : t.columns.find? (fun x => x.name == c) = some (.preprocessedIndex c)) (hr : r < 2 ^ 40) :
    rowZ (d := d) pub w t r c = (r : Int) := by
  have h : evalEmitColAt (d := d) pub w t r c = Fp61.ofNat r := by
    unfold evalEmitColAt; rw [hc]
  exact rowZ_of_eq h (Nat.lt_trans hr p61_gt)

theorem rowZ_pub {d : CanonicalDescriptor} {t : EmitTable} {r : Nat} {c : String}
    (hc : t.columns.find? (fun x => x.name == c) = some (.pubCol c)) :
    evalEmitColAt (d := d) pub w t r c = pub t.name c r := by
  unfold evalEmitColAt; rw [hc]

/-! ### Column lookups -/

set_option maxRecDepth 100000 in
theorem aesCol_idx : aesColumns.find? (fun x => x.name == "idx") = some (.preprocessedIndex "idx") := by
  decide
set_option maxRecDepth 100000 in
theorem aesCol_rnd : aesColumns.find? (fun x => x.name == "rnd") =
    some (.preprocessedValues "rnd" (mask 16 fun r => 1 ≤ r && r ≤ 10)) := by decide
set_option maxRecDepth 100000 in
theorem aesCol_mc : aesColumns.find? (fun x => x.name == "mc") =
    some (.preprocessedValues "mc" (mask 16 fun r => 1 ≤ r && r ≤ 9)) := by decide
set_option maxRecDepth 100000 in
theorem aesCol_fr : aesColumns.find? (fun x => x.name == "fr") =
    some (.preprocessedValues "fr" (mask 16 (· == 10))) := by decide
set_option maxRecDepth 100000 in
theorem aesCol_r0 : aesColumns.find? (fun x => x.name == "r0") =
    some (.preprocessedValues "r0" (mask 16 (· == 0))) := by decide
set_option maxRecDepth 100000 in
theorem aesCol_fin : aesColumns.find? (fun x => x.name == "fin") =
    some (.preprocessedValues "fin" (mask 16 (· == 11))) := by decide
set_option maxRecDepth 100000 in
theorem aesCol_rc : ∀ t < 8, aesColumns.find? (fun c => c.name == bitCol "rc" t) =
    some (.preprocessedValues (bitCol "rc" t) (rcVals t)) := by decide
set_option maxRecDepth 100000 in
theorem aesCol_iv : ∀ n < 96, aesColumns.find? (fun c => c.name == bitCol "iv" n) =
    some (.pubCol (bitCol "iv" n)) := by decide
set_option maxRecDepth 100000 in
theorem aesCol_tag : ∀ i < 16, aesColumns.find? (fun c => c.name == bitCol "tag" i) =
    some (.pubCol (bitCol "tag" i)) := by decide

theorem sbCol_x : sbTable.columns.find? (fun x => x.name == "x") = some (.preprocessedIndex "x") := rfl
theorem sbCol_s : sbTable.columns.find? (fun x => x.name == "s") =
    some (.preprocessedValues "s" sboxTable) := rfl

theorem ghCol_idx : (ghTable m).columns.find? (fun x => x.name == "idx") =
    some (.preprocessedIndex "idx") := rfl
theorem ghCol_mid : (ghTable m).columns.find? (fun x => x.name == "mid") =
    some (.preprocessedValues "mid" (mask (1 <<< ghLog m) fun r => r < 128 * m && r % 128 != 0)) := rfl
theorem ghCol_first : (ghTable m).columns.find? (fun x => x.name == "first") =
    some (.preprocessedValues "first" (mask (1 <<< ghLog m) fun r => r < 128 * m && r % 128 == 0)) := rfl
theorem ghCol_nb : (ghTable m).columns.find? (fun x => x.name == "nb") =
    some (.preprocessedValues "nb"
      (mask (1 <<< ghLog m) fun r => 128 ≤ r && r < 128 * m && r % 128 == 0)) := rfl
theorem ghCol_f0 : (ghTable m).columns.find? (fun x => x.name == "f0") =
    some (.preprocessedValues "f0" (mask (1 <<< ghLog m) (· == 0))) := rfl
theorem ghCol_xb : (ghTable m).columns.find? (fun x => x.name == "xb") = some (.pubCol "xb") := rfl

/-! ### Preprocessed values -/

theorem za_idx (r : Nat) (hr : r < 16) : za m pub w r "idx" = (r : Int) :=
  rowZ_index pub w aesCol_idx (by omega)

theorem za_rnd (r : Nat) (hr : r < 16) (h1 : 1 ≤ r) (h2 : r ≤ 10) : za m pub w r "rnd" = 1 := by
  rw [za, rowZ_mask pub w aesCol_rnd hr]; simp [h1, h2]

theorem za_mc (r : Nat) (hr : r < 16) (h1 : 1 ≤ r) (h2 : r ≤ 9) : za m pub w r "mc" = 1 := by
  rw [za, rowZ_mask pub w aesCol_mc hr]; simp [h1, h2]

theorem za_fr : za m pub w 10 "fr" = 1 := by rw [za, rowZ_mask pub w aesCol_fr (by decide)]; rfl
theorem za_r0 : za m pub w 0 "r0" = 1 := by rw [za, rowZ_mask pub w aesCol_r0 (by decide)]; rfl
theorem za_fin : za m pub w 11 "fin" = 1 := by rw [za, rowZ_mask pub w aesCol_fin (by decide)]; rfl

theorem rcVals_getD (t r : Nat) (hr : r < 16) (h1 : 1 ≤ r) (h2 : r ≤ 10) :
    (rcVals t)[r]?.getD 0 = ((rcon (r - 1)).testBit t).toNat := by
  simp [rcVals, hr, h1, h2]

theorem za_rc (t : Nat) (ht : t < 8) (r : Nat) (hr : r < 16) (h1 : 1 ≤ r) (h2 : r ≤ 10) :
    za m pub w r (bitCol "rc" t) = bi ((rcon (r - 1)).testBit t) := by
  have h : evalEmitColAt (d := aes128GcmDescriptor m) pub w aesTable r (bitCol "rc" t) =
      Fp61.ofNat ((rcon (r - 1)).testBit t).toNat := by
    unfold evalEmitColAt
    rw [show aesTable.columns = aesColumns from rfl, aesCol_rc t ht]
    simp only [rcVals_getD t r hr h1 h2]
  rw [za, rowZ_of_eq h (by cases (rcon (r - 1)).testBit t <;> decide)]
  rfl

theorem zs_x (j : Nat) (hj : j < 256) : zs m pub w j "x" = (j : Int) :=
  rowZ_index pub w sbCol_x (by omega)

theorem zs_s (j : Nat) (hj : j < 256) : zs m pub w j "s" = (sbox j : Int) := by
  have h : evalEmitColAt (d := aes128GcmDescriptor m) pub w sbTable j "s" = Fp61.ofNat (sbox j) := by
    unfold evalEmitColAt; rw [sbCol_s]; dsimp only; rw [sboxTable_getD j hj]
  exact rowZ_of_eq h (Nat.lt_trans (sbox_lt j) (by decide))

end Tables

/-! ## Gates, bits and pulls -/

section Facts

variable {m : Nat} {pub w : TableAssignment}

theorem decide_bi (b : Bool) : decide (bi b = 1) = b := by cases b <;> rfl

theorem bi_inj {a b : Bool} (h : bi a = bi b) : a = b := by
  rw [← decide_bi a, ← decide_bi b, h]

theorem bi_bit (b : Bool) : bi b = 0 ∨ bi b = 1 := by cases b <;> decide

/-- The expressions `l` take the bit values `bs`. -/
inductive BitsAre (env : String → Int) : List EmitExpr → List Bool → Prop
  | nil : BitsAre env [] []
  | cons {e : EmitExpr} {l : List EmitExpr} {b : Bool} {bs : List Bool} :
      evalZ env e = bi b → BitsAre env l bs → BitsAre env (e :: l) (b :: bs)

theorem BitsAre.append {env : String → Int} :
    ∀ {l1 l2 : List EmitExpr} {b1 b2 : List Bool}, BitsAre env l1 b1 → BitsAre env l2 b2 →
      BitsAre env (l1 ++ l2) (b1 ++ b2)
  | _, _, _, _, .nil, h2 => h2
  | _, _, _, _, .cons h hs, h2 => .cons h (hs.append h2)

theorem bitsOf_forall₂ (env : String → Int) :
    ∀ {l : List EmitExpr} {bs : List Bool}, BitsAre env l bs →
      bitsOf env l = bs ∧ ∀ e ∈ l, evalZ env e = 0 ∨ evalZ env e = 1
  | [], [], .nil => ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
  | e :: l, b :: bs, .cons h hs => by
    obtain ⟨h1, h2⟩ := bitsOf_forall₂ env hs
    refine ⟨?_, fun e' he' => ?_⟩
    · simp only [bitsOf, List.map_cons] at h1 ⊢
      rw [h, decide_bi, h1]
    · rcases List.mem_cons.mp he' with rfl | he'
      · rw [h]; exact bi_bit b
      · exact h2 e' he'

/-- An XOR gate on bits, as an equation between bits. -/
theorem xorEq_bits (env : String → Int) {out : EmitExpr} {o : Bool} (ho : evalZ env out = bi o)
    {l : List EmitExpr} {bs : List Bool} (hl : BitsAre env l bs)
    (h : evalZ env (xorEq out l) % (p61 : Int) = 0) : o = xorAll bs := by
  obtain ⟨h1, h2⟩ := bitsOf_forall₂ env hl
  have := xorEq_sound env out l h2 (by rw [ho]; exact bi_bit o) h
  rw [ho, h1] at this
  exact bi_inj this

theorem sel_xorEq_bits (env : String → Int) {s : String} (hs : env s = 1) {out : EmitExpr} {o : Bool}
    (ho : evalZ env out = bi o) {l : List EmitExpr} {bs : List Bool}
    (hl : BitsAre env l bs)
    (h : evalZ env (sel s (xorEq out l)) % (p61 : Int) = 0) : o = xorAll bs := by
  rw [evalZ_sel, hs, Int.one_mul] at h
  exact xorEq_bits env ho hl h

/-! ### Membership -/

theorem mem_aesGates_bool {c : String} (hc : c ∈ aesBitCols) :
    mkBoolGate s!"ab_{c}" aesT c ∈ aesGates :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩))))))

theorem mem_aesGates_key {n : Nat} (hn : n < 128) : keyGate n ∈ aesGates :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩))))))

theorem mem_aesGates_hInit {n : Nat} (hn : n < 128) : hInitGate n ∈ aesGates :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩)))))

theorem mem_aesGates_jInit {n : Nat} (hn : n < 128) : jInitGate n ∈ aesGates :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩))))

theorem mem_blockGates {p : String} {g : EmitPolyGate} (h : g ∈ blockGates p) (hp : p = "h" ∨ p = "j") :
    g ∈ aesGates := by
  rcases hp with rfl | rfl
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  · exact List.mem_append_left _ (List.mem_append_right _ h)

theorem mem_blockGates_d (p : String) {n : Nat} (hn : n < 128) : dGate p n ∈ blockGates p :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩))

theorem mem_blockGates_mc (p : String) {n : Nat} (hn : n < 128) : mcGate p n ∈ blockGates p :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩))

theorem mem_blockGates_fr (p : String) {n : Nat} (hn : n < 128) : frGate p n ∈ blockGates p :=
  List.mem_append_right _ (List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩)

theorem mem_aesGates_tag {i : Nat} (hi : i < 16) : tagGate i ∈ aesGates :=
  List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

theorem mem_aesBitCols {f : String} (hf : f ∈ aesBitFams) {n : Nat} (hn : n < 128) :
    bitCol f n ∈ aesBitCols :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩⟩)

theorem mem_aesBitCols_g {n : Nat} (hn : n < 32) : bitCol "g" n ∈ aesBitCols :=
  List.mem_append_right _ (List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩)

/-! ### The `aes` rows -/

theorem aesGate_row (hsat : Sat (aes128GcmDescriptor m) pub w) {g : EmitPolyGate}
    (hg : g ∈ aesGates) (ht : g.table = "aes") (r : Nat) (hr : r < 16) :
    evalZ (za m pub w r) g.expr % (p61 : Int) = 0 :=
  polyGate_rowZ (t := aesTable) (by rw [ht]; exact find_aes m)
    (hsat.1 g (List.mem_append_left _ hg)) r hr

theorem za_bit (hsat : Sat (aes128GcmDescriptor m) pub w) {c : String} (hc : c ∈ aesBitCols)
    (r : Nat) (hr : r < 16) : za m pub w r c = 0 ∨ za m pub w r c = 1 :=
  bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _)
    (aesGate_row hsat (mem_aesGates_bool hc) rfl r hr)

/-- The bit a bit column of `aes` holds on row `r`. -/
def ab (m : Nat) (pub w : TableAssignment) (r : Nat) (c : String) : Bool := decide (za m pub w r c = 1)

theorem za_ab (hsat : Sat (aes128GcmDescriptor m) pub w) {c : String} (hc : c ∈ aesBitCols)
    (r : Nat) (hr : r < 16) : za m pub w r c = bi (ab m pub w r c) :=
  eq_bi (za_bit hsat hc r hr)

theorem evalZ_aBit (hsat : Sat (aes128GcmDescriptor m) pub w) {f : String} (hf : f ∈ aesBitFams)
    {n : Nat} (hn : n < 128) (r : Nat) (hr : r < 16) :
    evalZ (za m pub w r) (bitE f n) = bi (ab m pub w r (bitCol f n)) := by
  rw [evalZ_bitE]; exact za_ab hsat (mem_aesBitCols hf hn) r hr

/-- Byte `i` of the bit family `f` on row `r` of `aes`. -/
def aByte (m : Nat) (pub w : TableAssignment) (r : Nat) (f : String) (i : Nat) : Nat :=
  byteVal fun t => ab m pub w r (bitCol f (8 * i + t))

/-- The block of the bit family `f` on row `r` of `aes`. -/
def aBlk (m : Nat) (pub w : TableAssignment) (r : Nat) (f : String) : List Nat := mkBlock (aByte m pub w r f)

theorem aByte_lt (r : Nat) (f : String) (i : Nat) : aByte m pub w r f i < 256 := byteVal_lt _

theorem aByte_testBit (r : Nat) (f : String) (i t : Nat) (ht : t < 8) :
    (aByte m pub w r f i).testBit t = ab m pub w r (bitCol f (8 * i + t)) := testBit_byteVal _ t ht

theorem aBlk_getD (r : Nat) (f : String) (i : Nat) (hi : i < 16) :
    (aBlk m pub w r f).getD i 0 = aByte m pub w r f i := mkBlock_getD _ i hi

theorem evalZ_aPack (hsat : Sat (aes128GcmDescriptor m) pub w) {f : String} (hf : f ∈ aesBitFams)
    {i : Nat} (hi : i < 16) (r : Nat) (hr : r < 16) :
    evalZ (za m pub w r) (packLE f i) = (aByte m pub w r f i : Int) :=
  evalZ_packLE _ f i _ fun t ht => za_ab hsat (mem_aesBitCols hf (by omega)) r hr

theorem evalZ_gPack (hsat : Sat (aes128GcmDescriptor m) pub w) {i : Nat} (hi : i < 4) (r : Nat)
    (hr : r < 16) : evalZ (za m pub w r) (packLE "g" i) = (aByte m pub w r "g" i : Int) :=
  evalZ_packLE _ "g" i _ fun t ht => za_ab hsat (mem_aesBitCols_g (by omega)) r hr

/-- Bit `n` of round key `r` (rows `1 .. 10`). -/
theorem key_bit (hsat : Sat (aes128GcmDescriptor m) pub w) (r : Nat) (h1 : 1 ≤ r) (h2 : r ≤ 10)
    (n : Nat) (hn : n < 128) :
    ab m pub w r (bitCol "k" n) =
      if n < 8 then
        xorAll [ab m pub w r (bitCol "kp" n), ab m pub w r (bitCol "g" n), (rcon (r - 1)).testBit n]
      else if n < 32 then xorAll [ab m pub w r (bitCol "kp" n), ab m pub w r (bitCol "g" n)]
      else xorAll [ab m pub w r (bitCol "kp" n), ab m pub w r (bitCol "k" (n - 32))] := by
  have hr : r < 16 := by omega
  have h := aesGate_row hsat (mem_aesGates_key hn) rfl r hr
  have hk := evalZ_aBit hsat (f := "k") (by decide) hn r hr
  have hkp := evalZ_aBit hsat (f := "kp") (by decide) hn r hr
  have hs := za_rnd m pub w r hr h1 h2
  simp only [keyGate] at h
  by_cases h8 : n < 8
  · simp only [keyIns, h8, ↓reduceIte] at h ⊢
    have hg : evalZ (za m pub w r) (bitE "g" n) = bi (ab m pub w r (bitCol "g" n)) := by
      rw [evalZ_bitE]; exact za_ab hsat (mem_aesBitCols_g (by omega)) r hr
    have hrc : evalZ (za m pub w r) (bitE "rc" n) = bi ((rcon (r - 1)).testBit n) := by
      rw [evalZ_bitE]; exact za_rc m pub w n h8 r hr h1 h2
    exact sel_xorEq_bits _ hs hk (.cons hkp (.cons hg (.cons hrc .nil))) h
  · by_cases h32 : n < 32
    · simp only [keyIns, h8, h32, ↓reduceIte] at h ⊢
      have hg : evalZ (za m pub w r) (bitE "g" n) = bi (ab m pub w r (bitCol "g" n)) := by
        rw [evalZ_bitE]; exact za_ab hsat (mem_aesBitCols_g h32) r hr
      exact sel_xorEq_bits _ hs hk (.cons hkp (.cons hg .nil)) h
    · simp only [keyIns, h8, h32, ↓reduceIte] at h ⊢
      have hk' := evalZ_aBit hsat (f := "k") (by decide) (n := n - 32) (by omega) r hr
      exact sel_xorEq_bits _ hs hk (.cons hkp (.cons hk' .nil)) h

/-- Bit `t` of the S-box output at the ShiftRows position `q` rows below byte `i`. -/
theorem evalZ_colBit (hsat : Sat (aes128GcmDescriptor m) pub w) {p : String}
    (hp : p ++ "t" ∈ aesBitFams) (i q t : Nat) (ht : t < 8) (r : Nat) (hr : r < 16) :
    evalZ (za m pub w r) (colBit p i q t) =
      bi ((aByte m pub w r (p ++ "t") (srIdx (colPos i q))).testBit t) := by
  rw [colBit, evalZ_bitE, aByte_testBit _ _ _ _ ht]
  exact za_ab hsat (mem_aesBitCols hp (by have := srIdx_lt (colPos i q); omega)) r hr

theorem div8 (i t : Nat) (ht : t < 8) : (8 * i + t) / 8 = i := by omega
theorem mod8 (i t : Nat) (ht : t < 8) : (8 * i + t) % 8 = t := by omega

/-- `d = a_0 ⊕ a_1`, on every row. -/
theorem d_bit (hsat : Sat (aes128GcmDescriptor m) pub w) {p : String} (hp : p = "h" ∨ p = "j")
    (r : Nat) (hr : r < 16) (i : Nat) (hi : i < 16) (t : Nat) (ht : t < 8) :
    ab m pub w r (bitCol (p ++ "d") (8 * i + t)) =
      xorAll [(aByte m pub w r (p ++ "t") (srIdx (colPos i 0))).testBit t,
        (aByte m pub w r (p ++ "t") (srIdx (colPos i 1))).testBit t] := by
  have hpt : p ++ "t" ∈ aesBitFams := by rcases hp with rfl | rfl <;> decide
  have hpd : p ++ "d" ∈ aesBitFams := by rcases hp with rfl | rfl <;> decide
  have h := aesGate_row hsat (mem_blockGates (mem_blockGates_d p (n := 8 * i + t) (by omega)) hp) rfl r hr
  simp only [dGate, div8 i t ht, mod8 i t ht] at h
  exact xorEq_bits _ (evalZ_aBit hsat hpd (by omega) r hr)
    (.cons (evalZ_colBit hsat hpt i 0 t ht r hr) (.cons (evalZ_colBit hsat hpt i 1 t ht r hr) .nil)) h

/-- `o = xtime(d) ⊕ a_1 ⊕ a_2 ⊕ a_3 ⊕ k` on rows `1 .. 9`. -/
theorem mc_bit (hsat : Sat (aes128GcmDescriptor m) pub w) {p : String} (hp : p = "h" ∨ p = "j")
    (r : Nat) (h1 : 1 ≤ r) (h2 : r ≤ 9) (i : Nat) (hi : i < 16) (t : Nat) (ht : t < 8) :
    ab m pub w r (bitCol (p ++ "o") (8 * i + t)) =
      xorAll ([(aByte m pub w r (p ++ "t") (srIdx (colPos i 1))).testBit t,
          (aByte m pub w r (p ++ "t") (srIdx (colPos i 2))).testBit t,
          (aByte m pub w r (p ++ "t") (srIdx (colPos i 3))).testBit t,
          ab m pub w r (bitCol "k" (8 * i + t))] ++
        (if t = 0 then [] else [ab m pub w r (bitCol (p ++ "d") (8 * i + (t - 1)))]) ++
        (if t = 0 ∨ t = 1 ∨ t = 3 ∨ t = 4 then [ab m pub w r (bitCol (p ++ "d") (8 * i + 7))] else [])) := by
  have hr : r < 16 := by omega
  have hpt : p ++ "t" ∈ aesBitFams := by rcases hp with rfl | rfl <;> decide
  have hpd : p ++ "d" ∈ aesBitFams := by rcases hp with rfl | rfl <;> decide
  have hpo : p ++ "o" ∈ aesBitFams := by rcases hp with rfl | rfl <;> decide
  have h := aesGate_row hsat (mem_blockGates (mem_blockGates_mc p (n := 8 * i + t) (by omega)) hp) rfl r hr
  simp only [mcGate, mixIns, div8 i t ht, mod8 i t ht] at h
  have base := BitsAre.cons (evalZ_colBit hsat hpt i 1 t ht r hr)
    (.cons (evalZ_colBit hsat hpt i 2 t ht r hr) (.cons (evalZ_colBit hsat hpt i 3 t ht r hr)
      (.cons (evalZ_aBit hsat (f := "k") (by decide) (n := 8 * i + t) (by omega) r hr) .nil)))
  have dlo : t ≠ 0 → evalZ (za m pub w r) (bitE (p ++ "d") (8 * i + (t - 1))) =
      bi (ab m pub w r (bitCol (p ++ "d") (8 * i + (t - 1)))) := fun _ =>
    evalZ_aBit hsat hpd (by omega) r hr
  have dhi := evalZ_aBit hsat hpd (n := 8 * i + 7) (by omega) r hr
  refine sel_xorEq_bits _ (za_mc m pub w r hr h1 h2) (evalZ_aBit hsat hpo (by omega) r hr) ?_ h
  apply BitsAre.append (BitsAre.append base ?_) ?_
  · by_cases h0 : t = 0
    · simp only [h0, ↓reduceIte]; exact .nil
    · have hsub : 8 * i + t - 1 = 8 * i + (t - 1) := by omega
      simp only [h0, ↓reduceIte, hsub]; exact .cons (dlo h0) .nil
  · by_cases hc : t = 0 ∨ t = 1 ∨ t = 3 ∨ t = 4
    · simp only [hc, ↓reduceIte]; exact .cons dhi .nil
    · simp only [hc, ↓reduceIte]; exact .nil

/-- `o = a_0 ⊕ k` on row `10`. -/
theorem fr_bit (hsat : Sat (aes128GcmDescriptor m) pub w) {p : String} (hp : p = "h" ∨ p = "j")
    (i : Nat) (hi : i < 16) (t : Nat) (ht : t < 8) :
    ab m pub w 10 (bitCol (p ++ "o") (8 * i + t)) =
      xorAll [(aByte m pub w 10 (p ++ "t") (srIdx (colPos i 0))).testBit t,
        ab m pub w 10 (bitCol "k" (8 * i + t))] := by
  have hpt : p ++ "t" ∈ aesBitFams := by rcases hp with rfl | rfl <;> decide
  have hpo : p ++ "o" ∈ aesBitFams := by rcases hp with rfl | rfl <;> decide
  have h := aesGate_row hsat (mem_blockGates (mem_blockGates_fr p (n := 8 * i + t) (by omega)) hp) rfl 10
    (by decide)
  simp only [frGate, div8 i t ht, mod8 i t ht] at h
  exact sel_xorEq_bits _ (za_fr m pub w) (evalZ_aBit hsat hpo (by omega) 10 (by decide))
    (.cons (evalZ_colBit hsat hpt i 0 t ht 10 (by decide))
      (.cons (evalZ_aBit hsat (f := "k") (by decide) (n := 8 * i + t) (by omega) 10 (by decide)) .nil)) h

/-- `ho = k` on row `0`. -/
theorem hInit_bit (hsat : Sat (aes128GcmDescriptor m) pub w) (n : Nat) (hn : n < 128) :
    ab m pub w 0 (bitCol "ho" n) = xorAll [ab m pub w 0 (bitCol "k" n)] := by
  have h := aesGate_row hsat (mem_aesGates_hInit hn) rfl 0 (by decide)
  simp only [hInitGate] at h
  exact sel_xorEq_bits _ (za_r0 m pub w) (evalZ_aBit hsat (f := "ho") (by decide) hn 0 (by decide))
    (.cons (evalZ_aBit hsat (f := "k") (by decide) hn 0 (by decide)) .nil) h

/-- The public IV on row `0`, bit `n % 8` of byte `n / 8`. -/
def IvEncoded (pub : TableAssignment) (iv : List Nat) : Prop :=
  ∀ n < 96, pub "aes" (bitCol "iv" n) 0 = Fp61.ofNat ((iv.getD (n / 8) 0).testBit (n % 8)).toNat

theorem za_iv {iv : List Nat} (hiv : IvEncoded pub iv) (n : Nat) (hn : n < 96) :
    za m pub w 0 (bitCol "iv" n) = bi ((iv.getD (n / 8) 0).testBit (n % 8)) := by
  have h : evalEmitColAt (d := aes128GcmDescriptor m) pub w aesTable 0 (bitCol "iv" n) =
      Fp61.ofNat ((iv.getD (n / 8) 0).testBit (n % 8)).toNat := by
    rw [rowZ_pub pub w (aesCol_iv n hn)]; exact hiv n hn
  rw [za, rowZ_of_eq h (by cases (iv.getD (n / 8) 0).testBit (n % 8) <;> decide)]
  rfl

/-- `jo = J0 ⊕ k` on row `0`. -/
theorem jInit_bit (hsat : Sat (aes128GcmDescriptor m) pub w) {iv : List Nat} (hiv : IvEncoded pub iv)
    (n : Nat) (hn : n < 128) :
    ab m pub w 0 (bitCol "jo" n) =
      if n < 96 then xorAll [(iv.getD (n / 8) 0).testBit (n % 8), ab m pub w 0 (bitCol "k" n)]
      else if n = 120 then xorAll [true, ab m pub w 0 (bitCol "k" n)]
      else xorAll [ab m pub w 0 (bitCol "k" n)] := by
  have h := aesGate_row hsat (mem_aesGates_jInit hn) rfl 0 (by decide)
  have hk := evalZ_aBit hsat (f := "k") (by decide) hn 0 (by decide)
  have hjo := evalZ_aBit hsat (f := "jo") (by decide) hn 0 (by decide)
  simp only [jInitGate] at h
  by_cases h96 : n < 96
  · simp only [jInitIns, h96, ↓reduceIte] at h ⊢
    have hivb : evalZ (za m pub w 0) (bitE "iv" n) = bi ((iv.getD (n / 8) 0).testBit (n % 8)) := by
      rw [evalZ_bitE]; exact za_iv hiv n h96
    exact sel_xorEq_bits _ (za_r0 m pub w) hjo (.cons hivb (.cons hk .nil)) h
  · by_cases h120 : n = 120
    · subst h120
      simp only [jInitIns, Nat.reduceLT, ↓reduceIte] at h ⊢
      have h1 : evalZ (za m pub w 0) (.const 1) = bi true := by rw [evalZ]; rfl
      exact sel_xorEq_bits _ (za_r0 m pub w) hjo (.cons h1 (.cons hk .nil)) h
    · simp only [jInitIns, h96, h120, ↓reduceIte] at h ⊢
      exact sel_xorEq_bits _ (za_r0 m pub w) hjo (.cons hk .nil) h

/-- The public tag on row `11`. -/
def TagEncoded (pub : TableAssignment) (tag : List Nat) : Prop :=
  ∀ i < 16, pub "aes" (bitCol "tag" i) 11 = Fp61.ofNat (tag.getD i 0)

/-- `tag_i = [ht ⊕ jt]_i` on row `11`. -/
theorem tag_byte (hsat : Sat (aes128GcmDescriptor m) pub w) {tag : List Nat} (htag : TagEncoded pub tag)
    (htb : ∀ b ∈ tag, b < 256) (i : Nat) (hi : i < 16) :
    tag.getD i 0 = aByte m pub w 11 "ht" i ^^^ aByte m pub w 11 "jt" i := by
  have h := aesGate_row hsat (mem_aesGates_tag hi) rfl 11 (by decide)
  have hlt : tag.getD i 0 < 256 := by
    rw [List.getD_eq_getElem?_getD]
    cases hx : tag[i]? with
    | none => decide
    | some x => exact htb x (List.mem_of_getElem? hx)
  have htz : za m pub w 11 (bitCol "tag" i) = (tag.getD i 0 : Int) := by
    have e : evalEmitColAt (d := aes128GcmDescriptor m) pub w aesTable 11 (bitCol "tag" i) =
        Fp61.ofNat (tag.getD i 0) := by
      rw [rowZ_pub pub w (aesCol_tag i hi)]; exact htag i hi
    exact rowZ_of_eq e (by unfold p61; omega)
  simp only [tagGate, evalZ_sel, za_fin, Int.one_mul, evalZ, htz] at h
  rw [evalZ_byteLE (za m pub w 11) _
    (fun t => ab m pub w 11 (bitCol "ht" (8 * i + t)) ^^ ab m pub w 11 (bitCol "jt" (8 * i + t)))
    (fun t ht => evalZ_xor2E _ (evalZ_aBit hsat (f := "ht") (by decide) (by omega) 11 (by decide))
      (evalZ_aBit hsat (f := "jt") (by decide) (by omega) 11 (by decide)))] at h
  have hb := byteVal_lt (fun t => ab m pub w 11 (bitCol "ht" (8 * i + t)) ^^
    ab m pub w 11 (bitCol "jt" (8 * i + t)))
  rw [p61_cast] at h
  have e : tag.getD i 0 = byteVal (fun t => ab m pub w 11 (bitCol "ht" (8 * i + t)) ^^
      ab m pub w 11 (bitCol "jt" (8 * i + t))) := by omega
  rw [e]
  exact (eq_byteVal (xor_lt256 (aByte_lt _ _ _) (aByte_lt _ _ _)) fun t ht => by
    rw [Nat.testBit_xor, aByte_testBit _ _ _ _ ht, aByte_testBit _ _ _ _ ht]).symm

/-! ### LogUp pulls -/

theorem pull_row (hsat : Sat (aes128GcmDescriptor m) pub w) {p : EmitLogUpPull}
    (hp : p ∈ (aes128GcmDescriptor m).logupPulls) {src tgt : EmitTable}
    (hs : (aes128GcmDescriptor m).tables.find? (fun t => t.name == p.source) = some src)
    (ht : (aes128GcmDescriptor m).tables.find? (fun t => t.name == p.target) = some tgt)
    (hlt : 1 <<< src.logRows < p61) (r : Nat) (hr : r < 1 <<< src.logRows)
    (hsel : evalZ (rowZ (d := aes128GcmDescriptor m) pub w src r) p.selector = 1)
    (hOne : p.extraSources = [] := by rfl) :
    ∃ j < 1 <<< tgt.logRows,
      p.targetTuple.map (fun e => ofInt (evalZ (rowZ (d := aes128GcmDescriptor m) pub w tgt j) e)) =
        p.sourceTuple.map (fun e => ofInt (evalZ (rowZ (d := aes128GcmDescriptor m) pub w src r) e)) := by
  have hact : evalEmitExpr (evalEmitColAt (d := aes128GcmDescriptor m) pub w src r) p.selector =
      Fp61.ofNat 1 := by
    rw [evalEmitExpr_row, hsel]; exact (ofNat_eq_ofInt 1).symm
  obtain ⟨j, hj, he, _⟩ := logupPullSat_sound_row hs ht hlt (hsat.2.1 p hp) r hr hact hOne
  rw [evalEmitTuple_row, evalEmitTuple_row] at he
  exact ⟨j, hj, he⟩

theorem mem_pull_chain : aesChain ∈ (aes128GcmDescriptor m).logupPulls :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    List.mem_cons_self)))
theorem mem_pull_finE : finE ∈ (aes128GcmDescriptor m).logupPulls :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_cons_of_mem _ List.mem_cons_self))))
theorem mem_pull_finS : finS m ∈ (aes128GcmDescriptor m).logupPulls :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
theorem mem_pull_key {j : Nat} (hj : j < 4) : keySbPull j ∈ (aes128GcmDescriptor m).logupPulls :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))))
theorem mem_pull_st {p : String} (hp : p = "h" ∨ p = "j") {i : Nat} (hi : i < 16) :
    stSbPull p i ∈ (aes128GcmDescriptor m).logupPulls := by
  rcases hp with rfl | rfl
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))
  · exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
theorem mem_pull_ghChain : ghChain ∈ (aes128GcmDescriptor m).logupPulls :=
  List.mem_append_right _ List.mem_cons_self
theorem mem_pull_ghNext : ghNext ∈ (aes128GcmDescriptor m).logupPulls :=
  List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
theorem mem_pull_ghH : ghH ∈ (aes128GcmDescriptor m).logupPulls :=
  List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem tuple_bytes1 {F G : EmitExpr → Fp61} {x x' : EmitExpr} {f f' : Nat → EmitExpr}
    (H : (x :: bytesOf f).map F = (x' :: bytesOf f').map G) :
    F x = G x' ∧ ∀ i < 16, F (f i) = G (f' i) := by
  simp only [List.map_cons, List.cons.injEq, bytesOf, List.map_map] at H
  exact ⟨H.1, fun i hi => (List.map_inj_left.mp H.2) i (List.mem_range.mpr hi)⟩

theorem tuple_bytes3 {F G : EmitExpr → Fp61} {x x' : EmitExpr} {f g h f' g' h' : Nat → EmitExpr}
    (H : (x :: (bytesOf f ++ bytesOf g ++ bytesOf h)).map F =
      (x' :: (bytesOf f' ++ bytesOf g' ++ bytesOf h')).map G) :
    F x = G x' ∧ ∀ i < 16, F (f i) = G (f' i) ∧ F (g i) = G (g' i) ∧ F (h i) = G (h' i) := by
  simp only [List.map_cons, List.cons.injEq, List.map_append, bytesOf, List.map_map] at H
  obtain ⟨h0, h1⟩ := H
  obtain ⟨h12, h3⟩ := List.append_inj h1 (by simp)
  obtain ⟨hA, hB⟩ := List.append_inj h12 (by simp)
  exact ⟨h0, fun i hi => ⟨(List.map_inj_left.mp hA) i (List.mem_range.mpr hi),
    (List.map_inj_left.mp hB) i (List.mem_range.mpr hi),
    (List.map_inj_left.mp h3) i (List.mem_range.mpr hi)⟩⟩

theorem byte_int_eq {a b : Nat} (ha : a < 256) (hb : b < 256)
    (h : ofInt (a : Int) = ofInt (b : Int)) : a = b := by
  have := ofInt_inj h (by omega) (by omega) (by omega) (by omega)
  omega

theorem za_lt (r : Nat) (c : String) : 0 ≤ za m pub w r c ∧ za m pub w r c < 2287828610704211969 :=
  ⟨rowZ_nonneg _ _ _ _ _, rowZ_lt _ _ _ _ _⟩

theorem zg_lt (r : Nat) (c : String) : 0 ≤ zg m pub w r c ∧ zg m pub w r c < 2287828610704211969 :=
  ⟨rowZ_nonneg _ _ _ _ _, rowZ_lt _ _ _ _ _⟩

/-- `aes_chain`: row `r` in `1 .. 10` reads round key `r - 1` and the two states of row `r - 1`. -/
theorem chain_row (hsat : Sat (aes128GcmDescriptor m) pub w) (r : Nat) (h1 : 1 ≤ r) (h2 : r ≤ 10)
    (i : Nat) (hi : i < 16) :
    aByte m pub w (r - 1) "k" i = aByte m pub w r "kp" i ∧
      (aByte m pub w (r - 1) "ho" i : Int) = za m pub w r (bitCol "hs" i) ∧
      (aByte m pub w (r - 1) "jo" i : Int) = za m pub w r (bitCol "js" i) := by
  have hr : r < 16 := by omega
  obtain ⟨j, hj, he⟩ := pull_row hsat (p := aesChain) mem_pull_chain (find_aes m) (find_aes m)
    (by decide) r hr (by rw [show aesChain.selector = .col "rnd" from rfl, evalZ_col]; exact za_rnd m pub w r hr h1 h2)
  have hj' : j < 16 := hj
  have he' : (aesChain.targetTuple.map fun e => ofInt (evalZ (za m pub w j) e)) =
      aesChain.sourceTuple.map fun e => ofInt (evalZ (za m pub w r) e) := he
  obtain ⟨h0, hb⟩ := tuple_bytes3 he'
  simp only [prevIdx, evalZ, za_idx m pub w j hj', za_idx m pub w r hr] at h0
  have hjr : j = r - 1 := by
    have := ofInt_inj h0 (by omega) (by omega) (by omega) (by omega)
    omega
  subst hjr
  obtain ⟨hk, hh, hjj⟩ := hb i hi
  have hr1 : r - 1 < 16 := by omega
  simp only [evalZ_aPack hsat (f := "k") (by decide) hi (r - 1) hr1,
    evalZ_aPack hsat (f := "kp") (by decide) hi r hr, evalZ_aPack hsat (f := "ho") (by decide) hi (r - 1) hr1,
    evalZ_aPack hsat (f := "jo") (by decide) hi (r - 1) hr1, evalZ_byteE] at hk hh hjj
  refine ⟨byte_int_eq (aByte_lt _ _ _) (aByte_lt _ _ _) hk, ?_, ?_⟩
  · have := aByte_lt (m := m) (pub := pub) (w := w) (r - 1) "ho" i
    have := za_lt (m := m) (pub := pub) (w := w) r (bitCol "hs" i)
    exact ofInt_inj hh (by omega) (by omega) (by omega) (by omega)
  · have := aByte_lt (m := m) (pub := pub) (w := w) (r - 1) "jo" i
    have := za_lt (m := m) (pub := pub) (w := w) r (bitCol "js" i)
    exact ofInt_inj hjj (by omega) (by omega) (by omega) (by omega)

/-- The state S-box pulls of rows `1 .. 10`. -/
theorem sb_row (hsat : Sat (aes128GcmDescriptor m) pub w) {p : String} (hp : p = "h" ∨ p = "j")
    (r : Nat) (h1 : 1 ≤ r) (h2 : r ≤ 10) (i : Nat) (hi : i < 16) :
    ∃ x : Nat, za m pub w r (bitCol (p ++ "s") i) = (x : Int) ∧ aByte m pub w r (p ++ "t") i = sbox x := by
  have hr : r < 16 := by omega
  have hpt : p ++ "t" ∈ aesBitFams := by rcases hp with rfl | rfl <;> decide
  obtain ⟨j, hj, he⟩ := pull_row hsat (p := stSbPull p i) (mem_pull_st hp hi) (find_aes m) (find_sb m)
    (by decide) r hr (by rw [show (stSbPull p i).selector = .col "rnd" from rfl, evalZ_col]; exact za_rnd m pub w r hr h1 h2)
  have hj' : j < 256 := hj
  have he' : ([EmitExpr.col "x", .col "s"].map fun e => ofInt (evalZ (zs m pub w j) e)) =
      [EmitExpr.col (bitCol (p ++ "s") i), packLE (p ++ "t") i].map
        fun e => ofInt (evalZ (za m pub w r) e) := he
  simp only [List.map_cons, List.map_nil, List.cons.injEq, evalZ_col, zs_x m pub w j hj',
    zs_s m pub w j hj', evalZ_aPack hsat hpt hi r hr] at he'
  obtain ⟨hx, hs, -⟩ := he'
  refine ⟨j, ?_, byte_int_eq (aByte_lt _ _ _) (sbox_lt j) hs.symm⟩
  have := za_lt (m := m) (pub := pub) (w := w) r (bitCol (p ++ "s") i)
  exact (ofInt_inj hx (by omega) (by omega) (by omega) (by omega)).symm

/-- The key-schedule S-box pulls of rows `1 .. 10`. -/
theorem ksb_row (hsat : Sat (aes128GcmDescriptor m) pub w) (r : Nat) (h1 : 1 ≤ r) (h2 : r ≤ 10)
    (j : Nat) (hj : j < 4) :
    aByte m pub w r "g" j = sbox (aByte m pub w r "kp" (12 + (j + 1) % 4)) := by
  have hr : r < 16 := by omega
  have hidx : 12 + (j + 1) % 4 < 16 := by omega
  obtain ⟨x, hx, he⟩ := pull_row hsat (p := keySbPull j) (mem_pull_key hj) (find_aes m) (find_sb m)
    (by decide) r hr (by rw [show (keySbPull j).selector = .col "rnd" from rfl, evalZ_col]; exact za_rnd m pub w r hr h1 h2)
  have hx' : x < 256 := hx
  have he' : ([EmitExpr.col "x", .col "s"].map fun e => ofInt (evalZ (zs m pub w x) e)) =
      [packLE "kp" (12 + (j + 1) % 4), packLE "g" j].map fun e => ofInt (evalZ (za m pub w r) e) := he
  simp only [List.map_cons, List.map_nil, List.cons.injEq, evalZ_col, zs_x m pub w x hx',
    zs_s m pub w x hx', evalZ_aPack hsat (f := "kp") (by decide) hidx r hr, evalZ_gPack hsat hj r hr] at he'
  obtain ⟨h0, hs, -⟩ := he'
  rw [byte_int_eq (by omega) (aByte_lt _ _ _) h0] at hs
  exact byte_int_eq (aByte_lt _ _ _) (sbox_lt _) hs.symm

/-- `aes_fin_e`: row `11` reads `E_K(J0)` from row `10`. -/
theorem finE_row (hsat : Sat (aes128GcmDescriptor m) pub w) (i : Nat) (hi : i < 16) :
    aByte m pub w 10 "jo" i = aByte m pub w 11 "jt" i := by
  obtain ⟨j, hj, he⟩ := pull_row hsat (p := finE) mem_pull_finE (find_aes m) (find_aes m)
    (by decide) 11 (by decide) (by rw [show finE.selector = .col "fin" from rfl, evalZ_col]; exact za_fin m pub w)
  have hj' : j < 16 := hj
  have he' : ((EmitExpr.col "idx" :: bytesOf (packLE "jo")).map fun e => ofInt (evalZ (za m pub w j) e)) =
      (EmitExpr.const 10 :: bytesOf (packLE "jt")).map fun e => ofInt (evalZ (za m pub w 11) e) := he
  obtain ⟨h0, hb⟩ := tuple_bytes1 he'
  simp only [evalZ, za_idx m pub w j hj'] at h0
  have h10 : j = 10 := by
    have := ofInt_inj h0 (by omega) (by omega) (by omega) (by omega)
    omega
  subst h10
  have := hb i hi
  simp only [evalZ_aPack hsat (f := "jo") (by decide) hi 10 (by decide),
    evalZ_aPack hsat (f := "jt") (by decide) hi 11 (by decide)] at this
  exact byte_int_eq (aByte_lt _ _ _) (aByte_lt _ _ _) this

/-! ### Size of `gh` -/

theorem ghRows_eq (m : Nat) : 1 <<< ghLog m = 2 ^ ghLog m := Nat.one_shiftLeft _

theorem ghRows_ge (m : Nat) (hm : 1 ≤ m) : 128 * m ≤ 1 <<< ghLog m := by
  rw [ghRows_eq, ghLog]
  have := Nat.lt_log2_self (n := 128 * m - 1)
  omega

theorem ghRows_le (m : Nat) (hm : m ≤ 2 ^ 20) : 1 <<< ghLog m ≤ 2 ^ 27 := by
  rw [ghRows_eq, ghLog]
  by_cases h0 : 128 * m - 1 = 0
  · rw [h0]; decide
  · have hlt : (128 * m - 1).log2 < 27 := (Nat.log2_lt h0).mpr (by
      have : 2 ^ 20 * 128 = 2 ^ 27 := by decide
      omega)
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem ghRows_p61 (m : Nat) (hm : m ≤ 2 ^ 20) : 1 <<< ghLog m < p61 :=
  Nat.lt_of_le_of_lt (ghRows_le m hm) (by decide)

/-- `aes_fin_s`: row `11` reads `Y_m` from the last GHASH row. -/
theorem finS_row (hsat : Sat (aes128GcmDescriptor m) pub w) (hm1 : 1 ≤ m) (hm : m ≤ 2 ^ 20)
    (i : Nat) (hi : i < 16) :
    zg m pub w (128 * m - 1) (bitCol "z" i) = (aByte m pub w 11 "ht" i : Int) := by
  obtain ⟨j, hj, he⟩ := pull_row hsat (p := finS m) mem_pull_finS (find_aes m) (find_gh m)
    (by decide) 11 (by decide) (by rw [show (finS m).selector = .col "fin" from rfl, evalZ_col]; exact za_fin m pub w)
  have hj' : j < 1 <<< ghLog m := hj
  have hj27 := Nat.lt_of_lt_of_le hj' (ghRows_le m hm)
  have he' : ((EmitExpr.col "idx" :: bytesOf (byteE "z")).map fun e => ofInt (evalZ (zg m pub w j) e)) =
      (EmitExpr.const (128 * m - 1) :: bytesOf (packLE "ht")).map
        fun e => ofInt (evalZ (za m pub w 11) e) := he
  obtain ⟨h0, hb⟩ := tuple_bytes1 he'
  simp only [evalZ, rowZ_index pub w (ghCol_idx m) (Nat.lt_trans hj27 (by decide))] at h0
  have hjm : j = 128 * m - 1 := by
    have h27 : (2 : Nat) ^ 27 < 2 ^ 40 := by decide
    have := ofInt_inj h0 (by omega) (by omega) (by omega) (by omega)
    omega
  subst hjm
  have hz := hb i hi
  simp only [evalZ_byteE, evalZ_aPack hsat (f := "ht") (by decide) hi 11 (by decide)] at hz
  have l1 := aByte_lt (m := m) (pub := pub) (w := w) 11 "ht" i
  have l2 := zg_lt (m := m) (pub := pub) (w := w) (128 * m - 1) (bitCol "z" i)
  exact ofInt_inj hz l2.1 l2.2 (by omega) (by omega)

/-! ### The `gh` rows -/

theorem mem_ghGates_bool {c : String} (hc : c ∈ ghBitCols) : mkBoolGate s!"gb_{c}" ghT c ∈ ghGates :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨c, hc, rfl⟩))))
theorem mem_ghGates_z {b : Nat} (hb : b < 16) : zGate b ∈ ghGates :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩))))
theorem mem_ghGates_vn {b : Nat} (hb : b < 16) : vnGate b ∈ ghGates :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩)))
theorem mem_ghGates_zp0 {k : Nat} (hk : k < 128) : zpZeroGate k ∈ ghGates :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))
theorem mem_ghGates_w0 {k : Nat} (hk : k < 128) : wZeroGate k ∈ ghGates :=
  List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
theorem mem_ghBitCols {f : String} (hf : f ∈ ["zp", "v", "w"]) {k : Nat} (hk : k < 128) :
    bitCol f k ∈ ghBitCols :=
  List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩⟩

theorem ghGate_row (hsat : Sat (aes128GcmDescriptor m) pub w) {g : EmitPolyGate} (hg : g ∈ ghGates)
    (ht : g.table = "gh") (r : Nat) (hr : r < 1 <<< ghLog m) :
    evalZ (zg m pub w r) g.expr % (p61 : Int) = 0 :=
  polyGate_rowZ (t := ghTable m) (by rw [ht]; exact find_gh m) (hsat.1 g (List.mem_append_right _ hg)) r hr

/-- The bit a bit column of `gh` holds on row `r`. -/
def gb (m : Nat) (pub w : TableAssignment) (r : Nat) (c : String) : Bool := decide (zg m pub w r c = 1)

theorem evalZ_gBit (hsat : Sat (aes128GcmDescriptor m) pub w) {f : String} (hf : f ∈ ["zp", "v", "w"])
    {k : Nat} (hk : k < 128) (r : Nat) (hr : r < 1 <<< ghLog m) :
    evalZ (zg m pub w r) (bitE f k) = bi (gb m pub w r (bitCol f k)) := by
  rw [evalZ_bitE]
  exact eq_bi (bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _)
    (ghGate_row hsat (mem_ghGates_bool (mem_ghBitCols hf hk)) rfl r hr))

theorem evalZ_gPackBE (hsat : Sat (aes128GcmDescriptor m) pub w) {f : String}
    (hf : f ∈ ["zp", "v", "w"]) (b : Nat) (hb : b < 16) (r : Nat) (hr : r < 1 <<< ghLog m) :
    evalZ (zg m pub w r) (packBE f b) = (byteVal (fun t => gb m pub w r (bitCol f (8 * b + (7 - t)))) : Int) :=
  evalZ_packBE _ f b _ fun t ht => by
    have hg := evalZ_gBit hsat hf (k := 8 * b + (7 - t)) (by omega) r hr
    rwa [evalZ_bitE] at hg

/-- Bit `k` of `Z ⊕ x · V` on row `r`, with multiplier bit `x = w_0 ⊕ xb`. -/
def znew (m : Nat) (pub w : TableAssignment) (r : Nat) (x : Bool) (k : Nat) : Bool :=
  gb m pub w r (bitCol "zp" k) ^^ ((gb m pub w r (bitCol "w" 0) ^^ x) && gb m pub w r (bitCol "v" k))

/-- Bit `k` of `V · x` on row `r`. -/
def vnew (m : Nat) (pub w : TableAssignment) (r k : Nat) : Bool :=
  ((k != 0) && gb m pub w r (bitCol "v" (k - 1))) ^^
    (gb m pub w r (bitCol "v" 127) && (k == 0 || k == 1 || k == 2 || k == 7))

theorem z_row (hsat : Sat (aes128GcmDescriptor m) pub w) (r : Nat) (hr : r < 1 <<< ghLog m)
    {x : Bool} (hx : zg m pub w r "xb" = bi x) (b : Nat) (hb : b < 16) :
    zg m pub w r (bitCol "z" b) = (byteVal (fun t => znew m pub w r x (8 * b + (7 - t))) : Int) := by
  have h := ghGate_row hsat (mem_ghGates_z hb) rfl r hr
  have hxe : evalZ (zg m pub w r) xE = bi (gb m pub w r (bitCol "w" 0) ^^ x) :=
    evalZ_xor2E _ (evalZ_gBit hsat (f := "w") (by decide) (by decide) r hr) (by rw [evalZ_col]; exact hx)
  simp only [zGate, evalZ, evalZ_byteE] at h
  rw [evalZ_byteLE _ _ (fun t => znew m pub w r x (8 * b + (7 - t))) (fun t ht => by
    rw [zBitE]
    exact evalZ_xor2E _ (evalZ_gBit hsat (f := "zp") (by decide) (by omega) r hr)
      (evalZ_and _ hxe (evalZ_gBit hsat (f := "v") (by decide) (by omega) r hr))), p61_cast] at h
  have := byteVal_lt (fun t => znew m pub w r x (8 * b + (7 - t)))
  have := zg_lt (m := m) (pub := pub) (w := w) r (bitCol "z" b)
  omega

theorem evalZ_shiftE (hsat : Sat (aes128GcmDescriptor m) pub w) (r : Nat) (hr : r < 1 <<< ghLog m)
    (k : Nat) (hk : k < 128) : evalZ (zg m pub w r) (shiftE k) = bi (vnew m pub w r k) := by
  have hv : ∀ j < 128, evalZ (zg m pub w r) (bitE "v" j) = bi (gb m pub w r (bitCol "v" j)) :=
    fun j hj => evalZ_gBit hsat (f := "v") (by decide) hj r hr
  unfold shiftE vnew
  by_cases h0 : k = 0
  · subst h0
    simp only [↓reduceIte]
    rw [hv 127 (by decide)]
    simp
  · by_cases h127 : k = 1 ∨ k = 2 ∨ k = 7
    · simp only [h0, h127, ↓reduceIte]
      rw [evalZ_xor2E _ (hv (k - 1) (by omega)) (hv 127 (by decide))]
      rcases h127 with rfl | rfl | rfl <;> simp
    · simp only [h0, h127, ↓reduceIte]
      rw [hv (k - 1) (by omega)]
      have e0 : (k == 0) = false := beq_eq_false_iff_ne.mpr h0
      have e1 : (k == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
      have e2 : (k == 2) = false := beq_eq_false_iff_ne.mpr (by omega)
      have e7 : (k == 7) = false := beq_eq_false_iff_ne.mpr (by omega)
      have en : (k != 0) = true := bne_iff_ne.mpr h0
      simp only [e0, e1, e2, e7, en, Bool.true_and, Bool.and_false, Bool.or_false, Bool.xor_false]

theorem vn_row (hsat : Sat (aes128GcmDescriptor m) pub w) (r : Nat) (hr : r < 1 <<< ghLog m)
    (b : Nat) (hb : b < 16) :
    zg m pub w r (bitCol "vn" b) = (byteVal (fun t => vnew m pub w r (8 * b + (7 - t))) : Int) := by
  have h := ghGate_row hsat (mem_ghGates_vn hb) rfl r hr
  simp only [vnGate, evalZ, evalZ_byteE] at h
  rw [evalZ_byteLE _ _ (fun t => vnew m pub w r (8 * b + (7 - t)))
    (fun t ht => evalZ_shiftE hsat r hr _ (by omega)), p61_cast] at h
  have := byteVal_lt (fun t => vnew m pub w r (8 * b + (7 - t)))
  have := zg_lt (m := m) (pub := pub) (w := w) r (bitCol "vn" b)
  omega

/-- `zp = 0` at the start of a block. -/
theorem zp0_row (hsat : Sat (aes128GcmDescriptor m) pub w) (hm1 : 1 ≤ m) (r : Nat) (hr : r < 128 * m)
    (h0 : r % 128 = 0) (k : Nat) (hk : k < 128) : gb m pub w r (bitCol "zp" k) = false := by
  have hR : r < 1 <<< ghLog m := Nat.lt_of_lt_of_le hr (ghRows_ge m hm1)
  have h := ghGate_row hsat (mem_ghGates_zp0 hk) rfl r hR
  have hf : zg m pub w r "first" = 1 := by
    rw [zg, rowZ_mask pub w (ghCol_first m) hR]; simp [hr, h0]
  simp only [zpZeroGate, evalZ_sel, evalZ_bitE, hf, Int.one_mul, p61_cast] at h
  have := zg_lt (m := m) (pub := pub) (w := w) r (bitCol "zp" k)
  have hz : zg m pub w r (bitCol "zp" k) = 0 := by omega
  simp [gb, hz]

/-- `w = 0` on row `0` (`Y_0 = 0`). -/
theorem w0_row (hsat : Sat (aes128GcmDescriptor m) pub w) (hm1 : 1 ≤ m) (k : Nat) (hk : k < 128) :
    gb m pub w 0 (bitCol "w" k) = false := by
  have hR : 0 < 1 <<< ghLog m := Nat.lt_of_lt_of_le (by omega) (ghRows_ge m hm1)
  have h := ghGate_row hsat (mem_ghGates_w0 hk) rfl 0 hR
  have hf : zg m pub w 0 "f0" = 1 := by
    rw [zg, rowZ_mask pub w (ghCol_f0 m) hR]; rfl
  simp only [wZeroGate, evalZ_sel, evalZ_bitE, hf, Int.one_mul, p61_cast] at h
  have := zg_lt (m := m) (pub := pub) (w := w) 0 (bitCol "w" k)
  have hz : zg m pub w 0 (bitCol "w" k) = 0 := by omega
  simp [gb, hz]

/-- The public GHASH input: row `128 i + j` holds GCM bit `j` of block `i`. -/
def XbEncoded (m : Nat) (pub : TableAssignment) (xs : List Nat) : Prop :=
  ∀ i < m, ∀ j < 128, pub "gh" "xb" (128 * i + j) = Fp61.ofNat ((blockBits (blockAt xs i)).getD j false).toNat

theorem zg_xb {xs : List Nat} (hxb : XbEncoded m pub xs) (i : Nat) (hi : i < m) (j : Nat) (hj : j < 128) :
    zg m pub w (128 * i + j) "xb" = bi ((blockBits (blockAt xs i)).getD j false) := by
  have h : evalEmitColAt (d := aes128GcmDescriptor m) pub w (ghTable m) (128 * i + j) "xb" =
      Fp61.ofNat ((blockBits (blockAt xs i)).getD j false).toNat := by
    rw [rowZ_pub pub w (ghCol_xb m)]; exact hxb i hi j hj
  rw [zg, rowZ_of_eq h (by cases (blockBits (blockAt xs i)).getD j false <;> decide)]
  rfl

theorem bits_of_bytes {F G : Nat → Bool}
    (h : ∀ b < 16, byteVal (fun t => F (8 * b + (7 - t))) = byteVal (fun t => G (8 * b + (7 - t)))) :
    ∀ k < 128, F k = G k := by
  intro k hk
  have ht : 7 - k % 8 < 8 := by omega
  have e := congrArg (fun x => Nat.testBit x (7 - k % 8)) (h (k / 8) (by omega))
  rw [testBit_byteVal _ _ ht, testBit_byteVal _ _ ht,
    show 8 * (k / 8) + (7 - (7 - k % 8)) = k by omega] at e
  exact e

theorem gh_idx (hm : m ≤ 2 ^ 20) (j : Nat) (hj : j < 1 <<< ghLog m) : zg m pub w j "idx" = (j : Int) :=
  rowZ_index pub w (ghCol_idx m) (Nat.lt_trans (Nat.lt_of_lt_of_le hj (ghRows_le m hm)) (by decide))

theorem gh_prev_row (hm : m ≤ 2 ^ 20) {r j : Nat} (hr1 : 1 ≤ r) (hr : r < 1 <<< ghLog m)
    (hj : j < 1 <<< ghLog m)
    (h : ofInt (evalZ (zg m pub w j) (.col "idx")) = ofInt (evalZ (zg m pub w r) prevIdx)) : j = r - 1 := by
  simp only [prevIdx, evalZ, gh_idx hm j hj, gh_idx hm r hr] at h
  have l1 := Nat.lt_of_lt_of_le hj (ghRows_le m hm)
  have l2 := Nat.lt_of_lt_of_le hr (ghRows_le m hm)
  have h27 : (2 : Nat) ^ 27 < 2287828610704211969 := by decide
  have := ofInt_inj h (by omega) (by omega) (by omega) (by omega)
  omega

/-- `gh_chain`: inside a block, row `r` continues row `r - 1`. -/
theorem ghChain_row (hsat : Sat (aes128GcmDescriptor m) pub w) (hm1 : 1 ≤ m) (hm : m ≤ 2 ^ 20)
    (r : Nat) (hr : r < 128 * m) (hmid : r % 128 ≠ 0) {x : Bool}
    (hx : zg m pub w (r - 1) "xb" = bi x) (k : Nat) (hk : k < 128) :
    gb m pub w r (bitCol "zp" k) = znew m pub w (r - 1) x k ∧
      gb m pub w r (bitCol "v" k) = vnew m pub w (r - 1) k ∧
      gb m pub w r (bitCol "w" k) = gb m pub w (r - 1) (bitCol "w" ((k + 1) % 128)) := by
  have hR : r < 1 <<< ghLog m := Nat.lt_of_lt_of_le hr (ghRows_ge m hm1)
  have hR1 : r - 1 < 1 <<< ghLog m := by omega
  obtain ⟨j, hj, he⟩ := pull_row hsat (p := ghChain) mem_pull_ghChain (find_gh m) (find_gh m)
    (ghRows_p61 m hm) r hR (by
      rw [show ghChain.selector = .col "mid" from rfl, evalZ_col, rowZ_mask pub w (ghCol_mid m) hR]
      simp [hr, hmid])
  have he' : (ghChain.targetTuple.map fun e => ofInt (evalZ (zg m pub w j) e)) =
      ghChain.sourceTuple.map fun e => ofInt (evalZ (zg m pub w r) e) := he
  obtain ⟨h0, hb⟩ := tuple_bytes3 he'
  have hjr := gh_prev_row hm (by omega) hR hj h0
  subst hjr
  have hz : ∀ b < 16, byteVal (fun t => znew m pub w (r - 1) x (8 * b + (7 - t))) =
      byteVal (fun t => gb m pub w r (bitCol "zp" (8 * b + (7 - t)))) := fun b hb' => by
    have e := (hb b hb').1
    simp only [evalZ_byteE, z_row hsat (r - 1) hR1 hx b hb',
      evalZ_gPackBE hsat (f := "zp") (by decide) b hb' r hR] at e
    exact byte_int_eq (byteVal_lt _) (byteVal_lt _) e
  have hv : ∀ b < 16, byteVal (fun t => vnew m pub w (r - 1) (8 * b + (7 - t))) =
      byteVal (fun t => gb m pub w r (bitCol "v" (8 * b + (7 - t)))) := fun b hb' => by
    have e := (hb b hb').2.1
    simp only [evalZ_byteE, vn_row hsat (r - 1) hR1 b hb',
      evalZ_gPackBE hsat (f := "v") (by decide) b hb' r hR] at e
    exact byte_int_eq (byteVal_lt _) (byteVal_lt _) e
  have hw : ∀ b < 16, byteVal (fun t => gb m pub w (r - 1) (bitCol "w" ((8 * b + (7 - t) + 1) % 128))) =
      byteVal (fun t => gb m pub w r (bitCol "w" (8 * b + (7 - t)))) := fun b hb' => by
    have e := (hb b hb').2.2
    rw [rotPack, evalZ_byteLE _ _ (fun t => gb m pub w (r - 1) (bitCol "w" ((8 * b + (7 - t) + 1) % 128)))
        (fun t _ => evalZ_gBit hsat (f := "w") (by decide) (Nat.mod_lt _ (by decide)) (r - 1) hR1),
      evalZ_gPackBE hsat (f := "w") (by decide) b hb' r hR] at e
    exact byte_int_eq (byteVal_lt _) (byteVal_lt _) e
  exact ⟨(bits_of_bytes (F := fun k => znew m pub w (r - 1) x k)
      (G := fun k => gb m pub w r (bitCol "zp" k)) hz k hk).symm,
    (bits_of_bytes (F := fun k => vnew m pub w (r - 1) k) (G := fun k => gb m pub w r (bitCol "v" k)) hv k hk).symm,
    (bits_of_bytes (F := fun k => gb m pub w (r - 1) (bitCol "w" ((k + 1) % 128)))
      (G := fun k => gb m pub w r (bitCol "w" k)) hw k hk).symm⟩

/-- `gh_next`: block `i ≥ 1` starts with `Y_i` from the last row of block `i - 1`. -/
theorem ghNext_row (hsat : Sat (aes128GcmDescriptor m) pub w) (hm1 : 1 ≤ m) (hm : m ≤ 2 ^ 20)
    (r : Nat) (h128 : 128 ≤ r) (hr : r < 128 * m) (h0 : r % 128 = 0) {x : Bool}
    (hx : zg m pub w (r - 1) "xb" = bi x) (k : Nat) (hk : k < 128) :
    gb m pub w r (bitCol "w" k) = znew m pub w (r - 1) x k := by
  have hR : r < 1 <<< ghLog m := Nat.lt_of_lt_of_le hr (ghRows_ge m hm1)
  have hR1 : r - 1 < 1 <<< ghLog m := by omega
  obtain ⟨j, hj, he⟩ := pull_row hsat (p := ghNext) mem_pull_ghNext (find_gh m) (find_gh m)
    (ghRows_p61 m hm) r hR (by
      rw [show ghNext.selector = .col "nb" from rfl, evalZ_col, rowZ_mask pub w (ghCol_nb m) hR]
      simp [hr, h0, h128])
  have he' : ((EmitExpr.col "idx" :: bytesOf (byteE "z")).map fun e => ofInt (evalZ (zg m pub w j) e)) =
      (prevIdx :: bytesOf (packBE "w")).map fun e => ofInt (evalZ (zg m pub w r) e) := he
  obtain ⟨h0', hb⟩ := tuple_bytes1 he'
  have hjr := gh_prev_row hm (by omega) hR hj h0'
  subst hjr
  have hz : ∀ b < 16, byteVal (fun t => znew m pub w (r - 1) x (8 * b + (7 - t))) =
      byteVal (fun t => gb m pub w r (bitCol "w" (8 * b + (7 - t)))) := fun b hb' => by
    have e := hb b hb'
    simp only [evalZ_byteE, z_row hsat (r - 1) hR1 hx b hb',
      evalZ_gPackBE hsat (f := "w") (by decide) b hb' r hR] at e
    exact byte_int_eq (byteVal_lt _) (byteVal_lt _) e
  exact (bits_of_bytes (F := fun k => znew m pub w (r - 1) x k)
    (G := fun k => gb m pub w r (bitCol "w" k)) hz k hk).symm

/-- `gh_h`: every block starts with `V = H`, read from row `10` of `aes`. -/
theorem ghH_row (hsat : Sat (aes128GcmDescriptor m) pub w) (hm1 : 1 ≤ m) (hm : m ≤ 2 ^ 20)
    (r : Nat) (hr : r < 128 * m) (h0 : r % 128 = 0) (k : Nat) (hk : k < 128) :
    gb m pub w r (bitCol "v" k) = (aByte m pub w 10 "ho" (k / 8)).testBit (7 - k % 8) := by
  have hR : r < 1 <<< ghLog m := Nat.lt_of_lt_of_le hr (ghRows_ge m hm1)
  obtain ⟨j, hj, he⟩ := pull_row hsat (p := ghH) mem_pull_ghH (find_gh m) (find_aes m)
    (ghRows_p61 m hm) r hR (by
      rw [show ghH.selector = .col "first" from rfl, evalZ_col, rowZ_mask pub w (ghCol_first m) hR]
      simp [hr, h0])
  have hj' : j < 16 := hj
  have he' : ((EmitExpr.col "idx" :: bytesOf (packLE "ho")).map fun e => ofInt (evalZ (za m pub w j) e)) =
      (EmitExpr.const 10 :: bytesOf (packBE "v")).map fun e => ofInt (evalZ (zg m pub w r) e) := he
  obtain ⟨h0', hb⟩ := tuple_bytes1 he'
  simp only [evalZ, za_idx m pub w j hj'] at h0'
  have h10 : j = 10 := by
    have := ofInt_inj h0' (by omega) (by omega) (by omega) (by omega)
    omega
  subst h10
  have hb8 : k / 8 < 16 := by omega
  have e := hb (k / 8) hb8
  simp only [evalZ_aPack hsat (f := "ho") (by decide) hb8 10 (by decide),
    evalZ_gPackBE hsat (f := "v") (by decide) (k / 8) hb8 r hR] at e
  rw [byte_int_eq (aByte_lt _ _ _) (byteVal_lt _) e, testBit_byteVal _ _ (by omega),
    show 8 * (k / 8) + (7 - (7 - k % 8)) = k by omega]

end Facts

end Dsig.Emit.Aes128Gcm
