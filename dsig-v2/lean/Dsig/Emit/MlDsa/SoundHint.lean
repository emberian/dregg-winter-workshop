import Dsig.Emit.MlDsa.SoundNtt
import Dsig.Emit.MlDsa.Tables
import Dsig.Emit.MlDsa.Parts

/-! # The `h` table of `mldsa65_verify`: Decompose, UseHint and the hint weight

Row `t = 256 r + j < 1536` holds `w = w'_approx,r[j]`, checks `w < q`, and computes `UseHint(hb, w)`
in the bits `o0..o3` (`useHint_circuit`, against Algorithms 36 and 40). The running sum `acc` of
the hint bits is at most `omega` on the last live row.

Everything but `h_w` is about the shared tables `DS` (`Dsig.Emit.MlDsa.Parts`), so it holds for
every descriptor containing them. `h_w` is the pull of `mlDsa65Descriptor` that reads `w` from the
row machine `m`.
-/
namespace Dsig.Emit.MlDsa

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect

set_option autoImplicit false

/-- **UseHint in the circuit.** The integer facts the `h` gates establish determine
    `UseHint(hb, w)` of FIPS 204 Algorithm 40. -/
theorem useHint_circuit (w hp s : Nat) (pos hb : Bool) (o : Nat) (c1 c2 : Int)
    (hw : w ≤ q - 1) (hdec : w + (gamma2 - 1) = 2 * gamma2 * hp + s) (hs : s + 512 < 2 ^ 19)
    (hpos : pos = true ↔ gamma2 ≤ s) (ho : o < 16)
    (huse : (o : Int) + 16 * c1 =
      (hp : Int) + (if hb then (if pos then 1 else -1) else 0) + 16 * c2) :
    useHint hb w = o := by
  unfold useHint decompose
  have hwq : w % q = w := Nat.mod_eq_of_lt (by unfold q at *; omega)
  simp only [hwq]
  unfold q gamma2 at *
  cases hb <;> cases pos <;> simp at hpos huse ⊢ <;> (repeat' (first | split | dsimp only at *)) <;>
    omega

abbrev hT : EmitTable := hTable

theorem find_h : DS.tables.find? (fun t => t.name == "h") = some hT := rfl

theorem hGate_mem {g : EmitPolyGate} (hg : g ∈ hGates) : g ∈ DS.polyGates :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ hg)))

theorem hPull_mem {p : EmitLogUpPull} (hp : p ∈ hPulls.tail) : p ∈ DS.logupPulls :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ hp)))

theorem find_h_live : hT.columns.find? (fun x => x.name == "live") =
    some (.preprocessedValues "live" ((List.range 2048).map fun t => b2n (t < hLive))) := rfl
theorem find_h_first : hT.columns.find? (fun x => x.name == "first") =
    some (.preprocessedValues "first" ((List.range 2048).map fun t => b2n (t == 0))) := rfl
theorem find_h_nf : hT.columns.find? (fun x => x.name == "nf") =
    some (.preprocessedValues "nf" ((List.range 2048).map fun t => b2n (1 ≤ t && t < hLive))) := rfl
theorem find_h_last : hT.columns.find? (fun x => x.name == "last") =
    some (.preprocessedValues "last" ((List.range 2048).map fun t => b2n (t == hLive - 1))) := rfl
theorem find_h_wa : hT.columns.find? (fun x => x.name == "wa") =
    some (.preprocessedValues "wa" ((List.range 2048).map fun t =>
      if t < hLive then nttAddr (12 + t / 256) 0 (t % 256) else 0)) := rfl
theorem find_h_i : hT.columns.find? (fun x => x.name == "i") = some (.preprocessedIndex "i") := rfl

theorem b2n_lt (b : Bool) : b2n b < p61 := by cases b <;> decide

section
variable {pub wit : TableAssignment} (hsat : Sat DS pub wit)
include hsat

abbrev he (pub wit : TableAssignment) (t : Nat) : String → Int := rowZ (d := DS) pub wit hT t

omit hsat in
theorem he_nn (t : Nat) (c : String) : 0 ≤ he pub wit t c := rowZ_nonneg _ _ _ _ _

omit hsat in
theorem he_lt (t : Nat) (c : String) : he pub wit t c < 2287828610704211969 := rowZ_lt _ _ _ _ _

theorem h_gate {g : EmitPolyGate} (hg : g ∈ hGates) (ht : g.table = "h") (t : Nat) (htl : t < 2048) :
    evalZ (he pub wit t) g.expr % (p61 : Int) = 0 :=
  polyGate_rowZ (t := hT) (by rw [ht]; exact find_h) (hsat.1 g (hGate_mem hg)) t htl

theorem h_bit {c : String} (hc : c ∈ hBitCols) (t : Nat) (htl : t < 2048) :
    he pub wit t c = 0 ∨ he pub wit t c = 1 := by
  have hg : mkBoolGate s!"hb_{c}" "h" c ∈ hGates :=
    List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  exact bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _) (h_gate hsat hg rfl t htl)

theorem h_pack {cs : List String} (hcs : ∀ c ∈ cs, c ∈ hBitCols) (t : Nat) (htl : t < 2048) :
    0 ≤ evalZ (he pub wit t) (packL cs) ∧ evalZ (he pub wit t) (packL cs) < ((2 ^ cs.length : Nat) : Int) :=
  packL_bounds _ cs fun c hc => h_bit hsat (hcs c hc) t htl

omit hsat in
theorem he_live (t : Nat) (ht : t < hLive) : he pub wit t "live" = 1 := by
  show rowZ (d := DS) pub wit hT t "live" = 1
  rw [rowZ_pre find_h_live t (by unfold hLive at ht; omega) (b2n_lt _)]
  simp [b2n, ht]

/-- The integer facts of a live row of `h`. -/
structure HRow (pub wit : TableAssignment) (t : Nat) : Prop where
  wb_lt : evalZ (he pub wit t) (packL wbBits) ≤ (q : Int) - 1
  dec : evalZ (he pub wit t) (packL wbBits) + ((gamma2 - 1 : Nat) : Int) =
    2 * (gamma2 : Int) * evalZ (he pub wit t) (packL hpBits) + evalZ (he pub wit t) (packL sBits)
  srange : evalZ (he pub wit t) (packL sBits) + 512 < 2 ^ 19
  pos : he pub wit t "pos" = 1 ↔ (gamma2 : Int) ≤ evalZ (he pub wit t) (packL sBits)
  use : evalZ (he pub wit t) (packL oBits) + 16 * he pub wit t "c1" =
    evalZ (he pub wit t) (packL hpBits) +
      he pub wit t "hb" * (2 * he pub wit t "pos" - 1) + 16 * he pub wit t "c2"

set_option maxHeartbeats 400000 in
theorem h_row (t : Nat) (ht : t < hLive) : HRow pub wit t := by
  have htl : t < 2048 := by unfold hLive at ht; omega
  have hl := he_live (pub := pub) (wit := wit) t ht
  have bits : ∀ c ∈ hBitCols, he pub wit t c = 0 ∨ he pub wit t c = 1 := fun c hc => h_bit hsat hc t htl
  have pWB := h_pack hsat (cs := wbBits) (by decide) t htl
  have pWC := h_pack hsat (cs := wcBits) (by decide) t htl
  have pHP := h_pack hsat (cs := hpBits) (by decide) t htl
  have pS := h_pack hsat (cs := sBits) (by decide) t htl
  have pSD := h_pack hsat (cs := sdBits) (by decide) t htl
  have pD := h_pack hsat (cs := dBitsH) (by decide) t htl
  have pO := h_pack hsat (cs := oBits) (by decide) t htl
  have bpos := bits "pos" (by decide)
  have bhb := bits "hb" (by decide)
  have bc1 := bits "c1" (by decide)
  have bc2 := bits "c2" (by decide)
  have gCanon := h_gate hsat (g := g_h_canon) (by simp [hGates]) rfl t htl
  have gDec := h_gate hsat (g := g_h_dec) (by simp [hGates]) rfl t htl
  have gSr := h_gate hsat (g := g_h_srange) (by simp [hGates]) rfl t htl
  have gPos := h_gate hsat (g := g_h_pos) (by simp [hGates]) rfl t htl
  have gUse := h_gate hsat (g := g_h_use) (by simp [hGates]) rfl t htl
  simp only [g_h_canon, g_h_dec, g_h_srange, g_h_pos, g_h_use, gate, live, c, k, one_minus,
    evalZ, evalZAdd, evalZMul, hl, Int.one_mul, Int.mul_one, Int.add_zero] at gCanon gDec gSr gPos gUse
  rw [show wbBits.length = 23 by decide] at pWB
  rw [show wcBits.length = 23 by decide] at pWC
  rw [show hpBits.length = 5 by decide] at pHP
  rw [show sBits.length = 19 by decide] at pS
  rw [show sdBits.length = 19 by decide] at pSD
  rw [show dBitsH.length = 18 by decide] at pD
  rw [show oBits.length = 4 by decide] at pO
  have key : evalZ (he pub wit t) (packL wbBits) ≤ (q : Int) - 1 ∧
      evalZ (he pub wit t) (packL wbBits) + ((gamma2 - 1 : Nat) : Int) =
        2 * (gamma2 : Int) * evalZ (he pub wit t) (packL hpBits) + evalZ (he pub wit t) (packL sBits) ∧
      evalZ (he pub wit t) (packL sBits) + 512 < 2 ^ 19 ∧
      (he pub wit t "pos" = 1 ↔ (gamma2 : Int) ≤ evalZ (he pub wit t) (packL sBits)) ∧
      evalZ (he pub wit t) (packL oBits) + 16 * he pub wit t "c1" =
        evalZ (he pub wit t) (packL hpBits) +
          he pub wit t "hb" * (2 * he pub wit t "pos" - 1) + 16 * he pub wit t "c2" := by
    generalize evalZ (he pub wit t) (packL wbBits) = WB at *
    generalize evalZ (he pub wit t) (packL wcBits) = WC at *
    generalize evalZ (he pub wit t) (packL hpBits) = HP at *
    generalize evalZ (he pub wit t) (packL sBits) = S at *
    generalize evalZ (he pub wit t) (packL sdBits) = SD at *
    generalize evalZ (he pub wit t) (packL dBitsH) = DD at *
    generalize evalZ (he pub wit t) (packL oBits) = O at *
    generalize he pub wit t "pos" = P at *
    generalize he pub wit t "hb" = HB at *
    generalize he pub wit t "c1" = C1 at *
    generalize he pub wit t "c2" = C2 at *
    unfold q gamma2 at *
    have e1 := gate_zero gCanon (by constructor <;> omega)
    have e2 := gate_zero gDec (by constructor <;> omega)
    have e3 := gate_zero gSr (by constructor <;> omega)
    rcases bpos with rfl | rfl <;> rcases bhb with rfl | rfl <;> rcases bc1 with rfl | rfl <;>
      rcases bc2 with rfl | rfl <;>
    · simp only [Int.zero_mul, Int.one_mul, Int.mul_one, Int.sub_zero, Int.zero_add, Int.add_zero,
        Int.mul_zero] at gPos gUse
      have e4 := gate_zero gPos (by constructor <;> omega)
      have e5 := gate_zero gUse (by constructor <;> omega)
      refine ⟨by omega, by omega, by omega, ?_, by omega⟩
      constructor <;> intro h <;> omega
  exact ⟨key.1, key.2.1, key.2.2.1, key.2.2.2.1, key.2.2.2.2⟩

/-! ## Pulls of `h` -/

omit hsat in
theorem find_m : D.tables.find? (fun t => t.name == "m") = some (memTable memLog mlProg) := rfl

omit hsat in
theorem find_m_i : (memTable memLog mlProg).columns.find? (fun x => x.name == "i") =
    some (.preprocessedIndex "i") := rfl

omit hsat in
theorem find_kin : DS.tables.find? (fun t => t.name == "kin") = some kinTable := rfl

omit hsat in
theorem find_kin_i : kinTable.columns.find? (fun x => x.name == "i") = some (.preprocessedIndex "i") :=
  rfl

omit hsat in
theorem find_h_ka (b : Nat) (hb : b < 4) : hT.columns.find? (fun x => x.name == s!"ka{b}") =
    some (.preprocessedValues s!"ka{b}" ((List.range 2048).map fun t =>
      if t < hLive then kinRowOfMsgBit (512 + 4 * t + b) else 0)) := by
  have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl

omit hsat in
theorem shift_lt (L : Nat) (hL : L ≤ 24) : (1 <<< L) < p61 := shift_lt_p61 hL

/-- The four bits of `UseHint` on row `t` of `h` are the message bits `512 + 4 t + b` the sponge
    absorbs. -/
theorem h_k (t : Nat) (ht : t < hLive) (b : Nat) (hb : b < 4) :
    rowZ (d := DS) pub wit kinTable (kinRowOfMsgBit (512 + 4 * t + b)) "blk" = he pub wit t s!"o{b}" := by
  have htl : t < 2048 := by unfold hLive at ht; omega
  have hrow : kinRowOfMsgBit (512 + 4 * t + b) < 32768 := by
    unfold kinRowOfMsgBit hLive at *; omega
  have hmem : pullIdx s!"h_k{b}" "h" "kin" "live" s!"mw{b}" (c s!"ka{b}") [c s!"o{b}"] [c "blk"] ∈
      DS.logupPulls :=
    hPull_mem (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩))
  have h := pull_idx (p := pullIdx s!"h_k{b}" "h" "kin" "live" s!"mw{b}" (c s!"ka{b}") [c s!"o{b}"]
      [c "blk"]) find_h find_kin (shift_lt 11 (by decide)) (shift_lt 15 (by decide))
    (hsat.2.1 _ hmem) find_kin_i rfl rfl t htl
    (act_of_pre find_h_live t htl (by simp [b2n, ht]))
    (a := kinRowOfMsgBit (512 + 4 * t + b))
    (by
      show rowZ (d := DS) pub wit hT t s!"ka{b}" = _
      rw [rowZ_pre (find_h_ka b hb) t htl (by simp only [ht, ite_true]; unfold p61; omega)]
      simp [ht])
    hrow
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, ofInt_eq_iff] at h
  have u0 := he_nn (pub := pub) (wit := wit) t s!"o{b}"
  have u1 := he_lt (pub := pub) (wit := wit) t s!"o{b}"
  have v0 := rowZ_nonneg (d := DS) pub wit kinTable (kinRowOfMsgBit (512 + 4 * t + b)) "blk"
  have v1 := rowZ_lt (d := DS) pub wit kinTable (kinRowOfMsgBit (512 + 4 * t + b)) "blk"
  exact eq_of_emod_eq h (by omega) (by omega)

/-! ## The hint weight -/

/-- The hint bit of row `t`. -/
def hbN (pub wit : TableAssignment) (t : Nat) : Nat := if he pub wit t "hb" = 1 then 1 else 0

theorem he_hb (t : Nat) (ht : t < 2048) : he pub wit t "hb" = (hbN pub wit t : Int) := by
  unfold hbN
  rcases h_bit hsat (c := "hb") (by decide) t ht with h | h <;> simp [h]

omit hsat in
theorem sumRange_succ (n : Nat) (f : Nat → Nat) : sumRange (n + 1) f = sumRange n f + f n := by
  simp [sumRange, List.range_succ, List.foldl_append]

omit hsat in
theorem sumRange_le (n : Nat) (f : Nat → Nat) (h : ∀ i, i < n → f i ≤ 1) : sumRange n f ≤ n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange_succ]
    have := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    omega

omit hsat in
theorem sumRange_add (n : Nat) (f : Nat → Nat) :
    ∀ m, sumRange (n + m) f = sumRange n f + sumRange m (fun i => f (n + i))
  | 0 => by simp [sumRange]
  | m + 1 => by
    rw [← Nat.add_assoc, sumRange_succ, sumRange_add n f m, sumRange_succ]
    omega

omit hsat in
theorem sumRange_nest (b : Nat) (f : Nat → Nat) :
    ∀ a, sumRange a (fun r => sumRange b (fun j => f (b * r + j))) = sumRange (b * a) f
  | 0 => by simp [sumRange]
  | a + 1 => by
    rw [sumRange_succ, sumRange_nest b f a, Nat.mul_succ, sumRange_add]

theorem h_acc_chain : ∀ t, t < hLive →
    he pub wit t "acc" = (sumRange (t + 1) (hbN pub wit) : Int)
  | 0, ht => by
    have g0 := h_gate hsat (g := g_h_acc0) (by simp [hGates]) rfl 0 (by decide)
    have gA := h_gate hsat (g := g_h_acc) (by simp [hGates]) rfl 0 (by decide)
    simp only [g_h_acc0, g_h_acc, gate, live, c, evalZ, evalZAdd, evalZMul, Int.mul_one,
      Int.add_zero] at g0 gA
    rw [show he pub wit 0 "first" = 1 by
      show rowZ (d := DS) pub wit hT 0 "first" = 1
      rw [rowZ_pre find_h_first 0 (by decide) (b2n_lt _)]; rfl] at g0
    rw [he_live (pub := pub) (wit := wit) 0 ht, he_hb hsat 0 (by decide)] at gA
    have hb := h_bit hsat (c := "hb") (by decide) 0 (by decide)
    have a0 := he_nn (pub := pub) (wit := wit) 0 "accin"
    have a1 := he_lt (pub := pub) (wit := wit) 0 "accin"
    have b0 := he_nn (pub := pub) (wit := wit) 0 "acc"
    have b1 := he_lt (pub := pub) (wit := wit) 0 "acc"
    have hhb : hbN pub wit 0 ≤ 1 := by unfold hbN; split <;> omega
    rw [Int.one_mul] at g0
    have e0 := eq_zero_of_emod_eq_zero g0 (by omega) (by omega)
    rw [e0, Int.one_mul] at gA
    have e1 := eq_zero_of_emod_eq_zero gA (by omega) (by omega)
    rw [show sumRange (0 + 1) (hbN pub wit) = hbN pub wit 0 by simp [sumRange]]
    omega
  | t + 1, ht => by
    have ih := h_acc_chain t (by omega)
    have htl : t + 1 < 2048 := by unfold hLive at ht; omega
    have gA := h_gate hsat (g := g_h_acc) (by simp [hGates]) rfl (t + 1) htl
    simp only [g_h_acc, gate, live, c, evalZ, evalZAdd, evalZMul, Int.mul_one, Int.add_zero] at gA
    rw [he_live (pub := pub) (wit := wit) (t + 1) ht, he_hb hsat (t + 1) htl, Int.one_mul] at gA
    have hch := pull_idx (p := p_h_chain) find_h find_h (shift_lt 11 (by decide))
      (shift_lt 11 (by decide)) (hsat.2.1 _ (hPull_mem (by simp [hPulls]))) find_h_i rfl rfl
      (t + 1) htl (act_of_pre find_h_nf (t + 1) htl (by simp [b2n, ht])) (a := t)
      (by
        simp only [k, evalZ]
        show rowZ (d := DS) pub wit hT (t + 1) "i" - _ = _
        rw [rowZ_idx find_h_i (t + 1) (by unfold p61; omega)]
        simp)
      (show t < 2048 by omega)
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, ofInt_eq_iff, c,
      evalZ] at hch
    change he pub wit t "acc" % _ = he pub wit (t + 1) "accin" % _ at hch
    rw [ih] at hch
    have hs := sumRange_le (t + 1) (hbN pub wit) (fun i _ => by unfold hbN; split <;> omega)
    have hhb : hbN pub wit (t + 1) ≤ 1 := by unfold hbN; split <;> omega
    have a0 := he_nn (pub := pub) (wit := wit) (t + 1) "accin"
    have a1 := he_lt (pub := pub) (wit := wit) (t + 1) "accin"
    have b0 := he_nn (pub := pub) (wit := wit) (t + 1) "acc"
    have b1 := he_lt (pub := pub) (wit := wit) (t + 1) "acc"
    have hp := p61_cast
    have e0 : he pub wit (t + 1) "accin" = (sumRange (t + 1) (hbN pub wit) : Int) := by
      rw [hp] at hch; unfold hLive at ht; omega
    rw [e0] at gA
    have e1 := eq_zero_of_emod_eq_zero gA (by unfold hLive at ht; omega) (by unfold hLive at ht; omega)
    rw [sumRange_succ (t + 1)]
    push_cast
    omega

/-- **The hint weight, exactly**: at most `omega` hint bits are set. -/
theorem h_weight : sumRange hLive (hbN pub wit) ≤ omega := by
  have gW := h_gate hsat (g := g_h_weight) (by simp [hGates]) rfl (hLive - 1) (by decide)
  simp only [g_h_weight, gate, c, k, evalZ, evalZAdd, evalZMul, Int.mul_one, Int.add_zero] at gW
  rw [show he pub wit (hLive - 1) "last" = 1 by
    show rowZ (d := DS) pub wit hT (hLive - 1) "last" = 1
    rw [rowZ_pre find_h_last (hLive - 1) (by decide) (b2n_lt _)]; rfl, Int.one_mul,
    h_acc_chain hsat (hLive - 1) (by decide)] at gW
  have pE := h_pack hsat (cs := eBits) (by decide) (hLive - 1) (by decide)
  rw [show eBits.length = 6 by decide] at pE
  have hs := sumRange_le (hLive - 1 + 1) (hbN pub wit) (fun i _ => by unfold hbN; split <;> omega)
  rw [show hLive - 1 + 1 = hLive by decide] at hs gW
  unfold Dsig.Emit.MlDsa.omega at *
  generalize sumRange hLive (hbN pub wit) = W at *
  have := eq_zero_of_emod_eq_zero gW (by unfold hLive at hs; omega) (by unfold hLive at hs; omega)
  omega

end

/-! ## The pull into the row machine -/

section
variable {pub wit : TableAssignment} (hsat : Sat D pub wit)
include hsat

/-- Row `t` of `h` holds `w'_approx` coefficient `t mod 256` of row `t / 256`. -/
theorem h_w (t : Nat) (ht : t < hLive) :
    evalZ (he pub wit t) (packL wbBits) = (mv pub wit (nttAddr (12 + t / 256) 0 (t % 256)) : Int) := by
  have htl : t < 2048 := by unfold hLive at ht; omega
  have ha : nttAddr (12 + t / 256) 0 (t % 256) < 65536 := by unfold nttAddr hLive at *; omega
  have hmem : p_h_w ∈ D.logupPulls :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ (by simp [hPulls])))))
  have h := pull_idx (p := p_h_w) (src := hT) (show D.tables.find? (fun t => t.name == "h") = some hT from rfl)
    find_m (shift_lt 11 (by decide)) (shift_lt 16 (by decide)) (hsat.2.1 _ hmem) find_m_i rfl rfl t htl
    (act_of_pre find_h_live t htl (by simp [b2n, ht]))
    (a := nttAddr (12 + t / 256) 0 (t % 256))
    (by
      show rowZ (d := D) pub wit hT t "wa" = _
      rw [rowZ_pre find_h_wa t htl (by simp only [ht, ite_true]; unfold nttAddr p61; omega)]
      simp [ht])
    ha
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  have hv := val_bounds hasMem hsat _ ha
  have hc := memVal_cast hasMem hsat _ ha
  have pWB : 0 ≤ evalZ (rowZ (d := D) pub wit hT t) (packL wbBits) ∧
      evalZ (rowZ (d := D) pub wit hT t) (packL wbBits) < ((2 ^ wbBits.length : Nat) : Int) :=
    h_pack (sharedPart_of_base hsat) (cs := wbBits) (by decide) t htl
  rw [show wbBits.length = 23 by decide] at pWB
  change evalZ (rowZ (d := D) pub wit hT t) (packL wbBits) = _
  simp only [menv] at hv hc pWB h ⊢
  have := int_eq_of_ofInt h (by constructor <;> omega) (by constructor <;> omega)
  rw [← this]
  exact hc.symm

end

end Dsig.Emit.MlDsa
