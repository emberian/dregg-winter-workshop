import Dsig.Emit.MlDsa.SoundSb
import Dsig.Emit.MlDsa.Shake

/-! # The sponge wiring of `mldsa65_verify`

Row `2048 p + i` of `kin` / `kout` is bit `i` of the state entering / leaving Keccak
permutation `p`. `Sat` constrains how the input of each permutation is formed (`kin_bit`): the
message and padding bits of SHAKE256(`mu || w1Encode(w1)`) for `p ≤ 6`, the previous output XOR
the next block for `1 ≤ p ≤ 6`, `c_tilde || pad` for `p = 7` (`c_tilde` being the first 384
output bits of permutation `6`), and `kout[7]` for `p = 8` (the second squeeze block of
`SampleInBall`). It does not constrain the permutation itself: that is the `keccak24` call,
carried here as the hypothesis `KeccakPermutationRelation`.
-/
namespace Dsig.Emit.MlDsa

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect

set_option autoImplicit false

/-- The input state of permutation `p`, read from `kin.bit`. -/
def kinState (pub wit : TableAssignment) (p : Nat) : Array UInt64 :=
  ofBits fun n => decide (rowZ (d := DS) pub wit kinTable (2048 * p + n) "bit" = 1)

/-- **The Keccak relation of the base descriptor's `keccak24` call** `mldsa_perm`: output bit
    `n < 1600` of each of the nine permutations is bit `n` of Keccak-f[1600] of its input bits.
    For the descriptors with the Keccak-f tables (`mlDsa65DescriptorK`,
    `mlDsa65ResidueDescriptor`) it follows from `Sat` of their part `DK`
    (`Dsig.Emit.MlDsa.KF.keccakPermutationRelation_of_sat`). The ideal check of `dsig-piop`
    (`IdealOracle::keccak_relation`) also requires the bits `1600 ..` of each instance to be `0`,
    so it implies this relation. -/
def KeccakPermutationRelation (pub wit : TableAssignment) : Prop :=
  ∀ p, p < 9 → ∀ n, n < 1600 →
    rowZ (d := DS) pub wit koutTable (2048 * p + n) "bit" =
      if laneBit (keccakF (kinState pub wit p)) n then 1 else 0

theorem kGate_mem {g : EmitPolyGate} (hg : g ∈ kGates) : g ∈ DS.polyGates :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hg)))

theorem kPull_mem {p : EmitLogUpPull} (hp : p ∈ kPulls) : p ∈ DS.logupPulls :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp)))

theorem find_kout_i : koutTable.columns.find? (fun x => x.name == "i") = some (.preprocessedIndex "i") := rfl

theorem find_kin_sx : kinTable.columns.find? (fun x => x.name == "sx") =
    some (.preprocessedValues "sx" ((List.range kRowsN).map fun r => b2n (kinXor (r / 2048) (r % 2048)))) := rfl
theorem find_kin_pa : kinTable.columns.find? (fun x => x.name == "pa") =
    some (.preprocessedValues "pa" ((List.range kRowsN).map fun r =>
      if kinXor (r / 2048) (r % 2048) then
        2048 * (r / 2048 - 1) + r % 2048
      else 0)) := rfl
theorem find_kin_isc : kinTable.columns.find? (fun x => x.name == "isc") =
    some (.preprocessedValues "isc" ((List.range kRowsN).map fun r =>
      b2n (kinConst (r / 2048) (r % 2048)).isSome)) := rfl
theorem find_kin_cv : kinTable.columns.find? (fun x => x.name == "cv") =
    some (.preprocessedValues "cv" ((List.range kRowsN).map fun r =>
      (kinConst (r / 2048) (r % 2048)).getD 0)) := rfl
theorem find_kin_ismu : kinTable.columns.find? (fun x => x.name == "ismu") =
    some (.preprocessedValues "ismu" ((List.range kRowsN).map fun r => b2n (r < 512))) := rfl

theorem kinConst_lt (p i : Nat) : (kinConst p i).getD 0 < 2 := by
  unfold kinConst
  split
  · decide
  · split
    · dsimp only; split
      · decide
      · simp only [Option.getD_some]; unfold b2n; split <;> decide
    · split
      · split
        · decide
        · simp only [Option.getD_some]; unfold b2n; split <;> decide
      · decide

section
variable {pub wit : TableAssignment} (hsat : Sat DS pub wit)
include hsat

theorem kin_bitcol {c : String} (hc : c ∈ ["bit", "blk", "prev"]) (r : Nat) (hr : r < 32768) :
    rowZ (d := DS) pub wit kinTable r c = 0 ∨ rowZ (d := DS) pub wit kinTable r c = 1 :=
  bit_col hsat (n := s!"kinb_{c}") (kGate_mem (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)))
    find_kin r hr

theorem kin_gate {g : EmitPolyGate} (hg : g ∈ kGates) (ht : g.table = "kin") (r : Nat) (hr : r < 32768) :
    evalZ (rowZ (d := DS) pub wit kinTable r) g.expr % (p61 : Int) = 0 :=
  polyGate_rowZ (t := kinTable) (by rw [ht]; exact find_kin) (hsat.1 g (kGate_mem hg)) r hr

/-- The input bit of row `r` of `kin`: `prev XOR blk` on continuation rows, `blk` otherwise. -/
theorem kin_bit (r : Nat) (hr : r < 32768) :
    rowZ (d := DS) pub wit kinTable r "bit" =
      if kinXor (r / 2048) (r % 2048) then
        (if rowZ (d := DS) pub wit kinTable r "prev" = rowZ (d := DS) pub wit kinTable r "blk" then 0 else 1)
      else rowZ (d := DS) pub wit kinTable r "blk" := by
  have gX := kin_gate hsat (g := g_k_xor) (by simp [kGates]) rfl r hr
  have gP := kin_gate hsat (g := g_k_plain) (by simp [kGates]) rfl r hr
  simp only [g_k_xor, g_k_plain, gate, c, k, one_minus, evalZ, evalZAdd, evalZMul, Int.mul_one,
    Int.add_zero] at gX gP
  rw [rowZ_pre find_kin_sx r hr (b2n_lt _)] at gX gP
  have bb := kin_bitcol hsat (c := "bit") (by decide) r hr
  have bl := kin_bitcol hsat (c := "blk") (by decide) r hr
  have bp := kin_bitcol hsat (c := "prev") (by decide) r hr
  unfold b2n at gX gP
  generalize rowZ (d := DS) pub wit kinTable r "bit" = B at *
  generalize rowZ (d := DS) pub wit kinTable r "blk" = L at *
  generalize rowZ (d := DS) pub wit kinTable r "prev" = P at *
  generalize kinXor (r / 2048) (r % 2048) = X at *
  cases X <;>
    rcases bb with rfl | rfl <;> rcases bl with rfl | rfl <;> rcases bp with rfl | rfl <;>
    simp at gX gP ⊢ <;> (try simp only [p61_cast] at gX) <;> (try simp only [p61_cast] at gP) <;> omega

/-- A continuation row reads `prev` from the output row `pa`. -/
theorem kin_prev (r : Nat) (hr : r < 32768) (hx : kinXor (r / 2048) (r % 2048) = true) :
    rowZ (d := DS) pub wit kinTable r "prev" =
      rowZ (d := DS) pub wit koutTable (2048 * (r / 2048 - 1) + r % 2048) "bit" := by
  have hpa : 2048 * (r / 2048 - 1) + r % 2048 < 32768 := by omega
  have h := pull_idx (p := p_k_prev) find_kin find_kout (shift_lt 15 (by decide)) (shift_lt 15 (by decide))
    (hsat.2.1 _ (kPull_mem (by simp [kPulls]))) find_kout_i rfl rfl r hr
    (act_of_pre find_kin_sx r hr (by simp [b2n, hx]))
    (a := 2048 * (r / 2048 - 1) + r % 2048)
    (by
      show rowZ (d := DS) pub wit kinTable r "pa" = _
      rw [rowZ_pre find_kin_pa r hr (by simp only [hx, ite_true]; unfold p61; omega)]
      simp [hx])
    hpa
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, ofInt_eq_iff, c, evalZ] at h
  exact (rowZ_eq_of_ofInt h).symm

/-- A row with a fixed block bit holds it. -/
theorem kin_const (r : Nat) (hr : r < 32768) (v : Nat) (hv : kinConst (r / 2048) (r % 2048) = some v) :
    rowZ (d := DS) pub wit kinTable r "blk" = v := by
  have g := kin_gate hsat (g := g_k_const) (by simp [kGates]) rfl r hr
  simp only [g_k_const, gate, c, evalZ, evalZAdd, evalZMul, Int.mul_one, Int.add_zero] at g
  have hv2 : v < 2 := by have := kinConst_lt (r / 2048) (r % 2048); rw [hv] at this; simpa using this
  rw [rowZ_pre find_kin_isc r hr (b2n_lt _), rowZ_pre find_kin_cv r hr (by rw [hv]; simp; unfold p61; omega),
    hv] at g
  simp only [b2n, Option.isSome_some, ite_true, Int.ofNat_one, Int.one_mul, Option.getD_some] at g
  have := rowZ_nonneg (d := DS) pub wit kinTable r "blk"
  have := rowZ_lt (d := DS) pub wit kinTable r "blk"
  have := eq_zero_of_emod_eq_zero g (by omega) (by omega)
  omega

/-- The first 512 block bits are the public bits of `mu`. -/
theorem kin_mu (r : Nat) (hr : r < 512) :
    rowZ (d := DS) pub wit kinTable r "blk" = rowZ (d := DS) pub wit kinTable r "mub" := by
  have g := kin_gate hsat (g := g_k_mu) (by simp [kGates]) rfl r (by omega)
  simp only [g_k_mu, gate, c, evalZ, evalZAdd, evalZMul, Int.mul_one, Int.add_zero] at g
  rw [rowZ_pre find_kin_ismu r (by unfold kRowsN; omega) (b2n_lt _)] at g
  simp only [b2n, hr, decide_true, ite_true, Int.ofNat_one, Int.one_mul] at g
  have := rowZ_nonneg (d := DS) pub wit kinTable r "blk"
  have := rowZ_lt (d := DS) pub wit kinTable r "blk"
  have := rowZ_nonneg (d := DS) pub wit kinTable r "mub"
  have := rowZ_lt (d := DS) pub wit kinTable r "mub"
  have := eq_zero_of_emod_eq_zero g (by omega) (by omega)
  omega

/-- `0`/`1` of a bit. -/
def bI (b : Bool) : Int := if b then 1 else 0

omit hsat in
theorem decide_bI (b : Bool) : decide (bI b = 1) = b := by cases b <;> decide

omit hsat in
theorem kinState_eq (p : Nat) (st : Array UInt64) (hst : st.size = 25)
    (h : ∀ n, n < 1600 → rowZ (d := DS) pub wit kinTable (2048 * p + n) "bit" = bI (laneBit st n)) :
    kinState pub wit p = st := by
  unfold kinState
  rw [ofBits_congr _ (laneBit st) (fun n hn => by rw [h n hn, decide_bI]), ofBits_laneBit st hst]

omit hsat in
/-- The xor of two bits, as the circuit's `if`. -/
theorem bI_xor (a b : Bool) : (if bI a = bI b then (0 : Int) else 1) = bI (a ^^ b) := by
  cases a <;> cases b <;> decide

/-- **The absorb phase.** With the 832-byte message `msg` in the message rows of `kin`, the input of
    permutation `p ≤ 6` is the absorb state of SHAKE256(`msg`) XOR block `p`. -/
theorem kin_chain (hK : KeccakPermutationRelation pub wit) (msg : List UInt8) (hlen : msg.length = 832)
    (hmsg : ∀ n, n < 6656 → rowZ (d := DS) pub wit kinTable (kinRowOfMsgBit n) "blk" =
      bI ((msg.getD (n / 8) 0).toNat.testBit (n % 8))) :
    ∀ p, p ≤ 6 → kinState pub wit p = xorBytes (absorbChain msg p) (padBlock msg p) := by
  have hpad := shakePad_832 msg hlen
  have hplen : (shakePad 136 msg).length = 136 * 7 := by rw [hpad]; simp [hlen]
  -- the state before permutation `p`, and its size
  have hsz : ∀ p, (absorbChain msg p).size = 25 := by
    intro p; cases p with
    | zero => rfl
    | succ p => exact keccakF_size _
  intro p
  induction p with
  | zero =>
    intro _
    apply kinState_eq 0 _ (by rw [xorBytes_size]; exact hsz 0)
    intro n hn
    have hr : 2048 * 0 + n < 32768 := by omega
    rw [kin_bit hsat _ hr]
    rw [laneBit_xorBytes _ (hsz 0) _
      (Nat.le_trans (Nat.le_of_eq (padBlock_length msg 0 7 hplen (by decide))) (by decide)) n,
      padBlock_length msg 0 7 hplen (by decide)]
    have hx : kinXor ((2048 * 0 + n) / 2048) ((2048 * 0 + n) % 2048) = false := by
      unfold kinXor; simp; omega
    simp only [hx, Bool.false_eq_true, ite_false]
    have hz : laneBit (absorbChain msg 0) n = false := by
      simp [absorbChain, zeroState, laneBit, Array.getD]
    rw [hz, Bool.false_xor]
    by_cases hn1 : n < 1088
    · rw [show (2048 * 0 + n) = kinRowOfMsgBit (1088 * 0 + n) by unfold kinRowOfMsgBit; omega]
      by_cases hm : 1088 * 0 + n < 6656
      · rw [hmsg _ hm, padBlock_bit msg 118 0 n hpad hn1]
        simp only [show n / 8 < 136 by omega, decide_true, Bool.true_and,
          show 136 * 0 + n / 8 < msg.length by omega, ite_true]
        rw [show (1088 * 0 + n) / 8 = 136 * 0 + n / 8 by omega, show (1088 * 0 + n) % 8 = n % 8 by omega]
      · omega
    · rw [kin_const hsat _ hr 0 (by unfold kinConst; simp; omega)]
      simp [bI, show ¬ n / 8 < 136 by omega]
  | succ p ih =>
    intro hp
    have ihp := ih (by omega)
    apply kinState_eq (p + 1) _ (by rw [xorBytes_size]; exact hsz (p + 1))
    intro n hn
    have hr : 2048 * (p + 1) + n < 32768 := by omega
    have hdiv : (2048 * (p + 1) + n) / 2048 = p + 1 := by omega
    have hmod : (2048 * (p + 1) + n) % 2048 = n := by omega
    rw [kin_bit hsat _ hr]
    rw [laneBit_xorBytes _ (hsz (p + 1)) _
      (Nat.le_trans (Nat.le_of_eq (padBlock_length msg (p + 1) 7 hplen (by omega))) (by decide)) n,
      padBlock_length msg (p + 1) 7 hplen (by omega)]
    have hx : kinXor ((2048 * (p + 1) + n) / 2048) ((2048 * (p + 1) + n) % 2048) = true := by
      rw [hdiv, hmod]; unfold kinXor; simp; omega
    simp only [hx, ite_true]
    rw [kin_prev hsat _ hr hx]
    simp only [hdiv, hmod, show p + 1 - 1 = p by omega]
    rw [hK p (by omega) n hn]
    have hst : absorbChain msg (p + 1) = keccakF (kinState pub wit p) := by
      simp only [absorbChain, ihp]
    rw [hst]
    -- the block bit
    have hblk : rowZ (d := DS) pub wit kinTable (2048 * (p + 1) + n) "blk" =
        bI (decide (n / 8 < 136) && ((padBlock msg (p + 1)).getD (n / 8) 0).toNat.testBit (n % 8)) := by
      by_cases hn1 : n < 1088
      · by_cases hm : 1088 * (p + 1) + n < 6656
        · rw [show (2048 * (p + 1) + n) = kinRowOfMsgBit (1088 * (p + 1) + n) by
            unfold kinRowOfMsgBit; omega, hmsg _ hm, padBlock_bit msg 118 (p + 1) n hpad hn1]
          simp only [show n / 8 < 136 by omega, decide_true, Bool.true_and,
            show 136 * (p + 1) + n / 8 < msg.length by omega, ite_true]
          rw [show (1088 * (p + 1) + n) / 8 = 136 * (p + 1) + n / 8 by omega,
            show (1088 * (p + 1) + n) % 8 = n % 8 by omega]
        · rw [kin_const hsat _ hr (b2n (decide (1088 * (p + 1) + n < 512 + 4 * 1536 + 5) || n == 1087))
            (by
              rw [hdiv, hmod]; unfold kinConst
              simp only [show ¬ n ≥ 1088 by omega, ite_false, show p + 1 < 7 by omega, ite_true]
              simp only [msgBits, hLive, show ¬ 1088 * (p + 1) + n < 512 + 4 * 1536 by omega,
                ite_false]
              rfl),
            padBlock_bit msg 118 (p + 1) n hpad hn1]
          simp only [show n / 8 < 136 by omega, decide_true, Bool.true_and, hlen,
            show ¬ 136 * (p + 1) + n / 8 < 832 by omega, ite_false]
          unfold b2n bI
          by_cases h1 : 1088 * (p + 1) + n < 512 + 4 * 1536 + 5
          · have : 136 * (p + 1) + n / 8 = 832 ∧ n % 8 < 5 := by omega
            simp [h1, this.1, this.2]
          · by_cases h2 : n = 1087
            · have : p + 1 = 6 := by omega
              subst h2
              simp [this]
            · have e1 : decide (1088 * (p + 1) + n < 512 + 4 * 1536 + 5) = false := by simp; omega
              have e2 : (n == 1087) = false := by simp [h2]
              have e3 : (decide (136 * (p + 1) + n / 8 = 832) && decide (n % 8 < 5)) = false := by
                simp; omega
              have e4 : (decide (136 * (p + 1) + n / 8 = 832 + 118 + 1) && decide (n % 8 = 7)) = false := by
                simp; omega
              simp only [e1, e2, e3, e4, Bool.or_false, Bool.false_or, Bool.false_eq_true, ite_false]
              rfl
      · rw [kin_const hsat _ hr 0 (by rw [hdiv, hmod]; unfold kinConst; simp; omega)]
        simp [bI, show ¬ n / 8 < 136 by omega]
    rw [hblk]
    unfold bI
    cases laneBit (keccakF (kinState pub wit p)) n <;>
      cases (decide (n / 8 < 136) && ((padBlock msg (p + 1)).getD (n / 8) 0).toNat.testBit (n % 8)) <;>
      decide

/-- `c_tilde`: the first 48 bytes of the output of permutation `6`. -/
def ctildeOf (pub wit : TableAssignment) : List UInt8 :=
  (List.range 48).map (stateByte (keccakF (kinState pub wit 6)))

omit hsat in
theorem ctildeOf_length (pub wit : TableAssignment) : (ctildeOf pub wit).length = 48 := by
  simp only [ctildeOf, List.length_map, List.length_range]

/-- **The commitment hash.** `H(msg, 48)` is `c_tilde`. -/
theorem shake_ctilde (hK : KeccakPermutationRelation pub wit) (msg : List UInt8) (hlen : msg.length = 832)
    (hmsg : ∀ n, n < 6656 → rowZ (d := DS) pub wit kinTable (kinRowOfMsgBit n) "blk" =
      bI ((msg.getD (n / 8) 0).toNat.testBit (n % 8))) :
    shake256 msg 48 = ctildeOf pub wit := by
  rw [shake256_ctilde msg hlen, absorbChain.eq_2, ← kin_chain hsat hK msg hlen hmsg 6 (by decide)]
  unfold ctildeOf
  rfl

/-- The input of permutation `7` is `c_tilde || pad`. -/
theorem kin_sib (hK : KeccakPermutationRelation pub wit) :
    kinState pub wit 7 = xorBytes zeroState (padBlock (ctildeOf pub wit) 0) := by
  have hpad := shakePad_48 _ (ctildeOf_length pub wit)
  have hplen : (shakePad 136 (ctildeOf pub wit)).length = 136 * 1 := by
    rw [hpad]; simp [ctildeOf_length]
  apply kinState_eq 7 _ (by rw [xorBytes_size]; rfl)
  intro n hn
  have hr : 2048 * 7 + n < 32768 := by omega
  have hdiv : (2048 * 7 + n) / 2048 = 7 := by omega
  have hmod : (2048 * 7 + n) % 2048 = n := by omega
  rw [kin_bit hsat _ hr, laneBit_xorBytes _ rfl _
    (Nat.le_trans (Nat.le_of_eq (padBlock_length _ 0 1 hplen (by decide))) (by decide)) n,
    padBlock_length _ 0 1 hplen (by decide)]
  have hz : laneBit zeroState n = false := by simp [zeroState, laneBit, Array.getD]
  rw [hz, Bool.false_xor]
  by_cases h384 : n < 384
  · have hx : kinXor ((2048 * 7 + n) / 2048) ((2048 * 7 + n) % 2048) = true := by
      rw [hdiv, hmod]; unfold kinXor; simp; omega
    simp only [hx, ite_true]
    rw [kin_prev hsat _ hr hx,
      kin_const hsat _ hr 0 (by rw [hdiv, hmod]; unfold kinConst; simp [show ¬ n ≥ 1088 by omega, h384])]
    simp only [hdiv, hmod, show 7 - 1 = 6 by decide]
    rw [hK 6 (by decide) n (by omega), padBlock_bit _ 86 0 n hpad (by omega)]
    simp only [show n / 8 < 136 by omega, decide_true, Bool.true_and, ctildeOf_length,
      show 136 * 0 + n / 8 < 48 by omega, ite_true]
    rw [show 136 * 0 + n / 8 = n / 8 by omega]
    simp only [ctildeOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range
      (show n / 8 < 48 by omega), Option.map_some, Option.getD_some, stateByte_testBit,
      show n % 8 < 8 by omega, decide_true, Bool.true_and, show 8 * (n / 8) + n % 8 = n by omega]
    unfold bI
    cases laneBit (keccakF (kinState pub wit 6)) n <;> decide
  · have hx : kinXor ((2048 * 7 + n) / 2048) ((2048 * 7 + n) % 2048) = false := by
      rw [hdiv, hmod]; unfold kinXor; simp; omega
    simp only [hx, Bool.false_eq_true, ite_false]
    by_cases h1088 : n < 1088
    · rw [kin_const hsat _ hr (b2n (decide (n < 389) || n == 1087)) (by
        rw [hdiv, hmod]; unfold kinConst
        simp only [show ¬ n ≥ 1088 by omega, ite_false, show ¬ 7 < 7 by omega, beq_self_eq_true,
          ite_true, h384]),
        padBlock_bit _ 86 0 n hpad h1088]
      simp only [show n / 8 < 136 by omega, decide_true, Bool.true_and, ctildeOf_length,
        show ¬ 136 * 0 + n / 8 < 48 by omega, ite_false]
      unfold b2n bI
      by_cases h1 : n < 389
      · have : 136 * 0 + n / 8 = 48 ∧ n % 8 < 5 := by omega
        simp [h1, this.1, this.2]
      · by_cases h2 : n = 1087
        · subst h2; decide
        · have e1 : decide (n < 389) = false := by simp; omega
          have e2 : (n == 1087) = false := by simp [h2]
          have e3 : (decide (136 * 0 + n / 8 = 48) && decide (n % 8 < 5)) = false := by simp; omega
          have e4 : (decide (136 * 0 + n / 8 = 48 + 86 + 1) && decide (n % 8 = 7)) = false := by
            simp; omega
          simp only [e1, e2, e3, e4, Bool.or_false, Bool.false_or, Bool.false_eq_true, ite_false]
          rfl
    · rw [kin_const hsat _ hr 0 (by rw [hdiv, hmod]; unfold kinConst; simp; omega)]
      simp [bI, show ¬ n / 8 < 136 by omega]

/-- The input of permutation `8` is the output of permutation `7` (squeeze block 1). -/
theorem kin_sib2 (hK : KeccakPermutationRelation pub wit) :
    kinState pub wit 8 = keccakF (kinState pub wit 7) := by
  apply kinState_eq 8 _ (keccakF_size _)
  intro n hn
  have hr : 2048 * 8 + n < 32768 := by omega
  have hdiv : (2048 * 8 + n) / 2048 = 8 := by omega
  have hmod : (2048 * 8 + n) % 2048 = n := by omega
  have hx : kinXor ((2048 * 8 + n) / 2048) ((2048 * 8 + n) % 2048) = true := by
    rw [hdiv, hmod]; unfold kinXor; simp [hn]
  rw [kin_bit hsat _ hr]
  simp only [hx, ite_true]
  rw [kin_prev hsat _ hr hx,
    kin_const hsat _ hr 0 (by rw [hdiv, hmod]; unfold kinConst; split <;> simp)]
  simp only [hdiv, hmod, show 8 - 1 = 7 by decide]
  rw [hK 7 (by decide) n hn]
  unfold bI
  cases laneBit (keccakF (kinState pub wit 7)) n <;> decide

/-- **The SampleInBall stream.** Bit `b` of byte `k < 272` of `H(c_tilde)` is output bit
    `sibOutRow (8 k + b)` of `kout` (block 0 in permutation `7`, block 1 in permutation `8`). -/
theorem shake_sib (hK : KeccakPermutationRelation pub wit) (k b : Nat) (hk : k < 272) (hb : b < 8) :
    ((shake256 (ctildeOf pub wit) (136 * 2)).getD k 0).toNat.testBit b =
      decide (rowZ (d := DS) pub wit koutTable (sibOutRow (8 * k + b)) "bit" = 1) := by
  rw [shake256_sib _ (ctildeOf_length pub wit)]
  have hst1 : absorbChain (ctildeOf pub wit) 1 = keccakF (kinState pub wit 7) := by
    rw [absorbChain.eq_2, kin_sib hsat hK]; rfl
  have hst2 : keccakF (absorbChain (ctildeOf pub wit) 1) = keccakF (kinState pub wit 8) := by
    rw [hst1, kin_sib2 hsat hK]
  by_cases h136 : k < 136
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [h136]),
      List.getElem?_map, List.getElem?_range h136, Option.map_some, Option.getD_some,
      hst1, stateByte_testBit,
      show sibOutRow (8 * k + b) = 2048 * 7 + (8 * k + b) by unfold sibOutRow; split <;> omega,
      hK 7 (by decide) (8 * k + b) (by omega)]
    simp only [hb, decide_true, Bool.true_and]
    cases laneBit (keccakF (kinState pub wit 7)) (8 * k + b) <;> decide
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
      List.length_map, List.length_range, List.getElem?_map,
      List.getElem?_range (show k - 136 < 136 by omega), Option.map_some, Option.getD_some,
      hst2, stateByte_testBit,
      show sibOutRow (8 * k + b) = 2048 * 8 + (8 * (k - 136) + b) by unfold sibOutRow; split <;> omega,
      hK 8 (by decide) (8 * (k - 136) + b) (by omega)]
    simp only [hb, decide_true, Bool.true_and]
    cases laneBit (keccakF (kinState pub wit 8)) (8 * (k - 136) + b) <;> decide

end

end Dsig.Emit.MlDsa
