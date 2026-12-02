import Dsig.Emit.MlDsa.SoundSponge

/-! # Soundness of `mldsa65_verify`

`mlDsa65_sound`: a satisfying assignment of `mlDsa65Descriptor` whose public columns hold
`A_hat`, `t1` and `mu`, together with the Keccak relation of its `keccak24` call
(`KeccakPermutationRelation`), yields a signature `(c_tilde, z, h)` that Algorithm 8 accepts
(`verifyDecoded 2`, with SampleInBall reading the first two SHAKE256 blocks of `H(c_tilde)`).

`A_hat` is a public input of the circuit: the statement is verification given `A_hat`, and
`A_hat = ExpandA(rho)` is checked outside the circuit by the verifier. `mu` is likewise public.
-/
namespace Dsig.Emit.MlDsa

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect

set_option autoImplicit false

/-- The public columns hold `A_hat`: row `pwAddr r j s` of `m.pub` is `A_hat[r][s][j]`. -/
def PublicAHat (pub : TableAssignment) (aHat : Nat → Nat → Nat → Nat) : Prop :=
  ∀ r s j, r < kRows → s < lCols → j < 256 →
    aHat r s j < q ∧ pub "m" "pub" (pwAddr r j s) = Fp61.ofNat (aHat r s j)

/-- The public columns hold `t1`: row `nttAddr (6 + r) 0 j` of `m.pub` is `t1[r][j]`. -/
def PublicT1 (pub : TableAssignment) (t1 : Nat → Nat → Nat) : Prop :=
  ∀ r j, r < kRows → j < 256 → t1 r j < 2 ^ 10 ∧ pub "m" "pub" (nttAddr (6 + r) 0 j) = Fp61.ofNat (t1 r j)

/-- The public columns hold the 64 bytes of `mu`, bit `n` in row `n` of `kin.mub`. -/
def PublicMu (pub : TableAssignment) (mu : List UInt8) : Prop :=
  mu.length = 64 ∧ ∀ n, n < 512 → pub "kin" "mub" n = Fp61.ofNat (b2n ((mu.getD (n / 8) 0).toNat.testBit (n % 8)))

/-! ## `w1Encode` bit by bit -/

theorem w1Encode_bit (w : Nat → Nat → Nat) (hw : ∀ r j, w r j < 16) (m b : Nat) (hm : m < 768)
    (hb : b < 8) :
    ((w1Encode w).getD m 0).toNat.testBit b =
      (w (m / 128) (2 * (m % 128) + b / 4)).testBit (b % 4) := by
  unfold w1Encode
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range
    (show m < kRows * 128 by unfold kRows; omega), Option.map_some, Option.getD_some]
  have h1 := hw (m / 128) (2 * (m % 128))
  have h2 := hw (m / 128) (2 * (m % 128) + 1)
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
    show w (m / 128) (2 * (m % 128)) + 16 * w (m / 128) (2 * (m % 128) + 1) =
      2 ^ 4 * w (m / 128) (2 * (m % 128) + 1) + w (m / 128) (2 * (m % 128)) by omega,
    Nat.testBit_two_pow_mul_add _ (by omega)]
  by_cases h4 : b < 4
  · simp only [h4, ite_true, show b / 4 = 0 by omega, Nat.add_zero, show b % 4 = b by omega]
  · simp only [h4, ite_false, show b / 4 = 1 by omega, show b % 4 = b - 4 by omega]

section
variable {pub wit : TableAssignment} (hsat : Sat DS pub wit)
include hsat

/-! ## The SampleInBall bytes and signs (closed directly in `SoundSib.lean`) -/

omit hsat in
theorem kout_bit01 (hK : KeccakPermutationRelation pub wit) (p n : Nat) (hp : p < 9) (hn : n < 1600) :
    rowZ (d := DS) pub wit koutTable (2048 * p + n) "bit" = 0 ∨
      rowZ (d := DS) pub wit koutTable (2048 * p + n) "bit" = 1 := by
  rw [hK p hp n hn]; split <;> simp

/-- **SampleInBall in the circuit**: it accepts `c_tilde`'s challenge `sibSeq 49`, proved directly
    via `sib_fold_from_kout` using the emitted `st_b0..7` and `p_sp_sign` pulls. -/
theorem sampleInBall_eq (hK : KeccakPermutationRelation pub wit) :
    sampleInBall 2 (ctildeOf pub wit) = some (sibSeq pub wit tau) := by
  have hlen : (shake256 (ctildeOf pub wit) (136 * 2)).length = 272 := by
    rw [shake256_sib _ (ctildeOf_length pub wit)]; simp
  have hbit : ∀ k b, k < 272 → b < 8 → (((shake256 (ctildeOf pub wit) (136 * 2)).getD k 0).toNat.testBit b) =
      decide (rowZ (d := DS) pub wit koutTable (sibOutRow (8 * k + b)) "bit" = 1) :=
    fun k b hk hb => shake_sib hsat hK k b hk hb
  have hfold := sib_fold_from_kout hsat _ hlen hbit
  unfold sampleInBall
  dsimp only
  rw [hfold]
  simp

/-! ## UseHint and the message -/

/-- The hint the prover committed. -/
def hintOf (pub wit : TableAssignment) (r j : Nat) : Bool := decide (he pub wit (256 * r + j) "hb" = 1)

/-- The 4-bit value `w1` of row `t` of `h`. -/
def w1Row (pub wit : TableAssignment) (r j : Nat) : Nat :=
  if r < kRows ∧ j < 256 then packNat (he pub wit (256 * r + j)) oBits else 0

omit hsat in
theorem w1Row_lt (r j : Nat) : w1Row pub wit r j < 16 := by
  unfold w1Row; split
  · have := packNat_lt (he pub wit (256 * r + j)) oBits
    rwa [show oBits.length = 4 by decide] at this
  · decide

theorem he_bit01 {c : String} (hc : c ∈ hBitCols) (t : Nat) (ht : t < hLive) :
    he pub wit t c = 0 ∨ he pub wit t c = 1 := h_bit hsat hc t (by unfold hLive at ht; omega)

/-- **UseHint, row by row**: on a live row of `h`, `UseHint(hb, w)` of the row's `w` is its bits
    `o`. -/
theorem w1_row (t : Nat) (ht : t < hLive) :
    useHint (decide (he pub wit t "hb" = 1)) (evalZ (he pub wit t) (packL wbBits)).toNat =
      packNat (he pub wit t) oBits := by
  have hr := h_row hsat t ht
  have htl : t < 2048 := by unfold hLive at ht; omega
  have pWB := h_pack hsat (cs := wbBits) (by decide) t htl
  have pHP := h_pack hsat (cs := hpBits) (by decide) t htl
  have pS := h_pack hsat (cs := sBits) (by decide) t htl
  have hbO : ∀ c ∈ oBits, he pub wit t c = 0 ∨ he pub wit t c = 1 := fun c hc =>
    he_bit01 hsat (by revert c; decide) t ht
  have hO := packL_eval (he pub wit t) oBits hbO
  have hOl := packNat_lt (he pub wit t) oBits
  rw [show oBits.length = 4 by decide] at hOl
  have bpos := he_bit01 hsat (c := "pos") (by decide) t ht
  have bhb := he_bit01 hsat (c := "hb") (by decide) t ht
  obtain ⟨hwb, hdec, hsr, hpos, huse⟩ := hr
  rw [hO] at huse
  apply useHint_circuit (evalZ (he pub wit t) (packL wbBits)).toNat
    (evalZ (he pub wit t) (packL hpBits)).toNat (evalZ (he pub wit t) (packL sBits)).toNat
    (decide (he pub wit t "pos" = 1)) _ _ (he pub wit t "c1") (he pub wit t "c2")
  · unfold q at *; omega
  · unfold gamma2 at *; omega
  · omega
  · rw [decide_eq_true_iff, hpos]; omega
  · exact hOl
  · rcases bpos with hp | hp <;> rcases bhb with hh | hh <;> simp [hp, hh] at huse ⊢ <;> omega

/-- The message bits the sponge absorbs are `mu || w1Encode(w1)`. -/
theorem msg_bits (mu : List UInt8) (hmu : PublicMu pub mu) (n : Nat) (hn : n < 6656) :
    rowZ (d := DS) pub wit kinTable (kinRowOfMsgBit n) "blk" =
      bI (((mu ++ w1Encode (w1Row pub wit)).getD (n / 8) 0).toNat.testBit (n % 8)) := by
  obtain ⟨hml, hmb⟩ := hmu
  by_cases h512 : n < 512
  · rw [show kinRowOfMsgBit n = n by unfold kinRowOfMsgBit; omega, kin_mu hsat n h512]
    have hp : rowZ (d := DS) pub wit kinTable n "mub" = ((pub "kin" "mub" n).val : Int) := rfl
    have hg : (mu ++ w1Encode (w1Row pub wit)).getD (n / 8) 0 = mu.getD (n / 8) 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show n / 8 < mu.length by omega)]
    rw [hp, hmb n h512, hg]
    unfold b2n bI
    cases (mu.getD (n / 8) 0).toNat.testBit (n % 8) <;> decide
  · obtain ⟨t, b, ht, hb, hnt⟩ : ∃ t b, t < hLive ∧ b < 4 ∧ n = 512 + 4 * t + b :=
      ⟨(n - 512) / 4, (n - 512) % 4, by unfold hLive; omega, by omega, by omega⟩
    subst hnt
    rw [h_k hsat t ht b hb, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      ← List.getD_eq_getElem?_getD, hml,
      w1Encode_bit _ (fun r j => w1Row_lt r j) _ _ (by unfold hLive at ht; omega) (by omega)]
    have e1 : ((512 + 4 * t + b) / 8 - 64) / 128 = t / 256 := by omega
    have e2 : 2 * (((512 + 4 * t + b) / 8 - 64) % 128) + (512 + 4 * t + b) % 8 / 4 = t % 256 := by omega
    have e3 : (512 + 4 * t + b) % 8 % 4 = b := by omega
    rw [e1, e2, e3]
    unfold w1Row
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by unfold kRows hLive at *; omega, by omega⟩), show 256 * (t / 256) + t % 256 = t by omega,
      packNat_testBit]
    have hname : oBits.getD b "" = s!"o{b}" := by
      have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    rw [hname]
    have hbit := he_bit01 hsat (c := s!"o{b}") (by
      have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide) t ht
    have hbl : b < oBits.length := by rw [show oBits.length = 4 by decide]; exact hb
    simp only [hbl, decide_true, Bool.true_and]
    generalize he pub wit t s!"o{b}" = v at hbit ⊢
    unfold bI
    rcases hbit with h | h <;> subst h <;> decide

omit hsat in
theorem w1Encode_congr (f g : Nat → Nat → Nat) (h : ∀ r j, r < kRows → j < 256 → f r j = g r j) :
    w1Encode f = w1Encode g := by
  unfold w1Encode
  apply List.map_congr_left
  intro n hn
  rw [List.mem_range] at hn
  unfold kRows at *
  rw [h _ _ (by omega) (by omega), h _ _ (by omega) (by omega)]

/-! ## Verification from the rows of `h` -/

/-- **Algorithm 8 accepts the extracted signature once the rows of `h` hold `w'_approx`.** From
    the shared tables (`DS`) and the Keccak relation: SampleInBall yields `sibSeq 49`, the hint
    has weight at most `omega`, `UseHint` turns the rows' `w` into the `w1` the sponge absorbs
    with `mu`, and `H(mu || w1Encode(w1), 48)` is `c_tilde`. What the descriptors add is how
    row `256 r + j` of `h` comes to hold `w'_approx[r][j]` (`hw`) for the `z` they extract, and
    that `z` is short (`hz`). -/
theorem verify_of_rows (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat) (mu : List UInt8)
    (z : Nat → Nat → Int) (hkeccak : KeccakPermutationRelation pub wit) (hmu : PublicMu pub mu)
    (hz : zNormOk z = true)
    (hw : ∀ r j, r < kRows → j < 256 →
      (evalZ (he pub wit (256 * r + j)) (packL wbBits)).toNat =
        (wApprox aHat t1 (sibSeq pub wit tau) z r).getD j 0) :
    verifyDecoded 2 aHat t1 mu (ctildeOf pub wit) z (hintOf pub wit) = true := by
  -- `w1 = UseHint(h, w'_approx)`
  have hw1 : ∀ r j, r < kRows → j < 256 →
      ((w1Of aHat t1 (sibSeq pub wit tau) z (hintOf pub wit)).getD r #[]).getD j 0 =
        w1Row pub wit r j := by
    intro r j hr hj
    unfold w1Of
    rw [getD_map_range _ _ _ _ hr, tab_getD _ hj]
    have ht : 256 * r + j < hLive := by unfold hLive kRows at *; omega
    have := w1_row hsat (256 * r + j) ht
    rw [hw r j hr hj] at this
    unfold w1Row
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hr, hj⟩), ← this]
    rfl
  unfold verifyDecoded
  rw [sampleInBall_eq hsat hkeccak]
  dsimp only
  have hwt : hintWeight (hintOf pub wit) ≤ omega := by
    have := h_weight hsat
    unfold hintWeight
    have e : (fun r => sumRange 256 fun j => if hintOf pub wit r j = true then 1 else 0) =
        (fun r => sumRange 256 fun j => hbN pub wit (256 * r + j)) := by
      funext r; apply congrArg (sumRange 256); funext j; simp only [hintOf, hbN, decide_eq_true_eq]
    rw [e, sumRange_nest 256 (hbN pub wit) kRows]
    exact this
  have hct : shake256 (mu ++ w1Encode fun r j =>
      ((w1Of aHat t1 (sibSeq pub wit tau) z (hintOf pub wit)).getD r #[]).getD j 0) ctildeBytes =
      ctildeOf pub wit := by
    rw [w1Encode_congr _ (w1Row pub wit) hw1]
    exact shake_ctilde hsat hkeccak _ (by rw [List.length_append, hmu.1]; simp [w1Encode, kRows])
      (msg_bits hsat mu hmu)
  rw [hz, hct, ctildeOf_length]
  simp [hwt, ctildeBytes]

end

/-! ## The theorem -/

section
variable {pub wit : TableAssignment} (hsat : Sat D pub wit)
include hsat

/-- **Soundness of the base descriptor `mlDsa65Descriptor`, given the Keccak relation.** The
    pinned descriptor is `mlDsa65DescriptorK`, and its theorem is
    `Dsig.Emit.MlDsa.mlDsa65K_sound_witness`, which derives both hypotheses `hsat` and `hkeccak`
    below from `Sat` of the pinned descriptor. From a satisfying assignment, the extractors
    `ctildeOf`, `zOf` and `hintOf` read a signature `(c_tilde, z, h)` off the witness columns, and
    `verifyDecoded 2` accepts it: Algorithm 8 after `ExpandA`, `tr` and `mu`, with SampleInBall
    reading the first two SHAKE256 blocks of `H(c_tilde)` (264 candidate bytes, failing to finish
    only with probability `< 2^-345`). When those two blocks suffice the result is the FIPS one.

    Hypotheses:
    * `hsat`: `Sat` of `mlDsa65Descriptor` (`KF.sat_base` derives it from the pinned descriptor's).
    * `hkeccak`: `KeccakPermutationRelation` (each `kout` instance is Keccak-f[1600] of its `kin`
      instance). It is not part of the base descriptor's `Sat`;
      `KF.keccakPermutationRelation_of_sat` derives it from the pinned descriptor's `Sat`, whose
      `kf` tables compute the permutations.
    * `hA`, `hT`, `hmu`: the public columns `m.pub` and `kin.mub` hold `A_hat`, `t1` and the bits
      of `mu`. In `mldsa65_circuit.rs` the verifier builds those columns itself
      (`MlDsaCircuit::public_inputs`) from a `Statement`; `MlDsaCircuit::verify_message` computes
      it natively from the public key and message, `MlDsaCircuit::verify` takes it as given:
      `Statement::new` decodes `t1` and computes `A_hat = ExpandA(rho)` (`mldsa65::expand_a_hat`),
      `Statement::for_message` computes `mu = H(H(pk, 64) || M', 64)`, `Statement::with_a_hat`
      refuses a supplied `A_hat` that is not `ExpandA(rho)`, and `MlDsaCircuit::verify` refuses
      coefficients outside `[0, q)` / `[0, 2^10)`. -/
theorem mlDsa65_sound_witness (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat) (mu : List UInt8)
    (hkeccak : KeccakPermutationRelation pub wit)
    (hA : PublicAHat pub aHat) (hT : PublicT1 pub t1) (hmu : PublicMu pub mu) :
    verifyDecoded 2 aHat t1 mu (ctildeOf pub wit) (zOf pub wit) (hintOf pub wit) = true := by
  have hpubA : ∀ r, r < 6 → ∀ s, s < 5 → ∀ j, j < 256 → memPub pub (pwAddr r j s) = aHat r s j := by
    intro r hr s hs j hj
    obtain ⟨hlt, he⟩ := hA r s j hr hs hj
    simp only [memPub, he, Fp61.ofNat]; exact Nat.mod_eq_of_lt (by unfold q p61 at *; omega)
  have hpubT : ∀ r, r < 6 → ∀ j, j < 256 → memPub pub (nttAddr (6 + r) 0 j) = t1 r j := by
    intro r hr j hj
    obtain ⟨hlt, he⟩ := hT r j hr hj
    simp only [memPub, he, Fp61.ofNat]; exact Nat.mod_eq_of_lt (by unfold p61; omega)
  -- `w'_approx`
  have hwA : ∀ r, r < 6 → ∀ j, j < 256 →
      mv pub wit (nttAddr (12 + r) 0 j) = (wApprox aHat t1 (sibSeq pub wit tau) (zOf pub wit) r).getD j 0 := by
    intro r hr
    refine w_eq_wApprox hsat aHat t1 _ _ r hr (fun s hs j hj => hpubA r hr s hs j hj)
      (fun s hs j hj => by have := (hA r s j hr hs hj).1; unfold q at this; omega)
      (fun j hj => hpubT r hr j hj) (fun j hj => by have := (hT r j hr hj).1; omega)
      (fun x hx => c_rows hsat x hx) (fun s hs x hx => layer0_z hsat s x hs hx) ?_
    intro j hj
    have ht : 256 * r + j < hLive := by unfold hLive; omega
    have hw := h_w hsat _ ht
    have hb := (h_row (sharedPart_of_base hsat) _ ht).wb_lt
    rw [show (256 * r + j) / 256 = r by omega, show (256 * r + j) % 256 = j by omega] at hw
    rw [hw] at hb
    unfold q at *; omega
  refine verify_of_rows (sharedPart_of_base hsat) aHat t1 mu (zOf pub wit) hkeccak hmu ?_ ?_
  · unfold zNormOk
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro s hs j hj
    exact z_bound hsat s j (by unfold lCols at hs; omega) hj
  · intro r j hr hj
    have ht : 256 * r + j < hLive := by unfold hLive kRows at *; omega
    rw [h_w hsat _ ht, show (256 * r + j) / 256 = r by omega, show (256 * r + j) % 256 = j by omega,
      Int.toNat_natCast, hwA r (by unfold kRows at hr; omega) j hj]

/-- The existential corollary of `mlDsa65_sound_witness`, under the same hypotheses. -/
theorem mlDsa65_sound (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat) (mu : List UInt8)
    (hkeccak : KeccakPermutationRelation pub wit)
    (hA : PublicAHat pub aHat) (hT : PublicT1 pub t1) (hmu : PublicMu pub mu) :
    ∃ (ctilde : List UInt8) (z : Nat → Nat → Int) (h : Nat → Nat → Bool),
      verifyDecoded 2 aHat t1 mu ctilde z h = true :=
  ⟨ctildeOf pub wit, zOf pub wit, hintOf pub wit, mlDsa65_sound_witness hsat aHat t1 mu hkeccak hA hT hmu⟩

end

/--
info: [IACR-AUDIT PASS] Dsig.Emit.MlDsa.mlDsa65_sound_witness | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 5 | pred_hyps: [Dsig.Emit.MlDsa.KeccakPermutationRelation, Dsig.Emit.MlDsa.PublicAHat, Dsig.Emit.MlDsa.PublicMu, Dsig.Emit.MlDsa.PublicT1, Dsig.Ir.Sat]
[IACR-AUDIT PASS] Dsig.Emit.MlDsa.mlDsa65_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 5 | pred_hyps: [Dsig.Emit.MlDsa.KeccakPermutationRelation, Dsig.Emit.MlDsa.PublicAHat, Dsig.Emit.MlDsa.PublicMu, Dsig.Emit.MlDsa.PublicT1, Dsig.Ir.Sat]
-/
#guard_msgs in
#audit_iacr_theorems [
  mlDsa65_sound_witness,
  mlDsa65_sound
]

end Dsig.Emit.MlDsa
