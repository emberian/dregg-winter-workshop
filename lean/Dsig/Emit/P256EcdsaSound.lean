import Dsig.Emit.P256.EcdsaLadder
import Dsig.Emit.P256EcdsaDescriptor

/-! # Soundness of the ECDSA verification descriptor

`ecdsa_sound`: a satisfying assignment of `ecdsaDescriptor c` whose public columns hold the key
`(qx, qy)` and the digest `e` yields a signature `(r, s)` that `c.C.ecdsaVerify c.K` accepts.
`p256Ecdsa_sound` is the P-256 instance, for the descriptor `p256_ecdsa.dsig.cbor` is emitted
from, with the side conditions `ECfg.WF` and `ECfg.Pre` checked by evaluation in the kernel.

The signature is read off the witness: `r = xc mod n` with `xc` the canonical abscissa of the
ladder's result, `s` the committed `s` reduced modulo `n`. The scalars `u1, u2` the ladder used
are the committed `fin` values, which satisfy `e w ≡ u1`, `r w ≡ u2` with `s w ≡ 1 (mod n)`, so
they are the specification's `e s⁻¹ mod n`, `r s⁻¹ mod n` (`invMod` is an inverse whenever one
exists, `invMod_spec`; the explicit `w` is one).
-/

namespace Dsig.Emit.P256

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect

set_option autoImplicit false

theorem Curve.shamir_congr (C : Curve) (K : Nat) (g q gq : Point) {b1 b1' b2 b2' : Nat → Bool}
    (h1 : ∀ b < K, b1 b = b1' b) (h2 : ∀ b < K, b2 b = b2' b) :
    ∀ k ≤ K, C.shamir K g q gq b1 b2 k = C.shamir K g q gq b1' b2' k
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [Curve.shamir, C.shamir_congr K g q gq h1 h2 k (by omega), h1 (K - 1 - k) (by omega),
      h2 (K - 1 - k) (by omega)]

theorem emod_of_cg {m : Nat} {x u : Int} (h : Cg m x u) (hu0 : 0 ≤ u) (hu : u < m) : x % m = u := by
  rw [cg_iff_emod.mp h]; exact Int.emod_eq_of_lt hu0 hu

namespace ECfg

variable {c : ECfg} {pub w : TableAssignment}

theorem ok_transfer {ν ν' : String → Int} {a b : String}
    (h : (limbCols a c.L).map ν = (limbCols b c.L).map ν') (hb : (c.num b).Ok ν') : (c.num a).Ok ν := by
  intro k hk
  have hm : ν k ∈ (limbCols b c.L).map ν' := h ▸ List.mem_map_of_mem hk
  obtain ⟨k', hk', e⟩ := List.mem_map.mp hm
  rw [← e]; exact hb k' hk'

/-- The committed scalar `nm` of `fin` is the one the ladder accumulated. -/
theorem scalar_val (hwf : c.WF) {nm an : String} {β : Nat → Nat} (hβ : ∀ s < c.K, β s ≤ 1)
    (hacc : c.Acc (E c pub w (c.rows - 1)) an (topVal c.K β c.K))
    (hpu : (c.packU nm).map (evalZ (F c pub w)) = (c.uaCols an).map (E c pub w (c.rows - 1))) :
    lval 2 ((bitCols nm c.nbits).map (F c pub w)) = (topVal c.K β c.K : Int) := by
  have hp : p61 = 2287828610704211969 := rfl
  have hUWp := hwf.hUWp
  have hVlt : topVal c.K β c.K < 2 ^ (c.UW * c.UL) :=
    Nat.lt_of_lt_of_le (topVal_lt c.K β hβ) (Nat.pow_le_pow_right (by decide) hwf.hKn)
  generalize topVal c.K β c.K = V at hacc hVlt ⊢
  have hAD : (c.uaCols an).map (E c pub w (c.rows - 1)) =
      (List.range c.UL).map fun j => ((digit c.UW j V : Nat) : Int) := by
    apply List.ext_getElem
    · simp [uaCols]
    · intro j h1 h2
      simp only [uaCols, List.length_map, List.length_range] at h1
      simp only [uaCols, List.getElem_map, List.getElem_range]
      have hd : digit c.UW j V < 2 ^ c.UW := Nat.mod_lt _ (Nat.two_pow_pos _)
      have := E_range (pub := pub) (w := w) (c := c) (c.rows - 1) s!"{an}{j}"
      have hd' : ((digit c.UW j V : Nat) : Int) < (p61 : Int) := by
        have : digit c.UW j V < p61 := Nat.lt_trans hd hUWp
        exact_mod_cast this
      rw [← emod_of_cg (hacc j h1) (Int.natCast_nonneg _) hd']
      exact (Int.emod_eq_of_lt this.1 (by rw [p61_cast]; exact this.2)).symm
  have hB : ((2 ^ c.UW : Nat) : Int) = (2 : Int) ^ c.UW := by rw [Int.natCast_pow]; rfl
  have h1 : lval ((2 : Int) ^ c.UW) ((c.packU nm).map (evalZ (F c pub w))) =
      lval 2 ((bitCols nm c.nbits).map (F c pub w)) := by
    rw [packU_eval]
    exact lval_chunks 2 c.UW hwf.hUW c.nbits _ (by simp [bitCols])
  have h2 : lval ((2 : Int) ^ c.UW) ((List.range c.UL).map fun j => ((digit c.UW j V : Nat) : Int)) = V := by
    have e : ((List.range c.UL).map fun j => ((digit c.UW j V : Nat) : Int)) =
        (digits (2 ^ c.UW) c.UL V).map Int.ofNat := by
      rw [digits_eq_digit, List.map_map]; rfl
    rw [e, ← hB, lval_cast, lvalN_digits _ _ _ (by rw [← Nat.pow_mul]; exact hVlt)]
  rw [← h1, hpu, hAD, h2]

/-- The inverse of `s` modulo `n`, as the specification computes it, agrees with `w`. -/
theorem inv_agree {n : Nat} (hn : 1 < n) {S W : Int} (hS : 0 ≤ S) (hW : 0 ≤ W) (h : Cg n (S * W) 1) :
    S.toNat % n * invMod (S.toNat % n) n % n = 1 ∧ Cg n (invMod (S.toNat % n) n : Nat) W := by
  have hs : Cg n ((S.toNat % n : Nat) : Int) S := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg hS]; exact Cg.emod _
  have hi : S.toNat % n * (W.toNat % n) % n = 1 := by
    have e : (((S.toNat % n) * (W.toNat % n) % n : Nat) : Int) = 1 := by
      rw [Int.natCast_emod, Int.natCast_mul]
      apply emod_of_cg _ (by decide) (by omega)
      have hw : Cg n ((W.toNat % n : Nat) : Int) W := by
        rw [Int.natCast_emod, Int.toNat_of_nonneg hW]; exact Cg.emod _
      exact (hs.mul hw).trans h
    exact_mod_cast e
  have hJ := invMod_spec hn hi
  refine ⟨hJ, ?_⟩
  have hJ' : Cg n (((S.toNat % n : Nat) : Int) * (invMod (S.toNat % n) n : Nat)) 1 := by
    have e : (((S.toNat % n * invMod (S.toNat % n) n) % n : Nat) : Int) = 1 := by rw [hJ]; rfl
    rw [Int.natCast_emod, Int.natCast_mul] at e
    have := Cg.emod (m := n) (((S.toNat % n : Nat) : Int) * (invMod (S.toNat % n) n : Nat))
    rw [e] at this; exact this.symm
  -- `J ≡ J (s W) = (s J) W ≡ W`
  generalize hJ0 : ((invMod (S.toNat % n) n : Nat) : Int) = J at hJ' ⊢
  have e1 : Cg n J (J * (S * W)) := by simpa using (Cg.refl J).mul h.symm
  have e2 : J * (S * W) = (S * J) * W := by rw [Int.mul_comm S J, Int.mul_assoc]
  have e3 : Cg n ((S * J) * W) W := by
    have := ((hs.symm.mul (Cg.refl J)).trans hJ').mul (Cg.refl W)
    simpa using this
  exact (e1.trans (Cg.of_eq e2)).trans e3

/-- The signature component `r` an assignment carries: the abscissa `xc` of `key` row `0`
(range-checked below `p` there, and equal by `fin_xc` to the one `fin` multiplies by `w`),
reduced mod `n`. -/
def sigR (c : ECfg) (pub w : TableAssignment) : Nat := (c.val (Kr c pub w) "xc").toNat % c.C.n

/-- The signature component `s` an assignment carries: the committed `s` of `fin` row `0`, reduced
mod `n`. -/
def sigS (c : ECfg) (pub w : TableAssignment) : Nat := (c.val (F c pub w) "s").toNat % c.C.n

/-- **Soundness of the ECDSA verification descriptor.** The signature read off the witness by
`sigR`, `sigS` verifies for the public key and digest. -/
theorem ecdsa_sound (hwf : c.WF) (hpre : c.Pre) (h : Sat (ecdsaDescriptor c) pub w) (qx qy e : Nat)
    (hqx : qx < c.cfg.B ^ c.L) (hqy : qy < c.cfg.B ^ c.L) (he : e < c.cfg.B ^ c.L)
    (hp : PubOk c pub qx qy e) :
    c.C.ecdsaVerify c.K (qx, qy) e (c.sigR pub w) (c.sigS pub w) = true := by
  have hK := hwf.hK
  have hrows := hwf.hrows
  have hn := hwf.hn
  have hpn := hwf.hpn
  -- the key
  have hqxK := K_pub (w := w) hwf (fun k hk => hpre.pubKey k (List.mem_append_left _ hk)) hp.2.1
  have hqyK := K_pub (w := w) hwf (fun k hk => hpre.pubKey k (List.mem_append_right _ hk)) hp.2.2.1
  have kf := c.key_row hwf K_range (key_gatesZ h) (K_live hwf hpre) (c.num_ok_digits hqxK) (c.num_ok_digits hqyK)
  have vqx := c.val_digits hwf hqx hqxK
  have vqy := c.val_digits hwf hqy hqyK
  have hqxp : qx < c.C.p := by have := kf.rqx; have := kf.zqx0; omega
  have hqyp : qy < c.C.p := by have := kf.rqy; have := kf.zqy0; omega
  have hk : c.KeyIn pub w qx qy := ⟨hqxp, hqyp, fun r hr => by
    cases hkp : c.keyPull
    · have hpe := hp.1 hkp r hr
      have hsub : ∀ k ∈ c.ecPubCols, isPubCol c.ecTable k = true := hpre.pubEc
      simp only [ECfg.ecPubCols, ECfg.ecQCols, hkp, Bool.false_eq_true, ↓reduceIte] at hsub
      exact ⟨E_pub (w := w) hwf hpre (fun k hk => hsub k (List.mem_append_left _ hk)) hpe.1,
        E_pub (w := w) hwf hpre (fun k hk => hsub k (List.mem_append_right _ hk)) hpe.2⟩
    · obtain ⟨ex, ey⟩ := ec_key hwf hpre h hkp hr
      exact ⟨ex.trans hqxK, ey.trans hqyK⟩⟩
  -- the ladder's result
  obtain ⟨hR, hA1, hA2⟩ := ladder hwf hpre h hk (c.K - 1) (by omega)
  have elast : 2 * (c.K - 1) + 1 = c.rows - 1 := by omega
  have eK : c.K - 1 + 1 = c.K := by omega
  rw [elast, eK] at hR
  rw [elast, eK] at hA1 hA2
  obtain ⟨hinf, hxr, hpu1, hpu2⟩ := state_fin hwf hpre h
  rw [hinf] at hR
  rcases hR with ⟨h10, _⟩ | ⟨_, a, b, hacc, ha, _, hxa, _⟩
  · omega
  -- `fin`
  have hlast : c.rows - 1 < c.rows := by omega
  have hbl := c.ec_basics hwf (E_range _) (ec_gatesZ h hlast) (ec_range hwf h hlast)
  have hxc := xc_bus hwf hpre h
  have heF := F_pub (w := w) hwf hpre hp.2.2.2
  have ff := c.fin_row hwf F_range (fin_gatesZ h) (c.num_ok_digits heF) (ok_transfer hxr hbl.x3)
    (ok_transfer hxc kf.xc)
  have ve := c.val_digits hwf he heF
  have vxr : c.val (F c pub w) "xr" = c.val (E c pub w (c.rows - 1)) "x3" := val_eq hxr
  have vxc : c.val (F c pub w) "xc" = c.val (Kr c pub w) "xc" := val_eq hxc
  -- the abscissa: `a = xc`
  have hXCp : c.val (Kr c pub w) "xc" < c.C.p := by have := kf.rxc; have := kf.zxc0; omega
  obtain ⟨XC, hXC⟩ := Int.eq_ofNat_of_zero_le kf.xc0
  have haXC : a = XC := by
    refine Cg.canon ha (by omega) ?_
    have h1 : Cg c.C.p (c.val (F c pub w) "xr") (c.val (F c pub w) "xc") := by
      rw [ff.fx]; exact Cg.add_mul_self _ _
    rw [vxr, vxc, hXC] at h1
    exact hxa.trans h1
  subst haXC
  -- the scalars
  have hb1 : ∀ s < c.K, bn1 c pub w s ≤ 1 := fun s hs => by
    obtain ⟨h1, -⟩ := add_row_sel (w := w) hwf hpre h hk hs
    unfold bn1; rcases h1 with h' | h' <;> rw [h'] <;> decide
  have hb2 : ∀ s < c.K, bn2 c pub w s ≤ 1 := fun s hs => by
    obtain ⟨-, h2, -⟩ := add_row_sel (w := w) hwf hpre h hk hs
    unfold bn2; rcases h2 with h' | h' <;> rw [h'] <;> decide
  have hU1 : c.val (F c pub w) "u1" = (topVal c.K (bn1 c pub w) c.K : Int) := by
    rw [ff.pack1]; exact scalar_val hwf hb1 hA1 hpu1
  have hU2 : c.val (F c pub w) "u2" = (topVal c.K (bn2 c pub w) c.K : Int) := by
    rw [ff.pack2]; exact scalar_val hwf hb2 hA2 hpu2
  -- the signature
  have hsr : c.sigR pub w = a % c.C.n := by unfold sigR; rw [hXC]; rfl
  rw [hsr]
  show c.C.ecdsaVerify c.K (qx, qy) e (a % c.C.n) ((c.val (F c pub w) "s").toNat % c.C.n) = true
  obtain ⟨hJ, hJW⟩ := inv_agree hn ff.s0 ff.w0 (Cg.of_slot (u := 0) (v := c.valQ (F c pub w) "qa")
    (by rw [ff.n1]; simp))
  obtain ⟨J, hJdef⟩ : ∃ J, J = invMod ((c.val (F c pub w) "s").toNat % c.C.n) c.C.n := ⟨_, rfl⟩
  rw [← hJdef] at hJ hJW
  have hu1 : e * J % c.C.n = topVal c.K (bn1 c pub w) c.K := by
    have h1 : Cg c.C.n ((e * J : Nat) : Int) (c.val (F c pub w) "u1") := by
      rw [Int.natCast_mul]
      refine ((Cg.refl (e : Int)).mul hJW).trans ?_
      rw [← ve]
      exact Cg.of_slot (u := 0) (v := c.valQ (F c pub w) "qb") (by rw [ff.n2]; simp)
    have h2 := emod_of_cg h1 ff.u10 (by have := ff.r1; have := ff.zu10; omega)
    rw [hU1] at h2
    exact_mod_cast h2
  have hu2 : a % c.C.n * J % c.C.n = topVal c.K (bn2 c pub w) c.K := by
    have h1 : Cg c.C.n ((a % c.C.n * J : Nat) : Int) (c.val (F c pub w) "u2") := by
      rw [Int.natCast_mul, Int.natCast_emod]
      refine ((Cg.emod (a : Int)).mul hJW).trans ?_
      rw [← hXC, ← vxc]
      exact Cg.of_slot (u := 0) (v := c.valQ (F c pub w) "qc") (by rw [ff.n3]; simp)
    have h2 := emod_of_cg h1 ff.u20 (by have := ff.r2; have := ff.zu20; omega)
    rw [hU2] at h2
    exact_mod_cast h2
  -- the ladder's bits are those of `u1`, `u2`
  have hbits1 : ∀ b < c.K, bit1 c pub w b = (e * J % c.C.n).testBit b := by
    intro b hb
    rw [hu1]
    have := testBit_topVal c.K (bn1 c pub w) hb1 (c.K - 1 - b) (by omega)
    rw [show c.K - 1 - (c.K - 1 - b) = b by omega] at this
    rw [this]
    obtain ⟨h1, -⟩ := add_row_sel (w := w) hwf hpre h hk (t := c.K - 1 - b) (by omega)
    unfold bit1 bn1
    rcases h1 with h' | h' <;> rw [h'] <;> decide
  have hbits2 : ∀ b < c.K, bit2 c pub w b = (a % c.C.n * J % c.C.n).testBit b := by
    intro b hb
    rw [hu2]
    have := testBit_topVal c.K (bn2 c pub w) hb2 (c.K - 1 - b) (by omega)
    rw [show c.K - 1 - (c.K - 1 - b) = b by omega] at this
    rw [this]
    obtain ⟨-, h2, -⟩ := add_row_sel (w := w) hwf hpre h hk (t := c.K - 1 - b) (by omega)
    unfold bit2 bn2
    rcases h2 with h' | h' <;> rw [h'] <;> decide
  have hsh : c.C.shamir c.K (some (c.C.gx, c.C.gy)) (some (qx, qy))
      (c.C.pointAdd (some (c.C.gx, c.C.gy)) (some (qx, qy)))
      (e * J % c.C.n).testBit (a % c.C.n * J % c.C.n).testBit c.K = some (a, b) := by
    rw [← hacc]
    exact (Curve.shamir_congr c.C c.K _ _ _ hbits1 hbits2 c.K (Nat.le_refl _)).symm
  -- the key is on the curve
  have hon : c.C.onCurve qx qy = true := by
    unfold Curve.onCurve
    refine decide_eq_true ⟨hqxp, hqyp, ?_⟩
    have c1 := Cg.of_slot (m := c.C.p) (l := c.val (Kr c pub w) "qx" * c.val (Kr c pub w) "qx")
      (r := c.val (Kr c pub w) "t") (u := 0) (v := c.valQ (Kr c pub w) "qd") (by rw [kf.c1]; simp)
    have c2 := Cg.of_slot (m := c.C.p) (u := c.offQ) (v := c.valQ (Kr c pub w) "qe") kf.c2
    rw [vqx] at c1 c2; rw [vqy] at c2
    have ht : Cg c.C.p (c.val (Kr c pub w) "t" * qx) ((c.C.mulP (c.C.mulP qx qx) qx : Nat) : Int) :=
      ((c1.symm.trans (c.C.mulP_cg qx qx).symm).mul (Cg.refl _)).trans (c.C.mulP_cg _ _).symm
    have hy : Cg c.C.p ((qy * qy : Nat) : Int) ((c.C.mulP (c.C.mulP qx qx) qx + c.C.a * qx + c.C.b : Nat) : Int) := by
      rw [Int.natCast_mul]
      refine c2.trans ?_
      push_cast
      exact (ht.add (Cg.refl _)).add (Cg.refl _)
    have := cg_iff_emod.mp hy
    rw [← Int.natCast_emod, ← Int.natCast_emod] at this
    exact_mod_cast this
  -- `r` and `s` in range
  have hr0 : 1 ≤ a % c.C.n := by
    have hne0 : (a : Int) ≠ 0 := by rw [← hXC]; exact kf.ne0
    have hnen : (a : Int) ≠ c.C.n := by rw [← hXC]; exact kf.nen
    have hap : a < c.C.p := ha
    rcases Nat.lt_or_ge a c.C.n with h1 | h1
    · rw [Nat.mod_eq_of_lt h1]; omega
    · have : a % c.C.n = a - c.C.n := by
        rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
      omega
  have hs0 : 1 ≤ (c.val (F c pub w) "s").toNat % c.C.n := by
    rcases Nat.eq_zero_or_pos ((c.val (F c pub w) "s").toNat % c.C.n) with h0 | h0
    · rw [h0] at hJ; simp at hJ
    · exact h0
  unfold Curve.ecdsaVerify
  simp only [hon, Bool.true_and]
  rw [← hJdef, hsh]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨hr0, Nat.mod_lt _ (by omega), hs0, Nat.mod_lt _ (by omega)⟩, trivial⟩

/-- Some signature verifies. On its own this says little more than that the key is valid
(every valid key of a prime-order curve has signatures on every digest); `ecdsa_sound` names the
one the witness carries. -/
theorem ecdsa_sound_exists (hwf : c.WF) (hpre : c.Pre) (h : Sat (ecdsaDescriptor c) pub w)
    (qx qy e : Nat) (hqx : qx < c.cfg.B ^ c.L) (hqy : qy < c.cfg.B ^ c.L) (he : e < c.cfg.B ^ c.L)
    (hp : PubOk c pub qx qy e) :
    ∃ r s, c.C.ecdsaVerify c.K (qx, qy) e r s = true :=
  ⟨_, _, ecdsa_sound hwf hpre h qx qy e hqx hqy he hp⟩

end ECfg

/-! ## P-256 -/

theorem p256EcdsaCfg_wf : p256EcdsaCfg.WF where
  hB := by decide +kernel
  hfitE := by decide +kernel
  hfitF := by decide +kernel
  hfitK := by decide +kernel
  hp := by decide +kernel
  hn := by decide +kernel
  hpn := by decide +kernel
  hgx := by decide +kernel
  hgy := by decide +kernel
  ha := by decide +kernel
  hb := by decide +kernel
  hpL := by decide +kernel
  hnL := by decide +kernel
  hoffQ := by decide +kernel
  hoffL := by decide +kernel
  hkBits := by decide +kernel
  hK := by decide +kernel
  hrows := by decide +kernel
  hrowsP := by decide +kernel
  hUW := by decide +kernel
  hUL := by decide +kernel
  hUWp := by decide +kernel
  hKn := by decide +kernel
  hoffQE := by decide +kernel
  hkPull := fun h => absurd h (by decide)
  hfold := fun h => absurd h (by decide)
  hRngRows := by decide +kernel
  hfoldLen := fun h => absurd h (by decide)

set_option maxHeartbeats 2000000 in
theorem p256EcdsaCfg_pre : p256EcdsaCfg.Pre where
  i := by decide +kernel
  kd := by decide +kernel
  ka := by decide +kernel
  kg := by decide +kernel
  chl := by decide +kernel
  wa := by decide +kernel
  finLive := by decide +kernel
  keyLive := by decide +kernel
  keyLive1 := by decide +kernel
  pubEc := by decide +kernel
  pubFin := by decide +kernel
  pubKey := by decide +kernel

/-- **`p256_ecdsa` is sound.** A satisfying assignment of the descriptor `p256_ecdsa.dsig.cbor`
is emitted from, whose public columns hold the 13-bit limbs of a key `(qx, qy)` (on every row of
`ec`, and on `key`) and of a digest `e` (on `fin`), carries a signature, `(sigR, sigS)`: the
canonical abscissa `xc` and the committed `s`, each mod `n`. `ecdsaP256Verify`, the transcription
of FIPS 186-5 §6.4.2 in `P256/Spec`, accepts it for `e` under `(qx, qy)`. Key validation there is "on the curve, coordinates below `p`"; that such a point has
order `n` (cofactor 1) is not proved here. -/
theorem p256Ecdsa_sound (pub w : TableAssignment) (h : Sat p256EcdsaDescriptor pub w) (qx qy e : Nat)
    (hqx : qx < 2 ^ 256) (hqy : qy < 2 ^ 256) (he : e < 2 ^ 256)
    (hpec : ∀ r < 512, PubNum pub "ec" "qx" 8192 20 r qx ∧ PubNum pub "ec" "qy" 8192 20 r qy)
    (hpkey : PubNum pub "key" "qx" 8192 20 0 qx ∧ PubNum pub "key" "qy" 8192 20 0 qy)
    (hpfin : PubNum pub "fin" "e" 8192 20 0 e) :
    ecdsaP256Verify (qx, qy) e (p256EcdsaCfg.sigR pub w) (p256EcdsaCfg.sigS pub w) = true := by
  have hB : (2 : Nat) ^ 256 ≤ p256EcdsaCfg.cfg.B ^ p256EcdsaCfg.L := by decide +kernel
  exact ECfg.ecdsa_sound p256EcdsaCfg_wf p256EcdsaCfg_pre h qx qy e (by omega) (by omega) (by omega)
    ⟨fun _ => hpec, hpkey.1, hpkey.2, hpfin⟩

/-- Some signature verifies; see `p256Ecdsa_sound` for which. -/
theorem p256Ecdsa_sound_exists (pub w : TableAssignment) (h : Sat p256EcdsaDescriptor pub w)
    (qx qy e : Nat) (hqx : qx < 2 ^ 256) (hqy : qy < 2 ^ 256) (he : e < 2 ^ 256)
    (hpec : ∀ r < 512, PubNum pub "ec" "qx" 8192 20 r qx ∧ PubNum pub "ec" "qy" 8192 20 r qy)
    (hpkey : PubNum pub "key" "qx" 8192 20 0 qx ∧ PubNum pub "key" "qy" 8192 20 0 qy)
    (hpfin : PubNum pub "fin" "e" 8192 20 0 e) :
    ∃ r s, ecdsaP256Verify (qx, qy) e r s = true :=
  ⟨_, _, p256Ecdsa_sound pub w h qx qy e hqx hqy he hpec hpkey hpfin⟩

end Dsig.Emit.P256
