/-
# `Dsig.Piop.TwistEndToEndChar2` — the one-bit-digit theorem in the Rust's own formulas

`OneBit.AcceptsRs` is `verify_mode` (`Mode::SOUND`, `wide = 0`) with every check written as
`crates/dsig-twist/src/protocol.rs` and `sumcheck.rs` compute it:

* first claim `read · word_evals[0] + write · (word_evals[1] + word_evals[2])`, read = 1;
* first final check `eq_points(r', r_cycle) · (rw · val_eval + linear)`, `linear = 0`,
  with `rw = read · product(ra_evals) + write · product(wa_evals)`;
* second claim `val_eval + init.eval(r_addr)`, `init.eval` the binary-field fold `mle_eval_gf64`;
* second final check `product(wa_evals2) · inc_eval2 · lt_points(r2, r_cycle) +
  eq_points(r', r2) · orth`, `orth = 0`;
* lane final check `lane_weight(lane) · Σ e_i lane_evals[i]`.

`OneBit.ClaimsHoldRs` states the digit claims in the form `assemble_claims` emits for a one-bit
digit: the address bit column at `y` takes the value `value + 1 + x`.

Over any field with `1 + 1 = 0` these are equivalent to the model's `Accepts` and `ClaimsHold`
(`acceptsRs_iff`, `claimsHoldRs_iff`). At `BinExt320` with the Rust lane weights
`w_i = GF2_64(1 << (1 << i))` this gives `twist_one_bit_sound_binExt_rs`.
-/
import Dsig.Piop.TwistChar2
import Dsig.Piop.TwistEndToEndBinExt
import Dsig.Piop.TwistInterp

namespace Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CommRingOps LawfulCommRing

namespace OneBit

section Rust

variable {R : Type} [LawfulField R] [DecidableEq R]
variable (I : TwistInst R) (P : TwistProver R) (node : Nat → R)

def claim1Rs (u : List R) : R :=
  add (mul one (we I P u 0)) (mul (gch I u) (add (we I P u 1) (we I P u 2)))
def run1Rs (u : List R) : Option R :=
  scRunRust node (fun pref => P.main (u.take I.a1 ++ pref)) (mainDeg I.κ) [] (claim1Rs I P u)
    (pt1 I u)
def fin1Rs (u : List R) : R :=
  mul (eqPointsRs (rp I u) (yc I u))
    (add (mul (add (mul one (productRs (raE I P u) I.κ)) (mul (gch I u) (productRs (waE I P u) I.κ)))
      (valE I P u)) zero)

def claim2Rs (u : List R) : R := add (valE I P u) (mleRs I.init (xa I u))
def run2Rs (u : List R) : Option R :=
  scRunRust node (fun pref => P.cycle (u.take I.a2 ++ pref)) (fun _ => I.κ + 2) []
    (claim2Rs I P u) (r2 I u)
def fin2Rs (u : List R) : R :=
  add (mul (mul (productRs (wa2E I P u) I.κ) (incE I P u)) (ltPointsRs (r2 I u) (yc I u)))
    (mul (eqPointsRs (rp I u) (r2 I u)) zero)

def run3Rs (u : List R) : Option R :=
  scRunRust node (fun pref => P.lane (u.take I.a4 ++ pref)) (fun _ => 2) [] (claim3 I P u)
    (lp I u)

def fin3Rs (u : List R) : R :=
  mul (laneWeightRs I.lw (lp I u)) (linComb zero (laneE I P u) (es I u))

/-- **The verifier accepts**, every check in the Rust's characteristic-2 form (`interpRust` for
each sum-check round). -/
abbrev AcceptsRs (u : List R) : Prop :=
  run1Rs I P node u = some (fin1Rs I P u) ∧ run2Rs I P node u = some (fin2Rs I P u)
    ∧ run3Rs I P node u = some (fin3Rs I P u)

/-- **Every output claim holds**, the digit claims as `assemble_claims` emits them. -/
abbrev ClaimsHoldRs (u : List R) : Prop :=
  (∀ b, b < I.κ → mle (bitCol I.ra b) (yc I u) = add (add (raE I P u b) one) ((xa I u).getD b zero)
    ∧ mle (bitCol I.wa b) (yc I u) = add (add (waE I P u b) one) ((xa I u).getD b zero))
  ∧ (∀ b, b < I.κ →
    mle (bitCol I.wa b) (r2 I u) = add (add (wa2E I P u b) one) ((xa I u).getD b zero))
  ∧ LanesOk I P u

variable (h2 : Char2 R)
include h2

theorem run1Rs_eq (hnd : NodesDistinct node (I.κ + 3)) (u : List R) :
    run1Rs I P node u = run1 I P node u := by
  unfold run1Rs run1 claim1Rs claim1
  rw [scRunRust_eq_scRunNodes node _ (mainDeg I.κ)
    (fun m => nodesDistinct_mono node (by unfold mainDeg; split <;> omega) hnd),
    one_mul, sub_char2 h2]

theorem fin1Rs_eq (u : List R) : fin1Rs I P u = fin1 I P u := by
  unfold fin1Rs fin1
  rw [eqPointsRs_eq h2, productRs_eq, productRs_eq, one_mul, add_zero]

theorem run2Rs_eq (hnd : NodesDistinct node (I.κ + 3)) (u : List R) :
    run2Rs I P node u = run2 I P node u := by
  unfold run2Rs run2 claim2Rs claim2
  rw [scRunRust_eq_scRunNodes node _ _ (fun _ => hnd), mleRs_eq h2, sub_char2 h2]

theorem fin2Rs_eq (u : List R) : fin2Rs I P u = fin2 I P u := by
  unfold fin2Rs fin2
  rw [ltPointsRs_eq h2, productRs_eq, mul_zero, add_zero]

omit h2 in
theorem run3Rs_eq (hnd : NodesDistinct node (I.κ + 3)) (u : List R) :
    run3Rs I P node u = run3 I P node u := by
  unfold run3Rs run3
  exact scRunRust_eq_scRunNodes node _ _ (fun _ => nodesDistinct_mono node (by omega) hnd) _ _ _

theorem fin3Rs_eq (u : List R) : fin3Rs I P u = fin3 I P u := by
  unfold fin3Rs fin3
  rw [laneWeightRs_eq h2]

theorem acceptsRs_iff (hnd : NodesDistinct node (I.κ + 3)) (u : List R) :
    AcceptsRs I P node u ↔ Accepts I P node u := by
  rw [AcceptsRs, Accepts, Chk2, Chk3, Chk5, run1Rs_eq I P node h2 hnd, fin1Rs_eq I P h2,
    run2Rs_eq I P node h2 hnd, fin2Rs_eq I P h2, run3Rs_eq I P node hnd, fin3Rs_eq I P h2]

theorem claimsHoldRs_iff (u : List R) : ClaimsHoldRs I P u ↔ ClaimsHold I P u := by
  simp only [ClaimsHoldRs, ClaimsHold, DigitsOk, Digits2Ok, eqBit_claim_char2 h2]

end Rust

end OneBit

/-! ## `BinExt320` -/

open Dsig.BinField OneBit

theorem binExt_char2 : Char2 BinExt320 := by decide +kernel

/-- The Rust lane weights `w_i = GF2_64(1 << (1 << i))`, `i < 6`, in the 320-bit field. -/
def rustLaneWeights : List BinExt320 :=
  (List.range 6).map (fun i => BinExt320.ofWords (2 ^ (2 ^ i)) 0 0 0 0)

/-- **Soundness of the Twist verifier with one-bit digits over `GF(2^320)`, in the Rust's
formulas.** Lane weights, `eq_points`, `lt_points`, `lane_weight`, `init.eval`, `interpRust`
round interpolation, the claims and the digit output claims are the ones `verify_mode` and
`assemble_claims` compute. -/
theorem twist_one_bit_sound_binExt_rs (I : TwistInst BinExt320) (hκ : I.κ + 3 ≤ 2 ^ 64)
    (hra : ∀ j, j < 2 ^ I.τ → I.ra j < 2 ^ I.κ) (hwa : ∀ j, j < 2 ^ I.τ → I.wa j < 2 ^ I.κ)
    (hlw : I.lw = rustLaneWeights) (P : TwistProver BinExt320)
    (hbad : ¬ (TrueInc I.init I.trace I.inc (2 ^ I.τ) ∧ Consistent I.init I.trace (2 ^ I.τ))) :
    ((tuples BinExt320.elems I.a5).filter
        (fun t => decide (AcceptsRs I P binNode t ∧ ClaimsHoldRs I P t))).length * 2 ^ 320
      ≤ twistErrorNumerator I.κ I.τ I.κ 0 0 * (2 ^ 320) ^ I.a5 := by
  have hnd : NodesDistinct binNode (I.κ + 3) := binNode_distinct _ hκ
  have hcongr : ∀ t, decide (AcceptsRs I P binNode t ∧ ClaimsHoldRs I P t)
      = decide (Accepts I P binNode t ∧ ClaimsHold I P t) := fun t =>
    decide_eq_decide.mpr (and_congr (acceptsRs_iff I P binNode binExt_char2 hnd t)
      (claimsHoldRs_iff I P binExt_char2 t))
  rw [List.filter_congr (fun t _ => hcongr t)]
  exact twist_one_bit_sound_binExt I hκ hra hwa (by rw [hlw]; rfl) P hbad

/-! ## Deterministic Known-Answer Lock with `crates/dsig-twist/src/protocol.rs`

Cross-checked against `tests::lean_accepts_rs_kat_matches_verify_mode` in `crates/dsig-twist`:
`TwistParams::new(2, 2, 2)` (`κ = 2`, `τ = 2`, one-bit digits), `Init::Image([3, 10, 0, 7])`,
and operations `[Write(2, 13), Read(2), Write(0, 5), Read(0)]` over `BinTranscript::new(b"lean-kat")`. -/

namespace Kat

def laneTableOf (words : List Nat) (idx : Nat) : BinExt320 :=
  let u := idx % 64
  let j := idx / 64
  if (words.getD j 0).testBit u then one else zero

def katInstWithRv (rvWords : List Nat) : TwistInst BinExt320 where
  κ := 2
  τ := 2
  init := fun k => BinExt320.ofWords ([3, 10, 0, 7].getD k 0) 0 0 0 0
  ra := fun j => [2, 2, 0, 0].getD j 0
  wa := fun j => [2, 2, 0, 0].getD j 0
  lw := rustLaneWeights
  Lrv := laneTableOf rvWords
  Lwv := laneTableOf [13, 13, 5, 5]
  Linc := laneTableOf [13, 0, 6, 0]

def katInst : TwistInst BinExt320 := katInstWithRv [0, 13, 3, 5]
/-- Stale read on cycle 3: returns `3` (initial value of cell `0`) instead of `5` (written on cycle 2). -/
def katInstStaleRead : TwistInst BinExt320 := katInstWithRv [0, 13, 3, 3]

-- BEGIN generated by kat.rs: lean-kat (DSIG_WRITE_TWIST_KAT=1)
def katU : List BinExt320 := [
  BinExt320.ofWords 0xe26b9228a8ef156e 0x2ffa70d59caa4f3e 0x2d69382d15b731b1 0x8480b00763513ede 0x928a85e3ab2f8a79,
  BinExt320.ofWords 0x12b28698202b1e92 0x7f79fbf7e201172c 0xb786e47151487432 0x255465f895e050e2 0x2343f285e09fa383,
  BinExt320.ofWords 0xe9fbcdbc4b40afeb 0xc85702d689295dab 0xb6f5b6572cde411f 0x07b32ada6b4e364a 0xf31f00b7243a8809,
  BinExt320.ofWords 0xa6781b1e156f776e 0x42c54e51bfddccf3 0x72adf3499dc6ad45 0x388c13ea3618b23a 0x0d7ea7fe10a16606,
  BinExt320.ofWords 0x3845badb1a407197 0x8db484cdad03d4c3 0x748f863ca598cd00 0xeb9cfc65f89a9b53 0xde47ea24f0d01be4,
  BinExt320.ofWords 0xe0fe96e7b2958044 0x95a11079002afd6d 0x38620d4e15784759 0x2eb77cbf849284c0 0x30e50280576a7791,
  BinExt320.ofWords 0x75f49ff0049b894f 0x0f5388861d9eeb40 0xc5e7279a0702390a 0x3e91f14dd7a4e999 0xc29dc83a0de0d51b,
  BinExt320.ofWords 0x26989ebafd525c2f 0xc5ddc2d9904156a6 0x77f4be6181240858 0xc373f222527787bb 0xabd27cf33b49edb9,
  BinExt320.ofWords 0x617ee72c3e4e9eb1 0xc6be45ef63949fd5 0xa69fcbeba30666b1 0x28929beb4cb27a9a 0x754408af9b9e7aa7,
  BinExt320.ofWords 0xe37fdd5110c4e2c7 0xb2ffe6bc918e8efa 0xcc3c776bb1a6fda2 0x90b3fd78d90af912 0xa1058842bdf568db,
  BinExt320.ofWords 0x5c421ff71d27e3b9 0x57fd24f8fd9eaeb3 0xa78d0f69fc2ba074 0x9eb97e16c7bd1586 0xffa9a4168595b08c,
  BinExt320.ofWords 0x6f8143375e22e49f 0xa2c62e09671334d4 0xd100e9678d69718f 0x856b5a77b33e9afc 0x1b95d21c192f411d,
  BinExt320.ofWords 0x725e4e86a189d10c 0x7b61b5f810e0f67b 0x24e9ab7c5c5bdae1 0x150d4639bea99179 0x2f1d96c56a1d002c,
  BinExt320.ofWords 0x6ab1fe3334cd9689 0xfc877de15935e7fa 0xf723c828669421c7 0x4e7b54f2919f2e5c 0xf1d2d0b472001826,
  BinExt320.ofWords 0xa8640607488e679e 0x11e9dbb485201d6f 0x246b1857a21d6845 0x4c86c73e33ce64cc 0x2e6237aa44a9d43d,
  BinExt320.ofWords 0x319e848895dfe0d4 0x8cdef3382d8e80ea 0xdb54797e31eedf06 0xa09eaa15427f8e89 0x9a2c5dc578a723cf,
  BinExt320.ofWords 0xfb21fb5b17fee3f6 0x1f19a869ea13a458 0xd99d9f042fafb72a 0xf7199d119a1678e8 0x294f3bbc034f1c27,
  BinExt320.ofWords 0xf3352fc308462c72 0x70b400e99eae9c1f 0xd3bde809ae87f1ad 0xcfca0412bed7ecc8 0x5e76f5247d716a45,
  BinExt320.ofWords 0xaf79fa2b103181c1 0xe2f6a884b2be3dd4 0x87478b4044aa01da 0x63f7d046910c8855 0x6b1db8ad451e074a,
  BinExt320.ofWords 0xa3f7d7edf0bade90 0x5f014828416239c4 0x9d985c9557efade7 0x56bffac4072a5160 0xa55d553534fd631d,
  BinExt320.ofWords 0x05f8539d19401cea 0x45360565cc3d2fdb 0x8048032583ef56a7 0xc79c4370977b5d60 0x8130abd7d25161bc,
  BinExt320.ofWords 0x5b358017b6633ac4 0xc3c6dbc87fb9b8a1 0x434c1a4546029f5c 0x008757e2428aeab2 0xd26cd14205575c04,
  BinExt320.ofWords 0x3febbf2416d98efb 0x8ea1afb492d072dc 0x81d2e2109eb348c8 0xdf24ffc763dd70aa 0xe639156346842116
]

def katUMutMainRound : List BinExt320 := [
  BinExt320.ofWords 0xe26b9228a8ef156e 0x2ffa70d59caa4f3e 0x2d69382d15b731b1 0x8480b00763513ede 0x928a85e3ab2f8a79,
  BinExt320.ofWords 0x12b28698202b1e92 0x7f79fbf7e201172c 0xb786e47151487432 0x255465f895e050e2 0x2343f285e09fa383,
  BinExt320.ofWords 0xe9fbcdbc4b40afeb 0xc85702d689295dab 0xb6f5b6572cde411f 0x07b32ada6b4e364a 0xf31f00b7243a8809,
  BinExt320.ofWords 0xa6781b1e156f776e 0x42c54e51bfddccf3 0x72adf3499dc6ad45 0x388c13ea3618b23a 0x0d7ea7fe10a16606,
  BinExt320.ofWords 0x3845badb1a407197 0x8db484cdad03d4c3 0x748f863ca598cd00 0xeb9cfc65f89a9b53 0xde47ea24f0d01be4,
  BinExt320.ofWords 0xe0fe96e7b2958044 0x95a11079002afd6d 0x38620d4e15784759 0x2eb77cbf849284c0 0x30e50280576a7791,
  BinExt320.ofWords 0x75f49ff0049b894f 0x0f5388861d9eeb40 0xc5e7279a0702390a 0x3e91f14dd7a4e999 0xc29dc83a0de0d51b,
  BinExt320.ofWords 0x4cd9e35d06a6e19e 0xdcfc25c88fff4864 0x04e43c13c374d049 0xebbd66b395b91770 0xa29cd480cf911258,
  BinExt320.ofWords 0x0a1313a6cb5cc2d1 0x9f2574db6445b87b 0x32e18a06b48e622d 0x2ee97c2260a875aa 0x69eac55766f39e37,
  BinExt320.ofWords 0x55cb570c063b8781 0x2ba92bb2ea321b10 0x3b60f83969e8e9bb 0xbb4ea5d4cf3d1f33 0xafb92da7ade33a04,
  BinExt320.ofWords 0xee069ff79b99bf1d 0xc2fd05efbd25ebd5 0xfc6dc2452f8a1703 0xe3a80855b099b106 0x2caf32f7a1e0ddf7,
  BinExt320.ofWords 0x2e383a80f7ec5c83 0x2e38df27261f2f0a 0x8eb803a10fc8bca3 0x1d96376cf0608d30 0x26c75c454265e1a0,
  BinExt320.ofWords 0xe8aaaf4c28021cf0 0xf162fa58c23fc3d5 0xa4ec54c5dbac56dd 0x6a6f8c79425caa7b 0xe7502836e713f6f0,
  BinExt320.ofWords 0x4e260c7f194e2d1a 0xc8c474db02ee74c4 0x30dd36bb43620ea6 0x290ee4afa3441cd6 0x4dd30571481dc51c,
  BinExt320.ofWords 0x16e9fc191e0f1f6b 0xcd0b10d10aa4e3f1 0x9f37c3daf11410ee 0xfdce0f76b0f168c0 0x4985db7ab31283cd,
  BinExt320.ofWords 0x561a6006e6b87364 0x337a8c6b4c81a909 0xc793dbd338176fcc 0x14b7243b30db373f 0x3e859aaae02cf3b6,
  BinExt320.ofWords 0xf212246477ab0b18 0x73228df8f9b09cc2 0xb7d7533e5953e808 0xe9a81cba8f9c5cd2 0xe6becab4d3cd2d9c,
  BinExt320.ofWords 0xbbc4073f6d136b02 0x91605d2a5137b08b 0xd1d922ffaf090849 0x93cb2f64589cfe05 0xa34c64ca72596ae3,
  BinExt320.ofWords 0x5c52095db5e0a47a 0x1ba78dfb5b9468a4 0x7075c3108967ceea 0x0065981ce22b2534 0x6e7a7dfb2e335f44,
  BinExt320.ofWords 0xb70a0b3dd0c92aba 0x693e8b96747f47a6 0x385f541a1468a871 0x310d9c9cdd6e764f 0xae4c3d39747e98d8,
  BinExt320.ofWords 0x555d0c1b7e7bb131 0xad2a273cae54af07 0xbb403a9d50397ac3 0xc601cb19fe46bad2 0xca96d62f439b0274,
  BinExt320.ofWords 0xc7bb585fd6047ba3 0x7abed792c62e49a5 0x0c919421839501aa 0x2efba88fa6f0680e 0x4bfc135aac8afe5a,
  BinExt320.ofWords 0x4c0ea662eb052a3d 0x7887e0b296af6974 0x54c105b98f9053c0 0x406f64710f7da209 0x5655410c33fe4843
]

def katWordEvals : List BinExt320 := [
  BinExt320.ofWords 0x105d566e5c1c0932 0x0cdf937afab28173 0xcbbf04fd42f1472b 0xddada1d490759152 0xb619c1554a253b1c,
  BinExt320.ofWords 0x959434c10158f49d 0xfbcfdfbf1008b94d 0xbc37238a8a43a1e7 0x2aa32fc4af02870b 0x1a1f942f04fd1c03,
  BinExt320.ofWords 0x85c962af5d44fdaf 0xf7104cc5eaba383e 0x77882777c8b2e6cc 0xf70e8e103f771659 0xac06557a4ed8271f
]

def katMainRounds : List (List BinExt320) := [
  [ BinExt320.ofWords 0xbadd6e3a27975eaa 0x0b6966cbfe92a2bc 0xf19e7d1035870adc 0xebcdd2f69c17a7b4 0x68392709eb481277,
    BinExt320.ofWords 0x8fd00fc06b9dce55 0x7c10f66c8716986e 0xdd2e964fc3a4eeb6 0x50e5257a1b9a387c 0x24955bcc6eeac889 ],
  [ BinExt320.ofWords 0xcdd2442ba186e560 0xf91a92fd3c2ce4d0 0x27c1d278c4a03ad0 0x119eca1d90a7aeb0 0x2e9ea98f604df542,
    BinExt320.ofWords 0x25da75f9c3fe2578 0xd29cca5ddb95fda8 0xc22f8d8d95346eef 0xcea820f2b6b79538 0xf169ebf9dba643bd ],
  [ BinExt320.ofWords 0xcf18fbc794b567ea 0xefd4bbb8aa17834b 0x558ea3bd22ce56d9 0xa3d1c9db695e8bd7 0x45e4aa580fd925f9,
    BinExt320.ofWords 0x8948c1d147f3126d 0x5cea2843ec17989d 0x2b5c38e680c0bdcd 0x4c56d20f8b0169b3 0x0cf75bf553d1ad06,
    BinExt320.ofWords 0x8ca91680b27c50a7 0xf744e8c2ca7c13c2 0x873b1735107d71ee 0xce8ec17f622dd2a5 0x004e1e0bcdb9c155,
    BinExt320.ofWords 0x75f6dd3ed35a4cb3 0x1825d7aa0d4b811d 0x305886f86b064dd5 0xd4030aa66dfb1e65 0x9646a04334a97578 ],
  [ BinExt320.ofWords 0x19bf9d5a378c3848 0x8554a6a49e386d4a 0x3686b27f3030d8e5 0xb56df7015f8ed7f7 0xf1a90ea18eb1914f,
    BinExt320.ofWords 0x0960d3034f471445 0xd24437c52b9a2bd8 0xaba1d8cc38687882 0xe39b1d18e4b2b56f 0x8802309dcb084e26,
    BinExt320.ofWords 0xee2f682d7f23341f 0xfb606d2bcd4964df 0xaa16fe0d35c9a3a5 0xdf66143a196940ec 0x999e6b61b1cf92ea,
    BinExt320.ofWords 0x2f71dcc772cec728 0x9f61e446dcaadd71 0x4d400cb87f075805 0x1a513168c68a2ade 0x444a98e5c94479df ]
]

def katRaEvals : List BinExt320 := [
  BinExt320.ofWords 0x26989ebafd525c2e 0xc5ddc2d9904156a6 0x77f4be6181240858 0xc373f222527787bb 0xabd27cf33b49edb9,
  BinExt320.ofWords 0x3d3cf8db23697d08 0x914361179e0a3166 0x0112c4825f2dc6c5 0xb62be5fd8b0f6f1c 0x8aedacb91e0bca2b
]

def katWaEvals : List BinExt320 := katRaEvals

def katValEval : BinExt320 :=
  BinExt320.ofWords 0x642e5fc68d7e294a 0x4654743043507b60 0x50adcb647c97dd71 0x524eafcd4a7eac29 0xabc22f74a9be5f2b

def katCycleRounds : List (List BinExt320) := [
  [ BinExt320.ofWords 0xb56dd51983ee6e28 0x2a15598d31e32151 0x501f4c7c9aac9de3 0xa2779412f78e7116 0x88fd5fd0289c9373,
    BinExt320.ofWords 0x19e529d444f99d9a 0xaffa0e9380934511 0x6c37e9f28ee98da6 0x71c340634e2f6723 0xb3e8900ff3952e8d,
    BinExt320.ofWords 0xac88fccdc717f3b2 0x85ef571eb1706440 0x3c28a58e14451045 0xd3b4d471b9a11635 0x3b15cfdfdb09bdfe,
    BinExt320.ofWords 0xf53177790eed369e 0x66dc67a319db726f 0x5816f2bc36561353 0x5871cda0de3b8d59 0x556b0191b64d8483 ],
  [ BinExt320.ofWords 0x8e2562f591c6f500 0x1ed98b40528b02c6 0x2ecbd207c00b9a23 0x6dc25968aea9f725 0x21d574f41a0ae1dc,
    BinExt320.ofWords 0xbc3f7a2812f16572 0x1042e58c986fceaf 0x3c3f3016d2b37102 0x95bfcf74a91c747e 0x2658da2f84f5ebfb,
    BinExt320.ofWords 0x3f5feaefd8c48975 0x12329cc25274ad08 0xcfa7abe681915f98 0x7027cd30f2098a52 0x4d5517b0d6f98d13,
    BinExt320.ofWords 0x66f4c64e02350226 0x83a5733deed63f38 0x6a4a595f9086bc2a 0x049b6cecc94ba572 0x9649a141e55ad75a ]
]

def katWaEvals2 : List BinExt320 := [
  BinExt320.ofWords 0x26989ebafd525c2e 0xc5ddc2d9904156a6 0x77f4be6181240858 0xc373f222527787bb 0xabd27cf33b49edb9,
  BinExt320.ofWords 0x1320a9aa9fc74fbd 0xbddff017737469ae 0x82766097ff5dbc50 0x3d9fddd2f21bebe3 0x5a599e6af1837a8b
]

def katIncEval2 : BinExt320 :=
  BinExt320.ofWords 0x06b59dfdf00cb0a2 0xb5f8aaf8c970d996 0x7da6ddc01ea4594e 0xf1c1b9908873408f 0x4965d1a71403d426

def katLaneRounds : List (List BinExt320) := [
  [ BinExt320.ofWords 0x9307a5fcb6753280 0x0029b3dc63ee56ff 0xc89a3157ed6bc323 0x3420fd39c6368591 0x1ee61daf994d097e,
    BinExt320.ofWords 0x50b89efad4974f12 0x24ff4087dad83650 0x741495d1ca2767d9 0x923e8130267b5c1d 0x5cc32365bfcd9511 ],
  [ BinExt320.ofWords 0xf078be89679bdf57 0x1242e30babbc7308 0x5dd4115610112e95 0x95d0f02edf49d16f 0x75eba022665ca2aa,
    BinExt320.ofWords 0x9a00870f6d0f41cd 0xe8c0589c3c476e6b 0x1c060ac70124bfb4 0x3b2191a28a9c1aa5 0xe3386b9667a3273c ],
  [ BinExt320.ofWords 0x0ac00ef733253951 0xcacc1754155c2b2d 0xd5c5a6eef39ad2d6 0x2605a23047a8d0a3 0x456c256e64679423,
    BinExt320.ofWords 0xc9c256015258a258 0x0b7b7583bca32ac1 0x4b0e5b37a81f751a 0xffcfe0e84625ae20 0xa651468260ee4967 ],
  [ BinExt320.ofWords 0xc17f54462503fcd0 0x4c5ac0c56f6e0809 0x714c68838a131439 0x76d75de4eac524f7 0x5f1c41f78dc44405,
    BinExt320.ofWords 0xc77b9180b906d47c 0xa3b35cb3b6e60b15 0x1d0ec3b1c827cae7 0x5e467009df0b9cba 0x6ae97705234d5a7c ],
  [ BinExt320.ofWords 0x67c247b257c044c2 0x01bd7d2b30369e8f 0x3a1ebd79772e0b44 0xd3aa26c401d68054 0x8e5cd3ce57b78c3f,
    BinExt320.ofWords 0x6966a9fa92512afe 0x09b22930b7ce9eaa 0x5d737a789002a4d5 0x4b9ab923074a6b0d 0x5f8a6d4621c5a05b ],
  [ BinExt320.ofWords 0xb0289a9e4e19901a 0xaca0ee3afdc00114 0x11f32f7dc5809c83 0x6694736e91c77fbd 0x651a25d4bdc1d855,
    BinExt320.ofWords 0xd4df90989fc53ff3 0x12a3508cd4b3c5c0 0xcb3cd9851c04e33b 0x9856bf46e30a11b3 0x7df66364bf08f47f ]
]

def katLaneEvals : List BinExt320 := [
  BinExt320.ofWords 0xef003a972ae755c0 0xabad6f0316f96b53 0xeaeb8a6a0c1b10b3 0x6ad590bc913e4e18 0x351ada11f69d2566,
  BinExt320.ofWords 0xe00786854124b275 0xd46f239e67e4134d 0xac48caa18da706b7 0x5169f152ce5f4633 0x71bbbe9a4338c3df,
  BinExt320.ofWords 0x0f07bc126bc3e7b5 0x7fc24c9d711d781e 0x46a340cb81bc1604 0x3bbc61ee5f61082b 0x44a1648bb5a5e6b9,
  BinExt320.ofWords 0x5ddb8e4ef89b5cc1 0x8d03c0df162529aa 0x5a8f024be8ec6505 0xa7b980f013304707 0x1497f7b47eb1c561
]
-- END generated by kat.rs: lean-kat

def mkFixedProver (mainRs : List (List BinExt320)) (valEv incEv : BinExt320)
    (laneEvs : List BinExt320) : TwistProver BinExt320 where
  wordEvals := fun _ c => katWordEvals.getD c zero
  main := fun hist => mainRs.getD (hist.length - katInst.a1) []
  raEvals := fun _ b => katRaEvals.getD b zero
  waEvals := fun _ b => katWaEvals.getD b zero
  valEval := fun _ => valEv
  cycle := fun hist => katCycleRounds.getD (hist.length - katInst.a2) []
  waEvals2 := fun _ b => katWaEvals2.getD b zero
  incEval2 := fun _ => incEv
  lane := fun hist => katLaneRounds.getD (hist.length - katInst.a4) []
  laneEvals := fun _ i => laneEvs.getD i zero

def katProver : TwistProver BinExt320 :=
  mkFixedProver katMainRounds katValEval katIncEval2 katLaneEvals

def katProverMutVal : TwistProver BinExt320 :=
  mkFixedProver katMainRounds (add katValEval one) katIncEval2 katLaneEvals

def katProverMutInc : TwistProver BinExt320 :=
  mkFixedProver katMainRounds katValEval (add katIncEval2 one) katLaneEvals

def katProverMutLane : TwistProver BinExt320 :=
  mkFixedProver katMainRounds katValEval katIncEval2
    ((add (katLaneEvals.getD 0 zero) one) :: katLaneEvals.drop 1)

def katProverMutMainRound : TwistProver BinExt320 :=
  let r0 := katMainRounds.getD 0 []
  let r0' := (add (r0.getD 0 zero) one) :: r0.drop 1
  mkFixedProver (r0' :: katMainRounds.drop 1) katValEval katIncEval2 katLaneEvals

-- Honest transcript passes both `AcceptsRs` (through `interpRust`) and `ClaimsHoldRs`.
#guard decide (AcceptsRs katInst katProver binNode katU) == true
#guard decide (ClaimsHoldRs katInst katProver katU) == true

-- Mutated transcripts and stale-read witness fail, matching `verify_mode` (`protocol.rs:1060`).
#guard decide (AcceptsRs katInst katProverMutVal binNode katU) == false
#guard decide (AcceptsRs katInst katProverMutInc binNode katU) == false
#guard decide (AcceptsRs katInst katProverMutLane binNode katU) == false
#guard decide (AcceptsRs katInst katProverMutMainRound binNode katUMutMainRound) == false
#guard decide (ClaimsHoldRs katInstStaleRead katProver katU) == false

end Kat

end Dsig.Piop.Twist
