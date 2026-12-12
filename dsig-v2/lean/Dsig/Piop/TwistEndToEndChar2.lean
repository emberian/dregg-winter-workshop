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
    run2Rs_eq I P node h2 hnd, fin2Rs_eq I P h2, run3Rs_eq I P node h2 hnd, fin3Rs_eq I P h2]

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
  BinExt320.ofWords 0x0aabc22d7daffc5d 0x1d3decc3d3f5b23a 0x205cd175b8024882 0xe97a0653b5cc9c58 0x33fd8d75fc71f65a,
  BinExt320.ofWords 0xdbedad6abe3912b0 0xbde9f3deb19dde3c 0x61a67b711e124678 0x9128cc8f18f71113 0x988d22b5076429df,
  BinExt320.ofWords 0x50be8cd9a63d48bb 0x1fd12a3bb6a001d8 0xb4dc2c29cbf33ca3 0x02055cd70400be29 0xde25cf6d8f3ebf06,
  BinExt320.ofWords 0xc878e6555e00a9a1 0x2a79274f9ca24707 0xf18fc3956d8d579d 0xb4eacc012317a542 0x2ae362de35499fff,
  BinExt320.ofWords 0x64d69da75a6a8875 0x1a01d463e19efe16 0x2b0a3c1c5daacdd9 0xa17c16093c4704bd 0xe49c7a57fcb551da,
  BinExt320.ofWords 0xf593effd79584272 0xdec7491101eb4817 0x6f7a96881284adf7 0x6e97be8cd7aef0b0 0x0e98758da5839b81,
  BinExt320.ofWords 0x139984606181fa61 0x7636673cb701dc29 0xe5ca5901c5dfd4e1 0xe6004851e6ba372e 0x64b5eb81ab17886e,
  BinExt320.ofWords 0x4f028c9a5ce10ef7 0x9faa4a2696702dc9 0xe709692c6aca6bbb 0x6c686790be726ed3 0x15579282c7fe6245,
  BinExt320.ofWords 0xcad313dc5e6f6357 0x9ca16e18fe21ae37 0xb2151b54f9e56c34 0x05166c9dd65413c8 0x4d9ccb2b9be4a965,
  BinExt320.ofWords 0x7cfab7e369ce7ba0 0xfc3916ff2298e5c0 0x05c17136318fe1fb 0xb9f7e21ddf8bd52f 0x4368c996eef7fed1,
  BinExt320.ofWords 0xe09cd7ed051f5967 0xdc7fa871a2ad4697 0xfbd9c057177c411e 0x192ad5a63a9c47bf 0x539fb8ad350716b2,
  BinExt320.ofWords 0x7f9c00f9143a32ac 0x88e19e615c8d402a 0xf4d5c0a32c2fbb4d 0x47bbb613972de9e6 0x705599825dc1c32b,
  BinExt320.ofWords 0x74ae4e84e967626f 0x544fce55c51c1c10 0xddd363778147aa7a 0xa13d1f79dd049ac5 0xe202f23e12963ce3,
  BinExt320.ofWords 0x9e50e8be739a69a6 0x6f39d006154d2371 0x1faf9fffc2270004 0xbd970ef1bcc7730a 0xff847a129e05454b,
  BinExt320.ofWords 0x2aacbcc557319b8e 0x7b7f8959f52e81dd 0x1edee765e401ff01 0xefdca7909ba13397 0x34f4af209f9103fe,
  BinExt320.ofWords 0x7a8a0dc3eb2a0dcf 0x3addabf49e622dcb 0x586470e75a00b324 0x719668856e331c37 0xdf67f8f08804be96,
  BinExt320.ofWords 0x08105598b1cd27dc 0xf5e367d4699d671e 0xe0ff8c0972952a9b 0x57c130efbd5ab600 0x775c724fa69e5d19,
  BinExt320.ofWords 0x082060bebc787abd 0x4bf5a40930165b45 0x08f0d0c1c96c3ac5 0xb5f75ce2735f3f52 0x94e812fec3ea2e61,
  BinExt320.ofWords 0x4ec7e80621d2a613 0x37cbfb8d6e40c25e 0x8e40edede38a3271 0xdd8fd6b66709d590 0x4a0497c28b350454,
  BinExt320.ofWords 0x8f94ea82ce3caac2 0xfc21352de72996ab 0x5115525e90d36c09 0xd33d37e721386e71 0xeecc47ed8c7eed2d,
  BinExt320.ofWords 0xb9aadfd6b23188a4 0x0510cbb969d4785e 0x9c017c0e2ad3099d 0x9045a373b36888c5 0x2901f60b95c8a4e1,
  BinExt320.ofWords 0x2ebd11903a25bd5c 0x3ccd8bdda1d7f755 0xff2292870b2ee86d 0x6bfa75342b21990e 0xb1eadb101a2582fa,
  BinExt320.ofWords 0x958c5f5279d5b858 0x0b09134757227855 0x7a8f4364c25429b1 0x0f4ac2fd4271afb9 0xf602b0655107ac9b
]

def katUMutMainRound : List BinExt320 := [
  BinExt320.ofWords 0x0aabc22d7daffc5d 0x1d3decc3d3f5b23a 0x205cd175b8024882 0xe97a0653b5cc9c58 0x33fd8d75fc71f65a,
  BinExt320.ofWords 0xdbedad6abe3912b0 0xbde9f3deb19dde3c 0x61a67b711e124678 0x9128cc8f18f71113 0x988d22b5076429df,
  BinExt320.ofWords 0x50be8cd9a63d48bb 0x1fd12a3bb6a001d8 0xb4dc2c29cbf33ca3 0x02055cd70400be29 0xde25cf6d8f3ebf06,
  BinExt320.ofWords 0xc878e6555e00a9a1 0x2a79274f9ca24707 0xf18fc3956d8d579d 0xb4eacc012317a542 0x2ae362de35499fff,
  BinExt320.ofWords 0x64d69da75a6a8875 0x1a01d463e19efe16 0x2b0a3c1c5daacdd9 0xa17c16093c4704bd 0xe49c7a57fcb551da,
  BinExt320.ofWords 0xf593effd79584272 0xdec7491101eb4817 0x6f7a96881284adf7 0x6e97be8cd7aef0b0 0x0e98758da5839b81,
  BinExt320.ofWords 0x139984606181fa61 0x7636673cb701dc29 0xe5ca5901c5dfd4e1 0xe6004851e6ba372e 0x64b5eb81ab17886e,
  BinExt320.ofWords 0x7a6730dd0f6c60e3 0x9bc2fdf1dd1dbaf8 0x6e71ac272f79f974 0x056767c57baeb201 0x3fd62ba618c39cfb,
  BinExt320.ofWords 0x51d8d49d8a490bec 0xd39592f819073ce8 0xa092ddf4339ece7b 0x1979e17b8b5f29aa 0xcf19390bff497718,
  BinExt320.ofWords 0x899deca37c8c3643 0x53f8a436bddebed5 0x92e991da7c9ab92e 0xef8fe0db29c73f66 0xc0e51eb5802b8c74,
  BinExt320.ofWords 0x452af42d2b2cc9e4 0x45dd9d327f2eb094 0x557494336be490d9 0xd2d6c136d4096fb1 0xa4589b73681ac63c,
  BinExt320.ofWords 0x5802c7ea43340f6f 0xf576ab177864d506 0xa5e703769a14a152 0xc660cb8ae0807364 0x8c0aa100bc2091e8,
  BinExt320.ofWords 0x028f2cbdf41a4f62 0x255e13b74030a255 0x90a3854eaf49f097 0x574607ba056b76b6 0xa253eb6765c78a38,
  BinExt320.ofWords 0x9c66ba0f4c12b882 0xab171a35cb1b9020 0x049a42c6ac25e6b0 0x2031f66112a41f1c 0xf694426bc2b09022,
  BinExt320.ofWords 0xbb2652c967d58a8a 0x7bde3839bcf80fa9 0xf9b74df6346e82b9 0xf102ab4720d03447 0x9edeeca74ac94ca8,
  BinExt320.ofWords 0xe9adeb856d88ea78 0x54896c69cc6100ed 0xbff08ab44c9cabac 0x5f1f21f147cfbfb4 0x553a7abf128bf32b,
  BinExt320.ofWords 0x1a303b5899ea2e19 0x6fc5cdaa83683252 0x9927d06ea5d1ffed 0x97b473d4bc84ef82 0x7759302f740312b4,
  BinExt320.ofWords 0x294f8a39115ae336 0xd40d4dd6df603e93 0xbac58596b35074c2 0x61a32e4c563c6465 0x47b61b9504b0f6a1,
  BinExt320.ofWords 0xb716aa87c5f5421c 0x2ad1921319669fda 0x1eb3b471f28ff691 0x903933efcfe47dab 0x897cab02bdecdd88,
  BinExt320.ofWords 0x67d2dbf29845cb22 0x123633d4ecd65f48 0x5ea1780a7a0e894f 0xb3c4b463350d5fec 0xd82c15c7f3fb1bf2,
  BinExt320.ofWords 0x1785addfed1c0916 0xefb9f0847e97908d 0x812ce43baefe648a 0x67a014014906cd3e 0x78f7a1ced66c60c0,
  BinExt320.ofWords 0x926f3d36b68af8d1 0xd597a78a7e858e80 0x343991fa4acf4b29 0x634b355c641acbbd 0x98236613efcde422,
  BinExt320.ofWords 0xb44390d375d544e1 0xa2bdaadc2377bb1f 0x487a98c04a0ed419 0xdcc7b2f170afca99 0x6a68fbf42b7301ab
]

def katWordEvals : List BinExt320 := [
  BinExt320.ofWords 0x74296311ee67bb90 0x68a1514bb1b8926c 0x59d285baf1da958c 0xa46214a9639a4b06 0xdef301b4de804146,
  BinExt320.ofWords 0xdf6d6b55f1c895d7 0xef4f9ef58ceef197 0x0d33db88f09233ed 0x89466478c7b888f4 0xc46915a83b214e94,
  BinExt320.ofWords 0xab4408441faf2e47 0x87eecfbe3d5663fb 0x54e15e320148a661 0x2d2470d1a422c3f2 0x1a9a141ce5a10fd2
]

def katMainRounds : List (List BinExt320) := [
  [ BinExt320.ofWords 0x72d4556832eaa846 0xe3bcb7383ac158b0 0x86c6e31df43bdbad 0x777c754158e4d2c7 0x8e9ad6daaaf3910d,
    BinExt320.ofWords 0x00349d93cde6e67c 0x111d63242e821e9f 0x9e99bb2b84350814 0xd9ae7d1156faa095 0x6f90b6722939b0b7 ],
  [ BinExt320.ofWords 0xbd025944f6307727 0x703e36cdf0e08b58 0x489389a04e50cdcd 0x705ed0409916b74e 0x06713acf579da7ca,
    BinExt320.ofWords 0xca0685f14082b527 0x1748075f730c86c8 0x858b30747b7f44c9 0xace4d5181a72a530 0x821181c6658fb4f7 ],
  [ BinExt320.ofWords 0xb3ca7be7bfac9337 0x2800e9be41635e0a 0xbd9cd4711f862f2b 0x3c3e9d65e3423201 0x99d7fd39606c939d,
    BinExt320.ofWords 0x26df44e131f229c4 0x84724d5809b23729 0xba3fc11767b6c42c 0xedf3295fc087981a 0xe176eb5859699f45,
    BinExt320.ofWords 0x4306aa2b9661df96 0x02c6260eb62dc3c6 0x7adf23fd3c8c34bf 0x32bdec29ebc7d7b2 0x256a9f5a31ea8141,
    BinExt320.ofWords 0xe37b8fa5a6f4bf8d 0xf48c695e0f7b8ff9 0xab51bc76d6f3d1fb 0x22e50e4871ddb377 0xaaf2286cb26a492c ],
  [ BinExt320.ofWords 0xc4d601445203b508 0x1690881015c0e63d 0x20b4dad8b4455b75 0x40509b7be78bac1d 0xe23914dd040e79ff,
    BinExt320.ofWords 0x1842ef79418bfaac 0x02c7612a5ec0197a 0xd9802e8cdea90553 0xb6bdbc60462d1fc1 0xfbbdd0c9d50f0484,
    BinExt320.ofWords 0xb86b7479bb8e67c5 0x80f91faf33662cdd 0xf9cdd951976ef102 0x3b8ff84970cc24f0 0xef45fff7ceeacc61,
    BinExt320.ofWords 0x36ebd21af0e5afc4 0x30cf6a69b8f86762 0xc585b4fd805adaac 0x132ac5939ff9d6ad 0xdce507ca9e4a0778 ]
]

def katRaEvals : List BinExt320 := [
  BinExt320.ofWords 0x4f028c9a5ce10ef6 0x9faa4a2696702dc9 0xe709692c6aca6bbb 0x6c686790be726ed3 0x15579282c7fe6245,
  BinExt320.ofWords 0x2a4fc4315b703a30 0x40dec6695c8ce8a0 0x49ccdb03ee992d2a 0x1c3cb93becc85477 0x1e037386aee3bfd7
]

def katWaEvals : List BinExt320 := katRaEvals

def katValEval : BinExt320 :=
  BinExt320.ofWords 0x0f155f73bbc667f3 0x9ed870a8f542bb6a 0xd47b9d50c2591941 0x2c1e70d55810bef3 0x09db384825d2a3cc

def katCycleRounds : List (List BinExt320) := [
  [ BinExt320.ofWords 0xbdfb8ad602ed9981 0xd15bb77a31fd947c 0xdeb2010d2a7e388a 0x9e277007ebaebdfd 0x96edd9c9688a17a1,
    BinExt320.ofWords 0x2ef73323472b6a7c 0x8fc647109825b945 0x0e35b60c24aadb90 0x0444294423fe8e7a 0x0cca809d97c1b8f8,
    BinExt320.ofWords 0x930cb9f545c6f3fd 0x5e9df06aa9d82d39 0xd087b7010ed4e31a 0x9a635943c8503387 0x9a275954ff4baf59,
    BinExt320.ofWords 0x380c485989177ddd 0x9cca2dd44ac1d94b 0xc833bb625f75b6ea 0x325727b0073bfb46 0x7d50c0782f63493e ],
  [ BinExt320.ofWords 0x0c08ade9fab0b997 0x1b872a586f893c89 0x81962be94ff0fd53 0x1e2e0be58afa9c5c 0x5d3c52927a0a2b34,
    BinExt320.ofWords 0x95baf0ffb1a0f861 0xf6b77ee40b6443b0 0x564725b534fb8d20 0x2725d330d63371b8 0x125095e078a29e83,
    BinExt320.ofWords 0x249965be5b254b86 0x98e21ea05ded9943 0xcf1ed5b47cb829c3 0x339442520f546c67 0x25b445966592aad2,
    BinExt320.ofWords 0xbc5628dc7a69f6ea 0x5481d71ca403f758 0x614287f7150309fa 0xff39a6ea4276a92f 0xb0b5e00a65bae135 ]
]

def katWaEvals2 : List BinExt320 := [
  BinExt320.ofWords 0x4f028c9a5ce10ef6 0x9faa4a2696702dc9 0xe709692c6aca6bbb 0x6c686790be726ed3 0x15579282c7fe6245,
  BinExt320.ofWords 0xbe7d5d58b7080138 0xc8eea04d3b3db227 0x6fc6782378a2c64e 0xa42b73e40b50890d 0xaf9e391589729586
]

def katIncEval2 : BinExt320 :=
  BinExt320.ofWords 0xccd8ce2381be7f48 0xbe03bb47bf7c4585 0x07a7d81e586f628c 0xfa62430dfff3f7c7 0x99562ace8dad1bcf

def katLaneRounds : List (List BinExt320) := [
  [ BinExt320.ofWords 0xeb68635a9577e914 0x1bee8285a91c57b2 0xe6cb71f121986049 0xf5b8833424a383a7 0x5cf4c43b37388c32,
    BinExt320.ofWords 0x79fcef95b44cee60 0x5bc5f57bf2e403c4 0x4b8b6743f608c8ab 0x2ed43a048d77bf07 0x9166255d0bf3a0ed ],
  [ BinExt320.ofWords 0xa475728e6a11f84c 0x137fa073e241cd68 0xe0b60bad67b3f6b3 0xd99de5d8223a43d6 0x592d6c72590837b5,
    BinExt320.ofWords 0x489393c29da72115 0x2a56c4db3e8e4bce 0xc3615704b75f4ba0 0xd1b5d1dc39552d49 0x43ea52cc602ae744 ],
  [ BinExt320.ofWords 0x0853cafa566d3888 0x22358d0fd45c696e 0xb2e78e3320def425 0x30027da40b017d4e 0xbf4fbdcfdca69495,
    BinExt320.ofWords 0x379700cc5930e985 0x61315b3f19baba22 0x9c6bfc538fc6ab59 0xf0db56b7877472d8 0x786980fc134b731f ],
  [ BinExt320.ofWords 0x94872afcf22f0134 0x22a154042532b897 0x6f81d06325f6d6ae 0x9f07e21b67dbe73e 0x0396d03a91e343b1,
    BinExt320.ofWords 0xd4658b23d8959437 0x6fdc1cca1e6b2312 0xd567db3384da76b6 0xf354312620e6d406 0x7b2d0fb49de7ebb6 ],
  [ BinExt320.ofWords 0x9737fa86be380765 0x01a3d707833b052c 0xe4d1f88198c19aed 0x263feab0a6664fca 0xe2914542bae4d462,
    BinExt320.ofWords 0xd4ff940c55af3397 0xf53d8183913f6d04 0x64934802a5986738 0xc16395279f49e162 0xf75bce12a80bd926 ],
  [ BinExt320.ofWords 0x4bb9e765be609f17 0xc4def04bfbfb1181 0xffcd3cdc1547f8cb 0x7d080c4da1944637 0x4b8a8fa1a17b2b97,
    BinExt320.ofWords 0xe01d3895d8b9b98f 0xcfbf5458c10e2320 0x7f69dd204e377e52 0x4c51a9d2a716f3bf 0xa2ba4841b5ddf5e7 ]
]

def katLaneEvals : List BinExt320 := [
  BinExt320.ofWords 0x633db7b3676d7906 0x76120e6f05a180b4 0xa86a01b9673c04c9 0xccb3c788f0acfd2d 0xbbf1afa0838053bd,
  BinExt320.ofWords 0x78d439173e5d4b26 0xa46abf6e94ed47ec 0x7bc3356850601f92 0x39bbd7c75d1b9a67 0x3dc09250bc875e9a,
  BinExt320.ofWords 0x1be98ea459303220 0xd278b101914cc758 0xd3a934d1375c1b5b 0xf508104fadb7674a 0x86313df03f070d27,
  BinExt320.ofWords 0x96dde90a866ac75f 0x1fd1edf9f85e4226 0x365409d05f989400 0x6fb9a56e5d08246c 0x9eb673b9602f2e5c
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
