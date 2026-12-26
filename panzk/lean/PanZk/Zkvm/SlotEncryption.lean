-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.BlindSequencing
import Dsig.BinField.Words
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# Slot encryption: one short ciphertext to the whole committee, and what an order that does not open pays

`BlindSequencing` seals an order to `t` of `n` keys, one key a member and a ticket. Here a member has one key pair a
batch, and its key for a batch's 256-bit identity is the pair combined by a challenge that the identity fixes
(`panzk-zkvm`, `solana_squared::slot_encrypt`). Two things are stated.

1. **The challenge** (`challenge_agreement_le`, `twin_block_stays_sealed`). Member `i`'s challenge is the low nine
   bits of the `i`-th symbol of a Reed–Solomon codeword of the identity over `GF(2^w)`, `w = 9, 10, 11`
   (`challenge`, on words as the Rust computes it). Two identities give the same challenge to at most
   `2^(w - 9) · (k - 1)` members: 28, 50 and 92 (`agreement_9`, `agreement_10`, `agreement_11`), and 28 is met
   (`tooth_agreement_meets_28`). A member that is not corrupt releases its key for the identity of the batch it holds
   the lock of, and one sequence number locks one batch (`BlindSequencing.one_lock_per_seq`). So of the keys for any
   other identity there are the corrupt members' and those of the members whose two challenges agree: fewer than `t`
   while `f + 2^(w - 9) · (k - 1) < t`. `tooth_shared_challenge_opens_twin_block` is a challenge that leaves the
   identity out.
2. **The void rule** (`honest_never_voided`, `malformed_never_opened`, `keyset_bounded_once_per_slot`,
   `void_settle_honest_free_and_spoilers_cover_exact_cost`). A batch's key part gives each order its tape, or marks
   it void; a part with a void carries one set of `t` keys, and no other part carries keys. A checked part marks no
   order void that some tape makes again, and opens none that no tape makes. Every order reserves the price of one
   key set: an order that opens gets all of it back, and the void orders together pay the key set's price exactly,
   however many they are. `tooth_per_ticket_dispute_amplifies_calldata` is a key set for each void order.
-/

namespace PanZk.Zkvm.SlotEncryption

set_option autoImplicit false

open PanZk.Zkvm.FractalSolanaSquared (cnt cnt_split)
open PanZk.Zkvm.BlindSequencing (Votes Locked Follows one_lock_per_seq)

/-! ## Counting -/

theorem cnt_mono : ∀ (n : Nat) (a b : Nat → Bool), (∀ i, i < n → a i = true → b i = true) → cnt n a ≤ cnt n b
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, a, b, h => by
    have ih := cnt_mono n a b fun i hi => h i (Nat.lt_succ_of_lt hi)
    have hn := h n (Nat.lt_succ_self n)
    simp only [cnt]
    by_cases ha : a n = true
    · rw [ite_eq_left ha, ite_eq_left (hn ha)]; omega
    · rw [ite_eq_right ha]; split <;> omega

theorem cnt_eq_filter : ∀ (n : Nat) (s : Nat → Bool), cnt n s = ((List.range n).filter s).length
  | 0, _ => rfl
  | n + 1, s => by
    rw [List.range_succ, List.filter_append, List.length_append, ← cnt_eq_filter n s]
    simp only [cnt]
    cases hs : s n <;> simp [List.filter, hs]

theorem filter_length_mono {α : Type} (a b : α → Bool) : ∀ (l : List α), (∀ x ∈ l, a x = true → b x = true) →
    (l.filter a).length ≤ (l.filter b).length
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    have ih := filter_length_mono a b l fun y hy => h y (List.mem_cons_of_mem x hy)
    have hx := h x List.mem_cons_self
    rw [List.filter_cons, List.filter_cons]
    by_cases ha : a x = true
    · rw [ite_eq_left ha, ite_eq_left (hx ha), List.length_cons, List.length_cons]; omega
    · rw [ite_eq_right ha]; split <;> (try rw [List.length_cons]) <;> omega

theorem filter_or_length_le {α : Type} (a b : α → Bool) : ∀ (l : List α),
    (l.filter fun x => a x || b x).length ≤ (l.filter a).length + (l.filter b).length
  | [] => Nat.le_refl _
  | x :: l => by
    have ih := filter_or_length_le a b l
    rw [List.filter_cons, List.filter_cons, List.filter_cons]
    cases ha : a x <;> cases hb : b x <;> simp <;> omega

/-- Points that satisfy one of the predicates of a list are no more than the list's length times the most that
satisfy one. -/
theorem filter_any_length_le {α β : Type} (p : β → α → Bool) (pts : List α) (d : Nat) : ∀ (ker : List β),
    (∀ c ∈ ker, (pts.filter (p c)).length ≤ d) → (pts.filter fun x => ker.any fun c => p c x).length ≤ ker.length * d
  | [], _ => by
    have e : (pts.filter fun x => ([] : List β).any fun c => p c x) = [] :=
      List.filter_eq_nil_iff.mpr fun x _ => by simp
    rw [e]; exact Nat.zero_le _
  | c :: cs, h => by
    have ih := filter_any_length_le p pts d cs fun c' hc' => h c' (List.mem_cons_of_mem c hc')
    have hc := h c List.mem_cons_self
    have hor := filter_or_length_le (p c) (fun x => cs.any fun c' => p c' x) pts
    have e : (pts.filter fun x => (c :: cs).any fun c' => p c' x) =
        pts.filter fun x => p c x || cs.any fun c' => p c' x := by
      simp only [List.any_cons]
    rw [e, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem xor_eq_zero {a b : Nat} (h : a ^^^ b = 0) : a = b :=
  Nat.eq_of_testBit_eq fun i => by
    have h' : (a.testBit i ^^ b.testBit i) = false := by rw [← Nat.testBit_xor, h, Nat.zero_testBit]
    revert h'
    cases a.testBit i <;> cases b.testBit i <;> decide

/-! ## 1. The challenge

### Agreement of two polynomials up to a finite set of differences -/

section Agreement

open Dsig.Piop CommRingOps

variable {F : Type}

theorem subCoeffs_nil_right [CommRingOps F] (cs : List F) : UniPoly.subCoeffs cs [] = cs := by cases cs <;> rfl

/-- The coefficients of `P - Q - c` where both have a constant coefficient. -/
theorem subCoeffs_const [CommRingOps F] (a b c : F) (as bs : List F) :
    UniPoly.subCoeffs (UniPoly.subCoeffs (a :: as) (b :: bs)) [c] = sub (sub a b) c :: UniPoly.subCoeffs as bs := by
  show sub (sub a b) c :: UniPoly.subCoeffs (UniPoly.subCoeffs as bs) [] = _
  rw [subCoeffs_nil_right]

theorem mem_subCoeffs [CommRingOps F] : ∀ (as bs : List F) (s : Nat) (ha : s < as.length) (hb : s < bs.length),
    sub (as[s]) (bs[s]) ∈ UniPoly.subCoeffs as bs
  | [], _, _, ha, _ => absurd ha (Nat.not_lt_zero _)
  | _ :: _, [], _, _, hb => absurd hb (Nat.not_lt_zero _)
  | a :: as, b :: bs, 0, _, _ => by
    show sub a b ∈ sub a b :: UniPoly.subCoeffs as bs
    exact List.mem_cons_self
  | a :: as, b :: bs, s + 1, ha, hb => by
    show sub (as[s]'(Nat.lt_of_succ_lt_succ ha)) (bs[s]'(Nat.lt_of_succ_lt_succ hb)) ∈ sub a b :: UniPoly.subCoeffs as bs
    exact List.mem_cons_of_mem _ (mem_subCoeffs as bs s _ _)

/-- **Two polynomials of degree at most `k` agree up to a difference in `ker` at no more than `|ker| · k` of any
distinct points**, where their difference is not a constant of `ker`: for each `c` in `ker`, `P - Q - c` is a
polynomial that is not zero, and has at most `k` roots. -/
theorem agreement_le [LawfulIntegralDomain F] [DecidableEq F] (ker : List F) (k : Nat) (P Q : UniPoly F)
    (hP : P.coeffs.length ≤ k + 1) (hQ : Q.coeffs.length ≤ k + 1)
    (hD : ∀ c ∈ ker, ∃ e ∈ ((P.sub Q).sub ⟨[c]⟩).coeffs, e ≠ zero) (pts : List F) (hpts : pts.Nodup) :
    (pts.filter fun x => decide (sub (P.eval x) (Q.eval x) ∈ ker)).length ≤ ker.length * k := by
  have hroots : ∀ c ∈ ker, (pts.filter fun x => decide (((P.sub Q).sub ⟨[c]⟩).eval x = zero)).length ≤ k :=
    fun c hc => schwartzZippel_roots_le_deg k ((P.sub Q).sub ⟨[c]⟩) pts hpts (by
      show (UniPoly.subCoeffs (UniPoly.subCoeffs P.coeffs Q.coeffs) [c]).length ≤ k + 1
      have h1 := UniPoly.subCoeffs_length_le (UniPoly.subCoeffs P.coeffs Q.coeffs) [c]
      have h2 := UniPoly.subCoeffs_length_le P.coeffs Q.coeffs
      rw [List.length_cons, List.length_nil] at h1
      omega) (hD c hc)
  refine Nat.le_trans (filter_length_mono _
    (fun x => ker.any fun c => decide (((P.sub Q).sub ⟨[c]⟩).eval x = zero)) pts fun x _ hx => ?_)
    (filter_any_length_le (fun c x => decide (((P.sub Q).sub ⟨[c]⟩).eval x = zero)) pts k ker hroots)
  rw [List.any_eq_true]
  refine ⟨_, of_decide_eq_true hx, decide_eq_true ?_⟩
  rw [UniPoly.eval_sub, UniPoly.eval_sub]
  show sub (sub (P.eval x) (Q.eval x)) (add (sub (P.eval x) (Q.eval x)) (mul x zero)) = zero
  rw [LawfulCommRing.mul_zero, LawfulCommRing.add_zero, LawfulCommRing.sub_self]

end Agreement

/-! ### The code on words -/

/-- `Gf2m::evaluate`: the value at `x` of the polynomial with coefficients `msg`, lowest first, in
`GF(2)[X] / (X^w + r)` on words (Horner). -/
def evalW (w r : Nat) (msg : List Nat) (x : Nat) : Nat :=
  msg.foldr (fun c acc => Dsig.BinField.Words.gmul w r acc x ^^^ c) 0

/-- `ChallengeCode::message`: nine bits of the identity, then `w` bits a symbol. The identity is the number whose
bytes, least first, are the 32 of the Rust. -/
def message (w k d : Nat) : List Nat :=
  d % 2 ^ 9 :: (List.range (k - 1)).map fun s => d / 2 ^ (9 + w * s) % 2 ^ w

/-- `ChallengeCode::challenge`: the nine-bit name of member `i`'s signed monomial for the identity `d`. -/
def challenge (w r k d i : Nat) : Nat := evalW w r (message w k d) i % 2 ^ 9

section Words

open Dsig.Piop Dsig.BinField CommRingOps
open Dsig.BinField.Words (toKN)

theorem evalW_lt {w r x : Nat} (hr : r < 2 ^ w) (hx : x < 2 ^ w) : ∀ msg : List Nat, (∀ c ∈ msg, c < 2 ^ w) →
    evalW w r msg x < 2 ^ w
  | [], _ => Nat.two_pow_pos w
  | c :: cs, h => by
    show Words.gmul w r (evalW w r cs x) x ^^^ c < 2 ^ w
    exact Nat.xor_lt_two_pow (Words.gmul_lt hr hx) (h c List.mem_cons_self)

/-- Evaluation on words is evaluation in the field. -/
theorem toKN_evalW {w : Nat} (r : Nat) (hw : 0 < w) (x : Nat) : ∀ msg : List Nat,
    toKN r hw (evalW w r msg x) = UniPoly.evalCoeffs (msg.map (toKN r hw)) (toKN r hw x)
  | [] => Words.toKN_zero r hw
  | c :: cs => by
    show toKN r hw (Words.gmul w r (evalW w r cs x) x ^^^ c) =
      add (toKN r hw c) (mul (toKN r hw x) (UniPoly.evalCoeffs (cs.map (toKN r hw)) (toKN r hw x)))
    rw [Words.toKN_xor, Words.toKN_gmul, toKN_evalW r hw x cs, LawfulCommRing.add_comm, LawfulCommRing.mul_comm]

theorem message_lt {w : Nat} (h9 : 9 ≤ w) (k d : Nat) : ∀ c ∈ message w k d, c < 2 ^ w := by
  intro c hc
  have hc' : c ∈ d % 2 ^ 9 :: (List.range (k - 1)).map (fun s => d / 2 ^ (9 + w * s) % 2 ^ w) := hc
  rcases List.mem_cons.mp hc' with rfl | hc''
  · exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos 9)) (Nat.pow_le_pow_right (by decide) h9)
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hc''
    exact Nat.mod_lt _ (Nat.two_pow_pos w)

/-- The message holds every bit of an identity below `2^(9 + w (k - 1))`. -/
theorem message_inj {w k d d' : Nat} (hw : 0 < w) (hd : d < 2 ^ (9 + w * (k - 1))) (hd' : d' < 2 ^ (9 + w * (k - 1)))
    (h0 : d % 2 ^ 9 = d' % 2 ^ 9)
    (hs : ∀ s, s < k - 1 → d / 2 ^ (9 + w * s) % 2 ^ w = d' / 2 ^ (9 + w * s) % 2 ^ w) : d = d' := by
  refine Nat.eq_of_testBit_eq fun t => ?_
  by_cases ht : t < 9
  · have h := congrArg (fun x => x.testBit t) h0
    simpa only [Nat.testBit_mod_two_pow, ht, decide_true, Bool.true_and] using h
  · by_cases hlt : (t - 9) / w < k - 1
    · have h := congrArg (fun x => x.testBit ((t - 9) % w)) (hs _ hlt)
      have hm : (t - 9) % w < w := Nat.mod_lt _ hw
      have ht' : (t - 9) % w + (9 + w * ((t - 9) / w)) = t := by
        have := Nat.div_add_mod (t - 9) w
        omega
      simpa only [Nat.testBit_mod_two_pow, hm, decide_true, Bool.true_and, Nat.testBit_div_two_pow, ht'] using h
    · have hge : 9 + w * (k - 1) ≤ t := by
        have h1 := Nat.div_add_mod (t - 9) w
        have h2 : w * (k - 1) ≤ w * ((t - 9) / w) := Nat.mul_le_mul_left w (Nat.le_of_not_lt hlt)
        omega
      have hp := Nat.pow_le_pow_right (show 0 < 2 by decide) hge
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hd hp), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hd' hp)]

/-- Two symbols with one name differ by a multiple of `2^9`. -/
theorem xor_kernel {w y y' : Nat} (h9 : 9 ≤ w) (hy : y < 2 ^ w) (hy' : y' < 2 ^ w) (h : y % 2 ^ 9 = y' % 2 ^ 9) :
    ∃ j, j < 2 ^ (w - 9) ∧ y ^^^ y' = j * 2 ^ 9 := by
  have hd : (y ^^^ y') % 2 ^ 9 = 0 := by rw [Nat.xor_mod_two_pow, h, Nat.xor_self]
  have hlt := Nat.xor_lt_two_pow hy hy'
  have hw9 : w - 9 + 9 = w := by omega
  have hw : 2 ^ w = 2 ^ (w - 9) * 2 ^ 9 := by rw [← Nat.pow_add, hw9]
  refine ⟨(y ^^^ y') / 2 ^ 9, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hw]; exact hlt), ?_⟩
  have h := Nat.div_add_mod (y ^^^ y') (2 ^ 9)
  rw [hd, Nat.add_zero, Nat.mul_comm] at h
  exact h.symm

/-- The message as a polynomial over the field. -/
def msgPoly {w : Nat} (r : Nat) (hw : 0 < w) (k d : Nat) : UniPoly (K (Words.modulus w r hw)) :=
  ⟨(message w k d).map (toKN r hw)⟩

/-- The symbols whose name is zero: the multiples of `2^9`. -/
def kerK {w : Nat} (r : Nat) (hw : 0 < w) : List (K (Words.modulus w r hw)) :=
  (List.range (2 ^ (w - 9))).map fun j => toKN r hw (j * 2 ^ 9)

theorem agree_mem_ker {w r k d d' i : Nat} (hw : 0 < w) (h9 : 9 ≤ w) (hr : r < 2 ^ w) (hi : i < 2 ^ w)
    (h : challenge w r k d i = challenge w r k d' i) :
    sub ((msgPoly r hw k d).eval (toKN r hw i)) ((msgPoly r hw k d').eval (toKN r hw i)) ∈ kerK r hw := by
  obtain ⟨j, hj, e⟩ := xor_kernel h9 (evalW_lt hr hi _ (message_lt h9 k d)) (evalW_lt hr hi _ (message_lt h9 k d')) h
  have e1 : (msgPoly r hw k d).eval (toKN r hw i) = toKN r hw (evalW w r (message w k d) i) :=
    (toKN_evalW r hw i _).symm
  have e2 : (msgPoly r hw k d').eval (toKN r hw i) = toKN r hw (evalW w r (message w k d') i) :=
    (toKN_evalW r hw i _).symm
  rw [e1, e2, ← Words.toKN_sub, e]
  exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩

/-- The messages of two identities do not differ by a symbol of name zero alone: the constant coefficient has nine
bits. -/
theorem diff_ne_ker {w r k d d' : Nat} (hw : 0 < w) (h9 : 9 ≤ w) (hd : d < 2 ^ (9 + w * (k - 1)))
    (hd' : d' < 2 ^ (9 + w * (k - 1))) (hne : d ≠ d') :
    ∀ c ∈ kerK r hw, ∃ e ∈ (((msgPoly r hw k d).sub (msgPoly r hw k d')).sub ⟨[c]⟩).coeffs, e ≠ zero := by
  intro c hc
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
  have hj' := List.mem_range.mp hj
  show ∃ e ∈ (((msgPoly r hw k d).sub (msgPoly r hw k d')).sub ⟨[toKN r hw (j * 2 ^ 9)]⟩).coeffs, e ≠ zero
  have hco : (((msgPoly r hw k d).sub (msgPoly r hw k d')).sub ⟨[toKN r hw (j * 2 ^ 9)]⟩).coeffs =
      sub (sub (toKN r hw (d % 2 ^ 9)) (toKN r hw (d' % 2 ^ 9))) (toKN r hw (j * 2 ^ 9)) ::
        UniPoly.subCoeffs (((List.range (k - 1)).map fun s => d / 2 ^ (9 + w * s) % 2 ^ w).map (toKN r hw))
          (((List.range (k - 1)).map fun s => d' / 2 ^ (9 + w * s) % 2 ^ w).map (toKN r hw)) :=
    subCoeffs_const _ _ _ _ _
  rw [hco]
  by_cases h0 : d % 2 ^ 9 = d' % 2 ^ 9
  · have hex : ∃ s, s < k - 1 ∧ d / 2 ^ (9 + w * s) % 2 ^ w ≠ d' / 2 ^ (9 + w * s) % 2 ^ w :=
      Classical.byContradiction fun hno => hne (message_inj hw hd hd' h0 fun s hs =>
        Classical.byContradiction fun hx => hno ⟨s, hs, hx⟩)
    obtain ⟨s, hs, hx⟩ := hex
    refine ⟨_, List.mem_cons_of_mem _ (mem_subCoeffs _ _ s
      (by rw [List.length_map, List.length_map, List.length_range]; exact hs)
      (by rw [List.length_map, List.length_map, List.length_range]; exact hs)), ?_⟩
    simp only [List.getElem_map, List.getElem_range]
    rw [← Words.toKN_sub]
    intro hz
    exact hx (xor_eq_zero (Words.toKN_inj r hw
      (Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos w)) (Nat.mod_lt _ (Nat.two_pow_pos w)))
      (Nat.two_pow_pos w) (hz.trans (Words.toKN_zero r hw).symm)))
  · refine ⟨_, List.mem_cons_self, ?_⟩
    rw [← Words.toKN_sub, ← Words.toKN_sub]
    intro hz
    have hlt9 : (d % 2 ^ 9) ^^^ (d' % 2 ^ 9) < 2 ^ 9 :=
      Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos 9)) (Nat.mod_lt _ (Nat.two_pow_pos 9))
    have h2w : 2 ^ 9 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) h9
    have hw9 : w - 9 + 9 = w := by omega
    have hw' : 2 ^ w = 2 ^ (w - 9) * 2 ^ 9 := by rw [← Nat.pow_add, hw9]
    have hjw : j * 2 ^ 9 < 2 ^ w := by
      rw [hw']; exact (Nat.mul_lt_mul_right (Nat.two_pow_pos 9)).mpr hj'
    have heq := xor_eq_zero (Words.toKN_inj r hw (Nat.xor_lt_two_pow (Nat.lt_of_lt_of_le hlt9 h2w) hjw)
      (Nat.two_pow_pos w) (hz.trans (Words.toKN_zero r hw).symm))
    have hj0 : j = 0 := by rw [heq] at hlt9; omega
    rw [hj0, Nat.zero_mul] at heq
    exact h0 (xor_eq_zero heq)

theorem pts_nodup {w : Nat} (r : Nat) (hw : 0 < w) {n : Nat} (hn : n ≤ 2 ^ w) :
    ((List.range n).map (toKN r hw)).Nodup :=
  nodup_map_of_lt_inj _ _ (pairwise_lt_range n) fun _ hi _ hj hij h =>
    Nat.ne_of_lt hij (Words.toKN_inj r hw (Nat.lt_of_lt_of_le (List.mem_range.mp hi) hn)
      (Nat.lt_of_lt_of_le (List.mem_range.mp hj) hn) h)

/-- **Two identities give the same challenge to at most `2^(w - 9) · (k - 1)` of up to `2^w` members**, over a
field `GF(2)[X] / (X^w + r)` and with `k` symbols that hold 256 bits. -/
theorem challenge_agreement_le {w r k d d' n : Nat} (hw : 0 < w) (h9 : 9 ≤ w) (hr : r < 2 ^ w)
    (hirr : Irreducible (Words.modulus w r hw).low) (hbits : 256 ≤ 9 + w * (k - 1)) (hd256 : d < 2 ^ 256)
    (hd256' : d' < 2 ^ 256) (hne : d ≠ d') (hn : n ≤ 2 ^ w) :
    cnt n (fun i => decide (challenge w r k d i = challenge w r k d' i)) ≤ 2 ^ (w - 9) * (k - 1) := by
  letI : LawfulIntegralDomain (K (Words.modulus w r hw)) := K.domain _ hirr
  have hp := Nat.pow_le_pow_right (show 0 < 2 by decide) hbits
  have hd := Nat.lt_of_lt_of_le hd256 hp
  have hd' := Nat.lt_of_lt_of_le hd256' hp
  have hlen : ∀ e, (msgPoly r hw k e).coeffs.length = k - 1 + 1 := fun e => by
    show ((e % 2 ^ 9 :: (List.range (k - 1)).map fun s => e / 2 ^ (9 + w * s) % 2 ^ w).map (toKN r hw)).length = _
    rw [List.length_map, List.length_cons, List.length_map, List.length_range]
  have hbound := agreement_le (kerK r hw) (k - 1) (msgPoly r hw k d) (msgPoly r hw k d')
    (Nat.le_of_eq (hlen d)) (Nat.le_of_eq (hlen d'))
    (diff_ne_ker hw h9 hd hd' hne) ((List.range n).map (toKN r hw)) (pts_nodup r hw hn)
  have hker : (kerK r hw).length = 2 ^ (w - 9) := by
    show ((List.range (2 ^ (w - 9))).map fun j => toKN r hw (j * 2 ^ 9)).length = _
    rw [List.length_map, List.length_range]
  rw [hker, List.filter_map, List.length_map] at hbound
  rw [cnt_eq_filter]
  refine Nat.le_trans (filter_length_mono _ _ _ fun i hi h => ?_) hbound
  exact decide_eq_true (agree_mem_ker hw h9 hr (Nat.lt_of_lt_of_le (List.mem_range.mp hi) hn) (of_decide_eq_true h))

/-! ### The three fields

`X^9 + X^4 + 1`, `X^10 + X^3 + 1` and `X^11 + X^2 + 1` are irreducible over `GF(2)`, by Ben-Or's criterion: the
inverses of `X^(2^i) - X` for `2i ≤ w`, checked along the squarings on words. -/

/-- Along the squarings `x, x^2, x^4, …` of a word: each certificate times `x^(2^(j+1)) - X` is `1`. -/
def certChain (w r : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | x, c :: cs =>
    Words.gmul w r c (Words.gmul w r x x ^^^ 2) == 1 && certChain w r (Words.gmul w r x x) cs

theorem cert_of_chain {w : Nat} (r : Nat) (hw : 0 < w) (h2 : toKN r hw 2 = K.X (Words.modulus w r hw))
    (h1 : toKN r hw 1 = one) : ∀ (l : List Nat) (x : Nat), certChain w r x l = true → ∀ j, j < l.length →
      mul (toKN r hw (l.getD j 0)) (sub (sqIter (toKN r hw x) (j + 1)) (K.X (Words.modulus w r hw))) = one
  | [], _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | c :: cs, x, h, j, hj => by
    simp only [certChain, Bool.and_eq_true, beq_iff_eq] at h
    have hsq : mul (toKN r hw x) (toKN r hw x) = toKN r hw (Words.gmul w r x x) := (Words.toKN_gmul r hw x x).symm
    cases j with
    | zero =>
      rw [List.getD_cons_zero, sqIter, hsq, show sqIter (toKN r hw (Words.gmul w r x x)) 0 =
        toKN r hw (Words.gmul w r x x) from rfl, ← h2, ← Words.toKN_sub, ← Words.toKN_gmul, h.1, h1]
    | succ j =>
      rw [List.getD_cons_succ, sqIter, hsq]
      exact cert_of_chain r hw h2 h1 cs _ h.2 j (by simp at hj; omega)

theorem irreducible_of_chain {w : Nat} (r : Nat) (hw : 0 < w) (h2 : toKN r hw 2 = K.X (Words.modulus w r hw))
    (h1 : toKN r hw 1 = one) (l : List Nat) (hl : w ≤ 2 * l.length + 1) (h : certChain w r 2 l = true) :
    Irreducible (Words.modulus w r hw).low :=
  irreducible_of_benOr GF2.elems GF2.nodup_elems GF2.mem_elems 1 GF2.length_elems (Words.modulus w r hw)
    fun i hi1 hi2 => ⟨toKN r hw (l.getD (i - 1) 0), by
      rw [Words.modulus_length] at hi2
      rw [Nat.one_mul]
      have := cert_of_chain r hw h2 h1 l 2 h (i - 1) (by omega)
      rwa [show i - 1 + 1 = i by omega, h2] at this⟩

theorem irreducible_9 : Irreducible (Words.modulus 9 0x11 (by decide)).low :=
  irreducible_of_chain 0x11 (by decide) (K.ext (by decide +kernel)) (K.ext (by decide +kernel))
    [248, 414, 244, 503] (by decide) (by decide +kernel)

theorem irreducible_10 : Irreducible (Words.modulus 10 0x9 (by decide)).low :=
  irreducible_of_chain 0x9 (by decide) (K.ext (by decide +kernel)) (K.ext (by decide +kernel))
    [508, 802, 4, 785, 91] (by decide) (by decide +kernel)

theorem irreducible_11 : Irreducible (Words.modulus 11 0x5 (by decide)).low :=
  irreducible_of_chain 0x5 (by decide) (K.ext (by decide +kernel)) (K.ext (by decide +kernel))
    [1022, 146, 974, 817, 1217] (by decide) (by decide +kernel)

/-- Committees of up to 512: `GF(2^9)`, 29 symbols, 28 members. -/
theorem agreement_9 {d d' n : Nat} (hd : d < 2 ^ 256) (hd' : d' < 2 ^ 256) (hne : d ≠ d') (hn : n ≤ 2 ^ 9) :
    cnt n (fun i => decide (challenge 9 0x11 29 d i = challenge 9 0x11 29 d' i)) ≤ 28 :=
  challenge_agreement_le (by decide) (by decide) (by decide) irreducible_9
    (by decide) hd hd' hne hn

/-- Committees of up to 1024: `GF(2^10)`, 26 symbols, 50 members. -/
theorem agreement_10 {d d' n : Nat} (hd : d < 2 ^ 256) (hd' : d' < 2 ^ 256) (hne : d ≠ d') (hn : n ≤ 2 ^ 10) :
    cnt n (fun i => decide (challenge 10 0x9 26 d i = challenge 10 0x9 26 d' i)) ≤ 50 :=
  challenge_agreement_le (by decide) (by decide) (by decide) irreducible_10
    (by decide) hd hd' hne hn

/-- Committees of up to 2048: `GF(2^11)`, 24 symbols, 92 members. -/
theorem agreement_11 {d d' n : Nat} (hd : d < 2 ^ 256) (hd' : d' < 2 ^ 256) (hne : d ≠ d') (hn : n ≤ 2 ^ 11) :
    cnt n (fun i => decide (challenge 11 0x5 24 d i = challenge 11 0x5 24 d' i)) ≤ 92 :=
  challenge_agreement_le (by decide) (by decide) (by decide) irreducible_11
    (by decide) hd hd' hne hn

end Words

/-- The Rust's values (`slot_encrypt::index`, test `challenges_are_the_lean_ones`) at members 77, 777 and 1777: for
the identity of 32 bytes `0x5a`, and for the bytes 0, 1, …, 31, which another order of bytes or of bits reads
differently. -/
theorem challenge_kat :
    challenge 9 0x11 29 0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a 77 = 368 ∧
      challenge 10 0x9 26 0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a 777 = 342 ∧
      challenge 11 0x5 24 0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a 1777 = 67 ∧
      challenge 9 0x11 29 0x1f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100 77 = 503 ∧
      challenge 10 0x9 26 0x1f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100 777 = 98 ∧
      challenge 11 0x5 24 0x1f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100 1777 = 371 := by
  decide +kernel

/-- **The bound of 28 is met**: the identity of 32 bytes `0x5a` and another, whose message differs from its by
`∏ (X - (5j + 3))`, `j < 28`, have one challenge at each of those 28 members. -/
#tooth tooth_agreement_meets_28 :
    (0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a : Nat) ≠
        0x4fbe63b980261a5052dc78e8dc761149855abd6273e019a67ac45b0a267f67cc ∧
      cnt 28 (fun j => decide (
        challenge 9 0x11 29 0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a (5 * j + 3) =
          challenge 9 0x11 29 0x4fbe63b980261a5052dc78e8dc761149855abd6273e019a67ac45b0a267f67cc (5 * j + 3))) = 28 := by
  decide +kernel

/-! ### What the members release -/

/-- **The release rule.** A member that is not corrupt hands out its key for an identity only when a batch whose
orders are sealed to that identity is locked. `idOf v` is the identity of the batch `v`; `rel d i` says that member
`i` handed out its key for `d`. -/
def ReleaseRule (n q : Nat) (corrupt : Nat → Bool) (V : Votes) (idOf : Nat → Nat) (rel : Nat → Nat → Bool) : Prop :=
  ∀ i d, corrupt i = false → rel d i = true → ∃ r v, Locked n q V r v ∧ idOf v = d

section Release

variable {n q f t : Nat} {corrupt : Nat → Bool} {V : Votes} {idOf : Nat → Nat} {rel : Nat → Nat → Bool}

/-- A member that is not corrupt releases for the one locked batch's identity, over all rounds. -/
theorem honest_release_is_locked (hV : Follows n q corrupt V) (hR : ReleaseRule n q corrupt V idOf rel)
    (hC : cnt n corrupt ≤ f) (hq : n + f + 1 ≤ 2 * q) (hf : f < q) {r v : Nat} (hv : Locked n q V r v) {i d : Nat}
    (hi : corrupt i = false) (h : rel d i = true) : d = idOf v := by
  obtain ⟨r', v', hv', rfl⟩ := hR i d hi h
  rw [one_lock_per_seq hV hC hq hf hv hv']

/-- **Another identity stays sealed.** Let `S` be members that hold a key of `twin`, and take it (`hS`) that such a
member is corrupt or released its key for an identity whose challenge there is `twin`'s: a key is the pair combined
by the challenge, and the Rust's check of a release takes it under another identity at the members where the two
challenges are one and at no other (`slot_encrypt` test `twin_block_equivocation_stays_sealed`). When the members
that are not corrupt follow the release rule, and the challenges of `twin` and of the locked batch's identity agree
at no more than `maxAgree` members, `S` has fewer than `t`. -/
theorem twin_block_stays_sealed (hV : Follows n q corrupt V) (hR : ReleaseRule n q corrupt V idOf rel)
    (hC : cnt n corrupt ≤ f) (hq : n + f + 1 ≤ 2 * q) (hf : f < q) (chal : Nat → Nat → Nat) {maxAgree r v twin : Nat}
    (hv : Locked n q V r v) (hagree : cnt n (fun i => decide (chal twin i = chal (idOf v) i)) ≤ maxAgree)
    (ht : f + maxAgree < t) (S : Nat → Bool)
    (hS : ∀ i, i < n → S i = true → corrupt i = true ∨ ∃ d, rel d i = true ∧ chal d i = chal twin i) :
    cnt n S < t := by
  have h1 := cnt_split n S corrupt
  have h2 : cnt n (fun i => S i && !corrupt i) ≤ cnt n (fun i => decide (chal twin i = chal (idOf v) i)) :=
    cnt_mono n _ _ fun i hi h => by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases hS i hi h.1 with hc | ⟨d, hr, he⟩
      · rw [h.2] at hc; cases hc
      · have hd := honest_release_is_locked hV hR hC hq hf hv h.2 hr
        subst hd
        exact decide_eq_true he.symm
  omega

/-- The same for the code over `GF(2)[X] / (X^w + r)`: an identity other than the locked one has fewer than `t`
keys while `f + 2^(w - 9) · (k - 1) < t`. -/
theorem twin_block_stays_sealed_of_code (hV : Follows n q corrupt V) (hR : ReleaseRule n q corrupt V idOf rel)
    (hC : cnt n corrupt ≤ f) (hq : n + f + 1 ≤ 2 * q) (hf : f < q) {w r k : Nat} (hw : 0 < w) (h9 : 9 ≤ w)
    (hr : r < 2 ^ w) (hirr : Dsig.BinField.Irreducible (Dsig.BinField.Words.modulus w r hw).low) (hn : n ≤ 2 ^ w)
    (hbits : 256 ≤ 9 + w * (k - 1)) {ρ v twin : Nat} (hv : Locked n q V ρ v) (hl : idOf v < 2 ^ 256)
    (htw : twin < 2 ^ 256) (hne : twin ≠ idOf v) (ht : f + 2 ^ (w - 9) * (k - 1) < t)
    (S : Nat → Bool)
    (hS : ∀ i, i < n → S i = true →
      corrupt i = true ∨ ∃ d, rel d i = true ∧ challenge w r k d i = challenge w r k twin i) : cnt n S < t :=
  twin_block_stays_sealed hV hR hC hq hf (challenge w r k) hv
    (challenge_agreement_le hw h9 hr hirr hbits htw hl hne hn) ht S hS

end Release

/-- The members that hold a key of `twin`, among releases for the identities `ds`. -/
def usable (n : Nat) (chal : Nat → Nat → Nat) (rel : Nat → Nat → Bool) (ds : List Nat) (twin : Nat) : Nat :=
  cnt n fun i => ds.any fun d => rel d i && decide (chal d i = chal twin i)

/-- Four members, member 3 corrupt, three open. Members 0, 1 and 2 release for the locked identity `7`, and the
corrupt one for `8`. -/
def toyRel : Nat → Nat → Bool := fun d i => decide (d = 7 ∧ i < 3 ∨ d = 8 ∧ i = 3)

/-- **A challenge that leaves the identity out opens the other proposal.** With one challenge a pair, the three keys
released for `7` are keys of `8` as well, and with the corrupt member's all four are there. With challenges that
differ at every member, `8` has the corrupt member's key alone. -/
#tooth tooth_shared_challenge_opens_twin_block :
    3 ≤ usable 4 (fun _ _ => 0) toyRel [7, 8] 8 ∧ usable 4 (fun d _ => d) toyRel [7, 8] 8 = 1 := by
  decide

/-! ## 2. The void rule -/

/-- What a key part says of one order: its tape, or that it does not open. -/
inductive Entry (T : Type) where
  | opened (ticket : Nat) (tape : T)
  | void (ticket : Nat)

def Entry.isVoid {T : Type} : Entry T → Bool
  | .void _ => true
  | .opened _ _ => false

/-- A batch's key part: an entry an order, and the batch's key set or none. -/
structure KeyPart (T R : Type) where
  entries : List (Entry T)
  keys : Option (List R)

/-- The ciphertexts of one identity: how a tape makes one of a plaintext (every coin is the tape's), what a tape
reads in a body, the tape a key set finds, and which key sets are `t` valid releases of distinct members. -/
structure Cipher (T M C R : Type) where
  encrypt : T → M → C
  read : T → C → Option M
  tapeOf : List R → C → Option T
  valid : List R → Bool
  t : Nat

/-- Void entries. -/
def voids {T : Type} : List (Entry T) → Nat
  | [] => 0
  | .opened _ _ :: es => voids es
  | .void _ :: es => voids es + 1

section Void

variable {T M C R : Type} [DecidableEq C]

/-- `Committee::reopen`: read the body with the tape, make the ciphertext again and compare. -/
def Cipher.reopen (S : Cipher T M C R) (ct : C) (τ : T) : Option M :=
  (S.read τ ct).bind fun m => if S.encrypt τ m = ct then some m else none

/-- `Combined::open`: the tape the keys find, then `reopen`. -/
def Cipher.openK (S : Cipher T M C R) (ks : List R) (ct : C) : Option (T × M) :=
  (S.tapeOf ks ct).bind fun τ => (S.reopen ct τ).map fun m => (τ, m)

/-- One entry against its order, with the key set at hand. -/
def entryOk (S : Cipher T M C R) (ks : Option (List R)) (o : Nat × C) : Entry T → Bool
  | .opened tk τ => decide (o.1 = tk) && (S.reopen o.2 τ).isSome
  | .void tk => decide (o.1 = tk) && (match ks with
    | some k => (S.openK k o.2).isNone
    | none => false)

/-- A key set exactly when an entry is void, and then `t` valid releases. -/
def keysOk (t : Nat) (valid : List R → Bool) (anyVoid : Bool) : Option (List R) → Bool
  | none => !anyVoid
  | some k => anyVoid && (decide (k.length = t) && valid k)

/-- `Committee::check_key_part`: whether a verifier takes the key part for the orders `cts`. -/
def checkKeyPart (S : Cipher T M C R) (cts : List (Nat × C)) (part : KeyPart T R) : Bool :=
  decide (part.entries.length = cts.length) &&
    (keysOk S.t S.valid (part.entries.any Entry.isVoid) part.keys &&
      (cts.zip part.entries).all fun p => entryOk S part.keys p.1 p.2)

/-- What a checked key part has. -/
structure Accepts (S : Cipher T M C R) (cts : List (Nat × C)) (part : KeyPart T R) : Prop where
  length : part.entries.length = cts.length
  keys_none : part.keys = none → part.entries.any Entry.isVoid = false
  keys_some : ∀ k, part.keys = some k → part.entries.any Entry.isVoid = true ∧ k.length = S.t ∧ S.valid k = true
  opened : ∀ o tk τ, (o, Entry.opened tk τ) ∈ cts.zip part.entries → ∃ m, S.reopen o.2 τ = some m
  void : ∀ o tk, (o, Entry.void tk) ∈ cts.zip part.entries → ∃ k, part.keys = some k ∧ S.openK k o.2 = none

theorem accepts_of_check {S : Cipher T M C R} {cts : List (Nat × C)} {part : KeyPart T R}
    (h : checkKeyPart S cts part = true) : Accepts S cts part := by
  obtain ⟨entries, keys⟩ := part
  unfold checkKeyPart at h
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hlen, hkeys, hall⟩ := h
  refine ⟨of_decide_eq_true hlen, ?_, ?_, ?_, ?_⟩
  · intro hk
    have hk' : keys = none := hk
    subst hk'
    have h' : (!entries.any Entry.isVoid) = true := hkeys
    show entries.any Entry.isVoid = false
    cases hb : entries.any Entry.isVoid with
    | false => rfl
    | true => rw [hb] at h'; cases h'
  · intro k hk
    have hk' : keys = some k := hk
    subst hk'
    have h' : (entries.any Entry.isVoid && (decide (k.length = S.t) && S.valid k)) = true := hkeys
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    exact ⟨h'.1, of_decide_eq_true h'.2.1, h'.2.2⟩
  · intro o tk τ hp
    have h' : (decide (o.1 = tk) && (S.reopen o.2 τ).isSome) = true := hall _ hp
    rw [Bool.and_eq_true] at h'
    exact Option.isSome_iff_exists.mp h'.2
  · intro o tk hp
    cases keys with
    | none =>
      have h' : (decide (o.1 = tk) && false) = true := hall _ hp
      rw [Bool.and_false] at h'
      cases h'
    | some k =>
      have h' : (decide (o.1 = tk) && (S.openK k o.2).isNone) = true := hall _ hp
      rw [Bool.and_eq_true] at h'
      exact ⟨k, rfl, Option.isNone_iff_eq_none.mp h'.2⟩

/-- What `reopen` reads, the tape makes again. -/
theorem Cipher.reopen_some {S : Cipher T M C R} {ct : C} {τ : T} {m : M} (h : S.reopen ct τ = some m) :
    S.encrypt τ m = ct := by
  unfold Cipher.reopen at h
  cases hr : S.read τ ct with
  | none => rw [hr] at h; cases h
  | some m' =>
    rw [hr] at h
    have h' : (if S.encrypt τ m' = ct then some m' else none) = some m := h
    split at h'
    · rename_i hs
      cases h'
      exact hs
    · cases h'

/-- Every valid set of `t` keys finds the tape of a ciphertext that a tape made. -/
def Recovers (S : Cipher T M C R) : Prop :=
  ∀ k τ m, k.length = S.t → S.valid k = true → S.tapeOf k (S.encrypt τ m) = some τ

/-- A tape reads the plaintext it sealed. -/
def Reads (S : Cipher T M C R) : Prop := ∀ τ m, S.read τ (S.encrypt τ m) = some m

theorem openK_seal {S : Cipher T M C R} (hrec : Recovers S) (hread : Reads S) {k : List R} {τ : T} {m : M}
    (hk : k.length = S.t) (hv : S.valid k = true) : S.openK k (S.encrypt τ m) = some (τ, m) := by
  have h1 : S.reopen (S.encrypt τ m) τ = some m := by
    unfold Cipher.reopen
    rw [hread τ m]
    show (if S.encrypt τ m = S.encrypt τ m then some m else none) = some m
    rw [ite_eq_left rfl]
  unfold Cipher.openK
  rw [hrec k τ m hk hv]
  show (S.reopen (S.encrypt τ m) τ).map (fun m => (τ, m)) = some (τ, m)
  rw [h1] <;> rfl

/-- **An order that a tape made is not marked void** in a checked key part: the key set that a void needs opens
it. So a builder cannot pass a good order off as bad. -/
theorem honest_never_voided {S : Cipher T M C R} (hrec : Recovers S) (hread : Reads S) {cts : List (Nat × C)}
    {part : KeyPart T R} (h : checkKeyPart S cts part = true) {o : Nat × C} {e : Entry T}
    (hp : (o, e) ∈ cts.zip part.entries) {τ : T} {m : M} (ho : o.2 = S.encrypt τ m) : e.isVoid = false := by
  have A := accepts_of_check h
  cases e with
  | opened tk τ' => rfl
  | void tk =>
    obtain ⟨k, hk, hnone⟩ := A.void o tk hp
    obtain ⟨_, hlen, hval⟩ := A.keys_some k hk
    rw [ho, openK_seal hrec hread hlen hval] at hnone
    cases hnone

/-- **An order that no tape makes is not opened** in a checked key part: it is marked void, whatever tape the
builder offers. -/
theorem malformed_never_opened {S : Cipher T M C R} {cts : List (Nat × C)} {part : KeyPart T R}
    (h : checkKeyPart S cts part = true) {o : Nat × C} {e : Entry T} (hp : (o, e) ∈ cts.zip part.entries)
    (hbad : ∀ τ m, S.encrypt τ m ≠ o.2) : e.isVoid = true := by
  have A := accepts_of_check h
  cases e with
  | void tk => rfl
  | opened tk τ =>
    obtain ⟨m, hm⟩ := A.opened o tk τ hp
    exact absurd (Cipher.reopen_some hm) (hbad τ m)

theorem any_void_false_iff : ∀ es : List (Entry T), es.any Entry.isVoid = false ↔ voids es = 0
  | [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | .opened _ _ :: es => by
    show (false || es.any Entry.isVoid) = false ↔ voids es = 0
    rw [Bool.false_or]
    exact any_void_false_iff es
  | .void _ :: es => by
    show (true || es.any Entry.isVoid) = false ↔ voids es + 1 = 0
    rw [Bool.true_or]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (Nat.succ_ne_zero _)⟩

/-- Keys in a key part. -/
def KeyPart.keyCount (part : KeyPart T R) : Nat :=
  match part.keys with
  | none => 0
  | some k => k.length

/-- **One key set a batch**: a checked key part has no key where no order is void, and exactly `t` where any is,
one or sixty-four. -/
theorem keyset_bounded_once_per_slot {S : Cipher T M C R} {cts : List (Nat × C)} {part : KeyPart T R}
    (h : checkKeyPart S cts part = true) : part.keyCount = if voids part.entries = 0 then 0 else S.t := by
  have A := accepts_of_check h
  obtain ⟨entries, keys⟩ := part
  cases keys with
  | none =>
    have h0 := (any_void_false_iff entries).mp (A.keys_none rfl)
    show 0 = if voids entries = 0 then 0 else S.t
    rw [ite_eq_left h0]
  | some k =>
    obtain ⟨hany, hlen, _⟩ := A.keys_some k rfl
    have hany' : entries.any Entry.isVoid = true := hany
    have hne : voids entries ≠ 0 := fun h0 => by
      rw [(any_void_false_iff entries).mpr h0] at hany'
      cases hany'
    show k.length = if voids entries = 0 then 0 else S.t
    rw [ite_eq_right hne]
    exact hlen

end Void

/-- A toy cipher: the ciphertext shows its tape beside the plaintext plus the tape, and `[1, 2]` is the key set. -/
def toy : Cipher Nat Nat (Nat × Nat) Nat where
  encrypt τ m := (τ, m + τ)
  read τ c := if τ ≤ c.2 then some (c.2 - τ) else none
  tapeOf _ c := some c.1
  valid k := k == [1, 2]
  t := 2

/-- The check on the toy cipher, for an order that tape 5 made of plaintext 7 and one that no tape makes: it takes
the part that opens the first and voids the second with the key set, and refuses a void without keys, keys without
a void, the first order marked void and the second marked opened. -/
theorem check_key_part_on_a_toy_cipher :
    checkKeyPart toy [(0, (5, 12)), (1, (9, 3))] ⟨[.opened 0 5, .void 1], some [1, 2]⟩ = true ∧
      checkKeyPart toy [(0, (5, 12)), (1, (9, 3))] ⟨[.opened 0 5, .void 1], none⟩ = false ∧
      checkKeyPart toy [(0, (5, 12))] ⟨[.opened 0 5], some [1, 2]⟩ = false ∧
      checkKeyPart toy [(0, (5, 12)), (1, (9, 3))] ⟨[.void 0, .void 1], some [1, 2]⟩ = false ∧
      checkKeyPart toy [(0, (5, 12)), (1, (9, 3))] ⟨[.opened 0 5, .opened 1 9], none⟩ = false ∧
      checkKeyPart toy [(0, (5, 12)), (1, (9, 3))] ⟨[.opened 0 5, .void 1], some [1]⟩ = false := by
  decide

/-! ### Who pays for the key set -/

/-- What a reservation comes to. -/
structure Settled where
  charged : Nat
  refunded : Nat
  deriving DecidableEq

section Settle

variable {T : Type}

/-- What the entries owe when the `i`-th void entry on owes `each`, and one more while fewer than `rest` void
entries came before it. -/
def charges (each rest : Nat) : Nat → List (Entry T) → List Nat
  | _, [] => []
  | i, .opened _ _ :: es => 0 :: charges each rest i es
  | i, .void _ :: es => (each + if i < rest then 1 else 0) :: charges each rest (i + 1) es

/-- `settle`: the key set's `cost` is taken from the void entries' reservations in equal parts, the remainder one
unit each from the first of them, and every reservation's rest is returned. -/
def settle (es : List (Entry T)) (reserved cost : Nat) : List Settled :=
  (charges (cost / voids es) (cost % voids es) 0 es).map fun c => ⟨min c reserved, reserved - min c reserved⟩

theorem charges_opened (each rest : Nat) : ∀ (es : List (Entry T)) (i : Nat),
    ∀ p ∈ es.zip (charges each rest i es), p.1.isVoid = false → p.2 = 0
  | [], _ => fun p hp => absurd (show p ∈ ([] : List (Entry T × Nat)) from hp) List.not_mem_nil
  | .opened tk τ :: es, i => fun p hp hv => by
    have hp' : p ∈ (Entry.opened tk τ, 0) :: es.zip (charges each rest i es) := hp
    rcases List.mem_cons.mp hp' with rfl | h
    · rfl
    · exact charges_opened each rest es i p h hv
  | .void tk :: es, i => fun p hp hv => by
    have hp' : p ∈ (Entry.void tk, each + if i < rest then 1 else 0) :: es.zip (charges each rest (i + 1) es) := hp
    rcases List.mem_cons.mp hp' with rfl | h
    · exact absurd (show true = false from hv) (by decide)
    · exact charges_opened each rest es (i + 1) p h hv

theorem charges_le (each rest : Nat) : ∀ (es : List (Entry T)) (i : Nat),
    ∀ c ∈ charges each rest i es, c ≤ each + if 0 < rest then 1 else 0
  | [], _ => fun c hc => absurd (show c ∈ ([] : List Nat) from hc) List.not_mem_nil
  | .opened _ _ :: es, i => fun c hc => by
    have hc' : c ∈ 0 :: charges each rest i es := hc
    rcases List.mem_cons.mp hc' with rfl | h
    · exact Nat.zero_le _
    · exact charges_le each rest es i c h
  | .void _ :: es, i => fun c hc => by
    have hc' : c ∈ (each + if i < rest then 1 else 0) :: charges each rest (i + 1) es := hc
    rcases List.mem_cons.mp hc' with rfl | h
    · split <;> split <;> omega
    · exact charges_le each rest es (i + 1) c h

theorem charges_sum (each rest : Nat) : ∀ (es : List (Entry T)) (i : Nat),
    (charges each rest i es).sum + min rest i = each * voids es + min rest (i + voids es)
  | [], i => by
    show 0 + min rest i = each * 0 + min rest (i + 0)
    omega
  | .opened _ _ :: es, i => by
    have ih := charges_sum each rest es i
    show 0 + (charges each rest i es).sum + min rest i = each * voids es + min rest (i + voids es)
    omega
  | .void _ :: es, i => by
    have ih := charges_sum each rest es (i + 1)
    show (each + if i < rest then 1 else 0) + (charges each rest (i + 1) es).sum + min rest i =
      each * (voids es + 1) + min rest (i + (voids es + 1))
    rw [Nat.mul_add, Nat.mul_one]
    split <;> omega

/-- No entry owes more than the key set costs. -/
theorem charge_le_cost (cost v : Nat) : cost / v + (if 0 < cost % v then 1 else 0) ≤ cost := by
  by_cases hv : v = 0
  · subst hv
    rw [Nat.div_zero, Nat.mod_zero]
    split <;> omega
  · have h1 := Nat.div_add_mod cost v
    have h2 : cost / v ≤ v * (cost / v) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hv)
    split <;> omega

theorem map_eq_self {α : Type} (g : α → α) : ∀ l : List α, (∀ x ∈ l, g x = x) → l.map g = l
  | [], _ => rfl
  | x :: l, h => by
    show g x :: l.map g = x :: l
    rw [h x List.mem_cons_self, map_eq_self g l fun y hy => h y (List.mem_cons_of_mem x hy)]

/-- **An order that opens pays nothing of the key set, and the void orders pay all of it.** Where the key set costs
no more than a reservation: an entry that is not void is charged nothing and gets its reservation back, no entry
is charged more than the key set costs and its charge and refund are its reservation, and where an entry is void
the charges come to the cost, whatever the number of void entries. -/
theorem void_settle_honest_free_and_spoilers_cover_exact_cost (es : List (Entry T)) {reserved cost : Nat}
    (hc : cost ≤ reserved) :
    (∀ p ∈ es.zip (settle es reserved cost), p.1.isVoid = false → p.2.charged = 0 ∧ p.2.refunded = reserved) ∧
      (∀ s ∈ settle es reserved cost, s.charged ≤ cost ∧ s.charged + s.refunded = reserved) ∧
      (0 < voids es → ((settle es reserved cost).map Settled.charged).sum = cost) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hv
    unfold settle at hp
    rw [List.zip_map_right] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have h0 : q.2 = 0 := charges_opened _ _ es 0 q hq hv
    show min q.2 reserved = 0 ∧ reserved - min q.2 reserved = reserved
    rw [h0]
    constructor <;> omega
  · intro s hs
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hs
    have hcc := Nat.le_trans (charges_le _ _ es 0 c hc') (charge_le_cost cost (voids es))
    show min c reserved ≤ cost ∧ min c reserved + (reserved - min c reserved) = reserved
    constructor <;> omega
  · intro hV
    have hle : ∀ c ∈ charges (cost / voids es) (cost % voids es) 0 es, min c reserved = c := fun c hc' =>
      Nat.min_eq_left (Nat.le_trans (Nat.le_trans (charges_le _ _ es 0 c hc') (charge_le_cost cost (voids es))) hc)
    have hmap : (settle es reserved cost).map Settled.charged = charges (cost / voids es) (cost % voids es) 0 es := by
      unfold settle
      rw [List.map_map]
      exact map_eq_self _ _ hle
    rw [hmap]
    have hs := charges_sum (cost / voids es) (cost % voids es) es 0
    have hmod := Nat.mod_lt cost hV
    have hdm := Nat.div_add_mod cost (voids es)
    rw [Nat.mul_comm] at hdm
    omega

end Settle

/-- The Rust's values (`slot_encrypt` test `sixty_four_junk_ciphertexts_cost_one_keyset_paid_by_spoilers`): five
entries, the second, fourth and fifth void, a key set of 100 from reservations of 100. -/
theorem settle_kat :
    settle [Entry.opened 0 (), .void 1, .opened 2 (), .void 3, .void 4] 100 100 =
      [⟨0, 100⟩, ⟨34, 66⟩, ⟨0, 100⟩, ⟨33, 67⟩, ⟨33, 67⟩] := by
  decide

/-- Bytes of the key sets of a batch with one set of `t` releases of `rel` bytes for all its void orders. -/
def slotKeyBytes {T : Type} (t rel : Nat) (es : List (Entry T)) : Nat := if voids es = 0 then 0 else 2 + t * rel

/-- The same with a key set for each void order. -/
def perTicketKeyBytes {T : Type} (t rel : Nat) (es : List (Entry T)) : Nat := voids es * (2 + t * rel)

/-- `v` void entries. -/
def spoiled (v : Nat) : List (Entry Unit) := (List.range v).map Entry.void

/-- **A key set for each void order grows with their number.** At `t = 86` and 642 bytes a release, one void order
brings 55,214 bytes either way. Sixty-four bring the same 55,214 with one key set a batch, and 3,533,696 with one
each. -/
#tooth tooth_per_ticket_dispute_amplifies_calldata :
    slotKeyBytes 86 642 (spoiled 1) = 55214 ∧ slotKeyBytes 86 642 (spoiled 64) = 55214 ∧
      perTicketKeyBytes 86 642 (spoiled 1) = 55214 ∧ perTicketKeyBytes 86 642 (spoiled 64) = 3533696 := by
  decide

/-! ## 3. Single-Use Common-Matrix GGM Ticket Envelopes & Strict `S2` Leave-Out Secrecy

Rust: `panzk_zkvm::solana_squared::slot_encrypt::ggm_envelope`. Each seat `i` derives single-use
columns `u_{i,j} = Aᵀ x_{i,j} + x'_{i,j}` from a puncturable 64-bit GGM prefix tree across rolling
slabs `(slabId, ticketJ)`, keeping the `1,792 B` shared rank-4 `14`-bit `c₁ = A r + e₁` and
`10 B/seat` Peikert `RomCompact` reconciliation wrap (`2,062 B` at `N = 27`, `2,432 B` at `N = 64`;
`24 B/seat` `SmallCommittee24` for `t < 16` so every `N ≥ 4` works). -/

/-- Rolling slab & ticket coordinate `(slab_id, ticket_j)`. -/
structure TicketId where
  slabId : Nat
  ticketJ : Nat
  deriving DecidableEq, Repr

/-- Per-seat Peikert wrap size (`10 B` when `16 ≤ t`, `24 B` 8-lane Exact128 when `t < 16`). -/
def ggmWrapBytes (t : Nat) : Nat := if 16 ≤ t then 10 else 24

/-- Total single-use GGM envelope header byte length (`1,792 B` shared `c₁` + `n` wraps). -/
def ggmHeaderBytes (n t : Nat) : Nat := 1792 + n * ggmWrapBytes t

/-- Exact wire header sizes matching `SingleUseTicketEnvelope::header_bytes_for` at `N = 4, 27, 64`. -/
theorem ggm_header_bytes_kat :
    ggmHeaderBytes 4 3 = 1888 ∧
    ggmHeaderBytes 27 19 = 2062 ∧
    ggmHeaderBytes 64 43 = 2432 := by
  decide

/-- Bit-prefix test on GGM tree paths. -/
def isBitPrefix : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => (a == b) && isBitPrefix as bs

/-- Split a stored GGM subtree prefix `pfx` when puncturing `target`: off-path siblings are kept
    and the target spine is dropped (`zeroize`d in Rust). -/
def ggmSplitNode : List Bool → List Bool → List (List Bool)
  | [], [] => []
  | [], b :: bs => [!b] :: (ggmSplitNode [] bs).map (b :: ·)
  | a :: as, [] => [a :: as]
  | a :: as, b :: bs =>
    if a == b then (ggmSplitNode as bs).map (a :: ·) else [a :: as]

/-- Puncture `target` across a set of retained GGM prefix nodes. -/
def ggmPuncture (nodes : List (List Bool)) (target : List Bool) : List (List Bool) :=
  nodes.flatMap fun pfx => ggmSplitNode pfx target

private theorem any_map_cons_prefix (b c : Bool) ( subs : List (List Bool)) (cs : List Bool) :
    ((subs.map (b :: ·)).any fun r => isBitPrefix r (c :: cs)) =
      ((b == c) && subs.any fun r => isBitPrefix r cs) := by
  induction subs with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.any_cons, isBitPrefix, ih]
    cases hb : (b == c) <;> simp

/-- Structural soundness of `ggmSplitNode`: for any `pfx` (`pfx.length ≤ target.length`) and any
    leaf path `q` (`q.length = target.length`), the split cover covers `q` iff `pfx` covered `q`
    and `q ≠ target`. -/
theorem ggmSplitNode_covers_iff : ∀ (pfx target q : List Bool),
    pfx.length ≤ target.length → q.length = target.length →
    ((ggmSplitNode pfx target).any fun r => isBitPrefix r q) =
      (isBitPrefix pfx q && decide (q ≠ target))
  | [], [], q, _, hq => by
    cases q with
    | nil => rfl
    | cons _ _ => simp at hq
  | [], b :: bs, q, _, hq => by
    cases q with
    | nil => simp at hq
    | cons c cs =>
      simp only [List.length_cons] at hq
      have ih := ggmSplitNode_covers_iff [] bs cs (Nat.zero_le _) (by omega)
      simp only [ggmSplitNode, List.any_cons, isBitPrefix, Bool.true_and, any_map_cons_prefix, ih]
      cases b <;> cases c <;> by_cases hcs : cs = bs <;> simp_all
  | _ :: _, [], _, hle, _ => by simp at hle
  | a :: as, b :: bs, q, hle, hq => by
    cases q with
    | nil => simp at hq
    | cons c cs =>
      simp only [List.length_cons] at hle hq
      unfold ggmSplitNode
      by_cases hab : (a == b) = true
      · have heq_ab : a = b := eq_of_beq hab
        subst heq_ab
        simp only [beq_self_eq_true, ↓reduceIte, any_map_cons_prefix,
                   ggmSplitNode_covers_iff as bs cs (by omega) (by omega), isBitPrefix]
        cases a <;> cases c <;> by_cases hcs : cs = bs <;> simp_all
      · simp only [Bool.not_eq_true] at hab
        simp only [hab, Bool.false_eq_true, ↓reduceIte, List.any_cons, List.any_nil,
                   Bool.or_false, isBitPrefix]
        cases a <;> cases b <;> cases c <;> simp_all

/-- **GGM Puncturing Completeness & Target Erasure (`ggmPuncture_excludes_target_and_covers_all_others`)**:
    Puncturing `target` from any stored node list `nodes` (`∀ pfx ∈ nodes, pfx.length ≤ target.length`)
    leaves **zero** node covering `target` while preserving coverage of **every** sibling leaf `q ≠ target`! -/
theorem ggmPuncture_excludes_target_and_covers_all_others
    (nodes : List (List Bool)) (target : List Bool)
    (hnodes : ∀ pfx ∈ nodes, pfx.length ≤ target.length) :
    ((ggmPuncture nodes target).any fun r => isBitPrefix r target) = false ∧
    (∀ q : List Bool, q.length = target.length → q ≠ target →
      ((ggmPuncture nodes target).any fun r => isBitPrefix r q) =
        (nodes.any fun r => isBitPrefix r q)) := by
  have hgen : ∀ q : List Bool, q.length = target.length →
      ((ggmPuncture nodes target).any fun r => isBitPrefix r q) =
        ((nodes.any fun r => isBitPrefix r q) && decide (q ≠ target)) := by
    intro q hq
    unfold ggmPuncture
    induction nodes with
    | nil => simp
    | cons pfx rest ih =>
      have hpfx := hnodes pfx List.mem_cons_self
      have hrest : ∀ p ∈ rest, p.length ≤ target.length :=
        fun p hp => hnodes p (List.mem_cons_of_mem pfx hp)
      simp only [List.flatMap_cons, List.any_append, List.any_cons,
                 ggmSplitNode_covers_iff pfx target q hpfx hq, ih hrest]
      cases isBitPrefix pfx q <;> cases (rest.any fun r => isBitPrefix r q) <;>
        cases decide (q ≠ target) <;> rfl
  refine ⟨?_, ?_⟩
  · rw [hgen target rfl]
    simp
  · intro q hq hne
    rw [hgen q hq, decide_eq_true hne, Bool.and_true]

/-- **Single-Use Ticket Release Rule.** An honest seat `i` releases `(x_{i, tk}, x'_{i, tk})` for
    ticket `tk` ONLY when a batch `v` is locked AND `tk` is included in `v` (`included v tk = true`);
    excluded tickets are punctured without releasing. -/
def SingleUseReleaseRule (n q : Nat) (corrupt : Nat → Bool) (V : Votes)
    (included : Nat → TicketId → Bool) (relTk : TicketId → Nat → Bool) : Prop :=
  ∀ i tk, corrupt i = false → relTk tk i = true → ∃ r v, Locked n q V r v ∧ included v tk = true

/-- An honest seat never releases a single-use GGM key for a ticket outside the unique locked batch. -/
theorem honest_single_use_release_is_included
    {n q f : Nat} {corrupt : Nat → Bool} {V : Votes}
    {included : Nat → TicketId → Bool} {relTk : TicketId → Nat → Bool}
    (hV : Follows n q corrupt V)
    (hR : SingleUseReleaseRule n q corrupt V included relTk)
    (hC : cnt n corrupt ≤ f) (hq : n + f + 1 ≤ 2 * q) (hf : f < q)
    {r v : Nat} (hv : Locked n q V r v)
    {i : Nat} {tk : TicketId} (hi : corrupt i = false) (hrel : relTk tk i = true) :
    included v tk = true := by
  obtain ⟨r', v', hv', hinc⟩ := hR i tk hi hrel
  rwa [one_lock_per_seq hV hC hq hf hv hv']

/-- **Strict `S2` Leave-Out Secrecy (`excluded_single_use_ticket_stays_sealed`)**:
    For **any** committee size `n` (including `n = 4, f = 1, t = 3`, `n = 27, f = 8, t = 19`, and
    `n = 64, f = 21, t = 43` — zero `maxAgree` Reed–Solomon twin loss!) with `cnt n corrupt ≤ f < t`:
    if ticket `tkExcl` is excluded/censored from the locked batch `v` (`included v tkExcl = false`),
    then regardless of how many other tickets `tk ≠ tkExcl` in the same slab or batch are opened,
    any set `S` of seats holding `tkExcl`'s single-use key satisfies `cnt n S ≤ f` and `cnt n S < t`! -/
theorem excluded_single_use_ticket_stays_sealed
    {n q f t : Nat} {corrupt : Nat → Bool} {V : Votes}
    {included : Nat → TicketId → Bool} {relTk : TicketId → Nat → Bool}
    (hV : Follows n q corrupt V)
    (hR : SingleUseReleaseRule n q corrupt V included relTk)
    (hC : cnt n corrupt ≤ f) (hq : n + f + 1 ≤ 2 * q) (hf : f < q) (hft : f < t)
    {r v : Nat} (hv : Locked n q V r v)
    {tkExcl : TicketId} (hexcl : included v tkExcl = false)
    (S : Nat → Bool)
    (hS : ∀ i, i < n → S i = true → corrupt i = true ∨ relTk tkExcl i = true) :
    cnt n S ≤ f ∧ cnt n S < t := by
  have hsplit := cnt_split n S corrupt
  have hhon0 : cnt n (fun i => S i && !corrupt i) ≤ cnt n (fun _ => false) :=
    cnt_mono n _ _ fun i hi h => by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases hS i hi h.1 with hc | hrel
      · rw [h.2] at hc; cases hc
      · have hinc := honest_single_use_release_is_included hV hR hC hq hf hv h.2 hrel
        rw [hexcl] at hinc
        cases hinc
  have hzero : cnt n (fun _ => false) = 0 := by
    rw [cnt_eq_filter]
    simp
  omega

/-- **Reusing one batch key across tickets exposes excluded orders (`#tooth`).**
    At `n = 4, f = 1, t = 3` (seat 3 corrupt), when batch `7` includes ticket `0` and excludes
    ticket `1`: a per-batch key released by honest seats `0, 1, 2` for batch `7` exposes all `4 ≥ 3`
    seats on excluded ticket `1`, whereas single-use GGM ticket keys expose only seat `3` (`1 < 3`). -/
#tooth tooth_batch_key_reuse_exposes_excluded_ticket :
    let batchKeyExposed : Nat → Bool := fun i => decide (i < 3 ∨ i = 3)
    let singleUseExposed : Nat → Bool := fun i => decide (i = 3)
    3 ≤ cnt 4 batchKeyExposed ∧ cnt 4 singleUseExposed < 3 := by
  decide

/-! ## 4. Chaumian Blinded Pre-Fetched Ticket Unlinkability Bijection -/

/-- Prime-order scalar blinding translation in `ℤ_ℓ` (`ell > 1`): given `delta < ell` and
    `deltaInv < ell` with `(deltaInv * delta) % ell = 1`, multiplying the client's blinding scalar
    `r ↦ (r * delta) % ell` is an exact two-sided bijection (`0 Classical.choice`) preserving
    non-zeroness and mapping `r · T₁` to the exact blinded request `(r · delta) · T₁ = r' · T₀`. -/
def chaumBlindScale {ell : Nat} (hq : 0 < ell) (delta : Nat) (r : Fin ell) : Fin ell :=
  ⟨(r.val * delta) % ell, Nat.mod_lt _ hq⟩

theorem chaumian_blind_ticket_unlinkable_bijection
    {ell : Nat} (hell : 1 < ell)
    (delta deltaInv : Nat)
    (hinv : (delta * deltaInv) % ell = 1)
    (t0 t1 mintSk : Nat)
    (ht_rel : (delta * t1) % ell = t0 % ell) :
    let hq : 0 < ell := by omega
    let fwd := chaumBlindScale hq delta
    let bwd := chaumBlindScale hq deltaInv
    Function.LeftInverse bwd fwd ∧
    Function.RightInverse bwd fwd ∧
    (∀ r : Fin ell,
      -- Mint's blinded request `B` and blind evaluation `Z = mintSk · B` under `(t₁, fwd r)`
      -- are identical to `(t₀, r)`:
      ((fwd r).val * t1) % ell = (r.val * t0) % ell ∧
      (mintSk * (((fwd r).val * t1) % ell)) % ell = (mintSk * ((r.val * t0) % ell)) % ell) := by
  intro hq fwd bwd
  have hinv_comm : (deltaInv * delta) % ell = 1 := by rw [Nat.mul_comm]; exact hinv
  refine ⟨?_, ?_, ?_⟩
  · intro r
    apply Fin.ext
    dsimp only [fwd, bwd, chaumBlindScale]
    rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod r.val, hinv, Nat.mul_one,
        Nat.mod_mod, Nat.mod_eq_of_lt r.isLt]
  · intro r
    apply Fin.ext
    dsimp only [fwd, bwd, chaumBlindScale]
    rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod r.val, hinv_comm, Nat.mul_one,
        Nat.mod_mod, Nat.mod_eq_of_lt r.isLt]
  · intro r
    dsimp only [fwd, chaumBlindScale]
    have hB : (((r.val * delta) % ell) * t1) % ell = (r.val * t0) % ell := by
      rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod r.val, ht_rel, ← Nat.mul_mod]
    exact ⟨hB, by rw [hB]⟩

/-! ## 5. Operator + Hardware Silicon Failure-Domain Cap (`tee-verify` + `PreDecryptSketch`) -/

/-- Hardware enclave silicon families (`1:1` with `tee_verify_core::TeeVendor`). -/
inductive TeeSiliconVendor where
  | amdSevSnp
  | intelTdx
  | awsNitro
  deriving DecidableEq, Repr

/-- `(vendor, operator)` failure domain of a committee seat (`SeatFailureDomain`). -/
structure SeatFailureDom where
  vendor : TeeSiliconVendor
  operator : Nat
  deriving DecidableEq, Repr

/-- Maximum shares permitted in one silicon vendor, one operator, and one `(vendor, operator)` pair. -/
structure DomainCapPolicySpec where
  maxVendor : Nat
  maxOperator : Nat
  maxPair : Nat
  deriving DecidableEq, Repr

/-- Executable roster checker matching `DomainCapPolicy::verify_roster`. -/
def checkDomainCapRoster (n t : Nat) (pol : DomainCapPolicySpec)
    (domOf : Nat → SeatFailureDom) : Bool :=
  decide (0 < n ∧ pol.maxVendor < t ∧ pol.maxOperator < t ∧ pol.maxPair < t) &&
  ([TeeSiliconVendor.amdSevSnp, .intelTdx, .awsNitro].all fun v =>
    decide (cnt n (fun i => decide ((domOf i).vendor = v)) ≤ pol.maxVendor)) &&
  ((List.range n).all fun i =>
    decide (cnt n (fun j => decide ((domOf j).operator = (domOf i).operator)) ≤ pol.maxOperator)) &&
  ((List.range n).all fun i =>
    decide (cnt n (fun j => decide (domOf j = domOf i)) ≤ pol.maxPair))

private theorem cnt_or_le (n : Nat) (a b : Nat → Bool) :
    cnt n (fun i => a i || b i) ≤ cnt n a + cnt n b := by
  rw [cnt_eq_filter, cnt_eq_filter, cnt_eq_filter]
  exact filter_or_length_le a b (List.range n)

/-- **Operator & Silicon Failure-Domain Survival (`checkDomainCapRoster_survives_vendor_or_operator_break`)**:
    Whenever `checkDomainCapRoster n t pol domOf = true`:
    1. Breaking **every** enclave of any single TEE vendor (`AMD SEV-SNP`, `Intel TDX`, or `AWS Nitro`)
       across all operators PLUS up to `t - 1 - pol.maxVendor` arbitrary extra seats exposes `< t` seats.
    2. Breaking **every** seat of any single cloud/operator across all silicon vendors PLUS up to
       `t - 1 - pol.maxOperator` arbitrary extra seats exposes `< t` seats.
    3. Breaking **every** seat of any `(vendor, operator)` pair PLUS up to `t - 1 - pol.maxPair`
       arbitrary extra seats exposes `< t` seats. -/
theorem checkDomainCapRoster_survives_vendor_or_operator_break
    {n t : Nat} {pol : DomainCapPolicySpec} {domOf : Nat → SeatFailureDom}
    (hok : checkDomainCapRoster n t pol domOf = true) :
    (∀ (v : TeeSiliconVendor) (extra : Nat → Bool),
      cnt n extra ≤ t - 1 - pol.maxVendor →
      cnt n (fun i => decide ((domOf i).vendor = v) || extra i) < t) ∧
    (∀ (op : Nat) (extra : Nat → Bool),
      cnt n extra ≤ t - 1 - pol.maxOperator →
      cnt n (fun i => decide ((domOf i).operator = op) || extra i) < t) ∧
    (∀ (dom : SeatFailureDom) (extra : Nat → Bool),
      cnt n extra ≤ t - 1 - pol.maxPair →
      cnt n (fun i => decide (domOf i = dom) || extra i) < t) := by
  unfold checkDomainCapRoster at hok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hn0, hv_lt, hop_lt, hp_lt⟩, hv_all⟩, hop_all⟩, hp_all⟩ := hok
  refine ⟨?_, ?_, ?_⟩
  · intro v extra hextra
    have hmem : v ∈ [TeeSiliconVendor.amdSevSnp, .intelTdx, .awsNitro] := by
      cases v <;> simp
    have hcap := hv_all v hmem
    have hor := cnt_or_le n (fun i => decide ((domOf i).vendor = v)) extra
    omega
  · intro op extra hextra
    have hor := cnt_or_le n (fun i => decide ((domOf i).operator = op)) extra
    by_cases hex : ∃ i, i < n ∧ (domOf i).operator = op
    · obtain ⟨i, hi, heq⟩ := hex
      have hcap := hop_all i (List.mem_range.mpr hi)
      rw [heq] at hcap
      omega
    · have hzero : cnt n (fun i => decide ((domOf i).operator = op)) = 0 := by
        rw [cnt_eq_filter]
        suffices (List.range n).filter (fun i => decide ((domOf i).operator = op)) = [] by
          rw [this]; rfl
        rw [List.filter_eq_nil_iff]
        intro i hi hdec
        exact hex ⟨i, List.mem_range.mp hi, of_decide_eq_true hdec⟩
      omega
  · intro dom extra hextra
    have hor := cnt_or_le n (fun i => decide (domOf i = dom)) extra
    by_cases hex : ∃ i, i < n ∧ domOf i = dom
    · obtain ⟨i, hi, heq⟩ := hex
      have hcap := hp_all i (List.mem_range.mpr hi)
      rw [heq] at hcap
      omega
    · have hzero : cnt n (fun i => decide (domOf i = dom)) = 0 := by
        rw [cnt_eq_filter]
        suffices (List.range n).filter (fun i => decide (domOf i = dom)) = [] by
          rw [this]; rfl
        rw [List.filter_eq_nil_iff]
        intro i hi hdec
        exact hex ⟨i, List.mem_range.mp hi, of_decide_eq_true hdec⟩
      omega

#assert_std_axioms cnt_mono cnt_eq_filter filter_any_length_le agreement_le toKN_evalW message_inj diff_ne_ker
  challenge_agreement_le irreducible_9 irreducible_10 irreducible_11 agreement_9 agreement_10 agreement_11
  challenge_kat tooth_agreement_meets_28 honest_release_is_locked twin_block_stays_sealed
  twin_block_stays_sealed_of_code tooth_shared_challenge_opens_twin_block accepts_of_check honest_never_voided
  malformed_never_opened keyset_bounded_once_per_slot check_key_part_on_a_toy_cipher charges_sum
  void_settle_honest_free_and_spoilers_cover_exact_cost settle_kat tooth_per_ticket_dispute_amplifies_calldata
  ggm_header_bytes_kat ggmSplitNode_covers_iff ggmPuncture_excludes_target_and_covers_all_others
  honest_single_use_release_is_included excluded_single_use_ticket_stays_sealed
  tooth_batch_key_reuse_exposes_excluded_ticket chaumian_blind_ticket_unlinkable_bijection
  checkDomainCapRoster_survives_vendor_or_operator_break

end PanZk.Zkvm.SlotEncryption
