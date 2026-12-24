-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.RegionsSig

/-! # The fragment that reads a one-time signature

`signedM` is the same in a lane of a leg, of a change of key, and of the closed book's claims (`Closed`). `signedM_bwp` is what it establishes: a signature `SigOk` for the nonce, by one of
the first one-time keys of its generation. It holds in any book whose regions `1` and `2` are the step book's. -/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

/-! ## The nonce's two parts -/

/-- The place of the one-time key for a nonce. -/
theorem place_word (x : Word) : (x &&& 1023#64).toNat = x.toNat % 2 ^ keyDepth := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 10

theorem gen_word (x : Word) : x >>> 10 = BitVec.ofNat 64 (x.toNat / 2 ^ keyDepth) := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [shr_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold keyDepth; omega)]
  rfl

/-- A nonce with `s` left out, found by one comparison of words: the sum went past no end, and there is a nonce after it. -/
theorem later_word {b s n : Word} (e : n = b + s) (h : b.toNat < (n + 1#64).toNat) : b.toNat ≤ n.toNat ∧ n + 1#64 ≠ 0#64 := by
  subst e
  have := b.isLt; have := s.isLt
  have n0 : b + s + 1#64 ≠ 0#64 := fun z => by rw [z] at h; exact absurd h (Nat.not_lt_zero _)
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
  exact ⟨by omega, n0⟩

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

section
variable {mem : Heap} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {book : SemBook} {C : BookContracts book}

/-- `climbM_bwp`, among the contracts of a book whose region `1` is the step book's. -/
theorem climbIn_bwp (one : C 1 = stepContracts H Q 1) {sib idx : W .u64} {levels : Word} {v w : DW} (hs : sib.id < n) (hi : idx.id < n) (hv : v.Lt n) (hw : w.Lt n) :
    SemBWP mem sponge (ContractCallOk C mem) V g gVal n es (climbM sib idx levels v w) (fun o n' _ => n ≤ n' ∧
      (o.1.Lt n' ∧ o.2.Lt n') ∧
      (gVal = true → Climbs H Q (V idx.id).toNat levels.toNat (v.v V) (w.v V) (o.1.v V) (o.2.v V))) := by
  obtain ⟨_, _, _, _⟩ := hv
  obtain ⟨_, _, _, _⟩ := hw
  unfold climbM
  bstep one_ h1
  bstep m h2
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) ?_) ?_
  · intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro p _ _ _ ⟨_, _, h3, _⟩
  bstep r h4
  bfrag readD_bwp (by wlt) with x h5
  bfrag readD_bwp (by wlt) with y h6
  refine .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by dlt⟩, fun t => ?_⟩
  subst t
  have h3 := h3 rfl rfl
  have h4 := h4 rfl
  dsimp only at h3
  rw [h1, h2, show C (1#64).toNat = stepContracts H Q 1 from one] at h3
  dsimp only
  rw [h5 rfl, h6 rfl, h4.1, h4.2]
  exact h3

/-- **A one-time signature that the lanes of `sig` and of the tree checked is one** (`SigOk`), and its key one of the first `most` of its generation. -/
theorem signedM_bwp (one : C 1 = stepContracts H Q 1) (two : C 2 = stepContracts H Q 2) (hs : IsComp H Q sponge) {l vk : DW} {nonce salt sig ksib zero : W .u64} {most : Nat}
    (hl : l.Lt n) (hv : vk.Lt n) (hi : nonce.id < n) (hsalt : salt.id < n) (hsig : sig.id < n) (hk : ksib.id < n) (hz : zero.id < n) (h0 : V zero.id = 0#64)
    (few : most < 2 ^ 64) :
    SemBWP mem sponge (ContractCallOk C mem) V g gVal n es (signedM l vk nonce salt sig ksib zero most) (fun _ n' _ => n ≤ n' ∧
      (gVal = true → (V nonce.id).toNat % 2 ^ keyDepth < most ∧ ∃ s path, SigOk H Q (vk.v V) (V nonce.id).toNat (l.v V) s path)) := by
  have ⟨_, _, _, _⟩ := hl
  have ⟨_, _, _, _⟩ := hv
  unfold signedM
  dsimp only
  bstep two_ h2
  bstep lanes h33
  bstep low hlow
  bstep place hplace
  bstep top htop
  refine (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, hless⟩
  bstep gen hgen
  bfrag hashD_bwp hs (by dlt) (by dlt) with msg hmsg
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (sig_carry (a := ⟨zero, gen, zero, zero⟩) (by dlt) (by dlt) (by wlt))) ?_
  intro o _ _ _ ⟨_, _, h34, _⟩
  bfrag readD_bwp (by wlt) with key hkey
  refine SemBWP.step (climbIn_bwp one (by wlt) (by wlt) (by dlt) (by dlt)) ?_
  intro x _ _ _ ⟨_, ⟨_, _⟩, hclimb⟩
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, hsame⟩
  refine ⟨by omega, fun t => ?_⟩
  subst t
  have at_ : (V place.id).toNat = (V nonce.id).toNat % 2 ^ keyDepth := by rw [hplace, hlow]; exact place_word _
  have less := hless rfl
  rw [at_, htop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt few] at less
  refine ⟨less, ?_⟩
  have h34 := h34 rfl rfl
  dsimp only at h34
  rw [h2, h33, show C (2#64).toNat = stepContracts H Q 2 from two] at h34
  have h34 : SigLeft H Q 32 (msg.v V) (DW.v V ⟨zero, gen, zero, zero⟩) (V zero.id) (recAt mem (V o.id)) := h34
  obtain ⟨xs, hn, hin, hch, open_, sum⟩ := h34 (by decide)
  obtain ⟨em, qm⟩ := hmsg rfl
  have salt_ : DW.v V ⟨salt, zero, zero, zero⟩ = saltOf (V salt.id) := by simp only [DW.v, h0]; rfl
  have start_ : DW.v V ⟨zero, gen, zero, zero⟩ = genOf (V nonce.id).toNat := by
    simp only [DW.v, h0, hgen, genOf]
    rw [← gen_word]; rfl
  rw [salt_] at em qm
  rw [em] at hin
  rw [start_, em] at hch open_
  rw [h0, em] at sum
  obtain ⟨path, hp, up, _⟩ := hclimb rfl
  rw [hsame rfl, hkey rfl, ← open_, at_] at up
  exact ⟨⟨V salt.id, xs⟩, path, hn, hp, qm, sum_of_word sum, hin, hch, up⟩

theorem sealM_bwp (hs : IsComp H Q sponge) {CallOk : SRec → Prop} {z y inst : DW} {zero : W .u64} (hz : z.Lt n) (hy : y.Lt n) (hi : inst.Lt n)
    (h0 : zero.id < n) (vz : z.v V = Dg.zero) (v0 : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g gVal n es (sealM z y inst zero) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ (gVal = true →
      o.v V = chain H (sealOf (y.v V) (inst.v V)) ∧ ChainIn H Q Dg.zero (sealOf (y.v V) (inst.v V)))) := by
  unfold sealM
  bstep c hc
  refine (chainM_bwp hs _ (by dlt) (by dall)).weaken ?_
  intro o _ _ _ ⟨_, ho, h⟩
  refine ⟨by omega, ho, fun t => ?_⟩
  have h := h t
  simp only [List.map_cons, List.map_nil, vz, dwv, hc, v0] at h
  exact h

theorem changeReadM_bwp {CallOk : SRec → Prop} {p : W .u64} (hp : p.id < n) :
    SemBWP mem sponge CallOk V g true n es (changeReadM p) (fun o n' _ => n ≤ n' ∧ o.1.Lt n' ∧ (o.2.1.1.id < n' ∧ o.2.1.2.id < n') ∧ (o.2.2.1.1.id < n' ∧ o.2.2.1.2.id < n') ∧
      (o.2.2.2.1.1.id < n' ∧ o.2.2.2.1.2.id < n') ∧ o.2.2.2.2.id < n') := by
  unfold changeReadM
  bstep p6 h3
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro vk' _ _ _ ⟨_, hv, h4⟩
  bstep p7 h5
  bstep s1 h6
  bstep p8 h7
  bstep s2 h8
  bstep p9 h8a
  bstep s3 h8b
  bstep p10 h8c
  bstep s4 h8d
  refine .pure fun _ _ _ => ⟨by omega, by dlt, ⟨by wlt, by wlt⟩, ⟨by wlt, by wlt⟩, ⟨by wlt, by wlt⟩, by wlt⟩

theorem ownM_bwp {CallOk : SRec → Prop} {b k : W .u64} (hb : b.id < n) (hk : k.id < n) :
    SemBWP mem sponge CallOk V g true n es (ownM b k) (fun _ n' _ => n ≤ n' ∧ (V k.id).toNat / generation = (V b.id).toNat / generation) := by
  unfold ownM
  bstep x h1
  bstep y h2
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).weaken ?_
  intro _ _ _ _ ⟨_, _, h3⟩
  have h3 := congrArg BitVec.toNat (h3 rfl)
  rw [h1, h2, shr_toNat, shr_toNat] at h3
  exact ⟨by omega, h3⟩

theorem laterM_bwp {CallOk : SRec → Prop} {b how one : W .u64} (hb : b.id < n) (hw : how.id < n) (ho : one.id < n) (h1 : V one.id = 1#64) :
    SemBWP mem sponge CallOk V g true n es (laterM b how one) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ MayBe (V b.id) (V o.id) ∧ V o.id + 1#64 ≠ 0#64) := by
  unfold laterM
  bstep left h14a
  bstep n h14b
  bstep n1 h14c
  refine (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, hless⟩
  refine SemBWP.step (ownM_bwp (by wlt) (by wlt)) ?_
  intro _ _ _ _ ⟨_, own⟩
  refine .pure fun _ _ _ => ⟨by omega, by wlt, ?_⟩
  have less := hless rfl
  rw [h14c, h1] at less
  obtain ⟨later, ne⟩ := later_word h14b less
  exact ⟨⟨later, own⟩, ne⟩

theorem nextNonceM_bwp {CallOk : SRec → Prop} {k one : W .u64} (hk : k.id < n) (ho : one.id < n) (h1 : V one.id = 1#64) :
    SemBWP mem sponge CallOk V g true n es (nextNonceM k one) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = nextFirst (V k.id) ∧ nextFirst (V k.id) ≠ 0#64) := by
  unfold nextNonceM
  bstep gen h11a
  bstep gen' h11b
  bstep nonce h11
  bstep ok h12
  bstep u h13
  refine .pure fun _ _ _ => ⟨by omega, by wlt, ?_⟩
  have e : V nonce.id = nextFirst (V k.id) := by rw [h11, h11b, h11a, h1]; rfl
  exact ⟨e, e ▸ ne_of_mask h12 h13⟩

/-- **The claims after a change of key**: none more where its key signed it, by a one-time key that may, and else its consent. -/
theorem agreeM_bwp (one : C 1 = stepContracts H Q 1) (two : C 2 = stepContracts H Q 2) (hs : IsComp H Q sponge) {z h vk inst claims : DW} {how nonce salt sig ksib zero : W .u64}
    (hz : z.Lt n) (hh : h.Lt n) (hv : vk.Lt n) (hin : inst.Lt n) (hc : claims.Lt n) (hw : how.id < n) (hi : nonce.id < n) (hsalt : salt.id < n) (hsig : sig.id < n) (hk : ksib.id < n)
    (h0 : zero.id < n) (vz : z.v V = Dg.zero) (v0 : V zero.id = 0#64) :
    SemBWP mem sponge (ContractCallOk C mem) V g true n es (agreeM z h vk inst claims how nonce salt sig ksib zero) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      ((V how.id).getLsbD 0 = true → (V nonce.id).toNat % 2 ^ keyDepth < changeKeys ∧
        ∃ s path, SigOk H Q (vk.v V) (V nonce.id).toNat (chain H (sealOf (h.v V) (inst.v V))) s path) ∧
      o.v V = chainFrom H (claims.v V) (if (V how.id).getLsbD 0 then [] else [h.v V]) ∧
      ChainIn H Q (claims.v V) (if (V how.id).getLsbD 0 then [] else [h.v V])) := by
  unfold agreeM
  bstep signed h40
  refine bwp_withGuard_bind (by wlt) fun g₀ _ _ _ _ => ?_
  refine SemBWP.step (sealM_bwp hs (by dlt) (by dlt) (by dlt) (by wlt) vz v0) ?_
  intro s _ _ _ ⟨_, _, h41⟩
  refine (signedM_bwp one two hs (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) v0 (by decide)).weaken ?_
  intro _ _ _ _ ⟨_, says⟩
  bstep not h42
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  refine (hashD_bwp hs (by dlt) (by dlt)).weaken ?_
  intro cl _ _ _ ⟨_, _, h30⟩
  refine (muxD_bwp (by wlt) (by dlt) (by dlt)).weaken ?_
  intro o _ _ _ ⟨_, ho, h43⟩
  rw [h40] at h41 says h42 h43
  rw [h42, maskOf_not_eq] at h30
  rw [maskOf_getLsbD_zero] at h41 says h30 h43
  refine ⟨by omega, ho, fun t => ?_, ?_⟩
  · have says := says (by simpa using t)
    rw [(h41 (by simpa using t)).1] at says
    exact says
  · by_cases w : (V how.id).getLsbD 0 = true
    · simp only [h43, w, ite_true]; exact ⟨rfl, trivial⟩
    · simp only [h43, w, Bool.false_eq_true, ite_false]
      have h30 := h30 (by simpa using w)
      exact ⟨h30.1, h30.2, trivial⟩

end

#assert_std_axioms place_word gen_word later_word climbIn_bwp signedM_bwp sealM_bwp changeReadM_bwp ownM_bwp laterM_bwp nextNonceM_bwp agreeM_bwp

end PanZk.Zkvm.SolanaSquared.Book
