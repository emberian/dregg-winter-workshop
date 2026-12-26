-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.StakersSigned

/-!
# What a certificate that the program takes was

`certify_ok`: a run of `CERTIFY` with a statement goes through only if the signatures of one instruction of the transaction, the Ed25519 program's, are over that statement, one by the key of each account
after the second, which is a staker's of the vault; their keys ascend; and what stood behind those of them that are not convicted, when the epoch of the vault's table began, is more than two thirds of what is left of that
table. That is `Samasika.Certify.Takes`, of what the accounts say.
-/

namespace SolanaLift.Vault.Stakers
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Life SealedQueue PanZk.Zkvm.SolanaSquared.Book
open SolanaLift.Vault.Crossing (sf)

set_option autoImplicit false

section
variable {S : Runtime} {fs : List Stm} {n d : Nat} {g m m' : GuestMem}

/-! ## What is left of a table -/

/-- What is left of the table of epoch `e` of the vault at `v`: its total, without the weight of those convicted since. -/
def leftOf (g : GuestMem) (v : Nat) (e : UInt64) : Nat :=
  if fw g v vEpochs ≤ e then (fw g v vStaked).toNat else
    (wAt g (.ofNat (v + sf (vSnaps + 32) + 40 * (e.toNat % 4)))).toNat - (wAt g (.ofNat (v + sf vConvicted + 8 * (e.toNat % 4)))).toNat

theorem and_three (e : UInt64) : (e &&& 3).toNat = e.toNat % 4 := by
  rw [UInt64.toNat_and, show (3 : UInt64).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem shl_small {x : UInt64} {k : UInt64} {j : Nat} (hx : x.toNat < 4) (hk : (k &&& 63).toNat % 64 = j) (hj : j < 32) : (x <<< (k &&& 63)).toNat = x.toNat * 2 ^ j := by
  rw [UInt64.toNat_shiftLeft, hk, Nat.shiftLeft_eq]
  have : 2 ^ j ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hx this (Nat.two_pow_pos _)) (by decide))

/-- What `leftThen` writes. -/
def leftW : List (Nat × Nat) := [(kLeft, 8), (kN, 8)]

theorem left_ok {v : Nat} {e : UInt64} (F : Flat m) (hv : wd m kVault = some (.ofNat v)) (rv : input ≤ v ∧ v < 2 ^ 41) (he : wd m kTable = some e) (h : leftThen.eval S fs (n + 1) d m = .ok m') :
    Keeps leftW m m' ∧ (∃ x, wd m' kLeft = some x ∧ x.toNat = leftOf m v e) ∧ (¬ fw m v vEpochs ≤ e → (fw m v vEpochs).toNat ≤ e.toNat + 4) := by
  have W : Spares leftW kVault := by decide
  have fld : ∀ {o : Nat}, sf o = 88 + o := rfl
  have rd : ∀ {u : GuestMem} {o : Nat}, Keeps leftW m u → sf o < 32768 → (field vlt o).val u = m.load .b8 (.ofNat (v + sf o)) := fun K ho => ptr_val F K W (by decide) hv rv .b8 ho
  have tb : ∀ {u : GuestMem}, Keeps leftW m u → (at_ kTable).val u = some e := fun K => by rw [at_val, K.wd F (by decide) (by decide)]; exact he
  obtain ⟨m1, h1, h⟩ := Res.bind_ok h
  obtain ⟨x1, v1, w1, K1⟩ := put_word (by decide) F h1
  rw [rd (.refl F) (by decide)] at v1
  have K1 : Keeps leftW m m1 := K1.mono (by decide)
  have b1 : fw m v vStaked = x1 := wAt_load F v1
  rcases unless_ok h with ⟨t, rfl⟩ | ⟨t, h⟩
  · obtain ⟨x, y, a1, a2, ge⟩ := Test.held t
    rw [show (Test.mk .ge (at_ kTable) (field vlt vEpochs)).a = at_ kTable from rfl, tb K1] at a1; cases a1
    rw [show (Test.mk .ge (at_ kTable) (field vlt vEpochs)).b = field vlt vEpochs from rfl, rd K1 (by decide)] at a2
    have b : fw m v vEpochs = y := wAt_load F a2
    have le : fw m v vEpochs ≤ e := by rw [b]; simpa [evalJcc64] using ge
    exact ⟨K1, ⟨x1, w1, by rw [leftOf, ite_eq_left le, b1]⟩, fun no => absurd le no⟩
  · have t : ∃ x y, (at_ kTable).val m1 = some x ∧ (field vlt vEpochs).val m1 = some y ∧ evalJcc64 .ge x y = false := by
      simp only [Test.val, Option.bind_eq_some_iff, Option.map_eq_some_iff] at t
      obtain ⟨x, hx, y, hy, t⟩ := t; exact ⟨x, y, hx, hy, t⟩
    obtain ⟨x, y, a1, a2, lt⟩ := t
    rw [tb K1] at a1; cases a1
    rw [rd K1 (by decide)] at a2
    have b : fw m v vEpochs = y := wAt_load F a2
    have nle : ¬ fw m v vEpochs ≤ e := by rw [b]; simpa [evalJcc64] using lt
    obtain ⟨u, g1, h⟩ := Res.bind_ok h
    obtain ⟨near, eu⟩ := must_ok g1; rw [eu] at h; clear g1 eu
    have near : (fw m v vEpochs).toNat ≤ e.toNat + 4 := by
      obtain ⟨x, z, c1, c2, le⟩ := le_held near
      cases c2
      have := (val2 (op := .sub) ((rd K1 (by decide)).trans a2) (tb K1)).symm.trans c1
      rw [← Option.some.inj this] at le
      have lt : e.toNat < y.toNat := by rw [← b]; exact UInt64.lt_iff_toNat_lt.1 (UInt64.not_le.1 nle)
      have q : (Bop.val .sub y e).toNat = y.toNat - e.toNat := toNat_sub (by omega)
      have f : (UInt64.ofNat 4).toNat = 4 := rfl
      rw [q, f] at le
      rw [b]; omega
    have low : (e &&& 3).toNat < 4 := by rw [and_three]; omega
    have i_ : ∀ {u : GuestMem}, Keeps leftW m u → (E.bin .and (at_ kTable) 3).val u = some (e &&& 3) := fun K => val2 (op := .and) (b := 3) (tb K) rfl
    have vp : ∀ {u : GuestMem}, Keeps leftW m u → vlt.val u = some (.ofNat v) := fun K => by rw [show vlt = at_ kVault from rfl, at_val, K.wd F (by decide) (by decide)]; exact hv
    obtain ⟨m2, h2, h⟩ := Res.bind_ok h
    obtain ⟨x2, v2, w2, K2⟩ := put_word (by decide) K1.flat h2
    obtain ⟨m3, h3, h⟩ := Res.bind_ok h
    obtain ⟨x3, v3, w3, K3⟩ := put_word (by decide) K2.flat h3
    have K12 : Keeps leftW m m2 := K1.trans (K2.mono (by decide))
    have K13 : Keeps leftW m m3 := K12.trans (K3.mono (by decide))
    have w23 : wd m3 kLeft = some x2 := (K3.wd K2.flat (by decide) (by decide)).trans w2
    -- The two words.
    have s40 : ∀ {u : GuestMem}, Keeps leftW m u → (times40 (.bin .and (at_ kTable) 3)).val u = some (.ofNat (40 * (e.toNat % 4))) := fun K => by
      refine (val2 (op := .add) (val2 (op := .lsh) (b := 5) (i_ K) rfl) (val2 (op := .lsh) (b := 3) (i_ K) rfl)).trans (congrArg some (UInt64.toNat_inj.mp ?_))
      show ((e &&& 3) <<< ((5 : UInt64) &&& 63) + (e &&& 3) <<< ((3 : UInt64) &&& 63)).toNat = _
      rw [UInt64.toNat_add, shl_small low (j := 5) (by decide) (by decide), shl_small low (j := 3) (by decide) (by decide), and_three, lit_toNat (by omega)]; omega
    have s8 : ∀ {u : GuestMem}, Keeps leftW m u → (E.bin .lsh (.bin .and (at_ kTable) 3) 3).val u = some (.ofNat (8 * (e.toNat % 4))) := fun K => by
      refine (val2 (op := .lsh) (b := 3) (i_ K) rfl).trans (congrArg some (UInt64.toNat_inj.mp ?_))
      show ((e &&& 3) <<< ((3 : UInt64) &&& 63)).toNat = _
      rw [shl_small low (j := 3) (by decide) (by decide), and_three, lit_toNat (by omega)]; omega
    have r40 : sf (vSnaps + 32) < 32768 := by decide
    have r8 : sf vConvicted < 32768 := by decide
    have lo : Low leftW := by decide
    have vv2 : wAt m (.ofNat (v + sf (vSnaps + 32) + 40 * (e.toNat % 4))) = x2 := by
      rw [show w8 (vlt + times40 (.bin .and (at_ kTable) 3)) (sf (vSnaps + 32)) = .ld .b8 (vlt + times40 (.bin .and (at_ kTable) 3)) (sf (vSnaps + 32)) from rfl, sum_ld (vp K1) (s40 K1) r40, lit_toNat (by omega), in_load K1 F lo (by omega)] at v2
      rw [show v + sf (vSnaps + 32) + 40 * (e.toNat % 4) = v + 40 * (e.toNat % 4) + sf (vSnaps + 32) from by omega]; exact wAt_load F v2
    have vv3 : wAt m (.ofNat (v + sf vConvicted + 8 * (e.toNat % 4))) = x3 := by
      rw [show w8 (vlt + .bin .lsh (.bin .and (at_ kTable) 3) 3) (sf vConvicted) = .ld .b8 (vlt + .bin .lsh (.bin .and (at_ kTable) 3) 3) (sf vConvicted) from rfl, sum_ld (vp K12) (s8 K12) r8, lit_toNat (by omega), in_load K12 F lo (by omega)] at v3
      rw [show v + sf vConvicted + 8 * (e.toNat % 4) = v + 8 * (e.toNat % 4) + sf vConvicted from by omega]; exact wAt_load F v3
    obtain ⟨u, g1, h⟩ := Res.bind_ok h
    obtain ⟨le, eu⟩ := must_ok g1; rw [eu] at h; clear g1 eu
    have le : x3.toNat ≤ x2.toNat := by
      obtain ⟨x, z, c1, c2, le⟩ := le_held le
      rw [at_val, w3] at c1; rw [at_val, w23] at c2; cases c1; cases c2; exact le
    obtain ⟨x4, v4, w4, K4⟩ := put_word (by decide) K3.flat h
    have := (val2 (op := .sub) ((at_val m3 kLeft).trans w23) ((at_val m3 kN).trans w3)).symm.trans v4
    exact ⟨K13.trans (K4.mono (by decide)), ⟨x4, w4, by rw [← Option.some.inj this, leftOf, ite_eq_right nle, vv2, vv3]; exact toNat_sub le⟩, fun _ => near⟩

/-! ## Before the signatures -/

/-- What a function that calls none writes is what its text says. -/
theorem called_keeps {f : Nat} {b : Stm} {W : List (Nat × Nat)} (T : Tidy S) (hf : fs[f]? = some b) (hW : b.foot = some W) (F : Flat m) (h : (Stm.call f).eval S fs (n + 1) d m = .ok m') : Keeps W m m' := by
  change (if d < 63 then match fs[f]? with | some b => b.eval S fs n (d + 1) m | none => Res.no else .no) = _ at h
  rw [hf] at h
  split at h
  · exact foot_keeps T n (d + 1) b W hW m m' F h
  · cases h

/-- What `epochsF` writes. -/
def epochsW : List (Nat × Nat) := [(clockAt, 40), (kNext, 24), (kNum, 40)]

theorem epochs_keeps (T : Tidy S) (hq : fs[fQuot]? = some quotF) (F : Flat m) (h : epochsF.eval S fs (n + 1) d m = .ok m') : Keeps epochsW m m' := by
  obtain ⟨m1, h1, h⟩ := Res.bind_ok h
  have K1 := (foot_keeps (fs := fs) T (n + 1) d clock [(clockAt, 40)] (by decide +kernel) m m1 F h1).mono (W' := epochsW) (by decide)
  obtain ⟨u, g1, h⟩ := Res.bind_ok h; obtain ⟨-, eu⟩ := must_ok g1; rw [eu] at h; clear g1 eu
  obtain ⟨u, g1, h⟩ := Res.bind_ok h; obtain ⟨-, eu⟩ := must_ok g1; rw [eu] at h; clear g1 eu
  obtain ⟨u, g1, h⟩ := Res.bind_ok h; obtain ⟨-, eu⟩ := must_ok g1; rw [eu] at h; clear g1 eu
  obtain ⟨m2, h2, h⟩ := Res.bind_ok h
  obtain ⟨-, -, -, K2⟩ := put_word (by decide) K1.flat h2
  obtain ⟨m3, h3, h⟩ := Res.bind_ok h
  obtain ⟨-, -, -, K3⟩ := put_word (by decide) K2.flat h3
  have in_ : ∀ {p : Nat}, (kNext ≤ p ∧ p + 8 ≤ kNext + 24 ∨ kNum ≤ p ∧ p + 8 ≤ kNum + 40) → ∀ x ∈ [(p, 8)], ∃ v ∈ epochsW, v.1 ≤ x.1 ∧ x.1 + x.2 ≤ v.1 + v.2 := fun {p} a x hx => by
    cases List.mem_singleton.1 hx
    rcases a with a | a
    · exact ⟨(kNext, 24), by decide, a⟩
    · exact ⟨(kNum, 40), by decide, a⟩
  have K := (K1.trans (K2.widen (in_ (by decide)))).trans (K3.widen (in_ (by decide)))
  rcases unless_ok h with ⟨-, rfl⟩ | ⟨-, h⟩
  · exact K
  obtain ⟨m6, h, h7⟩ := Res.bind_ok h
  obtain ⟨m5, h, h6⟩ := Res.bind_ok h
  obtain ⟨m4, h4, h5⟩ := Res.bind_ok h
  obtain ⟨-, -, -, K4⟩ := put_word (by decide) K3.flat h4
  obtain ⟨-, -, -, K5⟩ := put_word (by decide) K4.flat h5
  have K6 := called_keeps T hq (W := (quotF.foot).getD []) (by decide +kernel) K5.flat h6
  obtain ⟨-, -, -, K7⟩ := put_word (by decide) K6.flat h7
  refine (((K.trans (K4.widen (in_ (by decide)))).trans (K5.widen (in_ (by decide)))).trans (K6.widen ?_)).trans (K7.widen (in_ (by decide)))
  exact (by decide +kernel : ∀ w ∈ (quotF.foot).getD [], ∃ v ∈ epochsW, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)

/-- **Where the signatures are that the program reads**: in the account at `s`, which is the runtime's record of the instructions of this transaction, that of number `k` is below the instruction count, is one of the Ed25519
program, and has `len` bytes of data at `w` beginning with the count byte `N` (`2 + 14 * N ≤ len`). -/
structure Ed25519At (g : GuestMem) (s k w len N : Nat) : Prop where
  sysvar : ∀ i, i < 4 → wd g (s + aKey + 8 * i) = instructionsKey[i]?
  within : ∃ num : UInt64, g.load .b2 (.ofNat (s + aData)) = some num ∧ k < num.toNat
  entry : ∃ x y : UInt64, g.load .b2 (.ofNat (s + aData + 2 * k + 2)) = some x ∧ g.load .b2 (.ofNat (s + aData + x.toNat)) = some y ∧
    g.load .b2 (.ofNat (s + aData + x.toNat + 2 + 33 * y.toNat + 32)) = some (.ofNat len) ∧ len < 65536 ∧
    w = s + aData + x.toNat + 2 + 33 * y.toNat + 34 ∧
    ∀ i, i < 4 → wd g (s + aData + x.toNat + 2 + 33 * y.toNat + 8 * i) = ed25519Key[i]?
  count : g.load .b1 (.ofNat w) = some (.ofNat N) ∧ N < 256 ∧ 0 < len ∧ 2 + 14 * N ≤ len

/-- What `signatures` writes. -/
def sigsW : List (Nat × Nat) := [(wData, 32), (wCount, 8)]

theorem key_held {r o : Nat} {a : E} {k : List UInt64} (hk : k.length = 4) (h : (isKey r a o k).eval S fs (n + 1) d m = .ok m') : m' = m ∧ ∀ i, i < 4 → ∃ x, (w8 a (o + 8 * i)).val m = some x ∧ k[i]? = some x := by
  obtain ⟨k0, k1, k2, k3, rfl⟩ : ∃ a b c d, k = [a, b, c, d] := by
    match k, hk with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  obtain ⟨u, g1, h⟩ := Res.bind_ok h; obtain ⟨t0, eu⟩ := must_ok g1; rw [eu] at h; clear g1 eu
  obtain ⟨u, g1, h⟩ := Res.bind_ok h; obtain ⟨t1, eu⟩ := must_ok g1; rw [eu] at h; clear g1 eu
  obtain ⟨u, g1, h⟩ := Res.bind_ok h; obtain ⟨t2, eu⟩ := must_ok g1; rw [eu] at h; clear g1 eu
  obtain ⟨t3, eu⟩ := must_ok h
  refine ⟨eu, fun i hi => ?_⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · obtain ⟨x, a, b⟩ := eq_held t0; cases b; exact ⟨_, a, rfl⟩
  · obtain ⟨x, a, b⟩ := eq_held t1; cases b; exact ⟨_, a, rfl⟩
  · obtain ⟨x, a, b⟩ := eq_held t2; cases b; exact ⟨_, a, rfl⟩
  · obtain ⟨x, a, b⟩ := eq_held t3; cases b; exact ⟨_, a, rfl⟩

theorem b1_small (F : Flat g) {a x : UInt64} (h : g.load .b1 a = some x) : x.toNat < 256 := by
  rw [(load_some F h).2]
  show (UInt8.toUInt64 _).toNat < _
  rw [UInt8.toNat_toUInt64]
  exact UInt8.toNat_lt _

set_option maxHeartbeats 800000 in
theorem signatures_ok {s D i : Nat} (F : Flat m) (hs : wd m wSys = some (.ofNat s)) (rs : input ≤ s ∧ s < 2 ^ 40) (hD : wd m dataAt = some (.ofNat D)) (hi : i < 200)
    (h : (Stm.all (signatures i)).eval S fs (n + 1) d m = .ok m') :
    ∃ (k : UInt64) (w : Nat) (len N : UInt64), m.load .b1 (.ofNat (D + i)) = some k ∧ Ed25519At m s k.toNat w len.toNat N.toNat ∧ Keeps sigsW m m' ∧ input ≤ w ∧ w < 2 ^ 41 ∧
      wd m' wData = some (.ofNat w) ∧ wd m' wLen = some (.ofNat len.toNat) ∧ len.toNat < 65536 ∧ wd m' wCount = some N ∧ N.toNat < 256 ∧ wd m' wI = some 0 ∧ wd m' wEntry = some (.ofNat (w + 2)) := by
  have i0 : input = 17179869184 := rfl
  have ak : aKey = 8 := rfl
  have ad : aData = 88 := rfl
  have low : Low sigsW := by decide
  obtain ⟨u, g1, h⟩ := Res.bind_ok h; obtain ⟨eu, sv⟩ := key_held (by decide) g1; rw [eu] at h; clear g1 eu
  obtain ⟨u, g1, h⟩ := Res.bind_ok h; obtain ⟨t, eu⟩ := must_ok g1; rw [eu] at h; clear g1 eu
  obtain ⟨k, num, hk, hnum, hlt⟩ := lt_held t
  rw [show w1 ixd i = .ld .b1 (at_ dataAt) i from rfl, ld_at hD, ofNat_off _ (by omega)] at hk
  have kb := b1_small F hk
  have in_ : ∀ {p : Nat}, (wData ≤ p ∧ p + 8 ≤ wData + 32 ∨ p = wCount) → ∀ x ∈ [(p, 8)], ∃ v ∈ sigsW, v.1 ≤ x.1 ∧ x.1 + x.2 ≤ v.1 + v.2 := fun {p} a x hx => by
    cases List.mem_singleton.1 hx
    rcases a with a | a
    · exact ⟨(wData, 32), by decide, a⟩
    · exact ⟨(wCount, 8), by decide, by simp only; omega⟩
  -- Where the instruction begins.
  have one : (w1 ixd i).val m = some k := by rw [show w1 ixd i = .ld .b1 (at_ dataAt) i from rfl, ld_at hD, ofNat_off _ (by omega)]; exact hk
  have sysd : (at_ wSys + lit aData).val m = some (.ofNat (s + aData)) := by rw [← ofNat_add]; exact val2 (op := .add) ((at_val m wSys).trans hs) rfl
  have hnum_ld : m.load .b2 (.ofNat (s + aData)) = some num := by
    change ((at_ wSys + lit aData).val m).bind (fun y => m.load .b2 (y + off (.ofNat 0))) = some num at hnum
    rwa [sysd, Option.bind_some, ofNat_off _ (by decide), Nat.add_zero] at hnum
  have twice : (E.bin .lsh (w1 ixd i) 1).val m = some (.ofNat (2 * k.toNat)) := by
    refine (val2 (op := .lsh) (b := 1) one rfl).trans (congrArg some (UInt64.toNat_inj.mp ?_))
    show (k <<< ((1 : UInt64) &&& 63)).toNat = _
    rw [UInt64.toNat_shiftLeft, show ((1 : UInt64) &&& 63).toNat % 64 = 1 from by decide, Nat.shiftLeft_eq, lit_toNat (by omega)]; omega
  obtain ⟨m1, h1, h⟩ := Res.bind_ok h
  obtain ⟨p1, v1, w1_, K1⟩ := put_word (by decide) F h1
  obtain ⟨a1, x, b1, hx, rfl⟩ := E.bin_some v1
  rw [sysd] at b1; cases b1
  have hx : m.load .b2 (.ofNat (s + aData + 2 * k.toNat + 2)) = some x := by
    have := (sum_ld sysd twice (o := 2) (by decide) .b2).symm.trans hx
    rwa [lit_toNat (by omega)] at this
  have xb := b2_small F hx
  have w1_ : wd m1 wData = some (.ofNat (s + aData + x.toNat)) := by
    refine w1_.trans (congrArg some (UInt64.toNat_inj.mp ?_))
    show (UInt64.ofNat (s + aData) + x).toNat = _
    rw [UInt64.toNat_add, lit_toNat (by omega), lit_toNat (by omega)]; omega
  have K1 := K1.widen (in_ (by decide))
  -- Its accounts, and then its program.
  obtain ⟨m2, h2, h⟩ := Res.bind_ok h
  obtain ⟨p2, v2, w2_, K2⟩ := put_word (by decide) K1.flat h2
  obtain ⟨a2, b2, c1, c2, rfl⟩ := E.bin_some v2
  obtain ⟨a3, b3, c3, c4, rfl⟩ := E.bin_some c1
  obtain ⟨y, b4, hy, c5, rfl⟩ := E.bin_some c2
  rw [at_val, w1_] at c3; cases c3; cases c4; cases c5
  have hy : m.load .b2 (.ofNat (s + aData + x.toNat)) = some y := by
    rw [show w2 (at_ wData) = .ld .b2 (at_ wData) 0 from rfl, ld_at w1_, ofNat_off _ (by decide), Nat.add_zero, in_load K1 F low (by omega)] at hy; exact hy
  have yb := b2_small F hy
  have w2_ : wd m2 wData = some (.ofNat (s + aData + x.toNat + 2 + 33 * y.toNat)) := by
    refine w2_.trans (congrArg some (UInt64.toNat_inj.mp ?_))
    show (UInt64.ofNat (s + aData + x.toNat) + 2 + y * 33).toNat = _
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, lit_toNat (by omega), lit_toNat (by omega), show (2 : UInt64).toNat = 2 from rfl, show (33 : UInt64).toNat = 33 from rfl]; omega
  have K2 := K1.trans (K2.widen (in_ (by decide)))
  obtain ⟨u, g1, h⟩ := Res.bind_ok h; obtain ⟨eu, pk⟩ := key_held (by decide) g1; rw [eu] at h; clear g1 eu
  obtain ⟨m3, h3, h⟩ := Res.bind_ok h
  obtain ⟨len, v3, w3l, K3⟩ := put_word (by decide) K2.flat h3
  have hlen_ld : m.load .b2 (.ofNat (s + aData + x.toNat + 2 + 33 * y.toNat + 32)) = some len := by
    rw [show w2 (at_ wData) 32 = .ld .b2 (at_ wData) 32 from rfl, ld_at w2_, ofNat_off _ (by decide), in_load K2 F low (by omega)] at v3; exact v3
  have lenb := b2_small F hlen_ld
  have w3_ := (K3.wd K2.flat (p := wData) (by decide) (by decide)).trans w2_
  have K3 := K2.trans (K3.widen (in_ (by decide)))
  obtain ⟨m4, h4, h⟩ := Res.bind_ok h
  obtain ⟨p4, v4, w4_, K4⟩ := put_word (by decide) K3.flat h4
  obtain rfl : p4 = .ofNat (s + aData + x.toNat + 2 + 33 * y.toNat + 34) := by
    have := (val2 (op := .add) (b := 34) ((at_val m3 wData).trans w3_) rfl).symm.trans v4
    rw [← Option.some.inj this]; exact ofNat_add _ 34
  have w4l := (K4.wd K3.flat (p := wLen) (by decide) (by decide)).trans w3l
  have K4 := K3.trans (K4.widen (in_ (by decide)))
  obtain ⟨u, g1, h⟩ := Res.bind_ok h; obtain ⟨t125, eu⟩ := must_ok g1; rw [eu] at h; clear g1 eu
  have len_pos : 0 < len.toNat := by
    obtain ⟨xl, zl, cl1, cl2, hne⟩ := ne_held t125
    rw [at_val, w4l] at cl1; cases cl1; cases cl2
    exact Nat.pos_of_ne_zero fun z => hne (UInt64.toNat_inj.mp z)
  obtain ⟨m5, h5, h⟩ := Res.bind_ok h
  obtain ⟨N, v5, w5, K5⟩ := put_word (by decide) K4.flat h5
  have hN_ld : m.load .b1 (.ofNat (s + aData + x.toNat + 2 + 33 * y.toNat + 34)) = some N := by
    rw [show w1 (at_ wData) = .ld .b1 (at_ wData) 0 from rfl, ld_at w4_, ofNat_off _ (by decide), Nat.add_zero, in_load K4 F low (by omega)] at v5; exact v5
  have Nb := b1_small F hN_ld
  have w5d := (K5.wd K4.flat (p := wData) (by decide) (by decide)).trans w4_
  have w5l := (K5.wd K4.flat (p := wLen) (by decide) (by decide)).trans w4l
  have K5 := K4.trans (K5.widen (in_ (by decide)))
  obtain ⟨u, g1, h⟩ := Res.bind_ok h; obtain ⟨t126, eu⟩ := must_ok g1; rw [eu] at h; clear g1 eu
  have count_fit : 2 + 14 * N.toNat ≤ len.toNat := by
    obtain ⟨x126, y126, c126a, c126b, le126⟩ := le_held t126
    rw [at_val, w5l] at c126b; cases c126b
    obtain ⟨a126, b126, ca126, cb126, rfl⟩ := E.bin_some c126a; cases ca126
    obtain ⟨n126, d126, cn126, cd126, rfl⟩ := E.bin_some cb126; cases cd126
    rw [at_val, w5] at cn126; cases cn126
    have le126 : ((2 : UInt64) + N * (14 : UInt64)).toNat ≤ len.toNat := le126
    rw [UInt64.toNat_add, UInt64.toNat_mul, show (2 : UInt64).toNat = 2 from rfl, show (14 : UInt64).toNat = 14 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at le126
    omega
  obtain ⟨m6, h6, h7⟩ := Res.bind_ok h
  obtain ⟨z, v6, w6, K6⟩ := put_word (by decide) K5.flat h6
  cases v6
  have w6d := (K6.wd K5.flat (p := wData) (by decide) (by decide)).trans w5d
  have w6l := (K6.wd K5.flat (p := wLen) (by decide) (by decide)).trans w5l
  have w6c := (K6.wd K5.flat (p := wCount) (by decide) (by decide)).trans w5
  obtain ⟨q, v7, w7, K7⟩ := put_word (by decide) K6.flat h7
  obtain rfl : q = .ofNat (s + aData + x.toNat + 2 + 33 * y.toNat + 34 + 2) := by
    have := (val2 (op := .add) (b := 2) ((at_val m6 wData).trans w6d) rfl).symm.trans v7
    rw [← Option.some.inj this]; exact ofNat_add _ 2
  have w7l : wd m' wLen = some (.ofNat len.toNat) := by
    rw [UInt64.ofNat_toNat]; exact (K7.wd K6.flat (by decide) (by decide)).trans w6l
  refine ⟨k, s + aData + x.toNat + 2 + 33 * y.toNat + 34, len, N, hk,
    ⟨fun i hi => ?_, ⟨num, hnum_ld, hlt⟩, ⟨x, y, hx, hy, by rwa [UInt64.ofNat_toNat], lenb, rfl, fun i hi => ?_⟩,
      ⟨by rwa [UInt64.ofNat_toNat], Nb, len_pos, count_fit⟩⟩,
    (K5.trans (K6.widen (in_ (by decide)))).trans (K7.widen (in_ (by decide))), by omega, by omega,
    (K7.wd K6.flat (by decide) (by decide)).trans w6d, w7l, lenb,
    (K7.wd K6.flat (by decide) (by decide)).trans w6c, Nb, (K7.wd K6.flat (by decide) (by decide)).trans w6, w7⟩
  · obtain ⟨z, a, b⟩ := sv i hi
    rw [show w8 (at_ wSys) (aKey + 8 * i) = .ld .b8 (at_ wSys) (aKey + 8 * i) from rfl, ld_at hs, ofNat_off _ (by omega), ← Nat.add_assoc] at a
    rw [b]; exact a
  · obtain ⟨z, a, b⟩ := pk i hi
    rw [show w8 (at_ wData) (0 + 8 * i) = .ld .b8 (at_ wData) (0 + 8 * i) from rfl, ld_at w2_, ofNat_off _ (by omega), in_load K2 F low (by omega), Nat.zero_add] at a
    rw [b]; exact a

/-! ## What was read is what was there -/

theorem in_signed {W : List (Nat × Nat)} (K : Keeps W g m) (F : Flat g) (h : Low W) {w len e a f : Nat} (hw : input ≤ w ∧ w < 2 ^ 41) (he : input ≤ e ∧ e < 2 ^ 41 + 1024) (ha : input ≤ a ∧ a < 2 ^ 41) (hf : input ≤ f ∧ f < 2 ^ 41 + 1024)
    (is : SignedBy m w len e a f) : SignedBy g w len e a f := by
  have ew : ∀ {k : Nat}, k < 7 → entryWord m e k = entryWord g e k := fun {k} hk => by unfold entryWord; rw [in_load K F h (by omega)]
  have small : ∀ k, entryWord g e k < 65536 := fun k => by
    unfold entryWord
    cases q : g.load .b2 (.ofNat (e + 2 * k)) with
    | none => decide
    | some x => exact b2_small F q
  have by_ : ∀ {q : Nat}, input ≤ q → q < 2 ^ 42 → bytesAt m (.ofNat q) finalLen = bytesAt g (.ofNat q) finalLen := fun {q} a b =>
    K.bytes (by rw [lit_toNat (by omega)]; exact h.off a) (by rw [lit_toNat (by omega)]; have : finalLen = 120 := rfl; omega)
  have sk : sf sKey = 96 := rfl
  have s2 := small 2; have s4 := small 4
  obtain ⟨⟨h1, h3, h6⟩, ⟨b2, b4⟩, key, long, said⟩ := is
  rw [ew (by decide)] at h1 h3 h6 b2 b4 key long said
  rw [ew (by decide)] at b4
  refine ⟨⟨h1, h3, h6⟩, ⟨b2, b4⟩, ?_, long, ?_⟩
  · rwa [in_dg K h (by omega), in_dg K h (by omega)] at key
  · rwa [by_ (by omega) (by omega), by_ (by omega) (by omega)] at said

theorem in_ed {W : List (Nat × Nat)} (K : Keeps W g m) (F : Flat g) (h : Low W) {s k w len N : Nat} (hs : input ≤ s ∧ s < 2 ^ 40) (hk : k < 256) (is : Ed25519At m s k w len N) : Ed25519At g s k w len N := by
  have i0 : input = 17179869184 := rfl
  have ak : aKey = 8 := rfl
  have ad : aData = 88 := rfl
  obtain ⟨sv, ⟨num, hnum, hlt⟩, ⟨x, y, hx, hy, hlen, lenb, e, pk⟩, ⟨hc, Nb, lpos, fit⟩⟩ := is
  have xb := b2_small K.flat hx
  have yb := b2_small K.flat hy
  have hw : input ≤ w ∧ w < 2 ^ 42 := by subst e; omega
  rw [in_load K F h (by omega)] at hnum hx hy hlen hc
  refine ⟨fun i hi => ?_, ⟨num, hnum, hlt⟩, ⟨x, y, hx, hy, hlen, lenb, e, fun i hi => ?_⟩, ⟨hc, Nb, lpos, fit⟩⟩
  · rw [← sv i hi]; exact (in_load K F h (by omega) .b8).symm
  · rw [← pk i hi]; exact (in_load K F h (by omega) .b8).symm

theorem in_left {W : List (Nat × Nat)} (K : Keeps W g m) (h : Low W) {v : Nat} (hv : input ≤ v ∧ v < 2 ^ 41) (e : UInt64) : leftOf m v e = leftOf g v e := by
  have w : ∀ {q : Nat}, v ≤ q → q < v + 65536 → wAt m (.ofNat q) = wAt g (.ofNat q) := fun a b => in_word K h (by rw [lit_toNat (by omega)]; omega)
  have b1 : sf vEpochs < 32768 := by decide
  have b2 : sf vStaked < 32768 := by decide
  have b3 : sf (vSnaps + 32) < 32768 := by decide
  have b4 : sf vConvicted < 32768 := by decide
  unfold leftOf fw
  rw [w (by omega) (by omega), w (by omega) (by omega), w (by omega) (by omega), w (by omega) (by omega)]

/-! ## The whole -/

/-- The heap after what the walk of the accounts leaves. -/
def later : List (Nat × Nat) := [(slices, input - slices)]
theorem later_low : Low later := by decide

theorem to_later {W : List (Nat × Nat)} (K : Keeps W m m') (h : ∀ x ∈ W, slices ≤ x.1 ∧ x.1 + x.2 ≤ input) : Keeps later m m' :=
  K.widen fun x hx => ⟨_, List.mem_singleton_self _, (h x hx).1, by rw [show slices + (input - slices) = input from by decide]; exact (h x hx).2⟩

/-- **What the certificate of a run was**, by the accounts `A` and the data at `D` of its transaction, before it. -/
structure Certificate (S : Runtime) (g : GuestMem) (c : Nat) (A : Nat → Nat) (D l : Nat) (k w N : Nat) (e : UInt64) : Prop where
  /-- The epoch of the vault's table. -/
  table : e = fw g (A 0) vTableEpoch
  /-- The signatures are those of one Ed25519 instruction of the transaction, each over the statement in the data by the key of the next account. -/
  sigs : ∃ wLen, Ed25519At g (A 1) k w wLen N ∧ ∀ j, j < N → SignedBy g w wLen (w + 2 + 14 * j) (A (j + 2)) (D + 2)
  all : N + 2 = c
  /-- Each account after the second is a staker's of the vault, and signed the statement in the data. -/
  each : ∀ j, j < N → IsStaker S g (A 0) (D + l) (A (j + 2)) ∧ ∃ wLen, Ed25519At g (A 1) k w wLen N ∧ SignedBy g w wLen (w + 2 + 14 * j) (A (j + 2)) (D + 2)
  /-- Their keys ascend, so that nobody is counted twice. -/
  ascend : ∀ j, j + 1 < N → keyAt g (A (j + 2) + sf sKey) < keyAt g (A (j + 3) + sf sKey)
  /-- And they are more than two thirds of what is left. -/
  most : 2 * leftOf g (A 0) e < 3 * ((List.range N).map fun j => counts g e (A (j + 2))).sum

variable {g0 g' : GuestMem} {c D l : Nat} {A L : Nat → Nat}

/-- The functions that `certify` calls, by their numbers. -/
structure Has (fs : List Stm) : Prop where
  quot : fs[fQuot]? = some quotF
  epochs : fs[fEpochs]? = some epochsF
  staker : fs[fStaker]? = some stakerF

theorem live_ok (h : (isLive vlt).eval S fs (n + 1) d m = .ok m') : m' = m := by
  obtain ⟨p, q1, q2⟩ := Res.bind_ok h
  obtain ⟨p1, q3, q4⟩ := Res.bind_ok q1
  obtain ⟨e1, -⟩ := same_words q3; rw [e1] at q4
  obtain ⟨p2, q5, q6⟩ := Res.bind_ok q4
  obtain ⟨-, e2⟩ := must_ok q5; rw [e2] at q6
  obtain ⟨-, e3⟩ := must_ok q6; rw [e3] at q2
  exact (must_ok q2).2

/-- What `follows` writes: the text that it hashes, and the digest. -/
def followsW : List (Nat × Nat) := (follows.foot).getD []

set_option maxHeartbeats 2000000 in
/-- **A run of `CERTIFY` with a statement goes through only with a certificate.** -/
theorem certify_ok (T : Tidy S) (H : Has fs) (B : Began g0 g c A L D l) (data : l ≠ 1) (h : certify.eval S fs (n + 1) d g = .ok g') : l = 2 + finalLen ∧ ∃ k w N e, Certificate S g c A D l k w N e := by
  have i0 : input = 17179869184 := rfl
  have F := B.flat
  have W := B.walked
  have few := W.few
  have hi := W.high; have lw := W.low
  have rA : ∀ i, i < c → input ≤ A i ∧ A i < 2 ^ 40 := fun i hi => by
    have h1 := W.walk.low i hi; have h2 := W.walk.top i hi
    simp only [span] at h2; omega
  have rD : input ≤ D ∧ D < 2 ^ 40 := by omega
  have lo := later_low
  have n1 : (UInt64.ofNat 1).toNat = 1 := rfl
  have n2 : (UInt64.ofNat 2).toNat = 2 := rfl
  -- A word that the walk left, in any later memory.
  have sl : slices = 12884902192 := rfl
  have wk : ∀ {u : GuestMem} {q : Nat} {x : UInt64}, Keeps later g u → q + 8 ≤ slices → wd g q = some x → wd u q = some x := fun K hq e =>
    (K.wd F (by omega) (fun x hx => by cases List.mem_singleton.1 hx; exact .inl hq)).trans e
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; obtain ⟨t0, eu⟩ := must_ok h1; rw [eu] at h; clear h1 eu
  have c1 : 0 < c := by
    obtain ⟨x, y, a1, a2, le⟩ := le_held t0
    cases a1; rw [at_val, W.count] at a2; cases a2
    rw [n1, lit_toNat (by omega)] at le; exact le
  have r0 := rA 0 c1
  obtain ⟨m1, h1, h⟩ := Res.bind_ok h
  obtain ⟨x1, v1, w1_, K1⟩ := put_word (by decide) F h1
  rw [show acct 0 = at_ (table + 8 * 0) from rfl, at_val, W.walk.table 0 c1] at v1; cases v1
  have G1 : Keeps later g m1 := to_later K1 (by decide)
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; have eu := live_ok h1; rw [eu] at h; clear h1 eu
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; obtain ⟨-, eu⟩ := must_ok h1; rw [eu] at h; clear h1 eu
  obtain ⟨m2, h2, h⟩ := Res.bind_ok h
  have K2 : Keeps epochsW m1 m2 := by
    change (if d < 63 then match fs[fEpochs]? with | some b => b.eval S fs n (d + 1) m1 | none => Res.no else .no) = _ at h2
    rw [H.epochs] at h2
    split at h2
    · cases n with
      | zero => cases h2
      | succ n => exact epochs_keeps T H.quot K1.flat h2
    · cases h2
  have G2 := G1.trans (to_later K2 (by decide))
  have v2 : wd m2 kVault = some (.ofNat (A 0)) := (K2.wd K1.flat (by decide) (by decide)).trans w1_
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; obtain ⟨-, eu⟩ := must_ok h1; rw [eu] at h; clear h1 eu
  obtain ⟨m3, h3, h⟩ := Res.bind_ok h
  obtain ⟨x3, -, -, K3⟩ := put_word (by decide) K2.flat h3
  have G3 := G2.trans (to_later K3 (by decide))
  have v3 : wd m3 kVault = some (.ofNat (A 0)) := (K3.wd K2.flat (by decide) (by decide)).trans v2
  obtain ⟨m4, h4, h⟩ := Res.bind_ok h
  obtain ⟨e, ve, w4, K4⟩ := put_word (by decide) K3.flat h4
  have G4 := G3.trans (to_later K4 (by decide))
  have v4 : wd m4 kVault = some (.ofNat (A 0)) := (K4.wd K3.flat (by decide) (by decide)).trans v3
  have et : e = fw g (A 0) vTableEpoch := by
    rw [show field vlt vTableEpoch = .ld .b8 (at_ kVault) (sf vTableEpoch) from rfl, ld_at v3, ofNat_off _ (by decide), in_load G3 F lo (by have : sf vTableEpoch < 32768 := by decide
                                                                                                                                            omega)] at ve
    exact (wAt_load F ve).symm
  -- There is data.
  have lx : ∀ {u : GuestMem}, Keeps later g u → ixl.val u = some (.ofNat l) := fun K => (at_val _ _).trans (wk K (by decide) W.long)
  obtain ⟨u, h1, h⟩ := Res.bind_ok h
  have eu : u = m4 := by
    rcases unless_ok h1 with ⟨-, e⟩ | ⟨t, -⟩
    · exact e
    · obtain ⟨x, a1, a2⟩ := ne_false t
      rw [lx G4] at a1; cases a1
      have := congrArg UInt64.toNat (Option.some.inj a2)
      rw [n1, lit_toNat (by omega)] at this
      exact absurd this.symm data
  rw [eu] at h; clear h1 eu
  rcases unless_ok h with ⟨t, -⟩ | ⟨-, h⟩
  · obtain ⟨x, a1, a2⟩ := eq_held t
    rw [lx G4] at a1; cases a1
    have := congrArg UInt64.toNat (Option.some.inj a2)
    rw [n1, lit_toNat (by omega)] at this
    exact absurd this.symm data
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; obtain ⟨t2, eu⟩ := must_ok h1; rw [eu] at h; clear h1 eu
  have c2 : 1 < c := by
    obtain ⟨x, y, a1, a2, le⟩ := le_held t2
    cases a1; rw [at_val, wk G4 (by decide) W.count] at a2; cases a2
    rw [n2, lit_toNat (by omega)] at le; exact le
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; obtain ⟨tl, eu⟩ := must_ok h1; rw [eu] at h; clear h1 eu
  have long : l = 2 + finalLen := by
    obtain ⟨x, a1, a2⟩ := eq_held tl
    rw [lx G4] at a1; cases a1
    have := congrArg UInt64.toNat (Option.some.inj a2)
    rw [show (UInt64.ofNat (2 + finalLen)).toNat = 2 + finalLen from rfl, lit_toNat (by omega)] at this
    exact this.symm
  refine ⟨long, ?_⟩
  obtain ⟨m5, h5, h⟩ := Res.bind_ok h
  have K5 : Keeps followsW m4 m5 := foot_keeps (fs := fs) T (n + 1) d follows followsW (by decide +kernel) m4 m5 K4.flat h5
  have G5 := G4.trans (to_later K5 (by decide +kernel))
  have v5 : wd m5 kVault = some (.ofNat (A 0)) := (K5.wd K4.flat (by decide) (by decide +kernel)).trans v4
  have t5 : wd m5 kTable = some e := (K5.wd K4.flat (by decide) (by decide +kernel)).trans w4
  -- What is left of the table.
  obtain ⟨m6, h6, h⟩ := Res.bind_ok h
  obtain ⟨K6, ⟨lf, w6, left⟩, -⟩ := left_ok K5.flat v5 ⟨r0.1, by omega⟩ t5 h6
  have G6 := G5.trans (to_later K6 (by decide))
  rw [in_left G5 lo ⟨r0.1, by omega⟩] at left
  have v6 : wd m6 kVault = some (.ofNat (A 0)) := (K6.wd K5.flat (by decide) (by decide)).trans v5
  have t6 : wd m6 kTable = some e := (K6.wd K5.flat (by decide) (by decide)).trans t5
  -- The signatures.
  obtain ⟨m7, h7, h⟩ := Res.bind_ok h
  obtain ⟨x7, a7, w7, K7⟩ := put_word (by decide) K6.flat h7
  rw [show acct 1 = at_ (table + 8 * 1) from rfl, at_val, wk G6 (by decide) (W.walk.table 1 c2)] at a7; cases a7
  have G7 := G6.trans (to_later K7 (by decide))
  obtain ⟨m8, h8, h⟩ := Res.bind_ok h
  obtain ⟨k, w, len, N, hk, ed, K8, wl, wh, w8a, w8len, lenb, w8b, Nb, w8c, w8d⟩ := signatures_ok K7.flat w7 (rA 1 c2) (wk G7 (by decide) W.data) (by decide) h8
  have ed := in_ed G7 F lo (rA 1 c2) (b1_small K7.flat hk) ed
  have G8 := G7.trans (to_later K8 (by decide))
  have on8 : ∀ {q : Nat} {x : UInt64}, q < 2 ^ 40 → Off [(wSys, 8)] q 8 → Off sigsW q 8 → wd m6 q = some x → wd m8 q = some x := fun hq o1 o2 e =>
    (K8.wd K7.flat (by omega) o2).trans ((K7.wd K6.flat (by omega) o1).trans e)
  have v8 := on8 (by decide) (by decide) (by decide) v6
  have t8 := on8 (by decide) (by decide) (by decide) t6
  have l8 := on8 (by decide) (by decide) (by decide) w6
  obtain ⟨m9, h9, h⟩ := Res.bind_ok h
  obtain ⟨x9, a9, w9, K9⟩ := put_word (by decide) K8.flat h9
  cases a9
  obtain ⟨m10, h10, h⟩ := Res.bind_ok h
  obtain ⟨x10, a10, w10, K10⟩ := put_word (by decide) K9.flat h10
  cases a10
  have G10 := (G8.trans (to_later K9 (by decide))).trans (to_later K10 (by decide))
  have on10 : ∀ {q : Nat} {x : UInt64}, q < 2 ^ 40 → Off [(kSigned, 8)] q 8 → Off [(kPrev, 8)] q 8 → wd m8 q = some x → wd m10 q = some x := fun hq o1 o2 e =>
    (K10.wd K9.flat (by omega) o2).trans ((K9.wd K8.flat (by omega) o1).trans e)
  have Z : Laid m10 c A (A 0) (D + l) D w len.toNat e := ⟨K10.flat, few, wk G10 (by decide) W.count, fun i hi => wk G10 (by have : table = 12884901920 := rfl; omega) (W.walk.table i hi), rA, ⟨on10 (by decide) (by decide) (by decide) v8, r0.1, by omega⟩,
    ⟨wk G10 (by decide) W.prog, by omega, by omega⟩, ⟨wk G10 (by decide) W.data, rD.1, by omega⟩, ⟨on10 (by decide) (by decide) (by decide) w8a, on10 (by decide) (by decide) (by decide) w8len, lenb, wl, wh⟩, on10 (by decide) (by decide) (by decide) t8⟩
  have I0 : Counted S m10 m10 c A (A 0) (D + l) D w len.toNat e 0 := ⟨.refl K10.flat, on10 (by decide) (by decide) (by decide) w8c, on10 (by decide) (by decide) (by decide) w8d, .inl rfl,
    ⟨0, (K10.wd K9.flat (by decide) (by decide)).trans w9, rfl⟩, w10, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have many : wd m10 wCount = some (.ofNat N.toNat) := by rw [UInt64.ofNat_toNat]; exact on10 (by decide) (by decide) (by decide) w8b
  obtain ⟨m11, h11, h⟩ := Res.bind_ok h
  have I : Counted S m10 m11 c A (A 0) (D + l) D w len.toNat e N.toNat := by
    rcases unless_ok h11 with ⟨t, e'⟩ | ⟨t, h11⟩
    · obtain ⟨x, a1, a2⟩ := eq_held t
      rw [at_val, many] at a1
      have := congrArg UInt64.toNat (Option.some.inj (a1.trans a2.symm))
      rw [lit_toNat (by omega)] at this
      rw [e', show N.toNat = 0 from this]; exact I0
    · obtain ⟨x, y, a1, a2, ne⟩ := eq_false t
      rw [at_val, many] at a1; cases a1; cases a2
      refine signed_all T H.staker Z (by omega) many _ _ 0 ?_ I0 h11
      refine Nat.pos_of_ne_zero fun z => ne ?_
      rw [z]
  have Gs := G10.trans (to_later I.keeps (by decide))
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; obtain ⟨tc, eu⟩ := must_ok h1; rw [eu] at h; clear h1 eu
  have all : N.toNat + 2 = c := by
    obtain ⟨x, a1, a2⟩ := eq_held tc
    have := (val2 (op := .add) (b := 2) ((at_val m11 wCount).trans ((I.keeps.wd K10.flat (by decide) (by decide)).trans many)) rfl).symm.trans a1
    rw [at_val, wk Gs (by decide) W.count] at a2; cases a2
    have := congrArg UInt64.toNat (Option.some.inj this)
    rw [show Bop.val .add (UInt64.ofNat N.toNat) (UInt64.ofNat 2) = UInt64.ofNat (N.toNat + 2) from ofNat_add _ _, lit_toNat (by omega), lit_toNat (by omega)] at this
    exact this
  obtain ⟨s, hs, sum⟩ := I.signed
  obtain ⟨m12, h12, -⟩ := Res.bind_ok h
  have l11 : wd m11 kLeft = some lf := (I.keeps.wd K10.flat (by decide) (by decide)).trans (on10 (by decide) (by decide) (by decide) l8)
  have most := (two_thirds_ok ((at_val m11 kLeft).trans l11) ((at_val m11 kSigned).trans hs) I.keeps.flat h12).1
  refine ⟨k.toNat, w, N.toNat, e, et, ⟨len.toNat, ed, fun j hj => ?_⟩, all, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · have ra := rA (j + 2) (by omega)
    exact in_signed G10 F lo ⟨wl, wh⟩ ⟨by omega, by omega⟩ ⟨ra.1, by omega⟩ ⟨by omega, by omega⟩ (I.each j hj).2
  · have ra := rA (j + 2) (by omega)
    obtain ⟨a, b⟩ := I.each j hj
    exact ⟨in_staker G10 F lo ⟨r0.1, by omega⟩ ⟨by omega, by omega⟩ ⟨ra.1, by omega⟩ a, len.toNat, ed, in_signed G10 F lo ⟨wl, wh⟩ ⟨by omega, by omega⟩ ⟨ra.1, by omega⟩ ⟨by omega, by omega⟩ b⟩
  · have ra := rA (j + 2) (by omega); have rb := rA (j + 3) (by omega)
    have sk : sf sKey = 96 := rfl
    have := I.ascend j hj
    rwa [in_key G10 lo ⟨by omega, by omega⟩, in_key G10 lo ⟨by omega, by omega⟩] at this
  · rw [← left]
    have : (List.range N.toNat).map (fun j => counts g e (A (j + 2))) = (List.range N.toNat).map fun j => counts m10 e (A (j + 2)) := List.map_congr_left fun j hj => by
      have ra := rA (j + 2) (by have := List.mem_range.1 hj; omega)
      exact (in_counts G10 F lo ⟨ra.1, by omega⟩ e).symm
    rw [this, ← sum]; exact most

/-- The program has them there. -/
theorem has_statements : Has statements := ⟨rfl, rfl, rfl⟩

/-- **A success of the emitted file that is a `CERTIFY` with a statement had a certificate**, whoever sent it with whatever accounts. -/
theorem vault_certifies (T : Tidy' S) {out : Assembled} (b : build = .ok out) {h : SyscallHandler} (hS : Answers h S) {vm v : VmState} (E : Entry vm) (F : Flat vm.mem) {k : Nat} (e : Accepts out.prog h k vm v) :
    ∃ g c A L D l, Began vm.mem g c A L D l ∧ ((at_ tagAt).val g = some (.ofNat opCertify) → l ≠ 1 → l = 2 + finalLen ∧ ∃ i w N e, Certificate S g c A D l i w N e) := by
  obtain ⟨n, m, c, A, L, D, l, B, x, hx, t, m', r, -⟩ := vault_began b hS E F e
  refine ⟨m, c, A, L, D, l, B, fun is data => ?_⟩
  cases n with
  | zero => cases r
  | succ n =>
    obtain rfl : x = (opCertify, certify) := by
      have small : ∀ y ∈ handlers, y.1 < 256 := fun y hy => of_decide_eq_true (List.all_eq_true.mp (by decide : handlers.all (fun y => decide (y.1 < 256)) = true) y hy)
      have e1 : x.1 = opCertify := by
        have := congrArg UInt64.toNat (Option.some.inj (t.symm.trans is))
        rwa [lit_toNat (by have := small x hx; omega), lit_toNat (by decide)] at this
      have one : handlers.all (fun y => y.1 != opCertify || decide (y.2 = certify)) = true := by decide +kernel
      have := List.all_eq_true.mp one x hx
      simp only [e1, bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at this
      exact Prod.ext e1 this
    exact certify_ok T.tidy has_statements B data r

#assert_std_axioms left_ok epochs_keeps signatures_ok certify_ok vault_certifies
end
end SolanaLift.Vault.Stakers
