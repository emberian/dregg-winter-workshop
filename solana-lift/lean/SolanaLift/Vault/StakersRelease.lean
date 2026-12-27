-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.StakersCertify
import SolanaLift.Vault.InputOf
import SolanaLift.Vault.OneRuntime

/-!
# A staker's stake is released only after its slot

`release_ok`: whenever `Stakers.release` succeeds on a walked input under a `Tidy` runtime,
the instruction has at least seven accounts and a 1-byte payload, account 1 is a vault of this
program, account 2 is a genuine unconvicted staker record of that vault matching the staker,
payout and bonds accounts, there is unbonding stake to pay out (or zero bonded stake to close),
and the record's `sRelease` slot is **strictly less** than the slot reported by the runtime
clock (`rel.toNat < now`).

* `release_after_slot_on_chain`: specialization to `OneRuntime`'s `Chain.run`, pinning `now = ch.slot.toNat`.
* `release_refuses_at_slot`: at the exact boundary `sRelease = now`, `release` cannot succeed.
* `vault_releases`: lifted through `vault_ran` to the deployed sBPF binary (`build = .ok out`).
* `release_example`: concrete runtime, serialized 7-account transaction, and `release.eval`
  execution satisfying every hypothesis of `release_ok` (releasing 500 unbonding stake at slot 100 > 99).
-/

namespace SolanaLift.Vault.Stakers
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Life SealedQueue PanZk.Zkvm.SolanaSquared.Book
open SolanaLift.Vault.Crossing (sf apart)

set_option autoImplicit false

/-! ## Footprint with known function-call footprints -/

/-- Footprint of a statement when called functions have known constant footprints `calls`. -/
def footWith (calls : Nat → Option (List (Nat × Nat))) : Stm → Option (List (Nat × Nat))
  | .skip | .refuse _ => some []
  | .st w a o _ => a.const?.map fun a => [((a + off (.ofNat o)).toNat, size w)]
  | .sys name args => (outArgs name).bind fun l =>
    if l.all fun (i, _) => ((args[i]?).bind fun e => e.const?).isSome then
      some (l.map fun (i, n) => ((((args[i]?).bind fun e => e.const?).getD 0).toNat, n))
    else none
  | .seq a b | .ite _ a b => (footWith calls a).bind fun x => (footWith calls b).map (x ++ ·)
  | .unless _ s | .loop s _ => footWith calls s
  | .call f => calls f
  | .raw _ | .ask .. => none

section
variable {S : Runtime} {fs : List Stm}

theorem footWith_keeps (T : Tidy S) (calls : Nat → Option (List (Nat × Nat)))
    (hcalls : ∀ f W n d g g', calls f = some W → Flat g → (Stm.call f).eval S fs n d g = .ok g' → Keeps W g g') :
    ∀ (n d : Nat) (s : Stm) (W : List (Nat × Nat)), footWith calls s = some W → ∀ g g', Flat g → s.eval S fs n d g = .ok g' → Keeps W g g'
  | 0, _, _, _, _, _, _, _, h => by cases h
  | n + 1, d, s, W, hW, g, g', F, h => by
    have again := footWith_keeps T calls hcalls n d
    change s.evalWith S fs (Stm.eval S fs n) d g = .ok g' at h
    induction s generalizing W g g' with
    | skip => cases h; exact .refl F
    | refuse => cases h
    | raw | ask => cases hW
    | call f => exact hcalls f W (n + 1) d g g' hW F h
    | st w a o v =>
      simp only [footWith, Option.map_eq_some_iff] at hW
      obtain ⟨x, hx, rfl⟩ := hW
      have h := Res.of_ok h
      simp only [E.const_val hx, Option.bind_some, Option.bind_eq_some_iff] at h
      obtain ⟨y, _, h⟩ := h
      exact store_keeps F h
    | sys name args =>
      have h := Res.of_ok h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨vs, hv, ⟨r, m⟩, hs, h⟩ := h
      dsimp only at h
      split at h
      · cases h
        simp only [footWith, Option.bind_eq_some_iff] at hW
        obtain ⟨l, hl, hW⟩ := hW
        split at hW
        · rename_i all
          cases hW
          have k := T name vs l g r _ F hl hs
          have e : (l.map fun x : Nat × Nat => ((((args[x.1]?).bind fun e => e.const?).getD 0).toNat, x.2)) =
              l.map fun x => ((vs.getD x.1 0).toNat, x.2) := by
            refine List.map_congr_left fun x hx => ?_
            obtain ⟨i, len⟩ := x
            have := List.all_eq_true.mp all _ hx
            simp only [Option.isSome_iff_exists, Option.bind_eq_some_iff] at this
            obtain ⟨v, e, he, hc⟩ := this
            simp only [he, Option.bind_some, hc, Option.getD_some, List.getD_eq_getElem?_getD, vals_const hv i e v he hc]
          exact e ▸ k
        · cases hW
      · cases h
    | seq a b iha ihb =>
      simp only [footWith, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hW
      obtain ⟨x, hx, y, hy, rfl⟩ := hW
      obtain ⟨m, h1, h2⟩ := Res.bind_ok h
      have k := iha x hx g m F h1
      exact (k.mono fun w hw => List.mem_append_left _ hw).trans ((ihb y hy m g' k.flat h2).mono fun w hw => List.mem_append_right _ hw)
    | «unless» t s ih =>
      simp only [Stm.evalWith] at h
      split at h
      · cases h
      · cases h; exact .refl F
      · exact ih W hW g g' F h
    | ite t a b iha ihb =>
      simp only [footWith, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hW
      obtain ⟨x, hx, y, hy, rfl⟩ := hW
      simp only [Stm.evalWith] at h
      split at h
      · cases h
      · exact (iha x hx g g' F h).mono fun w hw => List.mem_append_left _ hw
      · exact (ihb y hy g g' F h).mono fun w hw => List.mem_append_right _ hw
    | loop s t ih =>
      obtain ⟨m, h1, h2⟩ := Res.bind_ok h
      have k := ih W hW g m F h1
      split at h2
      · cases h2
      · exact k.trans (again (.loop s t) W hW m g' k.flat h2)
      · cases h2; exact k

/-! ## What `clearF` and pure checks leave alone -/

def clearCalls (f : Nat) : Option (List (Nat × Nat)) := if f = fOwed then owedF.foot else none
def clearW : List (Nat × Nat) := (footWith clearCalls clearF).getD []

theorem clearF_foot : footWith clearCalls clearF = some clearW := by decide +kernel

theorem clear_keeps (T : Tidy S) (ho : fs[fOwed]? = some owedF) {n d : Nat} {m m' : GuestMem}
    (F : Flat m) (h : clearF.eval S fs (n + 1) d m = .ok m') : Keeps clearW m m' :=
  footWith_keeps T clearCalls (fun f W k d' g g' hf Fg hc => by
    unfold clearCalls at hf
    split at hf
    · rename_i ef; subst ef
      cases k with
      | zero => cases hc
      | succ k => exact called_keeps T ho hf Fg hc
    · cases hf) (n + 1) d clearF clearW clearF_foot m m' F h

theorem apart_eq {r n d : Nat} : ∀ {ps : List (Nat × Nat)} {m m' : GuestMem}, (apart r ps).eval S fs (n + 1) d m = .ok m' → m' = m
  | [], _, _, h => by cases h; rfl
  | [(_, _)], _, _, h => (must_ok h).2
  | (_, _) :: p :: ps, _, _, h => by
    obtain ⟨u, h1, h2⟩ := Res.bind_ok h
    rw [(must_ok h1).2] at h2
    exact apart_eq h2

theorem notOurs_eq {r n d : Nat} {a : E} {m m' : GuestMem} (h : (notOurs r a).eval S fs (n + 1) d m = .ok m') : m' = m := by
  obtain ⟨u, h1, h2⟩ := Res.bind_ok h
  rw [foot_keeps_nothing h1] at h2
  exact foot_keeps_nothing h2

/-! ## What a `RELEASE` that went through had -/

/-- **What a `RELEASE` that went through had**: at least seven accounts, a 1-byte instruction,
a vault of this program at account 1, a genuine staker record of that vault at account 2 that is
not convicted, matching staker/payout/bonds accounts, unbonding stake to pay out (or zero bonded
stake to close), and a release slot **strictly less** than the slot reported by the runtime clock. -/
structure Released (S : Runtime) (g : GuestMem) (c : Nat) (A : Nat → Nat) (D l : Nat) : Prop where
  accounts : 7 ≤ c
  dataLen : l = 1
  vault : (∀ j, j < 4 → ∃ x, wd g (A 1 + (aOwner + 8 * j)) = some x ∧ wd g (D + l + 8 * j) = some x) ∧
    wd g (A 1 + aLen) = some (.ofNat vaultLen) ∧ wd g (A 1 + aData) = some (word "SSQVAULT")
  staker : IsStaker S g (A 1) (D + l) (A 2)
  ownerKey : ∀ j, j < 4 → ∃ x, wd g (A 2 + (sf sKey + 8 * j)) = some x ∧ wd g (A 0 + (aKey + 8 * j)) = some x
  payoutKey : ∀ j, j < 4 → ∃ x, wd g (A 2 + (sf sPayout + 8 * j)) = some x ∧ wd g (A 3 + (aKey + 8 * j)) = some x
  bondsKey : ∀ j, j < 4 → ∃ x, wd g (A 4 + (aKey + 8 * j)) = some x ∧ wd g (A 1 + (sf vBond + 8 * j)) = some x
  notConvicted : g.load .b1 (.ofNat (A 2 + sf sConvicted)) = some 0
  work : ∃ amt : UInt64, wd g (A 2 + sf sUnbonding) = some amt ∧ (amt ≠ 0 ∨ wd g (A 2 + sf sBonded) = some 0)
  afterSlot : ∃ (rel : UInt64) (now : Nat), wd g (A 2 + sf sRelease) = some rel ∧ Clock S now ∧ rel.toNat < now

/-- Heap ranges that `release` writes before its `must 758` clock check, excluding `kVault` and `kRecord`. -/
def relPrefixW : List (Nat × Nat) := [(kAcc, 8), (kAmount, 8), (clockAt, 40)] ++ stakerOuts ++ clearW

theorem relPrefixW_spares_vlt : Spares relPrefixW kVault := by decide +kernel
theorem relPrefixW_spares_rec : Spares relPrefixW kRecord := by decide +kernel
theorem relPrefixW_later : ∀ x ∈ relPrefixW, slices ≤ x.1 ∧ x.1 + x.2 ≤ input := by decide +kernel

/-- **A stake is paid back only strictly after its release slot** (`Stakers.release`). -/
theorem release_ok {g0 g g' : GuestMem} {c D l n d : Nat} {A L : Nat → Nat}
    (T : Tidy S) (B : Began g0 g c A L D l)
    (h : release.eval S statements (n + 1) d g = .ok g') :
    Released S g c A D l := by
  have i0 : input = 17179869184 := rfl
  have sl : slices = 12884902192 := rfl
  have F := B.flat
  have W := B.walked
  have few := W.few
  have hi := W.high; have lw := W.low
  have rA : ∀ i, i < c → input ≤ A i ∧ A i < 2 ^ 40 := fun i hi => by
    have h1 := W.walk.low i hi; have h2 := W.walk.top i hi
    simp only [span] at h2; omega
  have lo := later_low
  have wk : ∀ {u : GuestMem} {q : Nat} {x : UInt64}, Keeps later g u → q + 8 ≤ slices → wd g q = some x → wd u q = some x := fun K hq e =>
    (K.wd F (by omega) (fun x hx => by cases List.mem_singleton.1 hx; exact .inl hq)).trans e
  -- 1. `must 750 (le 7 (at_ countAt))`
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; obtain ⟨t750, eu⟩ := must_ok h1; rw [eu] at h; clear h1 eu
  have c7 : 7 ≤ c := by
    obtain ⟨x, y, a1, a2, le⟩ := le_held t750
    cases a1; rw [at_val, W.count] at a2; cases a2
    rw [show (UInt64.ofNat 7).toNat = 7 from rfl, lit_toNat (by omega)] at le; exact le
  have r0 := rA 0 (by omega); have r1 := rA 1 (by omega); have r2 := rA 2 (by omega)
  have r3 := rA 3 (by omega); have r4 := rA 4 (by omega)
  -- 2. `apart 752 releaseApart`
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; rw [apart_eq h1] at h; clear h1
  -- 3. `must 751 (eq ixl 1)`
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; obtain ⟨t751, eu⟩ := must_ok h1; rw [eu] at h; clear h1 eu
  have hl : l = 1 := by
    obtain ⟨x, a1, a2⟩ := eq_held t751
    rw [show ixl = at_ lenAt from rfl, at_val, W.long] at a1; cases a1
    have e := congrArg UInt64.toNat (Option.some.inj a2)
    rw [show (UInt64.ofNat 1).toNat = 1 from rfl, lit_toNat (by omega)] at e
    exact e.symm
  -- 4. `put kVault (acct 1)`
  obtain ⟨m4, h4, h⟩ := Res.bind_ok h
  obtain ⟨x4, v4, w4, K4⟩ := put_word (by decide) F h4
  rw [show acct 1 = at_ (table + 8 * 1) from rfl, at_val, W.walk.table 1 (by omega)] at v4; cases v4
  have G4 : Keeps later g m4 := to_later K4 (by decide)
  -- 5. `put kRecord (acct 2)`
  obtain ⟨m5, h5, h⟩ := Res.bind_ok h
  obtain ⟨x5, v5, w5, K5⟩ := put_word (by decide) K4.flat h5
  rw [show acct 2 = at_ (table + 8 * 2) from rfl, at_val, wk G4 (by decide) (W.walk.table 2 (by omega))] at v5; cases v5
  have G5 : Keeps later g m5 := G4.trans (to_later K5 (by decide))
  have vlt5 : wd m5 kVault = some (.ofNat (A 1)) := (K5.wd K4.flat (by decide) (by decide)).trans w4
  have rec5 : wd m5 kRecord = some (.ofNat (A 2)) := w5
  have pid5 : wd m5 idAt = some (.ofNat (D + l)) := wk G5 (by decide) W.prog
  -- 6. `isVault vlt`
  obtain ⟨u, h6, h⟩ := Res.bind_ok h
  obtain ⟨u1, h6a, h6bc⟩ := Res.bind_ok h6
  obtain ⟨eu1, hown⟩ := same_words h6a; rw [eu1] at h6bc; clear h6a eu1
  obtain ⟨u2, h6b, h6c⟩ := Res.bind_ok h6bc
  obtain ⟨t11, eu2⟩ := must_ok h6b; rw [eu2] at h6c; clear h6b eu2
  obtain ⟨t12, eu3⟩ := must_ok h6c; rw [eu3] at h; clear h6c eu3
  have hvault : (∀ j, j < 4 → ∃ x, wd g (A 1 + (aOwner + 8 * j)) = some x ∧ wd g (D + l + 8 * j) = some x) ∧
      wd g (A 1 + aLen) = some (.ofNat vaultLen) ∧ wd g (A 1 + aData) = some (word "SSQVAULT") := by
    refine ⟨fun j hj => ?_, ?_, ?_⟩
    · obtain ⟨x, a1, a2⟩ := hown j hj
      rw [show w8 vlt (aOwner + 8 * j) = .ld .b8 (at_ kVault) (aOwner + 8 * j) from rfl,
        ld_at vlt5, ofNat_off _ (by have : aOwner = 40 := rfl; omega), in_load G5 F lo (by have : aOwner = 40 := rfl; omega)] at a1
      rw [show w8 pid (0 + 8 * j) = .ld .b8 (at_ idAt) (0 + 8 * j) from rfl,
        ld_at pid5, ofNat_off _ (by omega), Nat.zero_add, in_load G5 F lo (by omega)] at a2
      exact ⟨x, a1, a2⟩
    · obtain ⟨x, a1, a2⟩ := eq_held t11; cases a2
      rw [show w8 vlt aLen = .ld .b8 (at_ kVault) aLen from rfl,
        ld_at vlt5, ofNat_off _ (by decide), in_load G5 F lo (by have : aLen = 80 := rfl; omega)] at a1
      exact a1
    · obtain ⟨x, a1, a2⟩ := eq_held t12; cases a2
      rw [show w8 vlt aData = .ld .b8 (at_ kVault) aData from rfl,
        ld_at vlt5, ofNat_off _ (by decide), in_load G5 F lo (by have : aData = 88 := rfl; omega)] at a1
      exact a1
  -- 7-8. `notOurs 749 (acct 3)`, `notOurs 749 (acct 4)`
  obtain ⟨u, h7, h⟩ := Res.bind_ok h; rw [notOurs_eq h7] at h; clear h7
  obtain ⟨u, h8, h⟩ := Res.bind_ok h; rw [notOurs_eq h8] at h; clear h8
  -- 9. `isStaker rec_`
  obtain ⟨m9, h9, h⟩ := Res.bind_ok h
  obtain ⟨m9a, h9a, h9b⟩ := Res.bind_ok h9
  obtain ⟨x9a, v9a, w9a, K9a⟩ := put_word (by decide) K5.flat h9a
  rw [show rec_ = at_ kRecord from rfl, at_val, rec5] at v9a; cases v9a
  have vlt9a : wd m9a kVault = some (.ofNat (A 1)) := (K9a.wd K5.flat (by decide) (by decide)).trans vlt5
  have pid9a : wd m9a idAt = some (.ofNat (D + l)) := (K9a.wd K5.flat (by decide) (by decide)).trans pid5
  obtain ⟨st9, K9b⟩ : IsStaker S m9a (A 1) (D + l) (A 2) ∧ Keeps stakerOuts m9a m9 := by
    have h9b := called_ok (b := stakerF) rfl h9b
    cases n with
    | zero => cases h9b
    | succ n => exact staker_ok T K9a.flat w9a vlt9a pid9a ⟨r2.1, by omega⟩ ⟨r1.1, by omega⟩ ⟨by omega, by omega⟩ h9b
  have K59 : Keeps relPrefixW m5 m9 :=
    (K9a.mono (by simp [relPrefixW])).trans (K9b.mono fun x hx => List.mem_append_left _ (List.mem_append_right _ hx))
  have G9a : Keeps later g m9a := G5.trans (to_later K9a (by decide))
  have hstaker : IsStaker S g (A 1) (D + l) (A 2) :=
    in_staker G9a F lo ⟨r1.1, by omega⟩ ⟨by omega, by omega⟩ ⟨r2.1, by omega⟩ st9
  -- 10. `.call fClear`
  obtain ⟨m10, h10, h⟩ := Res.bind_ok h
  have K910 : Keeps clearW m9 m10 := by
    have h10 := called_ok (b := clearF) rfl h10
    cases n with
    | zero => cases h10
    | succ n => exact clear_keeps T (fs := statements) rfl K9b.flat h10
  have K510 : Keeps relPrefixW m5 m10 := K59.trans (K910.mono fun x hx => List.mem_append_right _ hx)
  have G10 : Keeps later g m10 := G5.trans (to_later K510 relPrefixW_later)
  have rec10 : wd m10 kRecord = some (.ofNat (A 2)) :=
    (K510.wd K5.flat (by decide) fun x hx => by have := (relPrefixW_spares_rec x hx).2; omega).trans rec5
  have vlt10 : wd m10 kVault = some (.ofNat (A 1)) :=
    (K510.wd K5.flat (by decide) fun x hx => by have := (relPrefixW_spares_vlt x hx).2; omega).trans vlt5
  -- 11. `same 753 32 rec_ (acct 0) (sf sKey) aKey`
  obtain ⟨u, h11, h⟩ := Res.bind_ok h; obtain ⟨eu, hs11⟩ := same_words h11; rw [eu] at h; clear h11 eu
  have howner : ∀ j, j < 4 → ∃ x, wd g (A 2 + (sf sKey + 8 * j)) = some x ∧ wd g (A 0 + (aKey + 8 * j)) = some x := fun j hj => by
    obtain ⟨x, a1, a2⟩ := hs11 j hj
    have t0 : wd m10 (table + 8 * 0) = some (.ofNat (A 0)) := wk G10 (by decide) (W.walk.table 0 (by omega))
    rw [show w8 rec_ (sf sKey + 8 * j) = .ld .b8 (at_ kRecord) (sf sKey + 8 * j) from rfl,
      ld_at rec10, ofNat_off _ (by have : sf sKey = 96 := rfl; omega), in_load G10 F lo (by have : sf sKey = 96 := rfl; omega)] at a1
    rw [show w8 (acct 0) (aKey + 8 * j) = .ld .b8 (at_ (table + 8 * 0)) (aKey + 8 * j) from rfl,
      ld_at t0, ofNat_off _ (by have : aKey = 8 := rfl; omega), in_load G10 F lo (by have : aKey = 8 := rfl; omega)] at a2
    exact ⟨x, a1, a2⟩
  -- 12. `same 754 32 rec_ (acct 3) (sf sPayout) aKey`
  obtain ⟨u, h12, h⟩ := Res.bind_ok h; obtain ⟨eu, hs12⟩ := same_words h12; rw [eu] at h; clear h12 eu
  have hpayout : ∀ j, j < 4 → ∃ x, wd g (A 2 + (sf sPayout + 8 * j)) = some x ∧ wd g (A 3 + (aKey + 8 * j)) = some x := fun j hj => by
    obtain ⟨x, a1, a2⟩ := hs12 j hj
    have t3 : wd m10 (table + 8 * 3) = some (.ofNat (A 3)) := wk G10 (by decide) (W.walk.table 3 (by omega))
    rw [show w8 rec_ (sf sPayout + 8 * j) = .ld .b8 (at_ kRecord) (sf sPayout + 8 * j) from rfl,
      ld_at rec10, ofNat_off _ (by have : sf sPayout = 160 := rfl; omega), in_load G10 F lo (by have : sf sPayout = 160 := rfl; omega)] at a1
    rw [show w8 (acct 3) (aKey + 8 * j) = .ld .b8 (at_ (table + 8 * 3)) (aKey + 8 * j) from rfl,
      ld_at t3, ofNat_off _ (by have : aKey = 8 := rfl; omega), in_load G10 F lo (by have : aKey = 8 := rfl; omega)] at a2
    exact ⟨x, a1, a2⟩
  -- 13. `isBonds 755 (acct 4)`
  obtain ⟨u, h13, h⟩ := Res.bind_ok h; obtain ⟨eu, hs13⟩ := same_words h13; rw [eu] at h; clear h13 eu
  have hbonds : ∀ j, j < 4 → ∃ x, wd g (A 4 + (aKey + 8 * j)) = some x ∧ wd g (A 1 + (sf vBond + 8 * j)) = some x := fun j hj => by
    obtain ⟨x, a1, a2⟩ := hs13 j hj
    have t4 : wd m10 (table + 8 * 4) = some (.ofNat (A 4)) := wk G10 (by decide) (W.walk.table 4 (by omega))
    rw [show w8 (acct 4) (aKey + 8 * j) = .ld .b8 (at_ (table + 8 * 4)) (aKey + 8 * j) from rfl,
      ld_at t4, ofNat_off _ (by have : aKey = 8 := rfl; omega), in_load G10 F lo (by have : aKey = 8 := rfl; omega)] at a1
    rw [show w8 vlt (sf vBond + 8 * j) = .ld .b8 (at_ kVault) (sf vBond + 8 * j) from rfl,
      ld_at vlt10, ofNat_off _ (by have : sf vBond = 226 := rfl; omega), in_load G10 F lo (by have : sf vBond = 226 := rfl; omega)] at a2
    exact ⟨x, a1, a2⟩
  -- 14. `put kAmount (w8 rec_ (sf sUnbonding))`
  obtain ⟨m14, h14, h⟩ := Res.bind_ok h
  obtain ⟨amt, v14, w14, K14⟩ := put_word (by decide) K510.flat h14
  have hamt : wd g (A 2 + sf sUnbonding) = some amt := by
    rw [show w8 rec_ (sf sUnbonding) = .ld .b8 (at_ kRecord) (sf sUnbonding) from rfl,
      ld_at rec10, ofNat_off _ (by decide), in_load G10 F lo (by have : sf sUnbonding = 200 := rfl; omega)] at v14
    exact v14
  have K514 : Keeps relPrefixW m5 m14 := K510.trans (K14.mono (by simp [relPrefixW]))
  have G14 : Keeps later g m14 := G5.trans (to_later K514 relPrefixW_later)
  have rec14 : wd m14 kRecord = some (.ofNat (A 2)) :=
    (K514.wd K5.flat (by decide) fun x hx => by have := (relPrefixW_spares_rec x hx).2; omega).trans rec5
  -- 15. `must 756 (eq (w1 rec_ (sf sConvicted)) 0)`
  obtain ⟨u, h15, h⟩ := Res.bind_ok h; obtain ⟨t756, eu⟩ := must_ok h15; rw [eu] at h; clear h15 eu
  have hconv : g.load .b1 (.ofNat (A 2 + sf sConvicted)) = some 0 := by
    obtain ⟨x, a1, a2⟩ := eq_held t756; cases a2
    rw [show w1 rec_ (sf sConvicted) = .ld .b1 (at_ kRecord) (sf sConvicted) from rfl,
      ld_at rec14, ofNat_off _ (by decide), in_load G14 F lo (by have : sf sConvicted = 220 := rfl; omega)] at a1
    exact a1
  -- 16. `need 757 [ne (at_ kAmount) 0, eq (w8 rec_ (sf sBonded)) 0]`
  obtain ⟨u, h16, h⟩ := Res.bind_ok h
  have h757 := need_held h16
  rw [foot_keeps_nothing h16] at h; clear h16
  have hwork : amt ≠ 0 ∨ wd g (A 2 + sf sBonded) = some 0 := by
    obtain ⟨t, ht, e⟩ := h757
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · obtain ⟨x, y, a1, a2, ne⟩ := ne_held e
      rw [at_val, w14] at a1; cases a1; cases a2
      exact .inl ne
    · obtain ⟨x, a1, a2⟩ := eq_held e; cases a2
      rw [show w8 rec_ (sf sBonded) = .ld .b8 (at_ kRecord) (sf sBonded) from rfl,
        ld_at rec14, ofNat_off _ (by decide), in_load G14 F lo (by have : sf sBonded = 192 := rfl; omega)] at a1
      exact .inr a1
  -- 17. `clock`
  obtain ⟨m17, h17, h⟩ := Res.bind_ok h
  have hclk : S sysClock [.ofNat clockAt] m14 = some (0, m17) := by
    have h17 := Res.of_ok h17
    simp only [vals, E.val, lit, Option.bind_some, Option.map_some, Option.bind_eq_some_iff] at h17
    obtain ⟨⟨r, x⟩, hs, h17⟩ := h17
    dsimp only at h17
    split at h17
    · rename_i rz; cases h17; subst rz; exact hs
    · cases h17
  have K17 : Keeps [(clockAt, 40)] m14 m17 := by
    have := T sysClock [.ofNat clockAt] [(0, 40)] m14 0 m17 K14.flat rfl hclk
    simpa [lit_toNat (show clockAt < 2 ^ 64 by decide)] using this
  have K517 : Keeps relPrefixW m5 m17 := K514.trans (K17.mono (by simp [relPrefixW]))
  have G17 : Keeps later g m17 := G5.trans (to_later K517 relPrefixW_later)
  have rec17 : wd m17 kRecord = some (.ofNat (A 2)) :=
    (K517.wd K5.flat (by decide) fun x hx => by have := (relPrefixW_spares_rec x hx).2; omega).trans rec5
  -- 18. `must 758 (lt (w8 rec_ (sf sRelease)) slotNow)`
  obtain ⟨u, h18, -⟩ := Res.bind_ok h
  obtain ⟨t758, -⟩ := must_ok h18
  obtain ⟨rel, slot, a1, a2, hlt⟩ := lt_held t758
  have hrel : wd g (A 2 + sf sRelease) = some rel := by
    rw [show w8 rec_ (sf sRelease) = .ld .b8 (at_ kRecord) (sf sRelease) from rfl,
      ld_at rec17, ofNat_off _ (by decide), in_load G17 F lo (by have : sf sRelease = 208 := rfl; omega)] at a1
    exact a1
  have hslot : m17.load .b8 (.ofNat clockAt) = some slot := by
    rw [show slotNow = at_ clockAt from rfl, at_val] at a2
    exact a2
  exact ⟨c7, hl, hvault, hstaker, howner, hpayout, hbonds, hconv, ⟨amt, hamt, hwork⟩,
    ⟨rel, slot.toNat, hrel, ⟨m14, m17, slot, hclk, hslot, rfl⟩, hlt⟩⟩

/-- On any chain of `OneRuntime`, `Stakers.release` succeeds only when `sRelease < ch.slot`. -/
theorem release_after_slot_on_chain (ch : Chain) (I : Dg)
    {g0 g g' : GuestMem} {c D l n d : Nat} {A L : Nat → Nat}
    (B : Began g0 g c A L D l)
    (h : release.eval (ch.run I) statements (n + 1) d g = .ok g') :
    ∃ rel : UInt64, wd g (A 2 + sf sRelease) = some rel ∧ rel.toNat < ch.slot.toNat := by
  obtain ⟨rel, now, hrel, hclk, hlt⟩ := (release_ok run_tidy.tidy B h).afterSlot
  rw [run_tells hclk] at hlt
  exact ⟨rel, hrel, hlt⟩

/-- At the exact release slot (`sRelease = now`), `Stakers.release` cannot succeed. -/
theorem release_refuses_at_slot {g0 g : GuestMem} {c D l : Nat} {A L : Nat → Nat}
    (T : Tidy S) (B : Began g0 g c A L D l)
    {now : Nat} (tells : ∀ t, Clock S t → t = now)
    (atSlot : wd g (A 2 + sf sRelease) = some (.ofNat now)) (small : now < 2 ^ 64) :
    ∀ n d g', release.eval S statements (n + 1) d g ≠ .ok g' := by
  intro n d g' h
  obtain ⟨rel, t, hrel, hclk, hlt⟩ := (release_ok T B h).afterSlot
  have erel : rel = .ofNat now := Option.some.inj (hrel.symm.trans atSlot)
  rw [erel, lit_toNat small, tells t hclk] at hlt
  exact Nat.lt_irrefl now hlt

/-- **A success of the deployed vault binary that is a `RELEASE` releases a stake strictly after its slot.** -/
theorem vault_releases (T : Tidy' S) {out : Assembled} (b : build = .ok out)
    {h : SyscallHandler} (hS : Answers h S) {vm v : VmState}
    (E : Entry vm) (F : Flat vm.mem) {k : Nat} (e : Accepts out.prog h k vm v) :
    ∃ g c A L D l, Began vm.mem g c A L D l ∧ InputOpcode S vm.mem g D l ∧
      (vm.mem.load .b1 (.ofNat D) = some (.ofNat opRelease) → Released S g c A D l) := by
  obtain ⟨g, c, A, L, D, l, B, opIn, ran⟩ := vault_ran b hS E F e
  refine ⟨g, c, A, L, D, l, B, opIn, fun is => ?_⟩
  obtain ⟨n, m, r, -⟩ := ran opRelease release (by simp only [handlers, List.mem_cons, true_or, or_true]) is
  exact release_ok T.tidy B r

end

/-! ## Concrete real example meeting every hypothesis of `release_ok` -/

namespace ReleaseExample

def exProgK : Dg := ⟨9, 0, 0, 0⟩
def exStakerK : Dg := ⟨11, 0, 0, 0⟩
def exVaultK : Dg := ⟨12, 0, 0, 0⟩
def exPdaK : Dg := ⟨13, 0, 0, 0⟩
def exPayoutK : Dg := ⟨14, 0, 0, 0⟩
def exBondsK : Dg := ⟨15, 0, 0, 0⟩
def exTokProgK : Dg := ⟨16, 0, 0, 0⟩
def exPageK : Dg := ⟨17, 0, 0, 0⟩
def exOtherOwnerK : Dg := ⟨18, 0, 0, 0⟩

open Classical in
/-- Concrete runtime: derives `exPdaK`, reports slot `100`, and succeeds on SPL Token transfer CPIs. -/
noncomputable def exRuntime : Runtime := fun name vs g =>
  if Flat g then
    if name = sysFindPda then match vs with
      | [_, _, _, out, bump] => ((write (dgB exPdaK) out g).bind (write [255] bump)).map (0, ·)
      | _ => none
    else if name = sysClock then match vs with
      | [a] => (write (leB 8 100 ++ List.replicate 32 0) a g).map (0, ·)
      | _ => none
    else if name = sysInvoke then some (0, g)
    else none
  else none

theorem exRuntime_tidy : Tidy exRuntime := by
  intro name vs l g r g' F ho h
  unfold exRuntime at h
  rw [ite_eq_left F] at h
  unfold outArgs at ho
  split at ho <;> cases ho
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)] at h; cases h
  · rw [ite_eq_left (by decide)] at h
    match vs, h with
    | [_, _, _, out, bump], h =>
      obtain ⟨m, h, e⟩ := Option.map_eq_some_iff.1 h; cases e
      obtain ⟨u, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      have K1 := (write_ok F h1).1
      rw [dgB_length] at K1
      exact (K1.mono (by simp)).trans ((write_ok K1.flat h2).1.mono (by simp))
    | [], h | [_], h | [_, _], h | [_, _, _], h | _ :: _ :: _ :: _ :: _ :: _ :: _, h => cases h
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)] at h; cases h
  · rw [ite_eq_right (by decide), ite_eq_left (by decide)] at h
    match vs, h with
    | [a], h =>
      obtain ⟨m, h, e⟩ := Option.map_eq_some_iff.1 h; cases e
      exact (write_ok F h).1
    | [], h | _ :: _ :: _, h => cases h
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)] at h; cases h
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)] at h; cases h
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)] at h; cases h

theorem exRuntime_clock (t : Nat) (h : Clock exRuntime t) : t = 100 := by
  obtain ⟨u, u', x, hs, hx, rfl⟩ := h
  unfold exRuntime at hs
  split at hs
  · rename_i F
    rw [ite_eq_right (by decide), ite_eq_left rfl] at hs
    obtain ⟨m, hw, em⟩ := Option.map_eq_some_iff.1 hs
    cases em
    obtain ⟨hf, s⟩ := write_fill hw
    have at0 : (UInt64.ofNat clockAt).toNat = clockAt := by decide
    rw [at0] at hf s
    have w := fill_word (a := []) (c := List.replicate 32 0) (v := 100) F (by simpa using s) (by simpa using hf)
    simp only [List.length_nil, Nat.add_zero] at w
    have ex : x = 100 := Option.some.inj (hx.symm.trans w)
    rw [ex]; rfl
  · cases hs

/-- Concrete vault data: `SSQVAULT` tag, `vBond = exBondsK`, length `vaultLen`. -/
def exVaultData : List UInt8 :=
  leB 8 (word "SSQVAULT") ++ (List.replicate 130 0 ++ (dgB exBondsK ++ List.replicate (vaultLen - 170) 0))

/-- Concrete staker record: `SSQSTAKE` tag, `sKey = sTo = exStakerK`, `sPayout = exPayoutK`,
`sBonded = 1000`, `sUnbonding = 500`, `sRelease = 99`, `sConvicted = 0`, all `sStood` amounts `0`. -/
def exStakerData : List UInt8 :=
  leB 8 stakerTag ++ (dgB exStakerK ++ (List.replicate 32 0 ++ (dgB exPayoutK ++
    (leB 8 1000 ++ (leB 8 500 ++ (leB 8 99 ++ (List.replicate 13 0 ++ (dgB exStakerK ++ List.replicate (stakerLen - 173) 0))))))))

theorem exVaultData_len : exVaultData.length = vaultLen := by
  simp only [exVaultData, List.length_append, leB_length, List.length_replicate, dgB_length]
  have : 170 ≤ vaultLen := by decide
  omega

theorem exStakerData_len : exStakerData.length = stakerLen := by
  simp only [exStakerData, List.length_append, leB_length, List.length_replicate, dgB_length]
  have : 173 ≤ stakerLen := by decide
  omega

/-- Concrete account helper (`memWith` with header + data). -/
def exAcc (o : Dg) (lam : UInt64) (d : List UInt8) : Acc :=
  ⟨memWith (List.replicate 40 0 ++ (dgB o ++ (leB 8 lam ++ (leB 8 (.ofNat d.length) ++ d)))), input⟩

theorem exAcc_is {o : Dg} {lam : UInt64} {d : List UInt8} (hd : d.length < 2 ^ 20) :
    Full (exAcc o lam d) ∧ (exAcc o lam d).hw aLen = some (.ofNat d.length) ∧
    (∀ j, j < 4 → (exAcc o lam d).hw (aOwner + 8 * j) = some (wAt (memWith (dgB o)) (.ofNat (input + 8 * j)))) ∧
    (∀ a b c : List UInt8, d = a ++ (b ++ c) → bytesAt (exAcc o lam d).g (.ofNat ((exAcc o lam d).a + (aData + a.length))) b.length = b) := by
  have short : (List.replicate 40 0 ++ (dgB o ++ (leB 8 lam ++ (leB 8 (.ofNat d.length) ++ d)))).length < 2 ^ 31 := by
    simp only [List.length_append, List.length_replicate, dgB_length, leB_length]; omega
  have F := mem_flat short
  have i0 : input = 17179869184 := rfl
  have a1 : aOwner = 40 := rfl
  have a4 : aLen = 80 := rfl
  have a5 : aData = 88 := rfl
  have p1 := mem_part (a := List.replicate 40 0) (b := dgB o) (c := leB 8 lam ++ (leB 8 (.ofNat d.length) ++ d)) short
  have c3 : List.replicate 40 0 ++ (dgB o ++ (leB 8 lam ++ (leB 8 (.ofNat d.length) ++ d))) =
      (List.replicate 40 0 ++ dgB o ++ leB 8 lam) ++ (leB 8 (.ofNat d.length) ++ d) := by simp only [List.append_assoc]
  have p3 := mem_part (by rw [← c3]; exact short)
  have p4 := mem_part (a := List.replicate 40 0) (b := dgB o ++ (leB 8 lam ++ (leB 8 (.ofNat d.length) ++ d))) (c := [])
    (by rw [List.append_nil]; exact short)
  rw [← c3] at p3; rw [List.append_nil] at p4
  simp only [List.length_append, List.length_replicate, dgB_length, leB_length] at p1 p3 p4
  have len : (exAcc o lam d).hw aLen = some (.ofNat d.length) := Vault.word_of F p3.1 p3.2
  have ln : (exAcc o lam d).len = d.length := by unfold Acc.len; rw [len]; exact lit_toNat (by omega)
  refine ⟨⟨F, ⟨Nat.le_refl _, by show input < _; decide⟩, by rw [ln]; exact Nat.le_trans (Nat.le_of_lt hd) (by decide),
    by rw [ln]; intro i hi; exact p4.2 i (by omega)⟩, len, fun j hj => ?_, fun a b c e => ?_⟩
  · have sh0 : (dgB o).length < 2 ^ 31 := by rw [dgB_length]; decide
    have F0 := mem_flat sh0
    have q1 : bytesAt (exAcc o lam d).g (.ofNat (input + (aOwner + 8 * j))) 8 = bytesAt (memWith (dgB o)) (.ofNat (input + 8 * j)) 8 := by
      have c1 := p1.1
      have c2 := (mem_part (a := []) (b := dgB o) (c := []) (by simp [dgB_length])).1
      simp only [List.length_nil, Nat.add_zero, List.nil_append, List.append_nil] at c2
      refine List.ext_getElem (by simp [bytesAt]) fun k hk1 hk2 => ?_
      have hlt : 8 * j + k < 32 := by simp [bytesAt] at hk1; omega
      have g1 := congrArg (fun l : List UInt8 => l[8 * j + k]?) c1
      have g2 := congrArg (fun l : List UInt8 => l[8 * j + k]?) c2
      have eq12 := g1.trans g2.symm
      simp only [bytesAt, dgB_length, List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.some.injEq] at eq12
      simp only [bytesAt, List.getElem_map, List.getElem_range]
      rw [ofNat_add, ofNat_add] at eq12
      rw [ofNat_add, ofNat_add]
      have h1 : input + (aOwner + 8 * j) + k = input + 40 + (8 * j + k) := by omega
      have h2 : input + 8 * j + k = input + (8 * j + k) := by omega
      rwa [h1, h2]
    have r1 : Readable (memWith (List.replicate 40 0 ++ (dgB o ++ (leB 8 lam ++ (leB 8 (.ofNat d.length) ++ d))))) (.ofNat (input + (aOwner + 8 * j))) 8 := fun k hk => by
      have := p1.2 (8 * j + k) (by omega)
      rw [ofNat_add] at this
      rw [ofNat_add]
      rwa [show input + (aOwner + 8 * j) + k = input + 40 + (8 * j + k) by omega]
    show (memWith (List.replicate 40 0 ++ (dgB o ++ (leB 8 lam ++ (leB 8 (.ofNat d.length) ++ d))))).load .b8 (.ofNat (input + (aOwner + 8 * j))) = _
    rw [load_word F r1]
    refine congrArg some (leB_inj ?_)
    change leB 8 (wAt (exAcc o lam d).g (.ofNat (input + (aOwner + 8 * j)))) = leB 8 (wAt (memWith (dgB o)) (.ofNat (input + 8 * j)))
    rw [← bytes_word, ← bytes_word]
    exact q1
  · have cut : List.replicate 40 0 ++ (dgB o ++ (leB 8 lam ++ (leB 8 (.ofNat d.length) ++ d))) =
        (List.replicate 40 0 ++ dgB o ++ leB 8 lam ++ leB 8 (.ofNat d.length) ++ a) ++ (b ++ c) := by
      simp only [List.append_assoc]; rw [← e]
    have p := (mem_part (by rw [← cut]; exact short)).1
    rw [← cut] at p
    simp only [List.length_append, List.length_replicate, dgB_length, leB_length] at p
    exact p

def exWorld : World := fun k =>
  if k = exVaultK then exAcc exProgK 1000 exVaultData
  else if k = exPdaK then exAcc exProgK 1000 exStakerData
  else if k = exPayoutK ∨ k = exBondsK then exAcc exOtherOwnerK 1000 []
  else exAcc Dg.zero 1000 []

def exSlots : List Passed :=
  [.new exStakerK false true, .new exVaultK false true, .new exPdaK false true,
   .new exPayoutK false true, .new exBondsK false true, .new exTokProgK false false,
   .new exPageK false true]

def exData : List UInt8 := [.ofNat opRelease]

theorem exWorld_full (k : Dg) : Full (exWorld k) := by
  unfold exWorld
  split
  · exact (exAcc_is (by rw [exVaultData_len]; decide)).1
  · split
    · exact (exAcc_is (by rw [exStakerData_len]; decide)).1
    · split
      · exact (exAcc_is (by decide)).1
      · exact (exAcc_is (by decide)).1

theorem ex_allowed : Allowed exWorld exSlots := by
  refine ⟨by decide, fun i j k s w s' w' hi hj => ?_, fun i j h => ?_, fun i k s w h => exWorld_full k⟩
  · have eqi : (i = 0 ∧ k = exStakerK) ∨ (i = 1 ∧ k = exVaultK) ∨ (i = 2 ∧ k = exPdaK) ∨
        (i = 3 ∧ k = exPayoutK) ∨ (i = 4 ∧ k = exBondsK) ∨ (i = 5 ∧ k = exTokProgK) ∨ (i = 6 ∧ k = exPageK) := by
      match i, hi with
      | 0, hi => cases hi; exact .inl ⟨rfl, rfl⟩
      | 1, hi => cases hi; exact .inr (.inl ⟨rfl, rfl⟩)
      | 2, hi => cases hi; exact .inr (.inr (.inl ⟨rfl, rfl⟩))
      | 3, hi => cases hi; exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
      | 4, hi => cases hi; exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
      | 5, hi => cases hi; exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
      | 6, hi => cases hi; exact .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))
      | i + 7, hi => simp [exSlots] at hi
    have eqj : (j = 0 ∧ k = exStakerK) ∨ (j = 1 ∧ k = exVaultK) ∨ (j = 2 ∧ k = exPdaK) ∨
        (j = 3 ∧ k = exPayoutK) ∨ (j = 4 ∧ k = exBondsK) ∨ (j = 5 ∧ k = exTokProgK) ∨ (j = 6 ∧ k = exPageK) := by
      match j, hj with
      | 0, hj => cases hj; exact .inl ⟨rfl, rfl⟩
      | 1, hj => cases hj; exact .inr (.inl ⟨rfl, rfl⟩)
      | 2, hj => cases hj; exact .inr (.inr (.inl ⟨rfl, rfl⟩))
      | 3, hj => cases hj; exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
      | 4, hj => cases hj; exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
      | 5, hj => cases hj; exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
      | 6, hj => cases hj; exact .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))
      | j + 7, hj => simp [exSlots] at hj
    rcases eqi with ⟨rfl, e1⟩ | ⟨rfl, e1⟩ | ⟨rfl, e1⟩ | ⟨rfl, e1⟩ | ⟨rfl, e1⟩ | ⟨rfl, e1⟩ | ⟨rfl, e1⟩ <;>
    rcases eqj with ⟨rfl, e2⟩ | ⟨rfl, e2⟩ | ⟨rfl, e2⟩ | ⟨rfl, e2⟩ | ⟨rfl, e2⟩ | ⟨rfl, e2⟩ | ⟨rfl, e2⟩ <;>
      first | rfl | exact absurd (e1.symm.trans e2) (by decide)
  · match i, h with
    | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h => cases h
    | i + 7, h => simp [exSlots] at h

/-- Word `j` of a digest `d` as `UInt64`. -/
def dgW (d : Dg) : Nat → UInt64
  | 0 => .ofBitVec d.a
  | 1 => .ofBitVec d.b
  | 2 => .ofBitVec d.c
  | _ => .ofBitVec d.d

theorem dgB_word {g : GuestMem} (F : Flat g) {p : Nat} {d : Dg}
    (hb : bytesAt g (.ofNat p) 32 = dgB d) (hr : Readable g (.ofNat p) 32) {j : Nat} (hj : j < 4) :
    wd g (p + 8 * j) = some (dgW d j) := by
  have r8 : Readable g (.ofNat (p + 8 * j)) 8 := fun k hk => by
    have := hr (8 * j + k) (by omega)
    rw [ofNat_add] at this
    rw [ofNat_add]
    rwa [show p + 8 * j + k = p + (8 * j + k) by omega]
  have bw : bytesAt g (.ofNat (p + 8 * j)) 8 = leB 8 (dgW d j) := by
    have sub : bytesAt g (.ofNat (p + 8 * j)) 8 = ((bytesAt g (.ofNat p) 32).drop (8 * j)).take 8 := by
      refine List.ext_getElem (by simp [bytesAt]; omega) fun k hk1 hk2 => ?_
      simp only [bytesAt, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
      rw [ofNat_add, ofNat_add, show p + 8 * j + k = p + (8 * j + k) by omega]
    rw [sub, hb]
    have e : dgB d = leB 8 (dgW d 0) ++ (leB 8 (dgW d 1) ++ (leB 8 (dgW d 2) ++ leB 8 (dgW d 3))) := rfl
    have d8 : ∀ (n : Nat) (x : UInt64) (xs : List UInt8), 8 ≤ n → (leB 8 x ++ xs).drop n = xs.drop (n - 8) := fun n x xs hn => by
      rw [List.drop_append, List.drop_eq_nil_of_le (by rw [leB_length]; exact hn), List.nil_append, leB_length]
    have t8 : ∀ (x : UInt64) (xs : List UInt8), (leB 8 x ++ xs).take 8 = leB 8 x := fun x xs => by
      rw [List.take_append_of_le_length (by rw [leB_length]; exact Nat.le_refl _),
        List.take_of_length_le (by rw [leB_length]; exact Nat.le_refl _)]
    rw [e]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · simp only [Nat.mul_zero, List.drop_zero]; exact t8 _ _
    · rw [d8 8 _ _ (by decide)]; simp only [Nat.sub_self, List.drop_zero]; exact t8 _ _
    · rw [d8 16 _ _ (by decide), d8 8 _ _ (by decide)]; simp only [Nat.sub_self, List.drop_zero]; exact t8 _ _
    · rw [d8 24 _ _ (by decide), d8 16 _ _ (by decide), d8 8 _ _ (by decide)]; simp only [Nat.sub_self, List.drop_zero]
      exact List.take_of_length_le (by rw [leB_length]; exact Nat.le_refl _)
  exact Vault.word_of F bw r8

/-! ### Forward stepping helpers for `release.eval` -/

private theorem seq_go {S : Runtime} {fs : List Stm} {n d : Nat} {a b : Stm} {g m g' : GuestMem}
    (h1 : a.eval S fs n d g = .ok m) (h2 : b.eval S fs n d m = .ok g') :
    (a ++ b).eval S fs n d g = .ok g' := by
  cases n with
  | zero => cases h1
  | succ n =>
    change (a.eval S fs (n + 1) d g).bind (b.eval S fs (n + 1) d) = .ok g'
    rw [h1]; exact h2

private theorem must_go {S : Runtime} {fs : List Stm} {n d r : Nat} {t : Test} {g : GuestMem}
    (ht : t.val g = some true) : (must r t).eval S fs (n + 1) d g = .ok g := by
  change (match t.val g with | none => Res.no | some true => .ok g | some false => .no) = .ok g
  rw [ht]

private theorem unless_skip_go {S : Runtime} {fs : List Stm} {n d : Nat} {t : Test} {s : Stm} {g : GuestMem}
    (ht : t.val g = some true) : (Stm.unless t s).eval S fs (n + 1) d g = .ok g := by
  change (match t.val g with | none => Res.no | some true => .ok g | some false => s.eval S fs (n + 1) d g) = .ok g
  rw [ht]

private theorem unless_run_go {S : Runtime} {fs : List Stm} {n d : Nat} {t : Test} {s : Stm} {g g' : GuestMem}
    (ht : t.val g = some false) (hs : s.eval S fs (n + 1) d g = .ok g') :
    (Stm.unless t s).eval S fs (n + 1) d g = .ok g' := by
  change (match t.val g with | none => Res.no | some true => .ok g | some false => s.eval S fs (n + 1) d g) = .ok g'
  rw [ht]; exact hs

private theorem same32_go {S : Runtime} {fs : List Stm} {n d r oa ob : Nat} {a b : E} {g : GuestMem}
    (h : ∀ j, j < 4 → ∃ x, (w8 a (oa + 8 * j)).val g = some x ∧ (w8 b (ob + 8 * j)).val g = some x) :
    (same r 32 a b oa ob).eval S fs (n + 1) d g = .ok g := by
  have one : ∀ j, j < 4 → (must r (Kit.eq (w8 a (oa + 8 * j)) (w8 b (ob + 8 * j)))).eval S fs (n + 1) d g = .ok g := fun j hj => by
    obtain ⟨x, h1, h2⟩ := h j hj
    exact must_go (by rw [test_val h1 h2]; simp [Kit.eq, evalJcc64])
  exact seq_go (one 0 (by decide)) (seq_go (one 1 (by decide)) (seq_go (one 2 (by decide)) (one 3 (by decide))))

private theorem differ32_first_go {S : Runtime} {fs : List Stm} {n d r oa ob : Nat} {a b : E} {g : GuestMem} {x y : UInt64}
    (h1 : (w8 a oa).val g = some x) (h2 : (w8 b ob).val g = some y) (hne : x ≠ y) :
    (differ r 32 a b oa ob).eval S fs (n + 1) d g = .ok g := by
  exact unless_skip_go (by rw [test_val h1 h2]; simp [Kit.ne, evalJcc64, hne])

private theorem nonzero32_first_go {S : Runtime} {fs : List Stm} {n d r oa : Nat} {a : E} {g : GuestMem} {x : UInt64}
    (h1 : (w8 a oa).val g = some x) (hne : x ≠ 0) :
    (nonzero r 32 a oa).eval S fs (n + 1) d g = .ok g := by
  exact unless_skip_go (by rw [test_val h1 rfl]; simp [Kit.ne, evalJcc64, hne])

private theorem token_transfer_go {g : GuestMem} {a4 a3 a1 : Nat} {amt : UInt64} {n d : Nat}
    (F : Flat g) (R : Roomy 32768 g)
    (t4 : wd g (table + 8 * 4) = some (.ofNat a4)) (t3 : wd g (table + 8 * 3) = some (.ofNat a3))
    (tv : wd g kVault = some (.ofNat a1)) (ta : wd g kAmount = some amt)
    (h4 : Readable g (.ofNat a4) aData ∧ input ≤ a4 ∧ a4 < 2 ^ 40)
    (h3 : Readable g (.ofNat a3) aData ∧ input ≤ a3 ∧ a3 < 2 ^ 40)
    (h1 : Readable g (.ofNat a1) aData ∧ input ≤ a1 ∧ a1 < 2 ^ 40) :
    ∃ g', (token tTransfer (acct 4) (acct 3) vlt (at_ kAmount) true).eval exRuntime statements (n + 1) d g = .ok g' ∧
      Keeps [(heap + 512, 2984)] g g' := by
  let W : List (Nat × Nat) := [(heap + 512, 2984)]
  have inH : ∀ {u v : GuestMem}, Keeps W u v → Keeps [(heap, 32768)] u v := fun K =>
    K.widen fun x hx => by cases List.mem_singleton.1 hx; exact ⟨_, List.mem_singleton_self _, by decide⟩
  have stepW : ∀ {u : GuestMem} {w : MemWidth} {p o : Nat} {e : E} {v : UInt64},
      Keeps W g u → o < 32768 → heap + 512 ≤ p + o → p + o + size w ≤ heap + 512 + 2984 →
      e.val u = some v →
      ∃ m, (Stm.st w (lit p) o e).eval exRuntime statements (n + 1) d u = .ok m ∧ Keeps W g m := fun {u w p o e v} Ku ho hlo hhi he => by
    have h0 : heap = 12884901888 := rfl
    have Ru := R.keeps (inH Ku)
    have eq_addr : UInt64.ofNat p + off (.ofNat o) = .ofNat (p + o) := ofNat_off p ho
    have np : (UInt64.ofNat (p + o)).toNat = p + o := lit_toNat (by omega)
    obtain ⟨m, hm⟩ := store_some Ku.flat (w := w) (a := .ofNat (p + o)) v (heap_there Ru (by rw [np]; omega)) (by rw [np]; omega)
    have K := (store_keeps Ku.flat hm).widen (W' := W) fun x hx => by
      cases List.mem_singleton.1 hx; rw [np]; exact ⟨_, List.mem_singleton_self _, hlo, hhi⟩
    refine ⟨m, ?_, Ku.trans K⟩
    show Res.of ((some (UInt64.ofNat p)).bind fun a => (e.val u).bind fun v => u.store w (a + off (.ofNat o)) v) = .ok m
    rw [Option.bind_some, he, Option.bind_some, eq_addr, hm]; rfl
  have rd_hdr : ∀ {u : GuestMem} {a : E} {addr o : Nat} (w : MemWidth),
      Keeps W g u → a.val u = some (.ofNat addr) → Readable g (.ofNat addr) aData →
      input ≤ addr ∧ addr < 2 ^ 40 → o + size w ≤ aData →
      ∃ x, (E.ld w a o).val u = some x := fun {u a addr o} w Ku ha rda haddr ho => by
    have r : Readable u (.ofNat (addr + o)) (size w) := fun k hk => by
      rw [Ku.rd]
      have := rda (o + k) (by omega)
      rw [ofNat_add] at this
      rw [ofNat_add]
      rwa [show addr + o + k = addr + (o + k) by omega]
    refine ⟨wordOf (memOf u).byte (.ofNat (addr + o)) w, ?_⟩
    show (a.val u).bind (fun p => u.load w (p + off (.ofNat o))) = _
    rw [ha, Option.bind_some, ofNat_off _ (by have : aData = 88 := rfl; omega)]
    exact load_word Ku.flat r
  have ix_go : ∀ {u : GuestMem} {i : Nat} {a : E} {addr : Nat} {wr sg : Bool},
      Keeps W g u → i < 3 → (∀ u', Keeps W g u' → a.val u' = some (.ofNat addr)) →
      Readable g (.ofNat addr) aData → input ≤ addr ∧ addr < 2 ^ 40 →
      ∃ v, (ixAccount i a wr sg).eval exRuntime statements (n + 1) d u = .ok v ∧ Keeps W g v := fun {u i a addr wr sg} Ku hi ha rda haddr => by
    have hm : heap + 512 ≤ metasAt + 16 * i ∧ metasAt + 16 * i + 16 ≤ heap + 512 + 2984 := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide
    have hf : heap + 512 ≤ infosAt + 56 * i ∧ infosAt + 56 * i + 56 ≤ heap + 512 + 2984 := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide
    have hadd : ∀ {u' : GuestMem} (o : Nat), Keeps W g u' → (a + lit o).val u' = some (.ofNat (addr + o)) := fun {u'} o K' => by
      rw [← ofNat_add]; exact val2 (op := .add) (ha u' K') rfl
    obtain ⟨m1, e1, K1⟩ := stepW (w := .b8) (p := metasAt + 16 * i) (o := 0) Ku (by decide) (by omega) (by simp [size]; omega) (hadd aKey Ku)
    obtain ⟨m2, e2, K2⟩ := stepW (w := .b1) (p := metasAt + 16 * i) (o := 8) (e := if wr then 1 else 0) K1 (by decide) (by omega) (by simp [size]; omega) (v := if wr then 1 else 0) (by cases wr <;> rfl)
    obtain ⟨m3, e3, K3⟩ := stepW (w := .b1) (p := metasAt + 16 * i) (o := 9) (e := if sg then 1 else 0) K2 (by decide) (by omega) (by simp [size]; omega) (v := if sg then 1 else 0) (by cases sg <;> rfl)
    obtain ⟨m4, e4, K4⟩ := stepW (w := .b8) (p := infosAt + 56 * i) (o := 0) K3 (by decide) (by omega) (by simp [size]; omega) (hadd aKey K3)
    obtain ⟨m5, e5, K5⟩ := stepW (w := .b8) (p := infosAt + 56 * i + 8) (o := 0) K4 (by decide) (by omega) (by simp [size]; omega) (hadd aLamports K4)
    obtain ⟨x6, hx6⟩ := rd_hdr (o := aLen) .b8 K5 (ha m5 K5) rda haddr (by decide)
    obtain ⟨m6, e6, K6⟩ := stepW (w := .b8) (p := infosAt + 56 * i + 16) (o := 0) K5 (by decide) (by omega) (by simp [size]; omega) hx6
    obtain ⟨m7, e7, K7⟩ := stepW (w := .b8) (p := infosAt + 56 * i + 24) (o := 0) K6 (by decide) (by omega) (by simp [size]; omega) (hadd aData K6)
    obtain ⟨m8, e8, K8⟩ := stepW (w := .b8) (p := infosAt + 56 * i + 32) (o := 0) K7 (by decide) (by omega) (by simp [size]; omega) (hadd aOwner K7)
    obtain ⟨m9, e9, K9⟩ := stepW (w := .b8) (p := infosAt + 56 * i + 40) (o := 0) (e := 0) K8 (by decide) (by omega) (by simp [size]; omega) (v := 0) rfl
    obtain ⟨x10, hx10⟩ := rd_hdr (o := aSigner) .b1 K9 (ha m9 K9) rda haddr (by decide)
    obtain ⟨m10, e10, K10⟩ := stepW (w := .b1) (p := infosAt + 56 * i) (o := 48) K9 (by decide) (by omega) (by simp [size]; omega) hx10
    obtain ⟨x11, hx11⟩ := rd_hdr (o := aWritable) .b1 K10 (ha m10 K10) rda haddr (by decide)
    obtain ⟨m11, e11, K11⟩ := stepW (w := .b1) (p := infosAt + 56 * i) (o := 49) K10 (by decide) (by omega) (by simp [size]; omega) hx11
    obtain ⟨x12, hx12⟩ := rd_hdr (o := aExecutable) .b1 K11 (ha m11 K11) rda haddr (by decide)
    obtain ⟨m12, e12, K12⟩ := stepW (w := .b1) (p := infosAt + 56 * i) (o := 50) K11 (by decide) (by omega) (by simp [size]; omega) hx12
    exact ⟨m12, seq_go e1 (seq_go e2 (seq_go e3 (seq_go e4 (seq_go e5 (seq_go e6 (seq_go e7 (seq_go e8 (seq_go e9 (seq_go e10 (seq_go e11 e12)))))))))), K12⟩
  have keep_wd : ∀ {u : GuestMem} {p : Nat} {x : UInt64}, Keeps W g u → p < 2 ^ 40 →
      (p + 8 ≤ heap + 512 ∨ heap + 512 + 2984 ≤ p) → wd g p = some x → (at_ p).val u = some x := fun Ku hp ho ew => by
    rw [at_val, Ku.wd F (by omega) fun w hw => by cases List.mem_singleton.1 hw; exact ho, ew]
  -- 1. `tokenId Life.tokenKey` (4 stores at `tokenAt + 8*i`)
  obtain ⟨m1, e1, K1⟩ := stepW (w := .b8) (p := tokenAt + 8 * 0) (o := 0) (e := .lit (Life.tokenKey.getD 0 0)) (.refl F) (by decide) (by decide) (by decide) rfl
  obtain ⟨m2, e2, K2⟩ := stepW (w := .b8) (p := tokenAt + 8 * 1) (o := 0) (e := .lit (Life.tokenKey.getD 1 0)) K1 (by decide) (by decide) (by decide) rfl
  obtain ⟨m3, e3, K3⟩ := stepW (w := .b8) (p := tokenAt + 8 * 2) (o := 0) (e := .lit (Life.tokenKey.getD 2 0)) K2 (by decide) (by decide) (by decide) rfl
  obtain ⟨m4, e4, K4⟩ := stepW (w := .b8) (p := tokenAt + 8 * 3) (o := 0) (e := .lit (Life.tokenKey.getD 3 0)) K3 (by decide) (by decide) (by decide) rfl
  have etid : (tokenId Life.tokenKey).eval exRuntime statements (n + 1) d g = .ok m4 := seq_go e1 (seq_go e2 (seq_go e3 e4))
  -- 2-4. `ixAccount 0 (acct 4)`, `ixAccount 1 (acct 3)`, `ixAccount 2 vlt`
  obtain ⟨m5, e5, K5⟩ := ix_go K4 (i := 0) (by decide) (fun _ K' => keep_wd K' (by decide) (by decide) t4) h4.1 h4.2
  obtain ⟨m6, e6, K6⟩ := ix_go K5 (i := 1) (by decide) (fun _ K' => keep_wd K' (by decide) (by decide) t3) h3.1 h3.2
  obtain ⟨m7, e7, K7⟩ := ix_go K6 (i := 2) (by decide) (fun _ K' => keep_wd K' (by decide) (by decide) tv) h1.1 h1.2
  -- 5-6. `.st .b1 (lit ixData) 0 3`, `.st .b8 (lit ixData) 1 (at_ kAmount)`
  obtain ⟨m8, e8, K8⟩ := stepW (w := .b1) (p := ixData) (o := 0) (e := 3) K7 (by decide) (by decide) (by decide) rfl
  obtain ⟨m9, e9, K9⟩ := stepW (w := .b8) (p := ixData) (o := 1) K8 (by decide) (by decide) (by decide) (keep_wd K8 (by decide) (by decide) ta)
  -- 7. `vaultSeeds vlt` (8 stores into `seedsAt`)
  have vadd : ∀ {u' : GuestMem} (o : Nat), Keeps W g u' → (vlt + lit o).val u' = some (.ofNat (a1 + o)) := fun {u'} o K' => by
    rw [← ofNat_add]; exact val2 (op := .add) (keep_wd K' (by decide) (by decide) tv) rfl
  obtain ⟨s1, es1, Ks1⟩ := stepW (w := .b8) (p := seedsAt) (o := 0) K9 (by decide) (by decide) (by decide) (vadd aData K9)
  obtain ⟨s2, es2, Ks2⟩ := stepW (w := .b8) (p := seedsAt) (o := 8) (e := 8) Ks1 (by decide) (by decide) (by decide) rfl
  obtain ⟨s3, es3, Ks3⟩ := stepW (w := .b8) (p := seedsAt) (o := 16) Ks2 (by decide) (by decide) (by decide) (vadd (aData + vAuthority) Ks2)
  obtain ⟨s4, es4, Ks4⟩ := stepW (w := .b8) (p := seedsAt) (o := 24) (e := 32) Ks3 (by decide) (by decide) (by decide) rfl
  obtain ⟨s5, es5, Ks5⟩ := stepW (w := .b8) (p := seedsAt) (o := 32) Ks4 (by decide) (by decide) (by decide) (vadd (aData + vNamespace) Ks4)
  obtain ⟨s6, es6, Ks6⟩ := stepW (w := .b8) (p := seedsAt) (o := 40) (e := 32) Ks5 (by decide) (by decide) (by decide) rfl
  obtain ⟨s7, es7, Ks7⟩ := stepW (w := .b8) (p := seedsAt) (o := 48) Ks6 (by decide) (by decide) (by decide) (vadd (aData + vBump) Ks6)
  obtain ⟨s8, es8, Ks8⟩ := stepW (w := .b8) (p := seedsAt) (o := 56) (e := 1) Ks7 (by decide) (by decide) (by decide) rfl
  have esds : (vaultSeeds vlt).eval exRuntime statements (n + 1) d m9 = .ok s8 :=
    seq_go (seq_go es1 es2) (seq_go (seq_go es3 es4) (seq_go (seq_go es5 es6) (seq_go es7 es8)))
  -- 8. `invoke (lit tokenAt) 3 9 (some 4)`
  obtain ⟨v1, ev1, Kv1⟩ := stepW (w := .b8) (p := ixAt) (o := 0) (e := lit tokenAt) Ks8 (by decide) (by decide) (by decide) rfl
  obtain ⟨v2, ev2, Kv2⟩ := stepW (w := .b8) (p := ixAt + 8) (o := 0) (e := lit metasAt) Kv1 (by decide) (by decide) (by decide) rfl
  obtain ⟨v3, ev3, Kv3⟩ := stepW (w := .b8) (p := ixAt + 16) (o := 0) (e := 3) Kv2 (by decide) (by decide) (by decide) rfl
  obtain ⟨v4, ev4, Kv4⟩ := stepW (w := .b8) (p := ixAt + 24) (o := 0) (e := lit ixData) Kv3 (by decide) (by decide) (by decide) rfl
  obtain ⟨v5, ev5, Kv5⟩ := stepW (w := .b8) (p := ixAt + 32) (o := 0) (e := 9) Kv4 (by decide) (by decide) (by decide) rfl
  obtain ⟨v6, ev6, Kv6⟩ := stepW (w := .b8) (p := signersAt) (o := 0) (e := lit seedsAt) Kv5 (by decide) (by decide) (by decide) rfl
  obtain ⟨v7, ev7, Kv7⟩ := stepW (w := .b8) (p := signersAt + 8) (o := 0) (e := 4) Kv6 (by decide) (by decide) (by decide) rfl
  have ev8 : (Stm.sys sysInvoke [lit ixAt, lit infosAt, 3, lit signersAt, 1]).eval exRuntime statements (n + 1) d v7 = .ok v7 := by
    show Res.of ((vals v7 [lit ixAt, lit infosAt, 3, lit signersAt, 1]).bind fun vs =>
      (exRuntime sysInvoke vs v7).bind fun (r, m) => if r = 0 then some m else none) = .ok v7
    simp only [vals, E.val, lit, Option.bind_some, Option.map_some]
    unfold exRuntime
    rw [ite_eq_left Kv7.flat, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
    rfl
  have einv : (invoke (lit tokenAt) 3 9 (some 4)).eval exRuntime statements (n + 1) d s8 = .ok v7 :=
    seq_go ev1 (seq_go ev2 (seq_go ev3 (seq_go ev4 (seq_go ev5 (seq_go ev6 (seq_go ev7 ev8))))))
  exact ⟨v7, seq_go etid (seq_go e5 (seq_go e6 (seq_go e7 (seq_go e8 (seq_go e9 (seq_go esds einv)))))), Kv7⟩

private theorem release_steps_11_21 {g m9 : GuestMem} {A L : Nat → Nat} {D : Nat}
    (F : Flat g) (W : Walked g 7 A L D 1) (R0 : Roomy 32768 g)
    (rA : ∀ i, i < 7 → input ≤ A i ∧ A i < 2 ^ 40)
    (G9 : Keeps later g m9) (vlt9 : wd m9 kVault = some (.ofNat (A 1))) (rec9 : wd m9 kRecord = some (.ofNat (A 2)))
    (rHdrG : ∀ {k : Nat} {x : Dg} {s w : Bool}, k < 7 → exSlots[k]? = some (.new x s w) → Readable g (.ofNat (A k)) aData)
    (k0 : ∀ j, j < 4 → wd g (A 0 + (aKey + 8 * j)) = some (dgW exStakerK j))
    (k3 : ∀ j, j < 4 → wd g (A 3 + (aKey + 8 * j)) = some (dgW exPayoutK j))
    (k4 : ∀ j, j < 4 → wd g (A 4 + (aKey + 8 * j)) = some (dgW exBondsK j))
    (vBond_ : ∀ j, j < 4 → wd g (A 1 + (sf vBond + 8 * j)) = some (dgW exBondsK j))
    (sKey_ : ∀ j, j < 4 → wd g (A 2 + (sf sKey + 8 * j)) = some (dgW exStakerK j))
    (sPay_ : ∀ j, j < 4 → wd g (A 2 + (sf sPayout + 8 * j)) = some (dgW exPayoutK j))
    (sBon_ : wd g (A 2 + sf sBonded) = some 1000)
    (sUnb_ : wd g (A 2 + sf sUnbonding) = some 500)
    (sRel_ : wd g (A 2 + sf sRelease) = some 99)
    (sConv_ : g.load .b1 (.ofNat (A 2 + sf sConvicted)) = some 0) :
    ∃ m20, (Stm.all [
      same 753 32 rec_ (acct 0) (sf sKey) aKey, same 754 32 rec_ (acct 3) (sf sPayout) aKey, isBonds 755 (acct 4),
      put kAmount (w8 rec_ (sf sUnbonding)), must 756 (Kit.eq (Kit.w1 rec_ (sf sConvicted)) 0), need 757 [Kit.ne (at_ kAmount) 0, Kit.eq (w8 rec_ (sf sBonded)) 0],
      clock, must 758 (Kit.lt (w8 rec_ (sf sRelease)) slotNow), .st .b8 rec_ (sf sUnbonding) 0,
      .unless (Kit.eq (at_ kAmount) 0) <| token tTransfer (acct 4) (acct 3) vlt (at_ kAmount) true,
      .unless (Kit.ne (w8 rec_ (sf sBonded)) 0) <| .all [
        put kPlace (Kit.w4 rec_ (sf sPlace)), put kMake 0, page 0 (acct 6), giveUp (acct 6), close rec_ (acct 0)]]).eval exRuntime statements 5 1 m9 = .ok m20 := by
  have h0 : heap = 12884901888 := rfl
  have i0 : input = 17179869184 := rfl
  have haK : aKey = 8 := rfl; have hsK : sf sKey = 96 := rfl; have hsP : sf sPayout = 160 := rfl
  have hsB : sf sBonded = 192 := rfl; have hsU : sf sUnbonding = 200 := rfl; have hsR : sf sRelease = 208 := rfl
  have hsC : sf sConvicted = 220 := rfl; have hvB : sf vBond = 226 := rfl
  have wk : ∀ {u : GuestMem} {q : Nat} {x : UInt64}, Keeps later g u → q + 8 ≤ slices → wd g q = some x → wd u q = some x := fun K hq e =>
    (K.wd F (by have : slices < 2 ^ 64 := (by decide); omega) (fun x hx => by cases List.mem_singleton.1 hx; exact .inl hq)).trans e
  have inL : ∀ {u : GuestMem} {w : MemWidth} {p : Nat}, Keeps later g u → input ≤ p → p < 2 ^ 42 → u.load w (.ofNat p) = g.load w (.ofNat p) :=
    fun K h1 h2 => in_load K F later_low ⟨h1, h2⟩ _
  have R9 : Roomy 32768 m9 := R0.keeps G9
  -- Step 11-13: `same 753`, `same 754`, `isBonds 755`
  have e11 : (same 753 32 rec_ (acct 0) (sf sKey) aKey).eval exRuntime statements 5 1 m9 = .ok m9 := same32_go fun j hj => by
    refine ⟨dgW exStakerK j, ?_, ?_⟩
    · rw [show w8 rec_ (sf sKey + 8 * j) = .ld .b8 (at_ kRecord) (sf sKey + 8 * j) from rfl, ld_at rec9,
        ofNat_off _ (by omega), inL G9 (by have := rA 2 (by decide); omega) (by have := rA 2 (by decide); omega)]
      exact sKey_ j hj
    · rw [show w8 (acct 0) (aKey + 8 * j) = .ld .b8 (at_ (table + 8 * 0)) (aKey + 8 * j) from rfl,
        ld_at (wk G9 (by decide) (W.walk.table 0 (by decide))),
        ofNat_off _ (by omega), inL G9 (by have := rA 0 (by decide); omega) (by have := rA 0 (by decide); omega)]
      exact k0 j hj
  have e12 : (same 754 32 rec_ (acct 3) (sf sPayout) aKey).eval exRuntime statements 5 1 m9 = .ok m9 := same32_go fun j hj => by
    refine ⟨dgW exPayoutK j, ?_, ?_⟩
    · rw [show w8 rec_ (sf sPayout + 8 * j) = .ld .b8 (at_ kRecord) (sf sPayout + 8 * j) from rfl, ld_at rec9,
        ofNat_off _ (by omega), inL G9 (by have := rA 2 (by decide); omega) (by have := rA 2 (by decide); omega)]
      exact sPay_ j hj
    · rw [show w8 (acct 3) (aKey + 8 * j) = .ld .b8 (at_ (table + 8 * 3)) (aKey + 8 * j) from rfl,
        ld_at (wk G9 (by decide) (W.walk.table 3 (by decide))),
        ofNat_off _ (by omega), inL G9 (by have := rA 3 (by decide); omega) (by have := rA 3 (by decide); omega)]
      exact k3 j hj
  have e13 : (isBonds 755 (acct 4)).eval exRuntime statements 5 1 m9 = .ok m9 := same32_go fun j hj => by
    refine ⟨dgW exBondsK j, ?_, ?_⟩
    · rw [show w8 (acct 4) (aKey + 8 * j) = .ld .b8 (at_ (table + 8 * 4)) (aKey + 8 * j) from rfl,
        ld_at (wk G9 (by decide) (W.walk.table 4 (by decide))),
        ofNat_off _ (by omega), inL G9 (by have := rA 4 (by decide); omega) (by have := rA 4 (by decide); omega)]
      exact k4 j hj
    · rw [show w8 vlt (sf vBond + 8 * j) = .ld .b8 (at_ kVault) (sf vBond + 8 * j) from rfl, ld_at vlt9,
        ofNat_off _ (by omega), inL G9 (by have := rA 1 (by decide); omega) (by have := rA 1 (by decide); omega)]
      exact vBond_ j hj
  -- Step 14: `put kAmount (w8 rec_ (sf sUnbonding))`
  obtain ⟨m14, r14, K14, w14⟩ := put_goes_ (S := exRuntime) (fs := statements) (p := kAmount) (e := w8 rec_ (sf sUnbonding)) G9.flat R9 (by decide) (v := 500) (by
    rw [show w8 rec_ (sf sUnbonding) = .ld .b8 (at_ kRecord) (sf sUnbonding) from rfl, ld_at rec9, ofNat_off _ (by decide),
      inL G9 (by have := rA 2 (by decide); omega) (by have := rA 2 (by decide); omega)]; exact sUnb_)
  have G14 : Keeps later g m14 := G9.trans (to_later K14 (by decide))
  have vlt14 : wd m14 kVault = some (.ofNat (A 1)) := (K14.wd G9.flat (by decide) (by decide)).trans vlt9
  have rec14 : wd m14 kRecord = some (.ofNat (A 2)) := (K14.wd G9.flat (by decide) (by decide)).trans rec9
  have R14 : Roomy 32768 m14 := R0.keeps G14
  -- Step 15: `must 756 (eq (w1 rec_ (sf sConvicted)) 0)`
  have e15 : (must 756 (Kit.eq (Kit.w1 rec_ (sf sConvicted)) 0)).eval exRuntime statements 5 1 m14 = .ok m14 := must_go (by
    have hv : (Kit.w1 rec_ (sf sConvicted)).val m14 = some 0 := by
      rw [show Kit.w1 rec_ (sf sConvicted) = .ld .b1 (at_ kRecord) (sf sConvicted) from rfl, ld_at rec14, ofNat_off _ (by decide),
        inL G14 (by have := rA 2 (by decide); omega) (by have := rA 2 (by decide); omega)]; exact sConv_
    rw [test_val hv rfl]; rfl)
  -- Step 16: `need 757 [ne (at_ kAmount) 0, eq (w8 rec_ (sf sBonded)) 0]`
  have e16 : (need 757 [Kit.ne (at_ kAmount) 0, Kit.eq (w8 rec_ (sf sBonded)) 0]).eval exRuntime statements 5 1 m14 = .ok m14 :=
    unless_skip_go (by rw [test_val ((at_val m14 kAmount).trans w14) rfl]; decide)
  -- Step 17: `clock`
  obtain ⟨m17, hm17⟩ := write_goes (l := leB 8 100 ++ List.replicate 32 0) K14.flat (a := .ofNat clockAt)
    (heap_there R14 (by simp [leB_length]; decide)) (.inr (by decide))
  have K17 : Keeps [(clockAt, 40)] m14 m17 := by
    have := (write_ok K14.flat hm17).1
    simpa [leB_length, lit_toNat (show clockAt < 2 ^ 64 by decide)] using this
  have e17 : clock.eval exRuntime statements 5 1 m14 = .ok m17 := by
    show Res.of ((vals m14 [lit clockAt]).bind fun vs =>
      (exRuntime sysClock vs m14).bind fun (r, m) => if r = 0 then some m else none) = .ok m17
    simp only [vals, E.val, lit, Option.bind_some, Option.map_some]
    unfold exRuntime
    rw [ite_eq_left K14.flat, ite_eq_right (by decide), ite_eq_left rfl]; dsimp only; rw [hm17]; rfl
  have clk17 : wd m17 clockAt = some 100 := by
    obtain ⟨hf, s⟩ := write_fill hm17
    have at0 : (UInt64.ofNat clockAt).toNat = clockAt := by decide
    rw [at0] at hf s
    simpa using fill_word (a := []) (c := List.replicate 32 0) (v := 100) K14.flat (by simpa using s) (by simpa using hf)
  have G17 : Keeps later g m17 := G14.trans (to_later K17 (by decide))
  have vlt17 : wd m17 kVault = some (.ofNat (A 1)) := (K17.wd K14.flat (by decide) (by decide)).trans vlt14
  have rec17 : wd m17 kRecord = some (.ofNat (A 2)) := (K17.wd K14.flat (by decide) (by decide)).trans rec14
  have amt17 : wd m17 kAmount = some 500 := (K17.wd K14.flat (by decide) (by decide)).trans w14
  have R17 : Roomy 32768 m17 := R0.keeps G17
  -- Step 18: `must 758 (lt (w8 rec_ (sf sRelease)) slotNow)` (`99 < 100`!)
  have e18 : (must 758 (Kit.lt (w8 rec_ (sf sRelease)) slotNow)).eval exRuntime statements 5 1 m17 = .ok m17 := must_go (by
    have hv : (w8 rec_ (sf sRelease)).val m17 = some 99 := by
      rw [show w8 rec_ (sf sRelease) = .ld .b8 (at_ kRecord) (sf sRelease) from rfl, ld_at rec17, ofNat_off _ (by decide),
        inL G17 (by have := rA 2 (by decide); omega) (by have := rA 2 (by decide); omega)]; exact sRel_
    rw [test_val hv ((at_val m17 clockAt).trans clk17)]; rfl)
  -- Step 19: `.st .b8 rec_ (sf sUnbonding) 0`
  have hUnb17 : wd m17 (A 2 + sf sUnbonding) = some 500 :=
    (inL G17 (by have := rA 2 (by decide); omega) (by have := rA 2 (by decide); omega)).trans sUnb_
  obtain ⟨m19, hm19⟩ := store_some K17.flat (w := .b8) (a := .ofNat (A 2 + sf sUnbonding)) 0
    (load_some K17.flat hUnb17).1 (by have := rA 2 (by decide); rw [lit_toNat (by omega)]; omega)
  have K19 : Keeps [(A 2 + sf sUnbonding, 8)] m17 m19 := by
    have hk := store_keeps K17.flat hm19
    change Keeps [((UInt64.ofNat (A 2 + sf sUnbonding)).toNat, 8)] m17 m19 at hk
    have := rA 2 (by decide)
    rwa [lit_toNat (by omega)] at hk
  have e19 : (Stm.st .b8 rec_ (sf sUnbonding) 0).eval exRuntime statements 5 1 m17 = .ok m19 := by
    show Res.of ((rec_.val m17).bind fun a => (some (0 : UInt64)).bind fun v => m17.store .b8 (a + off (.ofNat (sf sUnbonding))) v) = .ok m19
    rw [show rec_ = at_ kRecord from rfl, at_val, rec17, Option.bind_some, Option.bind_some, ofNat_off _ (by decide), hm19]; rfl
  have R19' : Roomy 32768 m19 := R17.keeps K19
  have k19_heap : ∀ {p : Nat}, p < 2 ^ 35 → p + 8 ≤ input → wd m19 p = wd m17 p := fun hp hi =>
    K19.wd K17.flat (by omega) fun x hx => by
      cases List.mem_singleton.1 hx
      exact .inl (by have := rA 2 (by decide); dsimp only; omega)
  -- Step 20: `.unless (eq (at_ kAmount) 0) <| token tTransfer (acct 4) (acct 3) vlt (at_ kAmount) true`
  have rHdr19 : ∀ {k : Nat} {x : Dg} {s w : Bool}, k < 7 → exSlots[k]? = some (.new x s w) → Readable m19 (.ofNat (A k)) aData := fun hk hs j hj => by
    rw [K19.rd, G17.rd]; exact rHdrG hk hs j hj
  obtain ⟨m20, e20t, K20⟩ := token_transfer_go (n := 4) (d := 1) K19.flat R19'
    ((k19_heap (by decide) (by decide)).trans (wk G17 (by decide) (W.walk.table 4 (by decide))))
    ((k19_heap (by decide) (by decide)).trans (wk G17 (by decide) (W.walk.table 3 (by decide))))
    ((k19_heap (by decide) (by decide)).trans vlt17)
    ((k19_heap (by decide) (by decide)).trans amt17)
    ⟨rHdr19 (by decide) rfl, rA 4 (by decide)⟩
    ⟨rHdr19 (by decide) rfl, rA 3 (by decide)⟩
    ⟨rHdr19 (by decide) rfl, rA 1 (by decide)⟩
  have e20 : (Stm.unless (Kit.eq (at_ kAmount) 0) (token tTransfer (acct 4) (acct 3) vlt (at_ kAmount) true)).eval exRuntime statements 5 1 m19 = .ok m20 :=
    unless_run_go (by rw [test_val ((at_val m19 kAmount).trans ((k19_heap (by decide) (by decide)).trans amt17)) rfl]; decide) e20t
  -- Step 21: `.unless (ne (w8 rec_ (sf sBonded)) 0) <| ...` (skipped since `sBonded = 1000 ≠ 0`!)
  have rec20 : wd m20 kRecord = some (.ofNat (A 2)) :=
    (K20.wd K19.flat (by decide) (by decide)).trans ((k19_heap (by decide) (by decide)).trans rec17)
  have bon20 : wd m20 (A 2 + sf sBonded) = some 1000 := by
    have h2 : wd m19 (A 2 + sf sBonded) = wd m17 (A 2 + sf sBonded) :=
      K19.wd K17.flat (by have := rA 2 (by decide); omega) fun x hx => by
        cases List.mem_singleton.1 hx
        exact .inl (by change A 2 + sf sBonded + 8 ≤ A 2 + sf sUnbonding; omega)
    have h1 : wd m20 (A 2 + sf sBonded) = wd m19 (A 2 + sf sBonded) :=
      K20.wd K19.flat (by have := rA 2 (by decide); omega) fun x hx => by
        cases List.mem_singleton.1 hx
        exact .inr (Nat.le_trans (by decide : heap + 512 + 2984 ≤ input) (Nat.le_trans (rA 2 (by decide)).1 (Nat.le_add_right _ _)))
    rw [h1, h2]
    exact (inL G17 (by have := rA 2 (by decide); omega) (by have := rA 2 (by decide); omega)).trans sBon_
  have e21 : (Stm.unless (Kit.ne (w8 rec_ (sf sBonded)) 0) (.all [
      put kPlace (Kit.w4 rec_ (sf sPlace)), put kMake 0, page 0 (acct 6), giveUp (acct 6), close rec_ (acct 0)])).eval exRuntime statements 5 1 m20 = .ok m20 :=
    unless_skip_go (by
      have hv : (w8 rec_ (sf sBonded)).val m20 = some 1000 := by
        rw [show w8 rec_ (sf sBonded) = .ld .b8 (at_ kRecord) (sf sBonded) from rfl, ld_at rec20, ofNat_off _ (by decide)]
        exact bon20
      rw [test_val hv rfl]; rfl)
  exact ⟨m20, seq_go e11 (seq_go e12 (seq_go e13 (seq_go (r14 4 1) (seq_go e15 (seq_go e16
    (seq_go e17 (seq_go e18 (seq_go e19 (seq_go e20 e21)))))))))⟩

private theorem release_steps_1_10 {g : GuestMem} {A L : Nat → Nat} {D : Nat}
    (F : Flat g) (W : Walked g 7 A L D 1) (R0 : Roomy 32768 g)
    (rA : ∀ i, i < 7 → input ≤ A i ∧ A i < 2 ^ 40)
    (apart_ne : ∀ i j, i < 7 → j < 7 → i ≠ j → UInt64.ofNat (A i) ≠ .ofNat (A j))
    (k2 : ∀ j, j < 4 → wd g (A 2 + (aKey + 8 * j)) = some (dgW exPdaK j))
    (kProg : ∀ j, j < 4 → wd g (D + 1 + 8 * j) = some (dgW exProgK j))
    (vOwn : ∀ j, j < 4 → wd g (A 1 + (aOwner + 8 * j)) = some (dgW exProgK j))
    (vLen_ : wd g (A 1 + aLen) = some (.ofNat vaultLen))
    (vTag : wd g (A 1 + aData) = some (word "SSQVAULT"))
    (sOwn : ∀ j, j < 4 → wd g (A 2 + (aOwner + 8 * j)) = some (dgW exProgK j))
    (sLen_ : wd g (A 2 + aLen) = some (.ofNat stakerLen))
    (sTag : wd g (A 2 + sf 0) = some stakerTag)
    (sKey_ : ∀ j, j < 4 → wd g (A 2 + (sf sKey + 8 * j)) = some (dgW exStakerK j))
    (sBon_ : wd g (A 2 + sf sBonded) = some 1000)
    (sConv_ : g.load .b1 (.ofNat (A 2 + sf sConvicted)) = some 0)
    (sTo_ : ∀ j, j < 4 → wd g (A 2 + (sf sTo + 8 * j)) = some (dgW exStakerK j))
    (sStood_ : ∀ j, j < 4 → wd g (A 2 + sf (sStood + stoodLen * j + 40)) = some 0)
    (pOwn : ∀ j, j < 4 → wd g (A 3 + (aOwner + 8 * j)) = some (dgW exOtherOwnerK j))
    (bOwn : ∀ j, j < 4 → wd g (A 4 + (aOwner + 8 * j)) = some (dgW exOtherOwnerK j))
    (hTail : ∀ m9, Keeps later g m9 → wd m9 kVault = some (.ofNat (A 1)) → wd m9 kRecord = some (.ofNat (A 2)) →
      ∃ m20, (Stm.all [
        same 753 32 rec_ (acct 0) (sf sKey) aKey, same 754 32 rec_ (acct 3) (sf sPayout) aKey, isBonds 755 (acct 4),
        put kAmount (w8 rec_ (sf sUnbonding)), must 756 (Kit.eq (Kit.w1 rec_ (sf sConvicted)) 0), need 757 [Kit.ne (at_ kAmount) 0, Kit.eq (w8 rec_ (sf sBonded)) 0],
        clock, must 758 (Kit.lt (w8 rec_ (sf sRelease)) slotNow), .st .b8 rec_ (sf sUnbonding) 0,
        .unless (Kit.eq (at_ kAmount) 0) <| token tTransfer (acct 4) (acct 3) vlt (at_ kAmount) true,
        .unless (Kit.ne (w8 rec_ (sf sBonded)) 0) <| .all [
          put kPlace (Kit.w4 rec_ (sf sPlace)), put kMake 0, page 0 (acct 6), giveUp (acct 6), close rec_ (acct 0)]]).eval exRuntime statements 5 1 m9 = .ok m20) :
    ∃ m20, release.eval exRuntime statements 5 1 g = .ok m20 := by
  have h0 : heap = 12884901888 := rfl
  have i0 : input = 17179869184 := rfl
  have haK : aKey = 8 := rfl; have haO : aOwner = 40 := rfl; have haL : aLen = 80 := rfl; have haD : aData = 88 := rfl
  have hsK : sf sKey = 96 := rfl; have hsB : sf sBonded = 192 := rfl; have hsC : sf sConvicted = 220 := rfl; have hsT : sf sTo = 229 := rfl
  have wk : ∀ {u : GuestMem} {q : Nat} {x : UInt64}, Keeps later g u → q + 8 ≤ slices → wd g q = some x → wd u q = some x := fun K hq e =>
    (K.wd F (by have : slices < 2 ^ 64 := (by decide); omega) (fun x hx => by cases List.mem_singleton.1 hx; exact .inl hq)).trans e
  have inL : ∀ {u : GuestMem} {w : MemWidth} {p : Nat}, Keeps later g u → input ≤ p → p < 2 ^ 42 → u.load w (.ofNat p) = g.load w (.ofNat p) :=
    fun K h1 h2 => in_load K F later_low ⟨h1, h2⟩ _
  -- Step 1: `must 750 (le 7 (at_ countAt))`
  have e1 : (must 750 (Kit.le 7 (at_ countAt))).eval exRuntime statements 5 1 g = .ok g :=
    must_go (by rw [test_val rfl ((at_val g countAt).trans W.count)]; decide)
  -- Step 2: `apart 752 releaseApart`
  have e2 : (apart 752 releaseApart).eval exRuntime statements 5 1 g = .ok g := by
    have go : ∀ ps : List (Nat × Nat), (∀ p ∈ ps, p.1 < 7 ∧ p.2 < 7 ∧ p.1 ≠ p.2) →
        (apart 752 ps).eval exRuntime statements 5 1 g = .ok g := fun ps => by
      induction ps with
      | nil => intro _; rfl
      | cons p ps ih =>
        intro hps
        have hp := hps p List.mem_cons_self
        have one : (must 752 (Kit.ne (acct p.1) (acct p.2))).eval exRuntime statements 5 1 g = .ok g :=
          must_go (by
            rw [test_val ((at_val g _).trans (W.walk.table p.1 hp.1)) ((at_val g _).trans (W.walk.table p.2 hp.2.1))]
            simp only [Kit.ne, evalJcc64, Option.some.injEq, bne_iff_ne, ne_eq]
            exact apart_ne p.1 p.2 hp.1 hp.2.1 hp.2.2)
        cases ps with
        | nil => exact one
        | cons q qs => exact seq_go one (ih fun r hr => hps r (List.mem_cons_of_mem _ hr))
    exact go releaseApart (by decide)
  -- Step 3: `must 751 (eq ixl 1)`
  have e3 : (must 751 (Kit.eq ixl 1)).eval exRuntime statements 5 1 g = .ok g :=
    must_go (by rw [test_val ((at_val g lenAt).trans W.long) rfl]; decide)
  -- Step 4-5: `put kVault (acct 1)`, `put kRecord (acct 2)`
  obtain ⟨m4, r4, K4, w4⟩ := put_goes_ (S := exRuntime) (fs := statements) (p := kVault) F R0 (by decide) ((at_val g _).trans (W.walk.table 1 (by decide)))
  have G4 : Keeps later g m4 := to_later K4 (by decide)
  obtain ⟨m5, r5, K5, w5⟩ := put_goes_ (S := exRuntime) (fs := statements) (p := kRecord) K4.flat (R0.keeps K4) (by decide)
    ((at_val m4 _).trans (wk G4 (by decide) (W.walk.table 2 (by decide))))
  have G5 : Keeps later g m5 := G4.trans (to_later K5 (by decide))
  have vlt5 : wd m5 kVault = some (.ofNat (A 1)) := (K5.wd K4.flat (by decide) (by decide)).trans w4
  have rec5 : wd m5 kRecord = some (.ofNat (A 2)) := w5
  have R5 : Roomy 32768 m5 := R0.keeps G5
  -- Step 6: `isVault vlt`
  have e6 : (isVault vlt).eval exRuntime statements 5 1 m5 = .ok m5 := by
    have e6a : (owned 10 vlt).eval exRuntime statements 5 1 m5 = .ok m5 := same32_go fun j hj => by
      refine ⟨dgW exProgK j, ?_, ?_⟩
      · rw [show w8 vlt (aOwner + 8 * j) = .ld .b8 (at_ kVault) (aOwner + 8 * j) from rfl, ld_at vlt5,
          ofNat_off _ (by omega), inL G5 (by have := rA 1 (by decide); omega) (by have := rA 1 (by decide); omega)]
        exact vOwn j hj
      · rw [show w8 pid (0 + 8 * j) = .ld .b8 (at_ idAt) (0 + 8 * j) from rfl, ld_at (wk G5 (by decide) W.prog),
          ofNat_off _ (by omega), Nat.zero_add, inL G5 (by have := W.low; omega) (by have := W.high; omega)]
        exact kProg j hj
    have e6b : (must 11 (Kit.eq (w8 vlt aLen) (lit vaultLen))).eval exRuntime statements 5 1 m5 = .ok m5 := must_go (by
      have hv : (w8 vlt aLen).val m5 = some (.ofNat vaultLen) := by
        rw [show w8 vlt aLen = .ld .b8 (at_ kVault) aLen from rfl, ld_at vlt5, ofNat_off _ (by decide),
          inL G5 (by have := rA 1 (by decide); omega) (by have := rA 1 (by decide); omega)]; exact vLen_
      rw [test_val hv rfl]; rfl)
    have e6c : (must 12 (Kit.eq (w8 vlt aData) (.lit (word "SSQVAULT")))).eval exRuntime statements 5 1 m5 = .ok m5 := must_go (by
      have hv : (w8 vlt aData).val m5 = some (word "SSQVAULT") := by
        rw [show w8 vlt aData = .ld .b8 (at_ kVault) aData from rfl, ld_at vlt5, ofNat_off _ (by decide),
          inL G5 (by have := rA 1 (by decide); omega) (by have := rA 1 (by decide); omega)]; exact vTag
      rw [test_val hv rfl]; rfl)
    exact seq_go e6a (seq_go e6b e6c)
  -- Step 7-8: `notOurs 749 (acct 3)`, `notOurs 749 (acct 4)`
  have notOurs_go : ∀ (k : Nat), k < 7 → (∀ j, j < 4 → wd g (A k + (aOwner + 8 * j)) = some (dgW exOtherOwnerK j)) →
      (notOurs 749 (acct k)).eval exRuntime statements 5 1 m5 = .ok m5 := fun k hk hko => by
    have tk : wd m5 (table + 8 * k) = some (.ofNat (A k)) := wk G5 (by have : table + 8 * 7 ≤ slices := (by decide); omega) (W.walk.table k hk)
    have ha0 : (w8 (acct k) (aOwner + 0)).val m5 = some (dgW exOtherOwnerK 0) := by
      rw [show w8 (acct k) (aOwner + 0) = .ld .b8 (at_ (table + 8 * k)) aOwner from rfl, ld_at tk,
        ofNat_off _ (by decide), inL G5 (by have := rA k hk; omega) (by have := rA k hk; omega)]
      have h0 := hko 0 (by decide); rw [Nat.mul_zero, Nat.add_zero] at h0; exact h0
    have hp0 : (w8 pid (0 + 0)).val m5 = some (dgW exProgK 0) := by
      rw [show w8 pid (0 + 0) = .ld .b8 (at_ idAt) 0 from rfl, ld_at (wk G5 (by decide) W.prog),
        ofNat_off _ (by decide), Nat.add_zero, inL G5 (by have := W.low; omega) (by have := W.high; omega)]
      have h0 := kProg 0 (by decide); rw [Nat.mul_zero, Nat.add_zero] at h0; exact h0
    exact seq_go (differ32_first_go (oa := aOwner) (ob := 0) (by simpa using ha0) (by simpa using hp0) (by decide))
      (nonzero32_first_go (oa := aOwner) (by simpa using ha0) (by decide))
  have e7 := notOurs_go 3 (by decide) pOwn
  have e8 := notOurs_go 4 (by decide) bOwn
  -- Step 9: `isStaker rec_` (`put kAcc rec_ ++ .call fStaker`)
  obtain ⟨m9a, r9a, K9a, w9a⟩ := put_goes_ (S := exRuntime) (fs := statements) (p := kAcc) K5.flat R5 (by decide) ((at_val m5 kRecord).trans rec5)
  have G9a : Keeps later g m9a := G5.trans (to_later K9a (by decide))
  have R9a : Roomy 32768 m9a := R0.keeps G9a
  have vlt9a : wd m9a kVault = some (.ofNat (A 1)) := (K9a.wd K5.flat (by decide) (by decide)).trans vlt5
  have rec9a : wd m9a kRecord = some (.ofNat (A 2)) := (K9a.wd K5.flat (by decide) (by decide)).trans rec5
  have estk : ∃ m9, stakerF.eval exRuntime statements 4 2 m9a = .ok m9 ∧ Keeps stakerOuts m9a m9 := by
    have eo : (owned 702 (at_ kAcc)).eval exRuntime statements 4 2 m9a = .ok m9a := same32_go fun j hj => by
      refine ⟨dgW exProgK j, ?_, ?_⟩
      · rw [show w8 (at_ kAcc) (aOwner + 8 * j) = .ld .b8 (at_ kAcc) (aOwner + 8 * j) from rfl, ld_at w9a,
          ofNat_off _ (by omega), inL G9a (by have := rA 2 (by decide); omega) (by have := rA 2 (by decide); omega)]
        exact sOwn j hj
      · rw [show w8 pid (0 + 8 * j) = .ld .b8 (at_ idAt) (0 + 8 * j) from rfl, ld_at (wk G9a (by decide) W.prog),
          ofNat_off _ (by omega), Nat.zero_add, inL G9a (by have := W.low; omega) (by have := W.high; omega)]
        exact kProg j hj
    have esh : (shaped 703 (at_ kAcc)).eval exRuntime statements 4 2 m9a = .ok m9a := by
      have s1 : (must 703 (Kit.eq (w8 (at_ kAcc) aLen) (lit stakerLen))).eval exRuntime statements 4 2 m9a = .ok m9a := must_go (by
        have hv : (w8 (at_ kAcc) aLen).val m9a = some (.ofNat stakerLen) := by
          rw [show w8 (at_ kAcc) aLen = .ld .b8 (at_ kAcc) aLen from rfl, ld_at w9a, ofNat_off _ (by decide),
            inL G9a (by have := rA 2 (by decide); omega) (by have := rA 2 (by decide); omega)]; exact sLen_
        rw [test_val hv rfl]; rfl)
      have s2 : (must 703 (Kit.eq (w8 (at_ kAcc) (sf 0)) (.lit stakerTag))).eval exRuntime statements 4 2 m9a = .ok m9a := must_go (by
        have hv : (w8 (at_ kAcc) (sf 0)).val m9a = some stakerTag := by
          rw [show w8 (at_ kAcc) (sf 0) = .ld .b8 (at_ kAcc) (sf 0) from rfl, ld_at w9a, ofNat_off _ (by decide),
            inL G9a (by have := rA 2 (by decide); omega) (by have := rA 2 (by decide); have : sf 0 = 88 := rfl; omega)]; exact sTag
        rw [test_val hv rfl]; rfl)
      have s3 : (must 703 (Kit.le (Kit.w1 (at_ kAcc) (sf sConvicted)) 1)).eval exRuntime statements 4 2 m9a = .ok m9a := must_go (by
        have hv : (Kit.w1 (at_ kAcc) (sf sConvicted)).val m9a = some 0 := by
          rw [show Kit.w1 (at_ kAcc) (sf sConvicted) = .ld .b1 (at_ kAcc) (sf sConvicted) from rfl, ld_at w9a, ofNat_off _ (by decide),
            inL G9a (by have := rA 2 (by decide); omega) (by have := rA 2 (by decide); omega)]; exact sConv_
        rw [test_val hv rfl]; rfl)
      exact seq_go s1 (seq_go s2 s3)
    obtain ⟨q1, rq1, Kq1, -⟩ := put_goes_ (S := exRuntime) (fs := statements) (p := nameAt 0) (e := .lit (word "SSQSTAKE")) K9a.flat R9a (by decide) rfl
    have Rq1 := R9a.keeps Kq1
    have slSt : ∀ {u : GuestMem} {o : Nat} {e : E} {v : UInt64}, Flat u → Roomy 32768 u → o + 8 ≤ 192 → e.val u = some v →
        ∃ m, (Stm.st .b8 (lit slices) o e).eval exRuntime statements 4 2 u = .ok m ∧ Keeps [(slices, 192)] u m := fun {u o e v} Fu Ru ho he => by
      have hsl : heap ≤ slices ∧ slices + 200 ≤ heap + 32768 ∧ slices + 200 < 2 ^ 64 := by decide
      have eq_a : UInt64.ofNat slices + off (.ofNat o) = .ofNat (slices + o) := ofNat_off slices (by omega)
      have np : (UInt64.ofNat (slices + o)).toNat = slices + o := lit_toNat (by omega)
      obtain ⟨m, hm⟩ := store_some Fu (w := .b8) (a := .ofNat (slices + o)) v (heap_there Ru (by rw [np]; simp [size]; omega)) (by rw [np]; omega)
      have K := (store_keeps Fu hm).widen (W' := [(slices, 192)]) fun x hx => by
        cases List.mem_singleton.1 hx; rw [np]; exact ⟨_, List.mem_singleton_self _, by omega, by simp [size]; omega⟩
      refine ⟨m, ?_, K⟩
      show Res.of ((some (UInt64.ofNat slices)).bind fun a => (e.val u).bind fun v => u.store .b8 (a + off (.ofNat o)) v) = .ok m
      rw [Option.bind_some, he, Option.bind_some, eq_a, hm]; rfl
    obtain ⟨q2, eq2, Kq2⟩ := slSt Kq1.flat Rq1 (o := 0) (e := lit (nameAt 0)) (by decide) rfl
    obtain ⟨q3, eq3, Kq3⟩ := slSt Kq2.flat (Rq1.keeps Kq2) (o := 8) (e := 8) (by decide) rfl
    have Kq23 := Kq2.trans Kq3
    have vlt_q3 : (vlt + lit aKey).val q3 = some (.ofNat (A 1 + aKey)) := by
      rw [← ofNat_add]; exact val2 (op := .add) (by show (at_ kVault).val q3 = _; rw [at_val, Kq23.wd Kq1.flat (by decide) (by decide), Kq1.wd K9a.flat (by decide) (by decide), vlt9a]) rfl
    obtain ⟨q4, eq4, Kq4⟩ := slSt Kq3.flat (Rq1.keeps Kq23) (o := 16) (by decide) vlt_q3
    have Kq24 := Kq23.trans Kq4
    obtain ⟨q5, eq5, Kq5⟩ := slSt Kq4.flat (Rq1.keeps Kq24) (o := 24) (e := 32) (by decide) rfl
    have Kq25 := Kq24.trans Kq5
    have acc_q5 : (at_ kAcc + lit (sf sKey)).val q5 = some (.ofNat (A 2 + sf sKey)) := by
      rw [← ofNat_add]; exact val2 (op := .add) (by rw [at_val, Kq25.wd Kq1.flat (by decide) (by decide), Kq1.wd K9a.flat (by decide) (by decide), w9a]) rfl
    obtain ⟨q6, eq6, Kq6⟩ := slSt Kq5.flat (Rq1.keeps Kq25) (o := 32) (by decide) acc_q5
    have Kq26 := Kq25.trans Kq6
    obtain ⟨q7, eq7, Kq7⟩ := slSt Kq6.flat (Rq1.keeps Kq26) (o := 40) (e := 32) (by decide) rfl
    have Kq27 := Kq26.trans Kq7
    have Rq7 := Rq1.keeps Kq27
    obtain ⟨p1, hp1⟩ := write_goes (l := dgB exPdaK) Kq7.flat (a := .ofNat pdaAt) (heap_there Rq7 (by rw [dgB_length]; decide)) (.inr (by decide))
    have Kp1 := (write_ok Kq7.flat hp1).1
    obtain ⟨m9, hp2⟩ := write_goes (l := [255]) Kp1.flat (a := .ofNat bumpAt) (heap_there (Rq7.keeps Kp1) (by decide)) (.inr (by decide))
    have hp12 : (write (dgB exPdaK) (.ofNat pdaAt) q7).bind (write [255] (.ofNat bumpAt)) = some m9 := by rw [hp1]; exact hp2
    obtain ⟨Kp12, hdg9, -⟩ := found_put Kq7.flat pda_apart hp12
    have K9 : Keeps stakerOuts m9a m9 :=
      ((Kq1.mono (by decide)).trans (Kq27.mono (by decide))).trans (Kp12.mono (by decide))
    have efind : (Stm.sys sysFindPda [lit slices, lit 3, pid, lit pdaAt, lit bumpAt]).eval exRuntime statements 4 2 q7 = .ok m9 := by
      have hpid7 : pid.val q7 = some (.ofNat (D + 1)) := by
        rw [show pid = at_ idAt from rfl, at_val, Kq27.wd Kq1.flat (by decide) (by decide), Kq1.wd K9a.flat (by decide) (by decide), wk G9a (by decide) W.prog]
      show Res.of ((vals q7 [lit slices, lit 3, pid, lit pdaAt, lit bumpAt]).bind fun vs =>
        (exRuntime sysFindPda vs q7).bind fun (r, m) => if r = 0 then some m else none) = .ok m9
      simp only [vals, E.val, lit, hpid7, Option.bind_some, Option.map_some]
      unfold exRuntime
      rw [ite_eq_left Kq7.flat, ite_eq_left rfl]; dsimp only; rw [hp12]; rfl
    have epda : (isPda 704 (at_ kAcc)).eval exRuntime statements 4 2 m9 = .ok m9 := same32_go fun j hj => by
      have hacc9 : wd m9 kAcc = some (.ofNat (A 2)) := (K9.wd K9a.flat (by decide) (by decide)).trans w9a
      have Gm9 : Keeps later g m9 := G9a.trans (to_later K9 (by decide))
      have rPda : Readable m9 (.ofNat pdaAt) 32 := heap_there (R9a.keeps K9) (by decide)
      refine ⟨dgW exPdaK j, ?_, ?_⟩
      · rw [show w8 (at_ kAcc) (aKey + 8 * j) = .ld .b8 (at_ kAcc) (aKey + 8 * j) from rfl, ld_at hacc9,
          ofNat_off _ (by omega), inL Gm9 (by have := rA 2 (by decide); omega) (by have := rA 2 (by decide); omega)]
        exact k2 j hj
      · rw [show w8 (lit pdaAt) (0 + 8 * j) = .ld .b8 (lit pdaAt) (0 + 8 * j) from rfl, Nat.zero_add]
        show m9.load .b8 (.ofNat pdaAt + off (.ofNat (8 * j))) = some (dgW exPdaK j)
        rw [ofNat_off _ (by omega)]
        exact dgB_word K9.flat (by rw [bytes_dg, hdg9]) rPda hj
    exact ⟨m9, seq_go eo (seq_go esh (seq_go (seq_go (rq1 3 2) (seq_go (seq_go (seq_go eq2 eq3) (seq_go (seq_go eq4 eq5) (seq_go eq6 eq7))) efind)) epda)), K9⟩
  obtain ⟨m9, estk, K9⟩ := estk
  have e9 : (isStaker rec_).eval exRuntime statements 5 1 m5 = .ok m9 :=
    seq_go (r9a 4 1) (by show (if (1 : Nat) < 63 then stakerF.eval exRuntime statements 4 2 m9a else Res.no) = .ok m9; exact estk)
  have G9 : Keeps later g m9 := G9a.trans (to_later K9 (by decide))
  have vlt9 : wd m9 kVault = some (.ofNat (A 1)) := (K9.wd K9a.flat (by decide) (by decide)).trans vlt9a
  have rec9 : wd m9 kRecord = some (.ofNat (A 2)) := (K9.wd K9a.flat (by decide) (by decide)).trans rec9a
  -- Step 10: `.call fClear`
  have e10 : (Stm.call fClear).eval exRuntime statements 5 1 m9 = .ok m9 := by
    show (if (1 : Nat) < 63 then clearF.eval exRuntime statements 4 2 m9 else Res.no) = .ok m9
    have h_bon : (w8 rec_ (sf sBonded)).val m9 = some 1000 := by
      rw [show w8 rec_ (sf sBonded) = .ld .b8 (at_ kRecord) (sf sBonded) from rfl, ld_at rec9, ofNat_off _ (by decide),
        inL G9 (by have := rA 2 (by decide); omega) (by have := rA 2 (by decide); omega)]; exact sBon_
    have h_oth : (other32 rec_ rec_ (sf sTo) (sf sKey)).val m9 = some 0 := by
      have eqw : ∀ j, j < 4 → (E.bin .xor (w8 rec_ (sf sTo + 8 * j)) (w8 rec_ (sf sKey + 8 * j))).val m9 = some 0 := fun j hj => by
        have h1 : (w8 rec_ (sf sTo + 8 * j)).val m9 = some (dgW exStakerK j) := by
          rw [show w8 rec_ (sf sTo + 8 * j) = .ld .b8 (at_ kRecord) (sf sTo + 8 * j) from rfl, ld_at rec9,
            ofNat_off _ (by omega), inL G9 (by have := rA 2 (by decide); omega) (by have := rA 2 (by decide); omega)]
          exact sTo_ j hj
        have h2 : (w8 rec_ (sf sKey + 8 * j)).val m9 = some (dgW exStakerK j) := by
          rw [show w8 rec_ (sf sKey + 8 * j) = .ld .b8 (at_ kRecord) (sf sKey + 8 * j) from rfl, ld_at rec9,
            ofNat_off _ (by omega), inL G9 (by have := rA 2 (by decide); omega) (by have := rA 2 (by decide); omega)]
          exact sKey_ j hj
        rw [val2 (op := .xor) h1 h2]; exact congrArg some UInt64.xor_self
      unfold other32
      rw [val2 (op := .or) (val2 (op := .or) (eqw 0 (by decide)) (eqw 1 (by decide))) (val2 (op := .or) (eqw 2 (by decide)) (eqw 3 (by decide)))]
      rfl
    have j0 : (Stm.unless (Kit.eq (w8 rec_ (sf sBonded)) 0) <| Stm.unless (Kit.eq (other32 rec_ rec_ (sf sTo) (sf sKey)) 0) <| .all [
        stakerAt (rec_ + lit (sf sTo)), put kFound 0, put kJ 0,
        .loop (.all [
          put kAt (w8 (lit table + .bin .lsh (at_ kJ) 3)), .unless (Kit.ne (other32 (at_ kAt) (lit pdaAt) aKey 0) 0) <| put kFound (at_ kAt), put kJ (at_ kJ + 1)]) (Kit.lt (at_ kJ) (at_ countAt)),
        must 708 (Kit.ne (at_ kFound) 0),
        .unless (Kit.ne (other32 (at_ kFound) pid aOwner 0) 0) <| .all [shaped 709 (at_ kFound), put kGuilty (at_ kFound), .call fOwed, must 710 (Kit.eq (at_ kOwed) 0)]]).eval exRuntime statements 4 2 m9 = .ok m9 :=
      unless_run_go (by rw [test_val h_bon rfl]; decide) (unless_skip_go (by rw [test_val h_oth rfl]; decide))
    have jk : ∀ j, j < 4 → ∀ s : Stm, (Stm.unless (Kit.eq (w8 rec_ (sf (sStood + stoodLen * j + 40))) 0) s).eval exRuntime statements 4 2 m9 = .ok m9 := fun j hj s =>
      unless_skip_go (by
        have hsf : sf (sStood + stoodLen * j + 40) < 32768 := by simp [sf, sStood, stoodLen]; omega
        have hv : (w8 rec_ (sf (sStood + stoodLen * j + 40))).val m9 = some 0 := by
          rw [show w8 rec_ (sf (sStood + stoodLen * j + 40)) = .ld .b8 (at_ kRecord) (sf (sStood + stoodLen * j + 40)) from rfl, ld_at rec9,
            ofNat_off _ hsf, inL G9 (by have := rA 2 (by decide); omega) (by have := rA 2 (by decide); omega)]
          exact sStood_ j hj
        rw [test_val hv rfl]; rfl)
    exact seq_go j0 (seq_go (jk 0 (by decide) _) (seq_go (jk 1 (by decide) _) (seq_go (jk 2 (by decide) _) (jk 3 (by decide) _))))
  obtain ⟨m20, eTail⟩ := hTail m9 G9 vlt9 rec9
  exact ⟨m20, seq_go e1 (seq_go e2 (seq_go e3 (seq_go (r4 4 1) (seq_go (r5 4 1) (seq_go e6 (seq_go e7 (seq_go e8 (seq_go e9 (seq_go e10 eTail)))))))))⟩

set_option maxRecDepth 100000 in
/-- **Concrete real example meeting EVERY hypothesis of `release_ok`**:
7 accounts, 1-byte `opRelease` instruction, staker with `sBonded = 1000`, `sUnbonding = 500`,
`sRelease = 99`, `sConvicted = 0`, clock at slot `100`. Proves `Tidy exRuntime`, `Began`,
`release.eval = .ok g'`, and applies `release_ok` to recover `Released` with `99 < 100`. -/
theorem release_example :
    ∃ g0 g g' A L D,
      Tidy exRuntime ∧
      Began g0 g 7 A L D 1 ∧
      release.eval exRuntime statements 5 1 g = .ok g' ∧
      Released exRuntime g 7 A D 1 ∧
      wd g (A 2 + sf sRelease) = some 99 ∧
      (∀ t, Clock exRuntime t → t = 100) := by
  let g0 := inputOf exWorld exProgK exSlots exData
  obtain ⟨F0, La, W0, hprog, hbytes, hread⟩ := input_laid (I := exProgK) ex_allowed (data := exData) (by decide)
  -- Where the accounts lie, by name: the kernel would count their bytes to add to one of these.
  obtain ⟨P, eP⟩ : ∃ P, P = slotAt exWorld exSlots := ⟨_, rfl⟩
  obtain ⟨A, eA⟩ : ∃ A, A = headOf exWorld exSlots := ⟨_, rfl⟩
  obtain ⟨L, eL⟩ : ∃ L, L = lenOf exWorld exSlots := ⟨_, rfl⟩
  obtain ⟨D, eD⟩ : ∃ D, D = dataOf exWorld exSlots := ⟨_, rfl⟩
  rw [← eP, ← eA, ← eL, ← eD] at La
  rw [← eD] at W0 hprog hbytes hread
  have hfirst : g0.load .b1 (.ofNat D) = some (.ofNat opRelease) := by
    have r1 : Readable g0 (.ofNat D) 1 := fun k hk => hread k (by simpa [exData] using hk)
    rw [load_word F0 (w := .b1) r1]
    have b0 : (memOf g0).byte (.ofNat D) = .ofNat opRelease := by
      have := congrArg (fun l : List UInt8 => l[0]?) hbytes
      change (bytesAt g0 (.ofNat D) 1)[0]? = some (.ofNat opRelease) at this
      simp only [bytesAt, List.range_one, List.map_cons, List.map_nil,
        List.getElem?_cons_zero, Option.some.injEq] at this
      rwa [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at this
    change some ((memOf g0).byte (.ofNat D)).toUInt64 = some (.ofNat opRelease)
    rw [b0]; rfl
  obtain ⟨m0, g, -, -, -, -, -, -, B, Wg⟩ := starts (S := exRuntime) F0 La W0 (by decide) hfirst
  have F := B.flat
  have W := B.walked
  have h0 : heap = 12884901888 := rfl
  have i0 : input = 17179869184 := rfl
  have haK : aKey = 8 := rfl; have haO : aOwner = 40 := rfl; have haL : aLen = 80 := rfl; have haD : aData = 88 := rfl
  have hsK : sf sKey = 96 := rfl; have hsP : sf sPayout = 160 := rfl; have hsB : sf sBonded = 192 := rfl
  have hsU : sf sUnbonding = 200 := rfl; have hsR : sf sRelease = 208 := rfl; have hsC : sf sConvicted = 220 := rfl
  have hsT : sf sTo = 229 := rfl; have hvB : sf vBond = 226 := rfl
  have hD_lo : input ≤ D := by have := W.low; omega
  have hD_hi : D + 1 + 32 < 2 ^ 42 := by have := W.high; have : exData.length = 1 := rfl; omega
  have K0 : Keeps own_ g0 g := B.kept
  obtain ⟨_, hheap⟩ := Wg.heap
  have R0 : Roomy 32768 g := roomy_of F (o := 32760) (by decide) hheap
  -- Read properties of each account in `g` via `input_shows`.
  have acc_was : ∀ {k : Nat} {x : Dg} {s w : Bool}, exSlots[k]? = some (.new x s w) →
      AsWas g0 (A k) (exWorld x) x s w := fun {k x s w} hk => by
    have : A k = P k := by rw [eA, eP]; unfold headOf; rw [hk]
    rw [this, eP]; exact input_shows (I := exProgK) ex_allowed (by decide) hk
  have w0 := acc_was (k := 0) (x := exStakerK) (s := false) (w := true) rfl
  have w1 := acc_was (k := 1) (x := exVaultK) (s := false) (w := true) rfl
  have w2 := acc_was (k := 2) (x := exPdaK) (s := false) (w := true) rfl
  have w3 := acc_was (k := 3) (x := exPayoutK) (s := false) (w := true) rfl
  have w4 := acc_was (k := 4) (x := exBondsK) (s := false) (w := true) rfl
  have rA : ∀ i, i < 7 → input ≤ A i ∧ A i < 2 ^ 40 := fun i hi => by
    have h1 : input + 8 ≤ A i := W.walk.low i hi
    have h2 : A i + span (L i) ≤ D - 8 := W.walk.top i hi
    have h3 := W.high
    simp only [span] at h2; omega
  have inG_wd : ∀ {p : Nat}, input ≤ p → p < 2 ^ 42 → wd g p = wd g0 p :=
    fun h1 h2 => input_same F0 K0 h1 h2
  have dgG : ∀ {p : Nat} {d : Dg}, input ≤ p → p < 2 ^ 41 → dgOf g0 (.ofNat p) = d → Readable g0 (.ofNat p) 32 →
      ∀ j, j < 4 → wd g (p + 8 * j) = some (dgW d j) := fun {p d} h1 h2 hdg hr j hj => by
    have hb : bytesAt g0 (.ofNat p) 32 = dgB d := by rw [bytes_dg, hdg]
    rw [inG_wd (by omega) (by omega)]
    exact dgB_word F0 hb hr hj
  have rHdr : ∀ {k : Nat} {x : Dg} {s w : Bool}, k < 7 → exSlots[k]? = some (.new x s w) → Readable g0 (.ofNat (A k)) aData := fun {k x s w} hk hs => by
    have short := input_short (I := exProgK) ex_allowed (data := exData) (by decide)
    obtain ⟨a, c, e, at_⟩ := input_cut (I := exProgK) (data := exData) hs
    have hAk : A k = input + a.length := by rw [eA]; unfold headOf; rw [hs, ← at_]
    intro j hj
    have hlt : a.length + j < (inputBytes exWorld exProgK exSlots exData).length := by
      rw [e, List.length_append, List.length_append]
      have sl : (slotBytes exWorld (.new x s w)).length = stride (exWorld x).len := accBytes_length _ _ _ _
      simp only [stride] at sl; omega
    have mb := (mem_byte short hlt).2
    rwa [hAk, ofNat_add, Nat.add_assoc]
  have rKey : ∀ {k : Nat} {x : Dg} {s w : Bool}, k < 7 → exSlots[k]? = some (.new x s w) → Readable g0 (.ofNat (A k + aKey)) 32 := fun {k x s w} hk hs j hj => by
    have := rHdr hk hs (aKey + j) (by have : aKey = 8 := rfl; have : aData = 88 := rfl; omega)
    rwa [ofNat_add, ← Nat.add_assoc, ← ofNat_add] at this
  have k0 : ∀ j, j < 4 → wd g (A 0 + (aKey + 8 * j)) = some (dgW exStakerK j) := fun j hj => by
    rw [← Nat.add_assoc]; exact dgG (by have := rA 0 (by decide); omega) (by have := rA 0 (by decide); omega) w0.key (rKey (by decide) rfl) j hj
  have k2 : ∀ j, j < 4 → wd g (A 2 + (aKey + 8 * j)) = some (dgW exPdaK j) := fun j hj => by
    rw [← Nat.add_assoc]; exact dgG (by have := rA 2 (by decide); omega) (by have := rA 2 (by decide); omega) w2.key (rKey (by decide) rfl) j hj
  have k3 : ∀ j, j < 4 → wd g (A 3 + (aKey + 8 * j)) = some (dgW exPayoutK j) := fun j hj => by
    rw [← Nat.add_assoc]; exact dgG (by have := rA 3 (by decide); omega) (by have := rA 3 (by decide); omega) w3.key (rKey (by decide) rfl) j hj
  have k4 : ∀ j, j < 4 → wd g (A 4 + (aKey + 8 * j)) = some (dgW exBondsK j) := fun j hj => by
    rw [← Nat.add_assoc]; exact dgG (by have := rA 4 (by decide); omega) (by have := rA 4 (by decide); omega) w4.key (rKey (by decide) rfl) j hj
  -- Program id words at `D + 1`.
  have rProg_ : Readable g0 (.ofNat (D + 1)) 32 := fun j hj => by
    have := W0.input
    have e4 : inputBytes exWorld exProgK exSlots exData =
        (leB 8 (.ofNat exSlots.length) ++ exSlots.flatMap (slotBytes exWorld) ++ leB 8 (.ofNat exData.length) ++ exData) ++ (dgB exProgK ++ []) := by
      simp only [inputBytes, List.append_assoc, List.append_nil]
    have short := input_short (I := exProgK) ex_allowed (data := exData) (by decide)
    have p := (mem_part (by rw [← e4]; exact short)).2
    rw [← e4] at p
    simp only [List.length_append, leB_length, dgB_length] at p
    have hD1 : input + (8 + (exSlots.flatMap (slotBytes exWorld)).length + 8 + exData.length) = D + 1 := by
      rw [eD]; unfold dataOf slotAt exData; rw [List.take_length]; simp only [List.length_singleton]; omega
    rw [hD1] at p; exact p j hj
  have kProg : ∀ j, j < 4 → wd g (D + 1 + 8 * j) = some (dgW exProgK j) := fun j hj =>
    dgG (by have := W.low; omega) (by have := W.high; omega) hprog rProg_ j hj
  -- Helper to read bytes from `exAcc` inside `g` via `AsWas.same`.
  have rd_exAcc : ∀ {k : Nat} {x o : Dg} {lam : UInt64} {d : List UInt8} {s w : Bool},
      k < 7 → exSlots[k]? = some (.new x s w) → exWorld x = exAcc o lam d → d.length < 2 ^ 20 →
      (∀ j, j < 4 → wd g (A k + (aOwner + 8 * j)) = some (dgW o j)) ∧
      wd g (A k + aLen) = some (.ofNat d.length) ∧
      (∀ (a b c : List UInt8), d = a ++ (b ++ c) →
        bytesAt g (.ofNat (A k + (aData + a.length))) b.length = b ∧
        Readable g (.ofNat (A k + (aData + a.length))) b.length) := fun {k x o lam d s w} hk hs hwx hd => by
    have sh := acc_was hs
    rw [hwx] at sh
    have fu := (exAcc_is (o := o) (lam := lam) hd).1
    have hln : (exAcc o lam d).len = d.length := by
      unfold Acc.len; rw [(exAcc_is (o := o) (lam := lam) hd).2.1]; exact lit_toNat (by omega)
    have hAk := rA k hk
    have hown : ∀ j, j < 4 → wd g (A k + (aOwner + 8 * j)) = some (dgW o j) := fun j hj => by
      rw [inG_wd (by omega) (by omega), (sh.word F0 fu (o := aOwner + 8 * j) (by omega) (by rw [hln]; omega)).1,
        (exAcc_is (o := o) (lam := lam) hd).2.2.1 j hj]
      have sh0 : (dgB o).length < 2 ^ 31 := by rw [dgB_length]; decide
      have Fdg := mem_flat sh0
      have mp := mem_part (a := []) (b := dgB o) (c := []) (by simp [dgB_length])
      simp only [List.length_nil, Nat.add_zero, List.nil_append, List.append_nil, dgB_length] at mp
      have w := dgB_word Fdg mp.1 mp.2 hj
      rw [wAt_load Fdg w]
    have hlen : wd g (A k + aLen) = some (.ofNat d.length) := by
      rw [inG_wd (by omega) (by omega), (sh.word F0 fu (o := aLen) (by decide) (by rw [hln]; omega)).1,
        (exAcc_is (o := o) (lam := lam) hd).2.1]
    refine ⟨hown, hlen, fun a b c e => ?_⟩
    have hlen_eq : d.length = a.length + b.length + c.length := by rw [e]; simp only [List.length_append]; omega
    have hr0 : Readable g0 (.ofNat (A k + (aData + a.length))) b.length := fun i hi => by
      have := (sh.same (aData + a.length + i) (by have : aOwner = 40 := rfl; have : aData = 88 := rfl; omega) (by rw [hln]; omega)).2
      rwa [ofNat_add, show A k + (aData + a.length) + i = A k + (aData + a.length + i) by omega]
    have hr : Readable g (.ofNat (A k + (aData + a.length))) b.length := fun i hi => by
      rw [K0.rd]; exact hr0 i hi
    refine ⟨?_, hr⟩
    have hpart := (exAcc_is (o := o) (lam := lam) hd).2.2.2 a b c e
    rw [← hpart]
    refine List.ext_getElem (by simp [bytesAt]) fun i hi1 hi2 => ?_
    simp only [bytesAt, List.getElem_map, List.getElem_range]
    have hi : i < b.length := by simp [bytesAt] at hi1; exact hi1
    have hKbyte : (memOf g).byte (.ofNat (A k + (aData + a.length)) + .ofNat i) = (memOf g0).byte (.ofNat (A k + (aData + a.length)) + .ofNat i) :=
      K0.byte _ fun ⟨w, hw, a1, a2⟩ => by
        cases List.mem_singleton.1 hw
        rw [ofNat_add, lit_toNat (by omega)] at a2; simp only [heap, input] at *; omega
    rw [hKbyte, ofNat_add, ofNat_add, show A k + (aData + a.length) + i = A k + (aData + a.length + i) by omega,
      (sh.same (aData + a.length + i) (by have : aOwner = 40 := rfl; have : aData = 88 := rfl; omega) (by rw [hln]; omega)).1]
    show (memOf (exAcc o lam d).g).byte (.ofNat (input + (aData + a.length + i))) =
      (memOf (exAcc o lam d).g).byte (.ofNat (input + (aData + a.length) + i))
    rw [show input + (aData + a.length + i) = input + (aData + a.length) + i by omega]
  -- Extract concrete fields of Vault (acct 1), Staker (acct 2), Payout (acct 3), Bonds (acct 4).
  have hv_w : exWorld exVaultK = exAcc exProgK 1000 exVaultData := by unfold exWorld; rw [ite_eq_left rfl]
  have hs_w : exWorld exPdaK = exAcc exProgK 1000 exStakerData := by unfold exWorld; rw [ite_eq_right (by decide), ite_eq_left rfl]
  have hp_w : exWorld exPayoutK = exAcc exOtherOwnerK 1000 [] := by
    unfold exWorld; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (.inl rfl)]
  have hb_w : exWorld exBondsK = exAcc exOtherOwnerK 1000 [] := by
    unfold exWorld; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (.inr rfl)]
  obtain ⟨vOwn, vLen_, vBytes⟩ := rd_exAcc (k := 1) (by decide) rfl hv_w (by rw [exVaultData_len]; decide)
  obtain ⟨sOwn, sLen_, sBytes⟩ := rd_exAcc (k := 2) (by decide) rfl hs_w (by rw [exStakerData_len]; decide)
  obtain ⟨pOwn, -, -⟩ := rd_exAcc (k := 3) (by decide) rfl hp_w (by decide)
  obtain ⟨bOwn, -, -⟩ := rd_exAcc (k := 4) (by decide) rfl hb_w (by decide)
  rw [exVaultData_len] at vLen_
  rw [exStakerData_len] at sLen_
  -- Vault tag and vBond
  have vTag : wd g (A 1 + aData) = some (word "SSQVAULT") := by
    obtain ⟨hb, hr⟩ := vBytes [] (leB 8 (word "SSQVAULT")) _ rfl
    simp only [List.length_nil, Nat.add_zero, leB_length] at hb hr
    exact Vault.word_of F hb hr
  have vBond_ : ∀ j, j < 4 → wd g (A 1 + (sf vBond + 8 * j)) = some (dgW exBondsK j) := fun j hj => by
    obtain ⟨hb, hr⟩ := vBytes (leB 8 (word "SSQVAULT") ++ List.replicate 130 0) (dgB exBondsK) (List.replicate (vaultLen - 170) 0)
      (by simp only [exVaultData, List.append_assoc])
    simp only [List.length_append, leB_length, List.length_replicate, dgB_length] at hb hr
    rw [show A 1 + (sf vBond + 8 * j) = A 1 + (aData + 138) + 8 * j by have : sf vBond = aData + 138 := rfl; omega]
    exact dgB_word F hb hr hj
  -- Staker fields
  have sTag : wd g (A 2 + sf 0) = some stakerTag := by
    obtain ⟨hb, hr⟩ := sBytes [] (leB 8 stakerTag) _ rfl
    simp only [List.length_nil, Nat.add_zero, leB_length] at hb hr
    exact Vault.word_of F hb hr
  have sKey_ : ∀ j, j < 4 → wd g (A 2 + (sf sKey + 8 * j)) = some (dgW exStakerK j) := fun j hj => by
    obtain ⟨hb, hr⟩ := sBytes (leB 8 stakerTag) (dgB exStakerK) _ rfl
    simp only [leB_length, dgB_length] at hb hr
    rw [show A 2 + (sf sKey + 8 * j) = A 2 + (aData + 8) + 8 * j by have : sf sKey = aData + 8 := rfl; omega]
    exact dgB_word F hb hr hj
  have sPay_ : ∀ j, j < 4 → wd g (A 2 + (sf sPayout + 8 * j)) = some (dgW exPayoutK j) := fun j hj => by
    obtain ⟨hb, hr⟩ := sBytes (leB 8 stakerTag ++ dgB exStakerK ++ List.replicate 32 0) (dgB exPayoutK) _
      (by simp only [exStakerData, List.append_assoc]; rfl)
    simp only [List.length_append, leB_length, dgB_length, List.length_replicate] at hb hr
    rw [show A 2 + (sf sPayout + 8 * j) = A 2 + (aData + 72) + 8 * j by have : sf sPayout = aData + 72 := rfl; omega]
    exact dgB_word F hb hr hj
  have sBon_ : wd g (A 2 + sf sBonded) = some 1000 := by
    obtain ⟨hb, hr⟩ := sBytes (leB 8 stakerTag ++ dgB exStakerK ++ List.replicate 32 0 ++ dgB exPayoutK) (leB 8 1000) _
      (by simp only [exStakerData, List.append_assoc]; rfl)
    simp only [List.length_append, leB_length, dgB_length, List.length_replicate] at hb hr
    rw [show A 2 + sf sBonded = A 2 + (aData + (8 + 32 + 32 + 32)) from congrArg (A 2 + ·) (show sf sBonded = (aData + (8 + 32 + 32 + 32)) from rfl)]
    exact Vault.word_of F hb hr
  have sUnb_ : wd g (A 2 + sf sUnbonding) = some 500 := by
    obtain ⟨hb, hr⟩ := sBytes (leB 8 stakerTag ++ dgB exStakerK ++ List.replicate 32 0 ++ dgB exPayoutK ++ leB 8 1000) (leB 8 500) _
      (by simp only [exStakerData, List.append_assoc]; rfl)
    simp only [List.length_append, leB_length, dgB_length, List.length_replicate] at hb hr
    rw [show A 2 + sf sUnbonding = A 2 + (aData + (8 + 32 + 32 + 32 + 8)) from congrArg (A 2 + ·) (show sf sUnbonding = (aData + (8 + 32 + 32 + 32 + 8)) from rfl)]
    exact Vault.word_of F hb hr
  have sRel_ : wd g (A 2 + sf sRelease) = some 99 := by
    obtain ⟨hb, hr⟩ := sBytes (leB 8 stakerTag ++ dgB exStakerK ++ List.replicate 32 0 ++ dgB exPayoutK ++ leB 8 1000 ++ leB 8 500) (leB 8 99) _
      (by simp only [exStakerData, List.append_assoc]; rfl)
    simp only [List.length_append, leB_length, dgB_length, List.length_replicate] at hb hr
    rw [show A 2 + sf sRelease = A 2 + (aData + (8 + 32 + 32 + 32 + 8 + 8)) from congrArg (A 2 + ·) (show sf sRelease = (aData + (8 + 32 + 32 + 32 + 8 + 8)) from rfl)]
    exact Vault.word_of F hb hr
  have sConv_ : g.load .b1 (.ofNat (A 2 + sf sConvicted)) = some 0 := by
    obtain ⟨hb, hr⟩ := sBytes (leB 8 stakerTag ++ dgB exStakerK ++ List.replicate 32 0 ++ dgB exPayoutK ++ leB 8 1000 ++ leB 8 500 ++ leB 8 99 ++ List.replicate 4 0)
      [0] (List.replicate 8 0 ++ (dgB exStakerK ++ List.replicate (stakerLen - 173) 0))
      (by simp only [exStakerData, List.append_assoc]; rfl)
    simp only [List.length_append, leB_length, dgB_length, List.length_replicate, List.length_singleton] at hb hr
    rw [show A 2 + sf sConvicted = A 2 + (aData + (8 + 32 + 32 + 32 + 8 + 8 + 8 + 4)) from congrArg (A 2 + ·) (show sf sConvicted = (aData + (8 + 32 + 32 + 32 + 8 + 8 + 8 + 4)) from rfl), load_word F (w := .b1) hr]
    have b0 : (memOf g).byte (.ofNat (A 2 + (aData + (8 + 32 + 32 + 32 + 8 + 8 + 8 + 4)))) = 0 := by
      have := congrArg (fun l : List UInt8 => l[0]?) hb
      simp only [bytesAt, List.range_one, List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.some.injEq] at this
      rwa [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at this
    change some ((memOf g).byte _).toUInt64 = some 0
    rw [b0]; rfl
  have sTo_ : ∀ j, j < 4 → wd g (A 2 + (sf sTo + 8 * j)) = some (dgW exStakerK j) := fun j hj => by
    obtain ⟨hb, hr⟩ := sBytes (leB 8 stakerTag ++ dgB exStakerK ++ List.replicate 32 0 ++ dgB exPayoutK ++ leB 8 1000 ++ leB 8 500 ++ leB 8 99 ++ List.replicate 13 0)
      (dgB exStakerK) (List.replicate (stakerLen - 173) 0)
      (by simp only [exStakerData, List.append_assoc])
    simp only [List.length_append, leB_length, dgB_length, List.length_replicate] at hb hr
    rw [show A 2 + (sf sTo + 8 * j) = A 2 + (aData + 141) + 8 * j by have : sf sTo = aData + 141 := rfl; omega]
    exact dgB_word F hb hr hj
  have sStood_ : ∀ j, j < 4 → wd g (A 2 + sf (sStood + stoodLen * j + 40)) = some 0 := fun j hj => by
    let off := sStood + stoodLen * j + 40
    have hoff : 173 ≤ off ∧ off + 8 ≤ stakerLen := by
      simp only [off, sStood, stoodLen, stakerLen]; omega
    have hsplit : List.replicate (stakerLen - 173) (0 : UInt8) =
        List.replicate (off - 173) 0 ++ (leB 8 0 ++ List.replicate (stakerLen - off - 8) 0) := by
      have h0 : leB 8 (0 : UInt64) = List.replicate 8 0 := rfl
      rw [h0]
      refine List.ext_getElem (by simp; omega) fun k hk1 hk2 => ?_
      simp only [List.getElem_replicate, List.getElem_append]
      split
      · simp
      · split <;> simp
    obtain ⟨hb, hr⟩ := sBytes (leB 8 stakerTag ++ dgB exStakerK ++ List.replicate 32 0 ++ dgB exPayoutK ++ leB 8 1000 ++ leB 8 500 ++ leB 8 99 ++ List.replicate 13 0 ++ dgB exStakerK ++ List.replicate (off - 173) 0)
      (leB 8 0) (List.replicate (stakerLen - off - 8) 0)
      (by simp only [exStakerData, List.append_assoc, hsplit])
    simp only [List.length_append, leB_length, dgB_length, List.length_replicate] at hb hr
    rw [show A 2 + sf off = A 2 + (aData + (8 + 32 + 32 + 32 + 8 + 8 + 8 + 13 + 32 + (off - 173))) by
      have : sf off = aData + off := rfl; omega]
    exact Vault.word_of F hb hr
  -- Step `release.eval exRuntime statements 5 1 g` forward via the modular helpers!
  have apart_ne : ∀ i j, i < 7 → j < 7 → i ≠ j → UInt64.ofNat (A i) ≠ .ofNat (A j) := fun i j hi hj ne e => by
    have eqA : A i = A j := by
      have := congrArg UInt64.toNat e
      have ri := rA i hi; have rj := rA j hj
      rwa [lit_toNat (by omega), lit_toNat (by omega)] at this
    have d : A i ≠ A j := by
      rcases W.walk.apart i j hi hj with ⟨same, -⟩ | hlt | hlt
      · have hP : ∀ k, k < 7 → A k = P k := fun k hk => by
          have : ∃ x s w, exSlots[k]? = some (.new x s w) := by
            match k, hk with
            | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => exact ⟨_, _, _, rfl⟩
          obtain ⟨x, s, w, e⟩ := this
          rw [eA, eP]; unfold headOf; rw [e]
        rw [hP i hi, hP j hj] at same
        have mono : ∀ a b, a < b → b < 7 → P a < P b := by
          intro a b hab hb
          have stepP : ∀ k, k < 7 → P k < P (k + 1) := fun k hk => by
            have hk' : ∃ s, exSlots[k]? = some s := ⟨exSlots[k], List.getElem?_eq_getElem hk⟩
            obtain ⟨s, hs⟩ := hk'
            rw [eP, place_next hs]
            match k, s, hs with
            | 0, .new .., _ | 1, .new .., _ | 2, .new .., _ | 3, .new .., _ | 4, .new .., _ | 5, .new .., _ | 6, .new .., _ =>
              show slotAt _ _ _ < slotAt _ _ _ + (accBytes ..).length; rw [accBytes_length]; simp only [stride]; omega
          induction b with
          | zero => omega
          | succ b ih =>
            by_cases eab : a = b
            · subst eab; exact stepP a (by omega)
            · exact Nat.lt_trans (ih (by omega) (by omega)) (stepP b (by omega))
        rcases Nat.lt_or_gt_of_ne ne with hlt | hgt
        · exact absurd same (Nat.ne_of_lt (mono i j hlt hj))
        · exact absurd same.symm (Nat.ne_of_lt (mono j i hgt hi))
      · change A i + span (L i) ≤ A j at hlt
        have : 0 < span (L i) := by simp [span, aData, growth]
        omega
      · change A j + span (L j) ≤ A i at hlt
        have : 0 < span (L j) := by simp [span, aData, growth]
        omega
    exact d eqA
  have rHdrG : ∀ {k : Nat} {x : Dg} {s w : Bool}, k < 7 → exSlots[k]? = some (.new x s w) → Readable g (.ofNat (A k)) aData :=
    fun hk hs j hj => by rw [K0.rd]; exact rHdr hk hs j hj
  obtain ⟨m20, hrel_eval⟩ := release_steps_1_10 F W R0 rA apart_ne k2 kProg vOwn vLen_ vTag sOwn sLen_ sTag sKey_ sBon_ sConv_ sTo_ sStood_ pOwn bOwn
    (fun m9 G9 vlt9 rec9 => release_steps_11_21 F W R0 rA G9 vlt9 rec9 rHdrG k0 k3 k4 vBond_ sKey_ sPay_ sBon_ sUnb_ sRel_ sConv_)
  exact ⟨g0, g, m20, A, L, D, exRuntime_tidy, B, hrel_eval, release_ok exRuntime_tidy B hrel_eval, sRel_, exRuntime_clock⟩

end ReleaseExample

#assert_std_axioms footWith_keeps clear_keeps release_ok release_after_slot_on_chain release_refuses_at_slot vault_releases ReleaseExample.exRuntime_tidy ReleaseExample.exRuntime_clock ReleaseExample.release_example

end SolanaLift.Vault.Stakers

