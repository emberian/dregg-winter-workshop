-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CheckKeys
import SolanaLift.Vault.CheckFlows

namespace SolanaLift.Vault.Settle
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Crossing Life SealedQueue
open SolanaLift.Vault.Stakers (Low in_load in_dg in_word later later_low to_later sum_ld dg_same val2 toNat_sub)
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.SolanaSquared.Book (Dg ChainIn chain chainFrom inBlocks outBlocks)
open SolanaLift.SolanaSquared.Whole (atIns atOuts atInstance)

set_option autoImplicit false

set_option maxRecDepth 6000

/-! ### `Settle.checkSettle` preserves `CheckInfo` and establishes `kSettled` -/

section CheckSettleProof

variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {g0 g g' : GuestMem}
  {c D l n d : Nat} {A L : Nat → Nat}

private def csKeepZ : List Piece :=
  [tableP, ((false, yCheck), 8), ((false, yVault), 8),
   ((true, 80), 8), ((true, cw kKey), 32), ((true, bw 0), 256),
   ((true, bw bVault), 40), ((true, bw bInbox), 40), ((true, bw bTold), 64),
   ((true, bw bBegun), 8)]

set_option maxHeartbeats 1600000 in
/-- **A call of `Settle.checkSettle` preserves `CheckInfo` and transitions to `kSettled`**,
binding `bTold[0..3] = SolanaLift.SolanaSquared.Whole.dgIn stmt atIns`, `bTold[4..7] = SolanaLift.SolanaSquared.Whole.dgIn stmt atOuts`, and `cw kKey ∈ keys`
under `"SSQKEYS1"` against `vault.vExecution`. -/
theorem checkSettle_full (T : Tidy' S) (H : Hashes S K)
    {TF : Dg → Dg → List Nat → Prop} {St : Dg → Nat → Nat → Dg → Prop} {Ex : Dg → Dg → Prop}
    (B : Began g0 g c A L D l)
    (r : checkSettle.eval S statements (n + 1) d g = .ok g')
    {stmt : List Nat} {ds : List PanZk.Zkvm.SolanaSquared.Book.Crossing} {es : List Exit}
    (C : CheckInfo K TF St Ex g (A 2) stmt ds es)
    (hEx : IsVault (Acc.mk g (A 1)) (progOf g D l) →
      Ex (keyOf_ g A 1) (dgOf g (.ofNat (A 1 + (aData + vExecution))))) :
    3 ≤ c ∧ wd g' (A 2 + cw kPhase) = some (.ofNat kSettled) ∧ CheckInfo K TF St Ex g' (A 2) stmt ds es := by
  have hc3 : 3 ≤ c := check_settle_three B r
  have hTell := check_settle_tells (K := K) T B r C.toTelling
  obtain ⟨ha2, hD2⟩ := check_at B (by omega)
  have ha1 : input ≤ A 1 ∧ A 1 < 2 ^ 41 := by
    have := B.walked.walk.low 1 (by omega); have t := B.walked.walk.top 1 (by omega)
    have := B.walked.high; simp only [span, aData, growth] at t; omega
  have F := B.flat
  have W := B.walked
  have bound := W.high
  have lowD := W.low
  have hlist := Runs.list (Runs.one r)
  -- `need 440`, `put yPayer`, `put yVault`, `put yCheck`.
  obtain ⟨_, _, _, e0, hlist⟩ := Runs.cons (b := checkSettle.list.getD 0 .skip) (k := checkSettle.list.drop 1) hlist
  rw [Stakers.foot_keeps_nothing e0] at hlist
  obtain ⟨_, _, u1, e1, hlist⟩ := Runs.cons (b := put yPayer (acct 0)) (k := checkSettle.list.drop 2) hlist
  obtain ⟨_, _, _, K1⟩ := put_word (by decide) F e1
  obtain ⟨_, _, u2, e2, hlist⟩ := Runs.cons (b := put yVault (acct 1)) (k := checkSettle.list.drop 3) hlist
  obtain ⟨vv, evv, wv2, K2⟩ := put_word (by decide) K1.flat e2
  rw [show acct 1 = at_ (table + 8 * 1) from rfl, at_val, K1.wd F (by decide) (by decide), W.walk.table 1 (by omega)] at evv; cases evv
  obtain ⟨_, _, u3, e3, hlist⟩ := Runs.cons (b := put yCheck (acct 2)) (k := checkSettle.list.drop 4) hlist
  obtain ⟨vc, evc, wc3, K3⟩ := put_word (by decide) K2.flat e3
  rw [show acct 2 = at_ (table + 8 * 2) from rfl, at_val, K2.wd K1.flat (by decide) (by decide),
    K1.wd F (by decide) (by decide), W.walk.table 2 (by omega)] at evc; cases evc
  have K13 : Keeps [(yPayer, 8), (yVault, 8), (yCheck, 8)] g u3 :=
    ((K1.mono (by simp)).trans (K2.mono (by simp))).trans (K3.mono (by simp))
  have L3 : Keeps later g u3 := to_later K13 (by decide)
  have hyV3 : wd u3 yVault = some (.ofNat (A 1)) := (K3.wd K2.flat (by decide) (by decide)).trans wv2
  -- `isVault (at_ yVault)`.
  obtain ⟨_, _, u4, e4, hlist⟩ := Runs.cons (b := isVault (at_ yVault)) (k := checkSettle.list.drop 5) hlist
  have hIV1 : IsVault (Acc.mk g (A 1)) (progOf g D l) := by
    obtain ⟨u, q1, e4⟩ := Res.bind_ok e4
    obtain ⟨eu1, hown⟩ := owned_acc F L3 ha1 ⟨by have := W.low; omega, by have := W.high; omega⟩ (later_wk F L3 (by decide) W.prog)
      ((at_val u3 yVault).trans hyV3) q1
    rw [eu1] at e4
    obtain ⟨u, q2, q3⟩ := Res.bind_ok e4
    obtain ⟨t11, eu2⟩ := must_ok q2; rw [eu2] at q3
    obtain ⟨t12, _⟩ := must_ok q3
    have hlen1 : (Acc.mk g (A 1)).len = vaultLen := by
      obtain ⟨x, a1, a2⟩ := eq_held t11; cases a2
      rw [w8, ld_at hyV3, ofNat_off _ (by decide), later_input_load F L3 (by have : aLen = 80 := rfl; omega)] at a1
      change ((g.load .b8 (.ofNat (A 1 + aLen))).getD 0).toNat = vaultLen; rw [a1]; exact lit_toNat (by decide)
    have htag1 : (Acc.mk g (A 1)).w 0 = some vaultTag_ := by
      obtain ⟨x, a1, a2⟩ := eq_held t12; cases a2
      rw [w8, ld_at hyV3, ofNat_off _ (by decide), later_input_load F L3 (by have : aData = 88 := rfl; omega)] at a1
      exact a1
    exact ⟨hown, htag1, hlen1⟩
  have eu4 : u4 = u3 := by
    obtain ⟨_, q1, e4⟩ := Res.bind_ok e4; rw [(same_words q1).1] at e4
    obtain ⟨_, q2, q3⟩ := Res.bind_ok e4; rw [(must_ok q2).2] at q3; exact (must_ok q3).2
  rw [eu4] at hlist
  -- `opened`, `ofBatch`, `must 441`, `same 442`, `must 443`, `same 444 64`.
  obtain ⟨_, _, u5, e5, hlist⟩ := Runs.cons (b := opened) (k := checkSettle.list.drop 6) hlist
  have eu5 : u5 = u3 := by
    obtain ⟨_, q1, e5⟩ := Res.bind_ok e5; rw [(same_words q1).1] at e5
    obtain ⟨_, q2, e5⟩ := Res.bind_ok e5; rw [(must_ok q2).2] at e5
    obtain ⟨_, q3, e5⟩ := Res.bind_ok e5; rw [(must_ok q3).2] at e5
    obtain ⟨_, q4, q5⟩ := Res.bind_ok e5; rw [(must_ok q4).2] at q5; exact (same_words q5).1
  rw [eu5] at hlist
  obtain ⟨_, _, _, e6, hlist⟩ := Runs.cons (b := ofBatch) (k := checkSettle.list.drop 7) hlist; rw [(must_ok e6).2] at hlist
  obtain ⟨_, _, _, e7, hlist⟩ := Runs.cons (b := must 441 (Kit.eq (w8 check (cw kPhase)) (lit kDone))) (k := checkSettle.list.drop 8) hlist; rw [(must_ok e7).2] at hlist
  obtain ⟨_, _, _, e8, hlist⟩ := Runs.cons (b := same 442 32 check (at_ yVault) (bw bVault) aKey) (k := checkSettle.list.drop 9) hlist
  obtain ⟨eu8, hvault_eq⟩ := same32_dg K3.flat ((at_val u3 yCheck).trans wc3) ((at_val u3 yVault).trans hyV3)
    (by have : bw bVault = 664 := rfl; omega) (by have : aKey = 8 := rfl; omega) (by decide) (by decide) e8
  rw [eu8] at hlist
  rw [later_input_dg L3 (by have : bw bVault = 664 := rfl; omega), later_input_dg L3 (by have : aKey = 8 := rfl; omega)] at hvault_eq
  obtain ⟨_, _, _, e9, hlist⟩ := Runs.cons (b := must 443 (Kit.eq (w8 check (bw bBegun)) 1)) (k := checkSettle.list.drop 10) hlist
  have flag : wd g (A 2 + bw bBegun) = some 1 := by
    obtain ⟨_, a1, a2⟩ := eq_held (must_ok e9).1
    cases a2
    rw [w8, show check = at_ yCheck from rfl, ld_at wc3, ofNat_off _ (by decide),
      later_input_load F L3 (by have : bw bBegun = 1112 := rfl; omega)] at a1
    exact a1
  rw [(must_ok e9).2] at hlist
  obtain ⟨_, _, _, e10, hlist⟩ := Runs.cons (b := same 444 64 check check (bw bTold) (bw bDigests)) (k := checkSettle.list.drop 11) hlist
  obtain ⟨eu10, h64⟩ := same_held (pieces 64) e10; rw [eu10] at hlist
  have htold_eq_ins : dgOf g (.ofNat (A 2 + bw bTold)) = SolanaLift.SolanaSquared.Whole.dgIn stmt atIns := by
    rw [← dgOf_eq_dgIn F C.stmtAt (i := atIns) (by decide)]
    refine Stakers.dg_same fun j hj => ?_
    obtain ⟨x, a1, a2⟩ := h64 .b8 (8 * j) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨j, List.mem_range.mpr (by change _ < 8; omega), rfl⟩))))
    rw [show (E.ld .b8 check (bw bTold + 8 * j)).val u3 = g.load .b8 (.ofNat (A 2 + bw bTold + 8 * j)) from by
      rw [show check = at_ yCheck from rfl, ld_at wc3, ofNat_off _ (by have : bw bTold = 744 := rfl; omega),
        ← Nat.add_assoc, later_input_load F L3 (by have : bw bTold = 744 := rfl; omega)]] at a1
    rw [show (E.ld .b8 check (bw bDigests + 8 * j)).val u3 = g.load .b8 (.ofNat (A 2 + bw atIns + 8 * j)) from by
      rw [show check = at_ yCheck from rfl, ld_at wc3, ofNat_off _ (by have : bw bDigests = 600 := rfl; omega),
        ← Nat.add_assoc, later_input_load F L3 (by have : bw bDigests = 600 := rfl; omega)]; rfl] at a2
    rw [wAt_load F a1, wAt_load F a2]
  have htold_eq_outs : dgOf g (.ofNat (A 2 + bw (bTold + 4))) = SolanaLift.SolanaSquared.Whole.dgIn stmt atOuts := by
    rw [← dgOf_eq_dgIn F C.stmtAt (i := atOuts) (by decide)]
    refine Stakers.dg_same fun j hj => ?_
    obtain ⟨x, a1, a2⟩ := h64 .b8 (8 * (4 + j)) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨4 + j, List.mem_range.mpr (by change _ < 8; omega), rfl⟩))))
    rw [show (E.ld .b8 check (bw bTold + 8 * (4 + j))).val u3 = g.load .b8 (.ofNat (A 2 + bw (bTold + 4) + 8 * j)) from by
      rw [show check = at_ yCheck from rfl, ld_at wc3, ofNat_off _ (by have : bw bTold = 744 := rfl; omega),
        later_input_load F L3 (by have : bw bTold = 744 := rfl; omega)]
      congr 2; unfold bw cw; omega] at a1
    rw [show (E.ld .b8 check (bw bDigests + 8 * (4 + j))).val u3 = g.load .b8 (.ofNat (A 2 + bw atOuts + 8 * j)) from by
      rw [show check = at_ yCheck from rfl, ld_at wc3, ofNat_off _ (by have : bw bDigests = 600 := rfl; omega),
        later_input_load F L3 (by have : bw bDigests = 600 := rfl; omega)]
      congr 2; unfold bw cw bDigests atOuts; omega] at a2
    rw [wAt_load F a1, wAt_load F a2]
  -- `put yLeft (ixl - 1)`, `must 446` × 2, `must 447`, `amongKeys`, `must 447 (yFound = 1)`.
  obtain ⟨_, _, u11, e11, hlist⟩ := Runs.cons (b := put yLeft (ixl - 1)) (k := checkSettle.list.drop 12) hlist
  obtain ⟨vL, evL, wL11, K11⟩ := put_word (by decide) K3.flat e11
  obtain ⟨_, _, _, e12, hlist⟩ := Runs.cons (b := must 446 (Kit.le (at_ yLeft) (lit (32 * 16)))) (k := checkSettle.list.drop 13) hlist
  obtain ⟨t12, eu12⟩ := must_ok e12; rw [eu12] at hlist
  obtain ⟨_, _, _, e13, hlist⟩ := Runs.cons (b := must 446 (Kit.eq (.bin .and (at_ yLeft) 31) 0)) (k := checkSettle.list.drop 14) hlist
  obtain ⟨t13, eu13⟩ := must_ok e13; rw [eu13] at hlist
  obtain ⟨_, _, _, e14, hlist⟩ := Runs.cons (b := must 447 (Kit.ne (at_ yLeft) 0)) (k := checkSettle.list.drop 15) hlist
  obtain ⟨t14, eu14⟩ := must_ok e14; rw [eu14] at hlist
  have hcnt_ok : ∃ cnt : Nat, 0 < cnt ∧ cnt ≤ 16 ∧ vL = .ofNat (32 * cnt) ∧ l = 1 + 32 * cnt := by
    have hL_le : vL.toNat ≤ 512 := by
      obtain ⟨x, y, a1, a2, hle⟩ := le_held t12; rw [at_val, wL11] at a1; cases a1; cases a2; exact hle
    have hL_mod : vL.toNat % 32 = 0 := by
      obtain ⟨x, a1, a2⟩ := eq_held t13; cases a2
      obtain ⟨u, v, hu, hv, h0⟩ := E.bin_some a1; rw [at_val, wL11] at hu; cases hu; cases hv
      have := congrArg UInt64.toNat h0.symm
      change (vL &&& 31).toNat = 0 at this
      rw [UInt64.toNat_and, show (31 : UInt64).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at this
      exact this
    have hL_ne : vL.toNat ≠ 0 := by
      obtain ⟨x, y, a1, a2, hne⟩ := ne_held t14; rw [at_val, wL11] at a1; cases a1; cases a2
      exact fun z => hne (UInt64.toNat_inj.mp z)
    have hL_sub : vL = UInt64.ofNat l - 1 := by
      have := (val2 (op := .sub) (b := 1) ((at_val u3 lenAt).trans (later_wk F L3 (by decide) W.long)) rfl).symm.trans evL
      exact (Option.some.inj this).symm
    have hl_ge1 : 1 ≤ l := by
      exact Classical.byContradiction fun h0 => by
        have hl0 : l = 0 := by omega
        rw [hl0] at hL_sub
        have : vL.toNat = 2 ^ 64 - 1 := by rw [hL_sub]; decide
        omega
    have hvL_nat : vL.toNat = l - 1 := by rw [hL_sub, toNat_sub (by rw [lit_toNat (by omega)]; exact hl_ge1), lit_toNat (by omega)]; rfl
    refine ⟨vL.toNat / 32, by omega, by omega, ?_, by omega⟩
    apply UInt64.toNat_inj.mp; rw [lit_toNat (by omega)]; omega
  obtain ⟨cnt, hcnt_pos, hcnt_le, rfl, hl_eq⟩ := hcnt_ok
  have L11 : Keeps later g u11 := L3.trans (to_later K11 (by decide))
  obtain ⟨_, _, u15, e15, hlist⟩ := Runs.cons (b := amongKeys) (k := checkSettle.list.drop 16) hlist
  obtain ⟨_, _, _, e16, hlist⟩ := Runs.cons (b := must 447 (Kit.eq (at_ yFound) 1)) (k := checkSettle.list.drop 17) hlist
  obtain ⟨t16, eu16⟩ := must_ok e16; rw [eu16] at hlist
  have hfound15 : wd u15 yFound = some 1 := by
    obtain ⟨x, a1, a2⟩ := eq_held t16; cases a2; rw [at_val] at a1; exact a1
  obtain ⟨Kam, jHit, hjHit, hkeyHit⟩ := amongKeys_ok K11.flat ((K11.wd K3.flat (by decide) (by decide)).trans wc3)
    (later_wk F L11 (by decide) W.data) wL11 ha2 ⟨by have := W.low; omega, by have := W.high; omega⟩ hcnt_pos hcnt_le e15 hfound15
  rw [later_input_dg L11 (by omega), later_input_dg L11 (by have : cw kKey = 128 := rfl; omega)] at hkeyHit
  have L15 : Keeps later g u15 := L11.trans (to_later Kam (by decide))
  -- `putName 0 "SSQKEYS1"`, `hash (lit yNode) [...]`, `same 448 32 (lit yNode) (at_ yVault) 0 (aData + vExecution)`.
  obtain ⟨_, _, u17, e17, hlist⟩ := Runs.cons (b := putName 0 "SSQKEYS1") (k := checkSettle.list.drop 18) hlist
  obtain ⟨_, ev17, wn17, K17⟩ := put_word (by decide) Kam.flat e17; cases ev17
  obtain ⟨_, _, u18, e18, hlist⟩ := Runs.cons
    (b := hash (lit yNode) [(lit (nameAt 0), 8), (check + lit (bw bInstance), 32), (ixd + 1, at_ yLeft)])
    (k := checkSettle.list.drop 19) hlist
  have L17 : Keeps later g u17 := L15.trans (to_later K17 (by decide))
  have wc17 : wd u17 yCheck = some (.ofNat (A 2)) :=
    (K17.wd Kam.flat (by decide) (by decide)).trans ((Kam.wd K11.flat (by decide) (by decide)).trans ((K11.wd K3.flat (by decide) (by decide)).trans wc3))
  have wL17 : wd u17 yLeft = some (.ofNat (32 * cnt)) :=
    (K17.wd Kam.flat (by decide) (by decide)).trans ((Kam.wd K11.flat (by decide) (by decide)).trans wL11)
  obtain ⟨u18a, e18a, e18b⟩ := Res.bind_ok e18
  obtain ⟨ks18, ws18, -⟩ := slices_ok [(lit (nameAt 0), 8), (check + lit (bw bInstance), 32), (ixd + 1, at_ yLeft)] 0
    [(.ofNat (nameAt 0), 8), (.ofNat (A 2 + bw bInstance), 32), (.ofNat (D + 1), .ofNat (32 * cnt))] rfl (by simp)
    (fun j x y hx hy q kq => by
      match j, hx, hy with
      | 0, hx, hy => cases hx; cases hy; exact ⟨rfl, rfl⟩
      | 1, hx, hy => cases hx; cases hy; exact ⟨add_lit (bw bInstance) ((at_val q yCheck).trans ((kq.wd K17.flat (by decide) (by decide)).trans wc17)), rfl⟩
      | 2, hx, hy => cases hx; cases hy; exact ⟨add_lit 1 ((at_val q dataAt).trans
          (later_wk F (L17.trans (to_later kq (by decide))) (by decide) W.data)),
          (at_val q yLeft).trans ((kq.wd K17.flat (by decide) (by decide)).trans wL17)⟩
      | j + 3, hx, hy => simp at hx) u17 u18a (.refl K17.flat) e18a
  obtain ⟨eh18, kh18⟩ := keccak_ok T.tidy H ks18.flat (l := [(.ofNat (nameAt 0), 8), (.ofNat (A 2 + bw bInstance), 32), (.ofNat (D + 1), .ofNat (32 * cnt))]) (out := yNode) (by decide) (fun i x hx => by simpa using ws18 i x hx) (k := 3) rfl e18b
  have L18 : Keeps later g u18 := (L17.trans (to_later ks18 (by decide))).trans (to_later kh18 (by decide))
  obtain ⟨_, _, _, e19, hlist⟩ := Runs.cons (b := same 448 32 (lit yNode) (at_ yVault) 0 (aData + vExecution)) (k := checkSettle.list.drop 20) hlist
  have hyV18 : wd u18 yVault = some (.ofNat (A 1)) :=
    (kh18.wd ks18.flat (by decide) (by decide)).trans ((ks18.wd K17.flat (by decide) (by decide)).trans
      ((K17.wd Kam.flat (by decide) (by decide)).trans ((Kam.wd K11.flat (by decide) (by decide)).trans
        ((K11.wd K3.flat (by decide) (by decide)).trans hyV3))))
  obtain ⟨eu19, hExecEq⟩ := same32_dg kh18.flat (pa := yNode) (pb := A 1) rfl ((at_val u18 yVault).trans hyV18)
    (by decide) (by have : aData + vExecution = 666 := rfl; omega) (by decide) (by decide) e19
  rw [eu19] at hlist
  rw [Nat.add_zero, later_input_dg L18 (q := A 1 + (aData + vExecution)) (by have : aData + vExecution = 666 := rfl; omega)] at hExecEq
  let keys : List Dg := (List.range cnt).map fun i => dgOf g (.ofNat (D + 1 + 32 * i))
  have hbytes_keys : bytesAt g (.ofNat (D + 1)) (32 * cnt) = keys.flatMap dgB := by
    have go : ∀ k, k ≤ cnt → bytesAt g (.ofNat (D + 1)) (32 * k) = ((List.range k).map fun i => dgOf g (.ofNat (D + 1 + 32 * i))).flatMap dgB := fun k => by
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        rw [Nat.mul_succ, bytes_add, ih (by omega), List.range_succ, List.map_append, List.map_singleton,
          List.flatMap_append, List.flatMap_singleton, ofNat_add, bytes_dg]
    exact go cnt (Nat.le_refl _)
  have hkeysHash : K4 K (tagB "SSQKEYS1" ++ dgB (SolanaLift.SolanaSquared.Whole.dgIn stmt atInstance) ++ keys.flatMap dgB) =
      dgOf g (.ofNat (A 1 + (aData + vExecution))) := by
    rw [← hExecEq, eh18]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show (8 : UInt64).toNat = 8 from rfl, show (32 : UInt64).toNat = 32 from rfl,
      lit_toNat (by omega : 32 * cnt < 2 ^ 64),
      bytes_word, wAt_load ks18.flat ((ks18.wd K17.flat (by decide) (by decide)).trans wn17),
      bytes_dg, later_input_dg (L17.trans (to_later ks18 (by decide))) (by have : bw bInstance = 528 := rfl; omega),
      show bInstance = atInstance from rfl, dgOf_eq_dgIn F C.stmtAt (i := atInstance) (by decide),
      later_input_bytes (L17.trans (to_later ks18 (by decide))) (by omega), hbytes_keys]
    simp only [List.append_assoc]; rfl
  -- Remaining statements of `checkSettle`: claims check, `bEntries`, `.st .b8 check (cw kPhase) (lit kSettled)`.
  obtain ⟨u24, r24, hlist⟩ := Runs.cut (a := (checkSettle.list.drop 20).take 5) (b := checkSettle.list.drop 25) hlist
  have wc18 : wd u18 yCheck = some (.ofNat (A 2)) :=
    (kh18.wd ks18.flat (by decide) (by decide)).trans ((ks18.wd K17.flat (by decide) (by decide)).trans wc17)
  obtain ⟨P24, k24⟩ := runs_past (ks := ks0) (Z := csKeepZ) T.tidy ha2 (by decide +kernel) kh18.flat (ks0_holds wc18) r24
  have wc24 : wd u24 yCheck = some (.ofNat (A 2)) := k24 _ (List.mem_singleton_self _)
  obtain ⟨_, _, e25⟩ := Runs.single (s := .st .b8 check (cw kPhase) (lit kSettled)) hlist
  obtain ⟨_, ev25, wph25, K25⟩ := st_ck P24.flat ha2.2 wc24 (by decide) e25; cases ev25
  have P25 : Past csKeepZ (A 2) u24 g' := past_of ha2 (W := [((true, cw kPhase), 8)]) K25 (by decide +kernel)
  have P_g18 : Past (csKeepZ.filter fun z => decide (z.1.1 = true)) (A 2) g u18 :=
    ⟨later, L18, fun z hz w hw => by
      cases List.mem_singleton.1 hw
      have h1 : z.1.1 = true := of_decide_eq_true (List.mem_filter.mp hz).2
      rcases z with ⟨⟨b, o⟩, len⟩; cases h1; simp only [spotAt]; exact .inr (by rw [show slices + (input - slices) = input from by decide]; omega),
      fun p n hp w hw => by cases List.mem_singleton.1 hw; exact .inr (by rw [show slices + (input - slices) = input from by decide]; omega)⟩
  have P_all : Past (csKeepZ.filter fun z => decide (z.1.1 = true)) (A 2) g g' :=
    (P_g18.trans (P24.less (by decide))).trans (P25.less (by decide))
  refine ⟨hc3, wph25, hTell.long, C.stmtLen, fun j hj => ?_, ?_,
    (P_all.mine_dg ha2.2 (o := bw bTold) (n := 64) (by decide) (by have : bw bTold = 744 := rfl; omega)).trans C.toldIns,
    (P_all.mine_dg ha2.2 (o := bw bTold) (n := 64) (by decide) (by have : bw (bTold + 4) = 776 := rfl; have : bw bTold = 744 := rfl; omega)).trans C.toldOuts,
    hTell.told, ?_, .inr ⟨wph25,
      (P_all.mine F ha2.2 (o := bw bBegun) (n := 8) (by decide) (by have : bw bBegun = 1112 := rfl; omega)).trans flag,
      (P_all.mine_dg ha2.2 (o := bw bTold) (n := 64) (by decide) (by have : bw bTold = 744 := rfl; omega)).trans htold_eq_ins,
      (P_all.mine_dg ha2.2 (o := bw bTold) (n := 64) (by decide) (by have : bw (bTold + 4) = 776 := rfl; have : bw bTold = 744 := rfl; omega)).trans htold_eq_outs,
      keyOf_ g A 1, dgOf g (.ofNat (A 1 + (aData + vExecution))), keys, hEx hIV1,
      (P_all.mine_dg ha2.2 (o := bw bVault) (n := 40) (by decide) (by have : bw bVault = 664 := rfl; omega)).trans hvault_eq,
      by simp [keys]; omega, by simp [keys]; exact hcnt_le,
      by rw [P_all.mine_dg ha2.2 (o := cw kKey) (n := 32) (by decide) (by have : cw kKey = 128 := rfl; omega), ← hkeyHit]
         exact List.mem_map.mpr ⟨jHit, List.mem_range.mpr hjHit, rfl⟩,
      hkeysHash⟩⟩
  · obtain ⟨x, hx, ex⟩ := C.stmtAt j hj
    exact ⟨x, (P_all.mine F ha2.2 (o := bw 0) (n := 256) (p := bw j) (by decide) (by unfold bw cw aData headWords; omega)).trans hx, ex⟩
  · obtain ⟨owner, circ, sw, htf, hsl, hsw, hkey⟩ := C.verKey
    exact ⟨owner, circ, sw, htf, hsl, hsw, (P_all.mine_dg ha2.2 (o := cw kKey) (n := 32) (by decide) (by have : cw kKey = 128 := rfl; omega)).trans hkey⟩
  · rcases C.begun with ⟨hds, hes, h0⟩ | ⟨h1, vk, sq, initIb, initCh, hst, hvk, hsq, hib, hch⟩
    · exact .inl ⟨hds, hes, (P_all.mine F ha2.2 (o := bw bBegun) (n := 8) (by decide) (by have : bw bBegun = 1112 := rfl; omega)).trans h0⟩
    · exact .inr ⟨(P_all.mine F ha2.2 (o := bw bBegun) (n := 8) (by decide) (by have : bw bBegun = 1112 := rfl; omega)).trans h1,
        vk, sq, initIb, initCh, hst,
        (P_all.mine_dg ha2.2 (o := bw bVault) (n := 40) (by decide) (by have : bw bVault = 664 := rfl; omega)).trans hvk,
        (P_all.mine F ha2.2 (o := bw bVault) (n := 40) (by decide) (by have : bw bSeq = 696 := rfl; have : bw bVault = 664 := rfl; omega)).trans hsq,
        (P_all.mine F ha2.2 (o := bw bInbox) (n := 40) (by decide) (by have : bw bInbox = 704 := rfl; omega)).trans hib,
        (P_all.mine_dg ha2.2 (o := bw bInbox) (n := 40) (by decide) (by have : bw bChain = 712 := rfl; have : bw bInbox = 704 := rfl; omega)).trans hch⟩

end CheckSettleProof

#assert_std_axioms checkSettle_full
end SolanaLift.Vault.Settle
