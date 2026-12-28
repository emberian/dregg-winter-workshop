-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.FlowDigest

namespace SolanaLift.Vault.Settle
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Crossing Life SealedQueue
open SolanaLift.Vault.Stakers (Low in_load in_dg in_word later later_low to_later sum_ld dg_same val2 toNat_sub)
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.SolanaSquared.Book (Dg ChainIn chain chainFrom inBlocks outBlocks)
open SolanaLift.SolanaSquared.Whole (atIns atOuts atInstance)

set_option autoImplicit false

set_option maxRecDepth 6000

section FlowsCheckProof

variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {g0 g m m' g' : GuestMem}
  {c D l n d : Nat} {A L : Nat → Nat}

/-- Loop invariant for `flows` over `j` 80-byte items (entries if `kind = 1`, exits if `kind = 2`). -/
structure FlowLoop (K : List UInt8 → Nat → UInt64) (g m : GuestMem) (a D l kind j initInbox : Nat)
    (initChain : Dg) (ds : List PanZk.Zkvm.SolanaSquared.Book.Crossing) (es : List Exit) : Prop where
  past : Past flowsNoAtZ a g m
  ck : wd m yCheck = some (.ofNat a)
  kd : wd m yKind = some (.ofNat kind)
  at_ : wd m yAt = some (.ofNat (D + 2 + 80 * j))
  left : wd m yLeft = some (.ofNat (l - 2 - 80 * j))
  fit : 2 + 80 * j ≤ l
  toldIns : dgOf m (.ofNat (a + bw bTold)) =
    chain turbo (inBlocks (ds ++ if kind = 1 then (paidBy g D j).map exitToCrossing else []))
  toldOuts : dgOf m (.ofNat (a + bw (bTold + 4))) =
    chain turbo (outBlocks ((es ++ if kind = 2 then paidBy g D j else []).map exitToCrossing))
  inbox : wd m (a + bw bInbox) =
    some (.ofNat (initInbox + (ds ++ if kind = 1 then (paidBy g D j).map exitToCrossing else []).length))
  chain_ : dgOf m (.ofNat (a + bw bChain)) =
    linkChain K initChain initInbox (ds ++ if kind = 1 then (paidBy g D j).map exitToCrossing else [])

set_option maxHeartbeats 1250000 in
private theorem flow_step_ok (T : Tidy S) (H : Hashes S K) {a D l kind j initInbox : Nat}
    {initChain : Dg} {ds : List PanZk.Zkvm.SolanaSquared.Book.Crossing} {es : List Exit}
    (F : Flat g) (ha : input ≤ a ∧ a < 2 ^ 41) (hD : a + checkEnd ≤ D ∧ D + l < 2 ^ 41)
    (hkind : kind = 1 ∨ kind = 2)
    (hrT0 : ∀ i, i < 4 → ∃ x, wd g (a + bw bTold + 8 * i) = some x)
    (hrT4 : ∀ i, i < 4 → ∃ x, wd g (a + bw (bTold + 4) + 8 * i) = some x)
    (hrIn : ∀ p, D + 2 ≤ p → p + 8 ≤ D + l → ∃ x, wd g p = some x)
    (I : FlowLoop K g m a D l kind j initInbox initChain ds es)
    (h : roundStm.eval S statements (n + 1) d m = .ok m') :
    FlowLoop K g m' a D l kind (j + 1) initInbox initChain ds es := by
  have Fm := I.past.flat
  have i0 : input = 17179869184 := rfl
  have ce : checkEnd = 1160 := rfl
  have r := Runs.list (Runs.one h)
  -- `must 436 (le flowLen yLeft)`
  obtain ⟨_, _, u0, e0, r⟩ := Runs.cons (b := must 436 (Kit.le (lit flowLen) (at_ yLeft))) (k := flow.list) r
  obtain ⟨t436, eu0⟩ := must_ok e0; rw [eu0] at r
  have h80 : 2 + 80 * (j + 1) ≤ l := by
    obtain ⟨x, y, hx, hy, hle⟩ := le_held t436; cases hx; rw [at_val, I.left] at hy; cases hy
    change (80 : Nat) ≤ (UInt64.ofNat (l - 2 - 80 * j)).toNat at hle
    rw [lit_toNat (by omega)] at hle
    have := I.fit; omega
  -- `must 420 (lt (w8 f 32) limit)`
  obtain ⟨_, _, u1, e1, r⟩ := Runs.cons (b := must 420 (Kit.lt (w8 (at_ yAt) 32) (.lit limit))) (k := flow.list.drop 1) r
  rw [(must_ok e1).2] at r
  -- The 3 `compress fPermute` steps (indices 1..7 of `flow.list`).
  obtain ⟨u2, r2, r⟩ := Runs.cut (a := (flow.list.drop 1).take 7) (b := flow.list.drop 8) r
  let off := bw bTold + 32 * (kind - 1)
  have hP_m : ∀ {q : Nat}, D + 2 ≤ q → q + 8 ≤ D + l → ∃ x, wd m q = some x := fun {q} hq1 hq2 => by
    obtain ⟨x, hx⟩ := hrIn _ hq1 hq2
    exact ⟨x, (I.past.beyond F (w := .b8) (p := q) (by omega)).trans hx⟩
  have hT_m : ∀ i, i < 4 → ∃ x, wd m (a + off + 8 * i) = some x := fun i hi => by
    obtain ⟨W, k, _, _⟩ := I.past
    rcases hkind with rfl | rfl
    · obtain ⟨x, hx⟩ := hrT0 i hi
      exact k.wd_some F (by simpa [off] using hx)
    · obtain ⟨x, hx⟩ := hrT4 i hi
      have : a + (bw bTold + 32 * (2 - 1)) + 8 * i = a + bw (bTold + 4) + 8 * i := by unfold bw cw; omega
      exact k.wd_some F (by simpa [off, this] using hx)
  obtain ⟨hcomp, Kcomp⟩ := flow_compress_ok Fm ha (by omega) hkind I.ck I.at_ I.kd hT_m
    (fun i hi => hP_m (by omega) (by omega)) (fun i hi => hP_m (by omega) (by omega)) r2
  have Pcomp_keep : Past flowsKeepZ a m u2 := past_of ha
    (W := [((false, lanes), 448), ((false, yNode), 32), ((false, yBlock), 32), ((true, off), 32)])
    Kcomp (by rcases hkind with rfl | rfl <;> decide +kernel)
  have P2 := I.past.trans (Pcomp_keep.less (by decide))
  have hck2 : wd u2 yCheck = some (.ofNat a) := (Pcomp_keep.low Fm (o := yCheck) (n := 8) (by decide) (by decide)).trans I.ck
  have hkd2 : wd u2 yKind = some (.ofNat kind) := (Pcomp_keep.low Fm (o := yKind) (n := 8) (by decide) (by decide)).trans I.kd
  have hat2 : wd u2 yAt = some (.ofNat (D + 2 + 80 * j)) := (Pcomp_keep.low Fm (o := yAt) (n := 8) (by decide) (by decide)).trans I.at_
  have hlf2 : wd u2 yLeft = some (.ofNat (l - 2 - 80 * j)) := (Pcomp_keep.low Fm (o := yLeft) (n := 8) (by decide) (by decide)).trans I.left
  have hexit_m : exitAt m (D + 2 + 80 * j) = exitAt g (D + 2 + 80 * j) := by
    unfold exitAt
    rw [I.past.beyond_dg (by omega), I.past.beyond_at (by omega), I.past.beyond_at (by omega), I.past.beyond_dg (by omega)]
  have hpaid_snoc : paidBy g D (j + 1) = paidBy g D j ++ [exitAt g (D + 2 + 80 * j)] := by
    unfold paidBy; rw [List.range_succ, List.map_append, List.map_singleton]
  -- Entry branch (index 8 of `flow.list`) and exit branch (index 9 of `flow.list`).
  obtain ⟨nf, df, u3, e3, r⟩ := Runs.cons (b := flow.list.getD 8 .skip) (k := flow.list.drop 9) r
  obtain ⟨_, _, u4, e4, r⟩ := Runs.cons (b := flow.list.getD 9 .skip) (k := flow.list.drop 10) r
  have hmid : Past flowsKeepZ a u2 u4 ∧
      dgOf u4 (.ofNat (a + bw bTold)) =
        chain turbo (inBlocks (ds ++ if kind = 1 then (paidBy g D (j + 1)).map exitToCrossing else [])) ∧
      dgOf u4 (.ofNat (a + bw (bTold + 4))) =
        chain turbo (outBlocks ((es ++ if kind = 2 then paidBy g D (j + 1) else []).map exitToCrossing)) ∧
      wd u4 (a + bw bInbox) =
        some (.ofNat (initInbox + (ds ++ if kind = 1 then (paidBy g D (j + 1)).map exitToCrossing else []).length)) ∧
      dgOf u4 (.ofNat (a + bw bChain)) =
        linkChain K initChain initInbox (ds ++ if kind = 1 then (paidBy g D (j + 1)).map exitToCrossing else []) := by
    rcases hkind with rfl | rfl
    · -- `kind = 1`: entry branch executes, exit branch skips!
      have hne1 : (Kit.ne (at_ yKind) 1).val u2 = some false := by
        show ((at_ yKind).val u2).bind (fun a => some (a != 1)) = _; rw [at_val, hkd2]; rfl
      rcases unless_ok e3 with ⟨t, _⟩ | ⟨_, e3⟩
      · rw [hne1] at t; cases t
      -- Walk the entry branch: `copy 32 (lit yTo) f`, `zero 18 (lit yTo) 32`, `link`, `.st bInbox`, rest (`bLast`, `bOwes`).
      obtain ⟨v1, q1, e3⟩ := Res.bind_ok e3
      obtain ⟨v2, q2, e3⟩ := Res.bind_ok e3
      obtain ⟨v3, q3, e3⟩ := Res.bind_ok e3
      obtain ⟨v4, q4, e3⟩ := Res.bind_ok e3
      obtain ⟨cTo, Kv1⟩ := copied_ok Pcomp_keep.flat (by decide) (e := at_ yAt) (b := D + 2 + 80 * j)
        (fun q kq => (at_val q yAt).trans ((kq.wd Pcomp_keep.flat (by decide) (by decide)).trans hat2))
        (by omega) (by decide) q1
      obtain ⟨Kv2, hz18⟩ := zero18_at (p := yTo) Kv1.flat (by decide) q2
      have hTo2 : bytesAt v2 (.ofNat yTo) 50 = dgB (dgOf v2 (.ofNat (D + 2 + 80 * j))) ++ List.replicate 18 0 := by
        have e50 : (50 : Nat) = 32 + 18 := rfl
        rw [e50, bytes_add, ofNat_add, bytes_dg, hz18,
          Kv2.dg (by decide) (by decide), cTo, Nat.add_zero]
        have hKv12 : Keeps [(yTo, 32), (yTo + 32, 18)] u2 v2 := (Kv1.mono (by simp)).trans (Kv2.mono (by simp))
        rw [hKv12.dg (by rw [lit_toNat (by omega)]; intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> exact .inr (Nat.le_trans (by decide : _ ≤ input) (by omega)))
          (by rw [lit_toNat (by omega)]; omega)]
      have hKv12 : Keeps [(yTo, 32), (yTo + 32, 18)] u2 v2 := (Kv1.mono (by simp)).trans (Kv2.mono (by simp))
      have Pv12 : Past (flowsEntryZ ++ [((true, bw bTold), 32), ((true, bw bInbox), 40)]) a u2 v2 :=
        past_of ha (W := [((false, yTo), 32), ((false, yTo + 32), 18)]) hKv12 (by decide +kernel)
      have Pcomp_b : Past [((true, bw (bTold + 4)), 32), ((true, bw bInbox), 40)] a m u2 :=
        past_of ha (W := [((false, lanes), 448), ((false, yNode), 32), ((false, yBlock), 32), ((true, off), 32)])
          Kcomp (by decide +kernel)
      have hch_v2 : dgOf v2 (.ofNat (a + bw bChain)) = linkChain K initChain initInbox (ds ++ (paidBy g D j).map exitToCrossing) := by
        rw [Pv12.mine_dg ha.2 (o := bw bInbox) (n := 40) (by decide) (by have : bw bChain = 712 := rfl; have : bw bInbox = 704 := rfl; omega),
          Pcomp_b.mine_dg ha.2 (o := bw bInbox) (n := 40) (by decide) (by have : bw bChain = 712 := rfl; have : bw bInbox = 704 := rfl; omega)]
        rw [I.chain_, if_pos rfl]
      have hib_v2 : wd v2 (a + bw bInbox) = some (.ofNat (initInbox + (ds ++ (paidBy g D j).map exitToCrossing).length)) := by
        rw [Pv12.mine Pcomp_keep.flat ha.2 (o := bw bInbox) (n := 40) (by decide) (by have : bw bInbox = 704 := rfl; omega),
          Pcomp_b.mine Fm ha.2 (o := bw bInbox) (n := 40) (by decide) (by have : bw bInbox = 704 := rfl; omega)]
        rw [I.inbox, if_pos rfl]
      obtain ⟨hlink, Kv3⟩ := flow_link_ok T H Kv2.flat ha (by omega)
        ((Pv12.low Pcomp_keep.flat (o := yCheck) (n := 8) (by decide) (by decide)).trans hck2)
        ((Pv12.low Pcomp_keep.flat (o := yAt) (n := 8) (by decide) (by decide)).trans hat2)
        hch_v2 hib_v2 hTo2 q3
      have Pv3 : Past (flowsEntryZ ++ [((true, bw bTold), 32), ((true, bw bInbox), 8)]) a v2 v3 :=
        past_of ha (W := [((false, nameAt 0), 8), ((false, slices), 192), ((true, bw bChain), 32)]) Kv3 (by decide +kernel)
      have hy_v3 : wd v3 yCheck = some (.ofNat a) :=
        (Pv3.low Kv2.flat (o := yCheck) (n := 8) (by decide) (by decide)).trans
          ((Pv12.low Pcomp_keep.flat (o := yCheck) (n := 8) (by decide) (by decide)).trans hck2)
      obtain ⟨vib, evib, wib4, Kv4⟩ := st_ck Kv3.flat ha.2 hy_v3 (by decide) q4
      have hvib_eq : vib = .ofNat (initInbox + (ds ++ (paidBy g D j).map exitToCrossing).length + 1) := by
        have hib3 : wd v3 (a + bw bInbox) = some (.ofNat (initInbox + (ds ++ (paidBy g D j).map exitToCrossing).length)) :=
          (Pv3.mine Kv2.flat ha.2 (o := bw bInbox) (n := 8) (by decide) (by have : bw bInbox = 704 := rfl; omega)).trans hib_v2
        have := add_lit 1 ((ck_val (w := .b8) (o := bw bInbox) hy_v3 (by decide)).trans hib3)
        exact Option.some.inj (evib.symm.trans this)
      subst hvib_eq
      have Pv4 : Past (flowsEntryZ ++ [((true, bw bTold), 32), ((true, bw bChain), 32)]) a v3 v4 :=
        past_of ha (W := [((true, bw bInbox), 8)]) Kv4 (by decide +kernel)
      have hy_v4 : wd v4 yCheck = some (.ofNat a) := (Pv4.low Kv3.flat (o := yCheck) (n := 8) (by decide) (by decide)).trans hy_v3
      obtain ⟨Prest, _⟩ := clear_ok_ (n := nf+1) (d := df) (ks := ks0)
        (s := .all [.st .b8 check (bw bLast) (w8 (at_ yAt) 40), put yFound 1,
          .unless (Kit.ne (w8 (at_ yAt) 40) (lit kCall)) (put yFound 2),
          addTo yFound (w8 check (bw bOwes)), .st .b8 check (bw bOwes) (at_ yFound)]) (Z := flowsEntryZ ++ [((true, bw bTold), 32), ((true, bw bInbox), 40)])
        T ha (by decide +kernel) Kv4.flat (ks0_holds hy_v4) e3
      have P23 : Past flowsKeepZ a u2 u3 :=
        (((Pv12.less (by decide)).trans (Pv3.less (by decide))).trans (Pv4.less (by decide))).trans (Prest.less (by decide))
      -- Exit branch skips because `yKind = 1 ≠ 2`.
      have hkd3 : wd u3 yKind = some (.ofNat 1) := (P23.low Pcomp_keep.flat (o := yKind) (n := 8) (by decide) (by decide)).trans hkd2
      have eu4 : u4 = u3 := by
        rcases unless_ok e4 with ⟨_, rfl⟩ | ⟨tne2, _⟩
        · rfl
        · obtain ⟨x, hx, hy'⟩ := ne_false tne2; rw [at_val, hkd3] at hx; cases hx; cases hy'
      rw [eu4]
      have hex_v2 : exitAt v2 (D + 2 + 80 * j) = exitAt g (D + 2 + 80 * j) := by
        unfold exitAt
        have Pgv2 := P2.trans (Pv12.less (by decide))
        rw [Pgv2.beyond_dg (by omega), Pgv2.beyond_at (by omega), Pgv2.beyond_at (by omega), Pgv2.beyond_dg (by omega)]
      have hds_snoc : ds ++ (paidBy g D (j + 1)).map exitToCrossing =
          (ds ++ (paidBy g D j).map exitToCrossing) ++ [exitToCrossing (exitAt g (D + 2 + 80 * j))] := by
        rw [hpaid_snoc, List.map_append, List.map_singleton, List.append_assoc]
      have P23_entry : Past [((true, bw (bTold + 4)), 32), ((true, bw bTold), 32)] a u2 u3 :=
        (((Pv12.less (by decide)).trans (Pv3.less (by decide))).trans (Pv4.less (by decide))).trans (Prest.less (by decide))
      refine ⟨P23, ?_, ?_, ?_, ?_⟩
      · rw [P23_entry.mine_dg ha.2 (o := bw bTold) (n := 32) (by decide) (by have : bw bTold = 744 := rfl; omega)]
        rw [if_pos rfl, hds_snoc, chain_inBlocks_snoc]
        have hoff1 : bw bTold + 32 * (1 - 1) = bw bTold := rfl
        rw [hoff1, I.toldIns, if_pos rfl, hexit_m] at hcomp
        exact hcomp
      · rw [P23_entry.mine_dg ha.2 (o := bw (bTold + 4)) (n := 32) (by decide) (by have : bw (bTold + 4) = 776 := rfl; omega),
          Pcomp_b.mine_dg ha.2 (o := bw (bTold + 4)) (n := 32) (by decide) (by have : bw (bTold + 4) = 776 := rfl; omega)]
        rw [I.toldOuts, if_neg (by decide : (1 : Nat) ≠ 2), if_neg (by decide : (1 : Nat) ≠ 2)]
      · rw [Prest.mine Kv4.flat ha.2 (o := bw bInbox) (n := 40) (by decide) (by have : bw bInbox = 704 := rfl; omega), wib4, if_pos rfl, hds_snoc]
        simp [Nat.add_assoc]
      · rw [Prest.mine_dg ha.2 (o := bw bInbox) (n := 40) (by decide) (by have : bw bChain = 712 := rfl; have : bw bInbox = 704 := rfl; omega),
          Pv4.mine_dg ha.2 (o := bw bChain) (n := 32) (by decide) (by have : bw bChain = 712 := rfl; omega),
          hlink, hex_v2, if_pos rfl, hds_snoc, linkChain_snoc]
    · -- `kind = 2`: entry branch skips, exit branch preserves `flowsExitZ`!
      have eu3 : u3 = u2 := by
        rcases unless_ok e3 with ⟨_, rfl⟩ | ⟨tne1, _⟩
        · rfl
        · obtain ⟨x, hx, hy'⟩ := ne_false tne1; rw [at_val, hkd2] at hx; cases hx; cases hy'
      rw [eu3] at e4
      have hPexit : Past flowsExitZ a u2 u4 := by
        rcases unless_ok e4 with ⟨_, rfl⟩ | ⟨_, e4⟩
        · exact .refl Pcomp_keep.flat
        · exact exit_preserved T Pcomp_keep.flat ha hck2 e4
      have Pcomp_2 : Past [((true, bw bInbox), 40), ((true, bw bTold), 32)] a m u2 :=
        past_of ha (W := [((false, lanes), 448), ((false, yNode), 32), ((false, yBlock), 32), ((true, off), 32)])
          Kcomp (by decide +kernel)
      have hes_snoc : (es ++ paidBy g D (j + 1)).map exitToCrossing =
          (es ++ paidBy g D j).map exitToCrossing ++ [exitToCrossing (exitAt g (D + 2 + 80 * j))] := by
        rw [hpaid_snoc, ← List.append_assoc, List.map_append, List.map_singleton]
      refine ⟨hPexit.less (by decide), ?_, ?_, ?_, ?_⟩
      · rw [hPexit.mine_dg ha.2 (o := bw bTold) (n := 64) (by decide) (by have : bw bTold = 744 := rfl; omega),
          Pcomp_2.mine_dg ha.2 (o := bw bTold) (n := 32) (by decide) (by have : bw bTold = 744 := rfl; omega)]
        rw [I.toldIns, if_neg (by decide : (2 : Nat) ≠ 1), if_neg (by decide : (2 : Nat) ≠ 1)]
      · rw [hPexit.mine_dg ha.2 (o := bw bTold) (n := 64) (by decide) (by have : bw (bTold + 4) = 776 := rfl; have : bw bTold = 744 := rfl; omega)]
        rw [if_pos rfl, hes_snoc, chain_outBlocks_snoc]
        have hoff2 : bw bTold + 32 * (2 - 1) = bw (bTold + 4) := rfl
        rw [hoff2, I.toldOuts, if_pos rfl, hexit_m] at hcomp
        exact hcomp
      · rw [hPexit.mine Pcomp_keep.flat ha.2 (o := bw bInbox) (n := 40) (by decide) (by have : bw bInbox = 704 := rfl; omega),
          Pcomp_2.mine Fm ha.2 (o := bw bInbox) (n := 40) (by decide) (by have : bw bInbox = 704 := rfl; omega)]
        rw [I.inbox, if_neg (by decide : (2 : Nat) ≠ 1), if_neg (by decide : (2 : Nat) ≠ 1)]
      · rw [hPexit.mine_dg ha.2 (o := bw bInbox) (n := 40) (by decide) (by have : bw bChain = 712 := rfl; have : bw bInbox = 704 := rfl; omega),
          Pcomp_2.mine_dg ha.2 (o := bw bInbox) (n := 40) (by decide) (by have : bw bChain = 712 := rfl; have : bw bInbox = 704 := rfl; omega)]
        rw [I.chain_, if_neg (by decide : (2 : Nat) ≠ 1), if_neg (by decide : (2 : Nat) ≠ 1)]
  obtain ⟨P24, hTI4, hTO4, hIb4, hCh4⟩ := hmid
  -- Final two statements: `put yAt (yAt + 80)`, `put yLeft (yLeft - 80)`.
  obtain ⟨_, _, u5, e5, r⟩ := Runs.cons (b := put yAt (at_ yAt + lit flowLen)) (k := flow.list.drop 11) r
  obtain ⟨_, _, e6⟩ := Runs.single (s := put yLeft (at_ yLeft - lit flowLen)) r
  have hat4 : wd u4 yAt = some (.ofNat (D + 2 + 80 * j)) := (P24.low Pcomp_keep.flat (o := yAt) (n := 8) (by decide) (by decide)).trans hat2
  have hlf4 : wd u4 yLeft = some (.ofNat (l - 2 - 80 * j)) := (P24.low Pcomp_keep.flat (o := yLeft) (n := 8) (by decide) (by decide)).trans hlf2
  obtain ⟨vat, evat, wat5, K5⟩ := put_word (by decide) P24.flat e5
  obtain rfl : vat = .ofNat (D + 2 + 80 * (j + 1)) := by
    have := (add_lit 80 ((at_val u4 yAt).trans hat4)).symm.trans evat
    rw [← Option.some.inj this, Nat.mul_succ, ← Nat.add_assoc]
  have hlf5 : wd u5 yLeft = some (.ofNat (l - 2 - 80 * j)) := (K5.wd P24.flat (by decide) (by decide)).trans hlf4
  obtain ⟨vlf, evlf, wlf6, K6⟩ := put_word (by decide) K5.flat e6
  obtain rfl : vlf = .ofNat (l - 2 - 80 * (j + 1)) := by
    have := (val2 (op := .sub) (b := lit 80) ((at_val u5 yLeft).trans hlf5) rfl).symm.trans evlf
    rw [← Option.some.inj this]
    change UInt64.ofNat (l - 2 - 80 * j) - UInt64.ofNat 80 = _
    rw [sub_nat (by omega) (by omega), show l - 2 - 80 * j - 80 = l - 2 - 80 * (j + 1) by omega]
  have P46 : Past (flowsNoAtZ ++ [((true, bw bInbox), 40), ((true, bw bTold), 64)]) a u4 m' :=
    past_of ha (W := [((false, yAt), 8), ((false, yLeft), 8)]) ((K5.mono (by simp [rangeAt,spotAt])).trans (K6.mono (by simp [rangeAt,spotAt]))) (by decide +kernel)
  refine ⟨(P2.trans (P24.less (by decide))).trans (P46.less (by decide)),
    (P46.low P24.flat (o := yCheck) (n := 8) (by decide) (by decide)).trans
      ((P24.low Pcomp_keep.flat (o := yCheck) (n := 8) (by decide) (by decide)).trans hck2),
    (P46.low P24.flat (o := yKind) (n := 8) (by decide) (by decide)).trans
      ((P24.low Pcomp_keep.flat (o := yKind) (n := 8) (by decide) (by decide)).trans hkd2),
    (K6.wd K5.flat (by decide) (by decide)).trans wat5, wlf6, h80, ?_, ?_, ?_, ?_⟩
  · rw [P46.mine_dg ha.2 (o := bw bTold) (n := 64) (by decide) (by have : bw bTold = 744 := rfl; omega)]; exact hTI4
  · rw [P46.mine_dg ha.2 (o := bw bTold) (n := 64) (by decide) (by have : bw (bTold + 4) = 776 := rfl; have : bw bTold = 744 := rfl; omega)]; exact hTO4
  · rw [P46.mine P24.flat ha.2 (o := bw bInbox) (n := 40) (by decide) (by have : bw bInbox = 704 := rfl; omega)]; exact hIb4
  · rw [P46.mine_dg ha.2 (o := bw bInbox) (n := 40) (by decide) (by have : bw bChain = 712 := rfl; have : bw bInbox = 704 := rfl; omega)]; exact hCh4

theorem flow_loop_ok (T : Tidy S) (H : Hashes S K) {a D l kind initInbox : Nat}
    {initChain : Dg} {ds : List PanZk.Zkvm.SolanaSquared.Book.Crossing} {es : List Exit}
    (F : Flat g) (ha : input ≤ a ∧ a < 2 ^ 41) (hD : a + checkEnd ≤ D ∧ D + l < 2 ^ 41)
    (hkind : kind = 1 ∨ kind = 2)
    (hrT0 : ∀ i, i < 4 → ∃ x, wd g (a + bw bTold + 8 * i) = some x)
    (hrT4 : ∀ i, i < 4 → ∃ x, wd g (a + bw (bTold + 4) + 8 * i) = some x)
    (hrIn : ∀ p, D + 2 ≤ p → p + 8 ≤ D + l → ∃ x, wd g p = some x) :
    ∀ (n d j : Nat) {m m' : GuestMem},
      FlowLoop K g m a D l kind j initInbox initChain ds es →
      (Stm.loop roundStm (Kit.ne (at_ yLeft) 0)).eval S statements n d m = .ok m' →
      ∃ j', FlowLoop K g m' a D l kind j' initInbox initChain ds es ∧ l = 2 + 80 * j'
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, d, j, m, m', I, h => by
    obtain ⟨u, h1, h2⟩ := Res.bind_ok h
    have I' := flow_step_ok T H F ha hD hkind hrT0 hrT4 hrIn I h1
    split at h2
    · cases h2
    · exact flow_loop_ok T H F ha hD hkind hrT0 hrT4 hrIn n d (j + 1) I' h2
    · rename_i t
      cases h2
      obtain ⟨x, a1, a2⟩ := ne_false t
      rw [at_val, I'.left] at a1; cases a1
      have hz : l - 2 - 80 * (j + 1) = 0 := by
        have := congrArg UInt64.toNat (show UInt64.ofNat (l - 2 - 80 * (j + 1)) = (0 : UInt64) from (Option.some.inj a2).symm)
        rw [lit_toNat (by omega)] at this; exact this
      have := I'.fit
      exact ⟨j + 1, I', by omega⟩

end FlowsCheckProof

#assert_std_axioms flow_step_ok flow_loop_ok
end SolanaLift.Vault.Settle
