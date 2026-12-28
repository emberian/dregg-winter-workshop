-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.FlowLoop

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

private def flowsPreZ : List Piece :=
  [tableP, ((false, yCheck), 8), ((true, 80), 8), ((true, cw kKey), 32), ((true, cw kPhase), 8),
   ((true, bw 0), 256), ((true, bw bTold), 64), ((true, bw bVault), 40), ((true, bw bInbox), 40),
   ((true, bw bBegun), 8)]

private def flowsBeginZ : List Piece :=
  [tableP, ((false, yCheck), 8), ((true, 80), 8), ((true, cw kKey), 32), ((true, cw kPhase), 8),
   ((true, bw 0), 256), ((true, bw bTold), 64)]

/-- Decode entries from the bytes presented to the handler, in their original order. -/
def entriesBy (g : GuestMem) (D l : Nat) : List PanZk.Zkvm.SolanaSquared.Book.Crossing :=
  if g.load .b1 (.ofNat (D + 1)) = some 1 then
    (paidBy g D ((l - 2) / 80)).map exitToCrossing
  else []

set_option maxHeartbeats 1100000 in
/-- **A call of `Settle.flows` preserves `CheckInfo`**, recording the vault's `(vSeq, vInbox, vInboxChain)`
on the first call (`bBegun: 0 → 1`) and appending every 80-byte entry (`kind = 1`) or exit (`kind = 2`). -/
theorem flows_full (T : Tidy' S) (H : Hashes S K)
    {TF : Dg → Dg → List Nat → Prop} {St : Dg → Nat → Nat → Dg → Prop} {Ex : Dg → Dg → Prop}
    (B : Began g0 g c A L D l) (W0 : Whole g D l)
    (r : flows.eval S statements (n + 1) d g = .ok g')
    {stmt : List Nat} {ds : List PanZk.Zkvm.SolanaSquared.Book.Crossing} {es : List Exit}
    (C : CheckInfo K TF St Ex g (A 2) stmt ds es)
    (hSt : ∀ seq ib : UInt64,
      IsVault (Acc.mk g (A 1)) (progOf g D l) →
      dw g (A 1) vSeq = some seq → dw g (A 1) vInbox = some ib →
      St (keyOf_ g A 1) seq.toNat ib.toNat (dgOf g (.ofNat (A 1 + (aData + vInboxChain))))) :
    c = 3 ∧ (∃ j, l = 2 + 80 * j) ∧
      (g.load .b1 (.ofNat (D + 1)) = some 1 ∨ g.load .b1 (.ofNat (D + 1)) = some 2) ∧
      CheckInfo K TF St Ex g' (A 2) stmt (ds ++ entriesBy g D l) (es ++ toldBy g D l) := by
  obtain rfl := count_is (N := 3) (by decide +kernel) B r
  have hTell := flows_tells (K := K) T H B r C.toTelling
  obtain ⟨ha2, hD2⟩ := check_at B (by decide)
  have ha1 : input ≤ A 1 ∧ A 1 < 2 ^ 41 := by
    have := B.walked.walk.low 1 (by decide); have t := B.walked.walk.top 1 (by decide)
    have := B.walked.high; simp only [span, aData, growth] at t; omega
  have F := B.flat
  have W := B.walked
  have hsp : aData + growth = 10328 := rfl
  have hi0 : input = 17179869184 := rfl
  have a88 : aData = 88 := rfl
  have h40 : headWords = 40 := rfl
  have bound := W.high
  have lowD := W.low
  have hlist := Runs.list (Runs.one r)
  obtain ⟨_, _, _, e0, hlist⟩ := Runs.cons (b := must 430 (Kit.eq (at_ countAt) 3)) (k := flows.list.drop 1) hlist
  rw [(must_ok e0).2] at hlist
  obtain ⟨_, _, _, e1, hlist⟩ := Runs.cons (b := must 431 (Kit.le 2 ixl)) (k := flows.list.drop 2) hlist
  obtain ⟨t431, eu1⟩ := must_ok e1; rw [eu1] at hlist
  have hl2 : 2 ≤ l := by
    obtain ⟨x, y, a1, a2, hle⟩ := le_held t431; cases a1
    rw [show ixl = at_ lenAt from rfl, at_val, W.long] at a2; cases a2
    change 2 ≤ (UInt64.ofNat l).toNat at hle
    rwa [lit_toNat (by omega)] at hle
  obtain ⟨u1, r1, hlist⟩ := Runs.cut (a := (flows.list.drop 2).take 2) (b := flows.list.drop 4) hlist
  obtain ⟨P1, _⟩ := runs_past (ks := []) (Z := flowsPreZ) T.tidy ha2 (by decide +kernel) F (fun _ h => by cases h) r1
  obtain ⟨_, _, u2, e2, hlist⟩ := Runs.cons (b := put yCheck (acct 2)) (k := flows.list.drop 5) hlist
  obtain ⟨y2, P2⟩ := put_check (Z := [tableP]) B (by decide) (by decide) (P1.less (by decide)) (by decide +kernel) e2
  have P12_ck : Past (flowsPreZ.filter (· != ((false, yCheck), 8))) (A 2) g u2 := by
    obtain ⟨_, _, _, K2⟩ := put_word (by decide) P1.flat e2
    exact (P1.less (by decide)).trans (past_of ha2 (W := [((false, yCheck), 8)]) K2 (by decide +kernel))
  -- Read `yVault = A 1` from `r1`:
  have hyV2 : wd u2 yVault = some (.ofNat (A 1)) := by
    obtain ⟨_, _, _, e_p, r1⟩ := Runs.cons (b := put yPayer (acct 0)) (k := [put yVault (acct 1)]) r1
    obtain ⟨_, _, e_v⟩ := Runs.single (s := put yVault (acct 1)) r1
    obtain ⟨_, _, _, Kp⟩ := put_word (by decide) F e_p
    obtain ⟨vv, evv, wv, Kv⟩ := put_word (by decide) Kp.flat e_v
    rw [show acct 1 = at_ (table + 8 * 1) from rfl, at_val,
      Kp.wd F (by decide) (by decide), W.walk.table 1 (by decide)] at evv; cases evv
    obtain ⟨_, _, _, Kc⟩ := put_word (by decide) Kv.flat e2
    exact (Kc.wd Kv.flat (by decide) (by decide)).trans wv
  -- Next 4 statements: `isVault (at_ yVault)`, `opened`, `ofBatch`, `must 432 (kPhase = kDone)`.
  obtain ⟨_, _, u3a, e3a, hlist⟩ := Runs.cons (b := isVault (at_ yVault)) (k := flows.list.drop 6) hlist
  have hIV1 : IsVault (Acc.mk g (A 1)) (progOf g D l) := by
    have hK2 : Keeps [(yPayer, 8), (yVault, 8), (yCheck, 8)] g u2 := by
      obtain ⟨_, _, _, e_p, r1⟩ := Runs.cons (b := put yPayer (acct 0)) (k := [put yVault (acct 1)]) r1
      obtain ⟨_, _, e_v⟩ := Runs.single (s := put yVault (acct 1)) r1
      obtain ⟨_, _, _, Kp⟩ := put_word (by decide) F e_p
      obtain ⟨_, _, _, Kv⟩ := put_word (by decide) Kp.flat e_v
      obtain ⟨_, _, _, Kc⟩ := put_word (by decide) Kv.flat e2
      exact ((Kp.mono (by simp)).trans (Kv.mono (by simp))).trans (Kc.mono (by simp))
    have L2 : Keeps later g u2 := to_later hK2 (by decide)
    obtain ⟨u, q1, e3a⟩ := Res.bind_ok e3a
    obtain ⟨eu1, hown⟩ := owned_acc F L2 ha1 ⟨by have := W.low; omega, by have := W.high; omega⟩ (later_wk F L2 (by decide) W.prog)
      ((at_val u2 yVault).trans hyV2) q1
    rw [eu1] at e3a
    obtain ⟨u, q2, q3⟩ := Res.bind_ok e3a
    obtain ⟨t11, eu2⟩ := must_ok q2; rw [eu2] at q3
    obtain ⟨t12, _⟩ := must_ok q3
    have hlen1 : (Acc.mk g (A 1)).len = vaultLen := by
      obtain ⟨x, a1, a2⟩ := eq_held t11; cases a2
      rw [w8, ld_at hyV2, ofNat_off _ (by decide), later_input_load F L2 (by have : aLen = 80 := rfl; omega)] at a1
      change ((g.load .b8 (.ofNat (A 1 + aLen))).getD 0).toNat = vaultLen; rw [a1]; exact lit_toNat (by decide)
    have htag1 : (Acc.mk g (A 1)).w 0 = some vaultTag_ := by
      obtain ⟨x, a1, a2⟩ := eq_held t12; cases a2
      rw [w8, ld_at hyV2, ofNat_off _ (by decide), later_input_load F L2 (by have : aData = 88 := rfl; omega)] at a1
      exact a1
    exact ⟨hown, htag1, hlen1⟩
  have eu3a : u3a = u2 := by
    obtain ⟨_, q1, e3a⟩ := Res.bind_ok e3a; rw [(same_words q1).1] at e3a
    obtain ⟨_, q2, q3⟩ := Res.bind_ok e3a; rw [(must_ok q2).2] at q3; exact (must_ok q3).2
  rw [eu3a] at hlist
  -- Next 3 statements: `opened`, `ofBatch`, `must 432 (kPhase = kDone)` — all read-only!
  obtain ⟨_, _, u3b, e3b, hlist⟩ := Runs.cons (b := opened) (k := flows.list.drop 7) hlist
  have hOp : u3b = u2 ∧ wd g (A 2 + cw 0) = some checkTag := by
    obtain ⟨u, q1, e3b⟩ := Res.bind_ok e3b; rw [(same_words q1).1] at e3b
    obtain ⟨u, q2, e3b⟩ := Res.bind_ok e3b; rw [(must_ok q2).2] at e3b
    obtain ⟨u, q3, e3b⟩ := Res.bind_ok e3b; rw [(must_ok q3).2] at e3b
    obtain ⟨u, q4, q5⟩ := Res.bind_ok e3b; obtain ⟨t403, eu4⟩ := must_ok q4; rw [eu4] at q5
    refine ⟨(same_words q5).1, ?_⟩
    obtain ⟨x, hx, hy⟩ := eq_held t403; cases hy
    have htag_u2 := ck_read y2 (by decide) hx
    have hK2 : Keeps [(yPayer, 8), (yVault, 8), (yCheck, 8)] g u2 := by
      obtain ⟨_, _, _, e_p, r1⟩ := Runs.cons (b := put yPayer (acct 0)) (k := [put yVault (acct 1)]) r1
      obtain ⟨_, _, e_v⟩ := Runs.single (s := put yVault (acct 1)) r1
      obtain ⟨_, _, _, Kp⟩ := put_word (by decide) F e_p
      obtain ⟨_, _, _, Kv⟩ := put_word (by decide) Kp.flat e_v
      obtain ⟨_, _, _, Kc⟩ := put_word (by decide) Kv.flat e2
      exact ((Kp.mono (by simp)).trans (Kv.mono (by simp))).trans (Kc.mono (by simp))
    exact (in_load hK2 F (by decide) (by have : cw 0 = 88 := rfl; omega) .b8).symm.trans htag_u2
  obtain ⟨eu3b, htag2⟩ := hOp; rw [eu3b] at hlist
  obtain ⟨_, _, u3c, e3c, hlist⟩ := Runs.cons (b := ofBatch) (k := flows.list.drop 8) hlist
  rw [(must_ok e3c).2] at hlist
  obtain ⟨_, _, u3, e3d, hlist⟩ := Runs.cons (b := must 432 (Kit.eq (w8 check (cw kPhase)) (lit kDone))) (k := flows.list.drop 9) hlist
  rw [(must_ok e3d).2] at hlist
  have hK2_all : Keeps [(yPayer, 8), (yVault, 8), (yCheck, 8)] g u2 := by
    obtain ⟨_, _, _, e_p, r1⟩ := Runs.cons (b := put yPayer (acct 0)) (k := [put yVault (acct 1)]) r1
    obtain ⟨_, _, e_v⟩ := Runs.single (s := put yVault (acct 1)) r1
    obtain ⟨_, _, _, Kp⟩ := put_word (by decide) F e_p
    obtain ⟨_, _, _, Kv⟩ := put_word (by decide) Kp.flat e_v
    obtain ⟨_, _, _, Kc⟩ := put_word (by decide) Kv.flat e2
    exact ((Kp.mono (by simp)).trans (Kv.mono (by simp))).trans (Kc.mono (by simp))
  have Q3 : Past (flowsPreZ.filter (· != ((false, yCheck), 8))) (A 2) g u2 := P12_ck
  -- Step 9: `.unless (ne (w8 check (bw bBegun)) 0) beginPart`!
  obtain ⟨n4, d4, u4, e4, hlist⟩ := Runs.cons (b := .unless (Kit.ne (w8 check (bw bBegun)) 0) beginPart) (k := flows.list.drop 10) hlist
  have hBegun4 : Past flowsBeginZ (A 2) u2 u4 ∧ wd u4 (A 2 + bw bBegun) = some 1 ∧
      ∃ (vaultKey : Dg) (seq initInbox : Nat) (initChain : Dg),
        St vaultKey seq initInbox initChain ∧
        dgOf u4 (.ofNat (A 2 + bw bVault)) = vaultKey ∧
        wd u4 (A 2 + bw bSeq) = some (.ofNat seq) ∧
        wd u4 (A 2 + bw bInbox) = some (.ofNat (initInbox + ds.length)) ∧
        dgOf u4 (.ofNat (A 2 + bw bChain)) = linkChain K initChain initInbox ds := by
    rcases unless_ok e4 with ⟨tne0, rfl⟩ | ⟨teq0, e4⟩
    · obtain ⟨x, y, hx, hy, hne⟩ := ne_held tne0; cases hy
      have hx' : wd g (A 2 + bw bBegun) = some x :=
        (in_load hK2_all F (by decide) (by have : bw bBegun = 1112 := rfl; omega) .b8).symm.trans (ck_read y2 (by decide) hx)
      rcases C.begun with ⟨_, _, h0⟩ | ⟨h1, vk, sq, initIb, initCh, hst, hvk, hsq, hib, hch⟩
      · exact absurd (Option.some.inj (hx'.symm.trans h0)) hne
      · refine ⟨.refl P2.flat, (in_load hK2_all F (by decide) (by have : bw bBegun = 1112 := rfl; omega) .b8).trans h1,
          vk, sq, initIb, initCh, hst,
          (in_dg hK2_all (by decide) (by have : bw bVault = 664 := rfl; omega)).trans hvk,
          (in_load hK2_all F (by decide) (by have : bw bSeq = 696 := rfl; omega) .b8).trans hsq,
          (in_load hK2_all F (by decide) (by have : bw bInbox = 704 := rfl; omega) .b8).trans hib,
          (in_dg hK2_all (by decide) (by have : bw bChain = 712 := rfl; omega)).trans hch⟩
    · obtain ⟨x, hx, hy⟩ := ne_false teq0; cases hy
      have hx' : wd g (A 2 + bw bBegun) = some 0 :=
        (in_load hK2_all F (by decide) (by have : bw bBegun = 1112 := rfl; omega) .b8).symm.trans (ck_read y2 (by decide) hx)
      have hds0 : ds = [] := by
        rcases C.begun with ⟨hds, _, _⟩ | ⟨h1, _⟩
        · exact hds
        · exact absurd (Option.some.inj (hx'.symm.trans h1)) (by decide)
      -- `A 1` is `SSQVAULT` and `A 2` is `SSQCHK04`, so `A 1` and `A 2` are disjoint in memory!
      have h12_apart : A 1 + (aData + vInboxChain) + 32 ≤ A 2 + bw bVault ∨ A 2 + bw bBegun + 8 ≤ A 1 := by
        rcases W.walk.apart 1 2 (by decide) (by decide) with ⟨heq, _⟩ | hlt | hlt
        · exfalso
          have h1 : wd g (A 1 + cw 0) = some vaultTag_ := hIV1.tag
          rw [heq] at h1
          exact absurd (Option.some.inj (h1.symm.trans htag2)) (by decide +kernel)
        · left; have : span (L 1) ≥ aData + growth := by unfold span; omega
          have : aData + growth = 10328 := rfl; have : aData + vInboxChain = 520 := rfl; have : bw bVault = 664 := rfl; omega
        · right; have : span (L 2) ≥ aData + growth := by unfold span; omega
          have : aData + growth = 10328 := rfl; have : bw bBegun = 1112 := rfl; omega
      -- Step through the 5 writes of `beginPart`.
      obtain ⟨b1, q1, e4⟩ := Res.bind_ok e4
      obtain ⟨b2, q2, e4⟩ := Res.bind_ok e4
      obtain ⟨b3, q3, e4⟩ := Res.bind_ok e4
      obtain ⟨b4, q4, q5⟩ := Res.bind_ok e4
      obtain ⟨Kb1, hvk1⟩ := copy8_words (S := S) (fs := statements) (n := n4) (d := d4) 4 (ea := check) (eb := at_ yVault) (dst := A 2) (src := A 1)
        (oa := bw bVault) (ob := aKey) P2.flat (by have : bw bVault = 664 := rfl; omega)
        (by have : aKey = 8 := rfl; omega) (by decide) (by decide)
        (by rcases h12_apart with hlt | hlt
            · left; have : aKey = 8 := rfl; have : aData + vInboxChain = 520 := rfl; omega
            · right; have : bw bVault = 664 := rfl; have : bw bBegun = 1112 := rfl; omega)
        (fun q kq => ⟨(at_val q yCheck).trans ((kq.wd P2.flat (by decide)
            (fun w hw => by cases List.mem_singleton.1 hw; exact .inl (Nat.le_trans (by decide : _ ≤ input) (by omega)))).trans y2),
          (at_val q yVault).trans ((kq.wd P2.flat (by decide)
            (fun w hw => by cases List.mem_singleton.1 hw; exact .inl (Nat.le_trans (by decide : _ ≤ input) (by omega)))).trans hyV2)⟩)
        q1
      have y_b1 : wd b1 yCheck = some (.ofNat (A 2)) :=
        (Kb1.wd P2.flat (by decide) (fun w hw => by cases List.mem_singleton.1 hw; exact .inl (Nat.le_trans (by decide : _ ≤ input) (by omega)))).trans y2
      have v_b1 : wd b1 yVault = some (.ofNat (A 1)) :=
        (Kb1.wd P2.flat (by decide) (fun w hw => by cases List.mem_singleton.1 hw; exact .inl (Nat.le_trans (by decide : _ ≤ input) (by omega)))).trans hyV2
      obtain ⟨vsq, evsq, wsq2, Kb2⟩ := st_ck Kb1.flat ha2.2 y_b1 (by decide) q2
      have y_b2 : wd b2 yCheck = some (.ofNat (A 2)) :=
        (Kb2.wd Kb1.flat (by decide) (fun w hw => by cases List.mem_singleton.1 hw; exact .inl (Nat.le_trans (by decide : _ ≤ input) (by omega)))).trans y_b1
      have v_b2 : wd b2 yVault = some (.ofNat (A 1)) :=
        (Kb2.wd Kb1.flat (by decide) (fun w hw => by cases List.mem_singleton.1 hw; exact .inl (Nat.le_trans (by decide : _ ≤ input) (by omega)))).trans v_b1
      obtain ⟨vib, evib, wib3, Kb3⟩ := st_ck Kb2.flat ha2.2 y_b2 (by decide) q3
      have y_b3 : wd b3 yCheck = some (.ofNat (A 2)) :=
        (Kb3.wd Kb2.flat (by decide) (fun w hw => by cases List.mem_singleton.1 hw; exact .inl (Nat.le_trans (by decide : _ ≤ input) (by omega)))).trans y_b2
      have v_b3 : wd b3 yVault = some (.ofNat (A 1)) :=
        (Kb3.wd Kb2.flat (by decide) (fun w hw => by cases List.mem_singleton.1 hw; exact .inl (Nat.le_trans (by decide : _ ≤ input) (by omega)))).trans v_b2
      obtain ⟨Kb4, hch4⟩ := copy8_words (S := S) (fs := statements) (n := n4) (d := d4) 4 (ea := check) (eb := at_ yVault) (dst := A 2) (src := A 1)
        (oa := bw bChain) (ob := aData + vInboxChain) Kb3.flat (by have : bw bChain = 712 := rfl; omega)
        (by have : aData + vInboxChain = 520 := rfl; omega) (by decide) (by decide)
        (by rcases h12_apart with hlt | hlt
            · left; have : bw bVault = 664 := rfl; have : bw bChain = 712 := rfl; omega
            · right; have : bw bChain = 712 := rfl; have : bw bBegun = 1112 := rfl; omega)
        (fun q kq => ⟨(at_val q yCheck).trans ((kq.wd Kb3.flat (by decide)
            (fun w hw => by cases List.mem_singleton.1 hw; exact .inl (Nat.le_trans (by decide : _ ≤ input) (by omega)))).trans y_b3),
          (at_val q yVault).trans ((kq.wd Kb3.flat (by decide)
            (fun w hw => by cases List.mem_singleton.1 hw; exact .inl (Nat.le_trans (by decide : _ ≤ input) (by omega)))).trans v_b3)⟩)
        q4
      have y_b4 : wd b4 yCheck = some (.ofNat (A 2)) :=
        (Kb4.wd Kb3.flat (by decide) (fun w hw => by cases List.mem_singleton.1 hw; exact .inl (Nat.le_trans (by decide : _ ≤ input) (by omega)))).trans y_b3
      obtain ⟨_, ev5, wbeg5, Kb5⟩ := st_ck Kb4.flat ha2.2 y_b4 (by decide) q5; cases ev5
      have K_b15 : Keeps [(A 2 + bw bVault, 32), (A 2 + bw bSeq, 8), (A 2 + bw bInbox, 8), (A 2 + bw bChain, 32), (A 2 + bw bBegun, 8)] u2 u4 :=
        ((((Kb1.mono (by simp)).trans (Kb2.mono (by simp))).trans (Kb3.mono (by simp))).trans (Kb4.mono (by simp))).trans (Kb5.mono (by simp))
      have P_b15 : Past flowsBeginZ (A 2) u2 u4 :=
        past_of ha2 (W := [((true, bw bVault), 32), ((true, bw bSeq), 8), ((true, bw bInbox), 8), ((true, bw bChain), 32), ((true, bw bBegun), 8)])
          K_b15 (by decide +kernel)
      have offA1 : ∀ {o k : Nat}, o + k ≤ aData + vInboxChain + 32 →
          Off [(A 2 + bw bVault, 32), (A 2 + bw bSeq, 8), (A 2 + bw bInbox, 8), (A 2 + bw bChain, 32), (A 2 + bw bBegun, 8)] (A 1 + o) k :=
        fun ho w hw => by
          have c1 : bw bVault = 664 := rfl; have c2 : bw bSeq = 696 := rfl
          have c3 : bw bInbox = 704 := rfl; have c4 : bw bChain = 712 := rfl; have c5 : bw bBegun = 1112 := rfl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases h12_apart with hlt | hlt <;> rcases hw with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
      have hvsq_g : dw g (A 1) vSeq = some vsq := by
        rw [show field (at_ yVault) vSeq = .ld .b8 (at_ yVault) (aData + vSeq) from rfl, ld_at v_b1,
          ofNat_off _ (by decide)] at evsq
        have := (Kb1.wd P2.flat (by have : aData + vSeq = 456 := rfl; omega)
          (fun w hw => offA1 (by have : aData + vSeq = 456 := rfl; have : aData + vInboxChain = 520 := rfl; omega) w (by simp [List.mem_singleton.1 hw]))).symm.trans evsq
        exact (in_load hK2_all F (by decide) (by have : aData + vSeq = 456 := rfl; omega) .b8).symm.trans this
      have hvib_g : dw g (A 1) vInbox = some vib := by
        rw [show field (at_ yVault) vInbox = .ld .b8 (at_ yVault) (aData + vInbox) from rfl, ld_at v_b2,
          ofNat_off _ (by decide)] at evib
        have K12 : Keeps [(A 2 + bw bVault, 32), (A 2 + bw bSeq, 8)] u2 b2 := (Kb1.mono (by simp)).trans (Kb2.mono (by simp))
        have := (K12.wd P2.flat (by have : aData + vInbox = 512 := rfl; omega)
          (fun w hw => offA1 (by have : aData + vInbox = 512 := rfl; have : aData + vInboxChain = 520 := rfl; omega) w (by simp at hw; rcases hw with rfl | rfl <;> simp))).symm.trans evib
        exact (in_load hK2_all F (by decide) (by have : aData + vInbox = 512 := rfl; omega) .b8).symm.trans this
      have hdg_vk : dgOf u4 (.ofNat (A 2 + bw bVault)) = keyOf_ g A 1 := by
        refine Stakers.dg_same (g := u4) (a := A 2 + bw bVault) (b := A 1 + aKey) (fun j hj => ?_) |>.trans ?_
        · obtain ⟨v, hv1, hv2⟩ := hvk1 j hj
          have K25 : Keeps [(A 2 + bw bSeq, 8), (A 2 + bw bInbox, 8), (A 2 + bw bChain, 32), (A 2 + bw bBegun, 8)] b1 u4 :=
            (((Kb2.mono (by simp)).trans (Kb3.mono (by simp))).trans (Kb4.mono (by simp))).trans (Kb5.mono (by simp))
          have hw1 : wd u4 (A 2 + bw bVault + 8 * j) = some v :=
            (K25.wd Kb1.flat (by have : bw bVault = 664 := rfl; omega) fun w hw => by
              have c1 : bw bVault = 664 := rfl; have c2 : bw bSeq = 696 := rfl
              have c3 : bw bInbox = 704 := rfl; have c4 : bw bChain = 712 := rfl; have c5 : bw bBegun = 1112 := rfl
              simp at hw; rcases hw with rfl | rfl | rfl | rfl <;> dsimp only <;> omega).trans hv2
          have hw2 : wd u4 (A 1 + aKey + 8 * j) = some v :=
            (K_b15.wd P2.flat (by have : aKey = 8 := rfl; omega)
              (by rw [Nat.add_assoc]; exact offA1 (by have : aKey = 8 := rfl; have : aData + vInboxChain = 520 := rfl; omega))).trans hv1
          rw [wAt_load Kb5.flat hw1, wAt_load Kb5.flat hw2]
        · rw [K_b15.dg (by rw [lit_toNat (by have : aKey = 8 := rfl; omega)]; exact offA1 (by have : aKey = 8 := rfl; have : aData + vInboxChain = 520 := rfl; omega))
            (by rw [lit_toNat (by have : aKey = 8 := rfl; omega)]; have : aKey = 8 := rfl; omega),
            in_dg hK2_all (by decide) (by have : aKey = 8 := rfl; omega)]
      have hdg_ch : dgOf u4 (.ofNat (A 2 + bw bChain)) = dgOf g (.ofNat (A 1 + (aData + vInboxChain))) := by
        refine (Stakers.dg_same (g := u4) (a := A 2 + bw bChain) (b := A 1 + (aData + vInboxChain)) fun j hj => ?_).trans ?_
        · obtain ⟨v, hv1, hv2⟩ := hch4 j hj
          have hw1 : wd u4 (A 2 + bw bChain + 8 * j) = some v :=
            (Kb5.wd Kb4.flat (by have : bw bChain = 712 := rfl; omega) fun w hw => by
              cases List.mem_singleton.1 hw; have : bw bChain = 712 := rfl; have : bw bBegun = 1112 := rfl; dsimp only; omega).trans hv2
          have K45 : Keeps [(A 2 + bw bChain, 32), (A 2 + bw bBegun, 8)] b3 u4 := (Kb4.mono (by simp)).trans (Kb5.mono (by simp))
          have hw2 : wd u4 (A 1 + (aData + vInboxChain) + 8 * j) = some v :=
            (K45.wd Kb3.flat (by have : aData + vInboxChain = 520 := rfl; omega)
              (by rw [Nat.add_assoc]; exact fun w hw => offA1 (by have : aData + vInboxChain = 520 := rfl; omega) w (by simp at hw; rcases hw with rfl | rfl <;> simp))).trans hv1
          rw [wAt_load Kb5.flat hw1, wAt_load Kb5.flat hw2]
        · rw [K_b15.dg (by rw [lit_toNat (by have : aData + vInboxChain = 520 := rfl; omega)]; exact offA1 (by omega))
            (by rw [lit_toNat (by have : aData + vInboxChain = 520 := rfl; omega)]; have : aData + vInboxChain = 520 := rfl; omega),
            in_dg hK2_all (by decide) (by have : aData + vInboxChain = 520 := rfl; omega)]
      have hsq_u4 : wd u4 (A 2 + bw bSeq) = some (.ofNat vsq.toNat) := by
        rw [UInt64.ofNat_toNat]
        have K35 : Keeps [(A 2 + bw bInbox, 8), (A 2 + bw bChain, 32), (A 2 + bw bBegun, 8)] b2 u4 :=
          ((Kb3.mono (by simp)).trans (Kb4.mono (by simp))).trans (Kb5.mono (by simp))
        exact (K35.wd Kb2.flat (by have : bw bSeq = 696 := rfl; omega) fun w hw => by
          have c2 : bw bSeq = 696 := rfl; have c3 : bw bInbox = 704 := rfl
          have c4 : bw bChain = 712 := rfl; have c5 : bw bBegun = 1112 := rfl
          simp at hw; rcases hw with rfl | rfl | rfl <;> dsimp only <;> omega).trans wsq2
      have hib_u4 : wd u4 (A 2 + bw bInbox) = some (.ofNat (vib.toNat + ds.length)) := by
        rw [hds0, List.length_nil, Nat.add_zero, UInt64.ofNat_toNat]
        have K45 : Keeps [(A 2 + bw bChain, 32), (A 2 + bw bBegun, 8)] b3 u4 := (Kb4.mono (by simp)).trans (Kb5.mono (by simp))
        exact (K45.wd Kb3.flat (by have : bw bInbox = 704 := rfl; omega) fun w hw => by
          have c3 : bw bInbox = 704 := rfl; have c4 : bw bChain = 712 := rfl; have c5 : bw bBegun = 1112 := rfl
          simp at hw; rcases hw with rfl | rfl <;> dsimp only <;> omega).trans wib3
      refine ⟨P_b15, wbeg5, keyOf_ g A 1, vsq.toNat, vib.toNat, dgOf g (.ofNat (A 1 + (aData + vInboxChain))),
        hSt vsq vib hIV1 hvsq_g hvib_g, hdg_vk, hsq_u4, hib_u4, by rw [hds0]; exact hdg_ch⟩
  obtain ⟨P24, hbeg4, vaultKey, seq, initInbox, initChain, hSt_ok, hvk4, hsq4, hib4, hch4⟩ := hBegun4
  have Q4 : Past (flowsBeginZ.filter (· != ((false, yCheck), 8))) (A 2) g u4 := (Q3.less (by decide)).trans (P24.less (by decide))
  have y4 : wd u4 yCheck = some (.ofNat (A 2)) := (P24.low P2.flat (o := yCheck) (n := 8) (by decide) (by decide)).trans y2
  -- Walk `must 433`, `same 434`, `put yKind`, `must 435` × 2, `put yAt`, `put yLeft`.
  obtain ⟨_, _, _, e5, hlist⟩ := Runs.cons (b := must 433 (Kit.eq (w8 check (bw bBegun)) 1)) (k := flows.list.drop 11) hlist
  rw [(must_ok e5).2] at hlist
  obtain ⟨_, _, _, e6, hlist⟩ := Runs.cons (b := same 434 32 check (at_ yVault) (bw bVault) aKey) (k := flows.list.drop 12) hlist
  rw [(same_words e6).1] at hlist
  obtain ⟨_, _, u7, e7, hlist⟩ := Runs.cons (b := put yKind (w1 ixd 1)) (k := flows.list.drop 13) hlist
  obtain ⟨vk, evk, wk7, K7⟩ := put_word (by decide) P24.flat e7
  have hD4 : wd u4 dataAt = some (.ofNat D) := (Q4.low F (o := heap) (n := 288) (by decide) (by decide)).trans W.data
  have hl4 : wd u4 lenAt = some (.ofNat l) := (Q4.low F (o := heap) (n := 288) (by decide) (by decide)).trans W.long
  have hkv_g : g.load .b1 (.ofNat (D + 1)) = some vk := by
    rw [w1, show ixd = at_ dataAt from rfl, ld_at hD4, off_nat (by decide), ofNat_add, Q4.beyond F (by omega)] at evk; exact evk
  obtain ⟨_, _, _, e8, hlist⟩ := Runs.cons (b := must 435 (Kit.ne (at_ yKind) 0)) (k := flows.list.drop 14) hlist
  obtain ⟨t8, eu8⟩ := must_ok e8; rw [eu8] at hlist
  obtain ⟨_, _, _, e9, hlist⟩ := Runs.cons (b := must 435 (Kit.le (at_ yKind) 2)) (k := flows.list.drop 15) hlist
  obtain ⟨t9, eu9⟩ := must_ok e9; rw [eu9] at hlist
  have hkind : vk.toNat = 1 ∨ vk.toNat = 2 := by
    obtain ⟨x, y, a1, a2, hne⟩ := ne_held t8; rw [at_val, wk7] at a1; cases a1; cases a2
    obtain ⟨x, y, a1, a2, hle⟩ := le_held t9; rw [at_val, wk7] at a1; cases a1; cases a2
    have hne0 : vk.toNat ≠ 0 := fun h => hne (UInt64.toNat_inj.mp h)
    have hle2 : vk.toNat ≤ 2 := hle
    omega
  obtain ⟨_, _, u10, e10, hlist⟩ := Runs.cons (b := put yAt (ixd + 2)) (k := flows.list.drop 16) hlist
  obtain ⟨vat, evat, wat10, K10⟩ := put_word (by decide) K7.flat e10
  obtain rfl : vat = .ofNat (D + 2) := Option.some.inj (evat.symm.trans (add_lit 2 ((at_val _ _).trans ((K7.wd P24.flat (by decide) (by decide)).trans hD4))))
  obtain ⟨_, _, u11, e11, hlist⟩ := Runs.cons (b := put yLeft (ixl - 2)) (k := flows.list.drop 17) hlist
  obtain ⟨vlf, evlf, wlf11, K11⟩ := put_word (by decide) K10.flat e11
  obtain rfl : vlf = .ofNat (l - 2) := by
    have := (val2 (op := .sub) (b := lit 2) ((at_val _ _).trans ((K10.wd K7.flat (by decide) (by decide)).trans ((K7.wd P24.flat (by decide) (by decide)).trans hl4))) rfl).symm.trans evlf
    rw [← Option.some.inj this]
    change UInt64.ofNat l - UInt64.ofNat 2 = _
    rw [sub_nat hl2 (by omega)]
  have K411 : Keeps [(yKind, 8), (yAt, 8), (yLeft, 8)] u4 u11 :=
    ((K7.mono (by simp)).trans (K10.mono (by simp))).trans (K11.mono (by simp))
  have P411 : Past (flowsBeginZ ++ [((true, bw bVault), 40), ((true, bw bInbox), 40), ((true, bw bBegun), 8)]) (A 2) u4 u11 :=
    past_of ha2 (W := [((false, yKind), 8), ((false, yAt), 8), ((false, yLeft), 8)]) K411 (by decide +kernel)
  have Q11 : Past (flowsBeginZ.filter (· != ((false, yCheck), 8))) (A 2) g u11 := Q4.trans (P411.less (by decide))
  -- Build initial `FlowLoop` at `j = 0` and execute the loop!
  have I0 : FlowLoop K u11 u11 (A 2) D l vk.toNat 0 initInbox initChain ds es :=
    ⟨.refl K11.flat, (P411.low P24.flat (o := yCheck) (n := 8) (by decide) (by decide)).trans y4,
     by rw [K11.wd K10.flat (by decide) (by decide), K10.wd K7.flat (by decide) (by decide), UInt64.ofNat_toNat]; exact wk7,
     by rw [K11.wd K10.flat (by decide) (by decide)]; exact wat10, by simpa using wlf11, hl2,
     by rw [Q11.mine_dg ha2.2 (o := bw bTold) (n := 64) (by decide) (by have : bw bTold = 744 := rfl; omega)]; simpa [paidBy] using C.toldIns,
     by rw [Q11.mine_dg ha2.2 (o := bw bTold) (n := 64) (by decide) (by have : bw (bTold + 4) = 776 := rfl; have : bw bTold = 744 := rfl; omega)]; simpa [paidBy] using C.toldOuts,
     by rw [P411.mine P24.flat ha2.2 (o := bw bInbox) (n := 40) (by decide) (by have : bw bInbox = 704 := rfl; omega)]; simpa [paidBy] using hib4,
     by rw [P411.mine_dg ha2.2 (o := bw bInbox) (n := 40) (by decide) (by have : bw bChain = 712 := rfl; have : bw bInbox = 704 := rfl; omega)]; simpa [paidBy] using hch4⟩
  obtain ⟨_, _, e12⟩ := Runs.single (s := .unless (Kit.eq (at_ yLeft) 0) (.loop roundStm (Kit.ne (at_ yLeft) 0))) hlist
  have hrT0_u11 : ∀ i, i < 4 → ∃ x, wd u11 (A 2 + bw bTold + 8 * i) = some x := fun i hi => by
    obtain ⟨x, hx⟩ := W0.there B (i := 2) (by decide) (o := bw bTold + 8 * i) (by have : bw bTold = 744 := rfl; omega)
    obtain ⟨W', k', _, _⟩ := Q11
    exact k'.wd_some F (by simpa [Nat.add_assoc] using hx)
  have hrT4_u11 : ∀ i, i < 4 → ∃ x, wd u11 (A 2 + bw (bTold + 4) + 8 * i) = some x := fun i hi => by
    obtain ⟨x, hx⟩ := W0.there B (i := 2) (by decide) (o := bw (bTold + 4) + 8 * i) (by have : bw (bTold + 4) = 776 := rfl; omega)
    obtain ⟨W', k', _, _⟩ := Q11
    exact k'.wd_some F (by simpa [Nat.add_assoc] using hx)
  have hrIn_u11 : ∀ p, D + 2 ≤ p → p + 8 ≤ D + l → ∃ x, wd u11 p = some x := fun p hp1 hp2 => by
    obtain ⟨y, hy⟩ := W0.input
    obtain ⟨x,hx⟩ := load_below F hy (by omega) (p := p) (w := .b8) (by simp [size]; omega) (.inl (by omega))
    exact ⟨x, (Q11.beyond F (by omega)).trans hx⟩
  have hfin : ∃ j', FlowLoop K u11 g' (A 2) D l vk.toNat j' initInbox initChain ds es ∧ l = 2 + 80 * j' := by
    rcases unless_ok e12 with ⟨t0, rfl⟩ | ⟨_, e12⟩
    · obtain ⟨x, a1, a2⟩ := eq_held t0; rw [at_val, wlf11] at a1; cases a1
      have hz : l - 2 = 0 := by
        have := congrArg UInt64.toNat (show UInt64.ofNat (l - 2) = (0 : UInt64) from (Option.some.inj a2).symm)
        rwa [lit_toNat (by omega)] at this
      exact ⟨0, I0, by omega⟩
    · exact flow_loop_ok T.tidy H K11.flat ha2 (by omega) hkind hrT0_u11 hrT4_u11 hrIn_u11 _ _ 0 I0 e12
  obtain ⟨j', J, hl_eq⟩ := hfin
  have hQ_all : Past (flowsNoAtZ.filter fun z => decide (z.1.1 = true)) (A 2) u11 g' := J.past.less (by decide)
  have hQ_g : Past [((true, 80), 8), ((true, cw kKey), 32), ((true, cw kPhase), 8), ((true, bw 0), 256)] (A 2) g g' :=
    (Q11.less (by decide)).trans (J.past.less (by decide))
  have hQ_u4 : Past [((true, bw bVault), 40), ((true, bw bBegun), 8)] (A 2) u4 g' :=
    (P411.less (by decide)).trans (J.past.less (by decide))
  have payload : paidBy g D ((l - 2) / 80) = paidBy u11 D j' := by
    rw [show (l - 2) / 80 = j' by omega]
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.1 hi
    unfold exitAt
    rw [Q11.beyond_dg (by omega), Q11.beyond_at (by omega), Q11.beyond_at (by omega), Q11.beyond_dg (by omega)]
  have kindEq : ∀ k : UInt64, (g.load .b1 (.ofNat (D + 1)) = some k) = (vk.toNat = k.toNat) := by
    intro k
    rw [hkv_g]
    exact propext ⟨fun h => congrArg UInt64.toNat (Option.some.inj h), fun h => congrArg some (UInt64.toNat_inj.mp h)⟩
  have hentry_eq : entriesBy g D l = if vk.toNat = 1 then (paidBy u11 D j').map exitToCrossing else [] := by
    unfold entriesBy; simp only [kindEq, payload] <;> rfl
  have htold_eq : toldBy g D l = if vk.toNat = 2 then paidBy u11 D j' else [] := by
    unfold toldBy; simp only [kindEq, payload] <;> rfl
  refine ⟨rfl, ⟨_,hl_eq⟩, by rw [kindEq,kindEq]; exact hkind, ?_⟩
  rw [hentry_eq, htold_eq]
  refine ⟨
    hTell.long, C.stmtLen, fun j hj => ?_, ?_, J.toldIns, J.toldOuts, by rw [← htold_eq]; exact hTell.told,
    .inr ⟨(hQ_u4.mine P24.flat ha2.2 (o := bw bBegun) (n := 8) (by decide) (by have : bw bBegun = 1112 := rfl; omega)).trans hbeg4,
      vaultKey, seq, initInbox, initChain, hSt_ok,
      (hQ_u4.mine_dg ha2.2 (o := bw bVault) (n := 40) (by decide) (by have : bw bVault = 664 := rfl; omega)).trans hvk4,
      (hQ_u4.mine P24.flat ha2.2 (o := bw bVault) (n := 40) (by decide) (by have : bw bSeq = 696 := rfl; have : bw bVault = 664 := rfl; omega)).trans hsq4,
      J.inbox, J.chain_⟩, .inl ?_⟩
  · obtain ⟨x, hx, ex⟩ := C.stmtAt j hj
    exact ⟨x, (hQ_g.mine F ha2.2 (o := bw 0) (n := 256) (p := bw j) (by decide) (by unfold bw cw; omega)).trans hx, ex⟩
  · obtain ⟨owner, circ, sw, htf, hsl, hsw, hkey⟩ := C.verKey
    exact ⟨owner, circ, sw, htf, hsl, hsw, (hQ_g.mine_dg ha2.2 (o := cw kKey) (n := 32) (by decide) (by have : cw kKey = 128 := rfl; omega)).trans hkey⟩
  · have hph_g : wd g (A 2 + cw kPhase) = some (.ofNat kDone) := by
      obtain ⟨x, a1, a2⟩ := eq_held (must_ok e3d).1; cases a2
      exact (in_load hK2_all F (by decide) (by have : cw kPhase = 160 := rfl; omega) .b8).symm.trans (ck_read y2 (by decide) a1)
    exact (hQ_g.mine F ha2.2 (o := cw kPhase) (n := 8) (by decide) (by have : cw kPhase = 160 := rfl; omega)).trans hph_g

end FlowsCheckProof

#assert_std_axioms flows_full
end SolanaLift.Vault.Settle
