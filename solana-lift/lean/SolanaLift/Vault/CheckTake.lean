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

theorem Past.low_dg {Z : List Piece} {a : Nat} {m m' : GuestMem} (P : Past Z a m m')
    {o n p : Nat} (z : ((false, o), n) ∈ Z) (h : o ≤ p ∧ p + 32 ≤ o + n ∧ p < 2 ^ 40) :
    dgOf m' (.ofNat p) = dgOf m (.ofNat p) := by
  obtain ⟨W, k, q, -⟩ := P
  exact k.dg (by rw [lit_toNat (by omega)]; exact fun w hw => by have : o + n ≤ w.1 ∨ w.1 + w.2 ≤ o := q _ z w hw; omega)
    (by rw [lit_toNat (by omega)]; omega)

/-- Copy `k` consecutive 8-byte words from `src + ob` into `dst + oa` (disjoint ranges). -/
theorem copy8_words {S : Runtime} {fs : List Stm} {n d oa ob dst src : Nat} {ea eb : E} :
    ∀ (k : Nat) {m m' : GuestMem}, Flat m →
      dst + oa + 8 * k < 2 ^ 42 → src + ob + 8 * k < 2 ^ 42 →
      oa + 8 * k < 32768 → ob + 8 * k < 32768 →
      (src + ob + 8 * k ≤ dst + oa ∨ dst + oa + 8 * k ≤ src + ob) →
      (∀ q, Keeps [(dst + oa, 8 * k)] m q → ea.val q = some (.ofNat dst) ∧ eb.val q = some (.ofNat src)) →
      (Stm.all ((List.range k).map fun i => Stm.st .b8 ea (oa + 8 * i) (.ld .b8 eb (ob + 8 * i)))).eval S fs (n + 1) d m = .ok m' →
      Keeps [(dst + oa, 8 * k)] m m' ∧
        ∀ i, i < k → ∃ v, wd m (src + ob + 8 * i) = some v ∧ wd m' (dst + oa + 8 * i) = some v
  | 0, m, m', F, _, _, _, _, _, _, h => by
    cases h; exact ⟨.refl F, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | k + 1, m, m', F, hdst, hsrc, hoa, hob, hdisj, he, h => by
    have hsplit : (List.range (k + 1)).map (fun i => Stm.st .b8 ea (oa + 8 * i) (.ld .b8 eb (ob + 8 * i))) =
        ((List.range k).map fun i => Stm.st .b8 ea (oa + 8 * i) (.ld .b8 eb (ob + 8 * i))) ++
        [Stm.st .b8 ea (oa + 8 * k) (.ld .b8 eb (ob + 8 * k))] := by
      rw [List.range_succ, List.map_append, List.map_singleton]
    have hseq : ∀ (l : List Stm) (last : Stm) {u w : GuestMem},
        (Stm.all (l ++ [last])).eval S fs (n + 1) d u = .ok w →
        ∃ mid, (Stm.all l).eval S fs (n + 1) d u = .ok mid ∧ last.eval S fs (n + 1) d mid = .ok w := by
      intro l
      induction l with
      | nil => intro last u w h'; exact ⟨u, rfl, h'⟩
      | cons x l ih =>
        intro last u w h'
        cases l with
        | nil => exact Res.bind_ok h'
        | cons y l =>
          obtain ⟨u1, h1, h2⟩ := Res.bind_ok h'
          obtain ⟨mid, hm1, hm2⟩ := ih last h2
          exact ⟨mid, by change (Stm.evalWith S fs (Stm.eval S fs n) d x u).bind _ = _; rw [h1]; exact hm1, hm2⟩
    rw [hsplit] at h
    obtain ⟨mid, h1, h2⟩ := hseq _ _ h
    have widenK : ∀ {q}, Keeps [(dst + oa, 8 * k)] m q → Keeps [(dst + oa, 8 * (k + 1))] m q := fun Kq =>
      Kq.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by omega, by omega⟩
    obtain ⟨K1, prev⟩ := copy8_words k F (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun q kq => he q (widenK kq)) h1
    have h2' := Res.of_ok h2
    simp only [Option.bind_eq_some_iff] at h2'
    obtain ⟨p, hp, v, hv, hst⟩ := h2'
    rw [(he mid (widenK K1)).1] at hp; cases hp
    rw [off_nat (by omega), ofNat_add, ← Nat.add_assoc] at hst
    have K2 := store_keeps K1.flat hst
    change Keeps [(_,8)] mid m' at K2
    have wl2 := store_load K1.flat hst
    rw [lit_toNat (by omega)] at K2
    have hv_m : wd m (src + ob + 8 * k) = some v := by
      have hv' : (eb.val mid).bind (fun y => mid.load .b8 (y + off (.ofNat (ob + 8 * k)))) = some v := hv
      rw [(he mid (widenK K1)).2, Option.bind_some, off_nat (by omega), ofNat_add, ← Nat.add_assoc] at hv'
      change wd mid (src + ob + 8 * k) = some v at hv'
      rwa [K1.wd F (by omega) (fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega)] at hv'
    have K2w : Keeps [(dst + oa, 8 * (k + 1))] mid m' :=
      K2.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by omega, by omega⟩
    refine ⟨(widenK K1).trans K2w, fun i hi => ?_⟩
    by_cases hik : i = k
    · subst hik; exact ⟨v, hv_m, wl2⟩
    · obtain ⟨vi, hvi1, hvi2⟩ := prev i (by omega)
      exact ⟨vi, hvi1, (K2.wd K1.flat (by omega) (fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega)).trans hvi2⟩

theorem copy_32words {S : Runtime} {fs : List Stm} {n d oa ob dst src : Nat} {ea eb : E} {m m' : GuestMem}
    (F : Flat m) (hdst : dst + oa + 256 < 2 ^ 42) (hsrc : src + ob + 256 < 2 ^ 42)
    (hoa : oa + 256 < 32768) (hob : ob + 256 < 32768)
    (hdisj : src + ob + 256 ≤ dst + oa ∨ dst + oa + 256 ≤ src + ob)
    (he : ∀ q, Keeps [(dst + oa, 256)] m q → ea.val q = some (.ofNat dst) ∧ eb.val q = some (.ofNat src))
    (h : (copy (8 * statementLen) ea eb oa ob).eval S fs (n + 1) d m = .ok m') :
    Keeps [(dst + oa, 256)] m m' ∧
      ∀ i, i < 32 → ∃ v, wd m (src + ob + 8 * i) = some v ∧ wd m' (dst + oa + 8 * i) = some v := by
  have heq : copy (8 * statementLen) ea eb oa ob =
      Stm.all ((List.range 32).map fun i => Stm.st .b8 ea (oa + 8 * i) (.ld .b8 eb (ob + 8 * i))) := by
    unfold copy statementLen pieces; rfl
  rw [heq] at h
  exact copy8_words 32 F hdst hsrc hoa hob hdisj he h

/-! ### `Settle.take` establishes `CheckInfo` -/

section TakeCheckProof

variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {g0 g g' : GuestMem}
  {c D l n d : Nat} {A L : Nat → Nat}

private def takeFullZ : List Piece :=
  [((false, yCheck), 8), ((true, 80), 8), ((true, 744), 64), ((true, 808), 16), ((true, 1112), 8)]

set_option maxHeartbeats 1600000 in
/-- **A check created by `Settle.take` satisfies `CheckInfo`** with `ds = []`, `es = []`,
phase `kDone`, `bBegun = 0`, statement copied from `A 1` (after checking `len ≥ 448`, `w 0 = 2`,
and 56 zero guard bytes), and `cw kKey = K4 K ("SSQLAST1" ‖ owner ‖ circ ‖ stmt[0..3] ‖ stmt[10])`. -/
theorem take_full (T : Tidy' S) (H : Hashes S K)
    {TF : Dg → Dg → List Nat → Prop} {St : Dg → Nat → Nat → Dg → Prop} {Ex : Dg → Dg → Prop}
    (B : Began g0 g c A L D l) (W0 : Whole g D l)
    (r : take.eval S statements (n + 1) d g = .ok g')
    (hTF : ∀ stmt : List Nat, stmt.length = 32 →
      (Acc.mk g (A 1)).w 0 = some 2 → 448 ≤ (Acc.mk g (A 1)).len →
      (∀ j, j < 32 → (Acc.mk g (A 1)).w (136 + 8 * j) = some (.ofNat (stmt.getD j 0))) →
      (∀ j, 32 ≤ j → j < 39 → (Acc.mk g (A 1)).w (136 + 8 * j) = some 0) →
      TF (dgOf g (.ofNat (A 1 + aOwner))) (dgOf g (.ofNat (A 1 + (aData + 8)))) stmt) :
    c = 3 ∧ ∃ stmt, CheckInfo K TF St Ex g' (A 2) stmt [] [] := by
  obtain rfl := count_is (N := 3) (by decide +kernel) B r
  have hTell := take_tells (K := K) T B r
  obtain ⟨ha2, _⟩ := check_at B (by decide)
  have ha1 : input ≤ A 1 ∧ A 1 < 2 ^ 41 := by
    have := B.walked.walk.low 1 (by decide); have t := B.walked.walk.top 1 (by decide)
    have := B.walked.high; simp only [span, aData, growth] at t; omega
  have F := B.flat
  have checkLen : checkWords = 134 := rfl
  have data88 : aData = 88 := rfl
  have in0 : input = 17179869184 := rfl
  have t0 : table + 16 ≤ input := by decide
  have yc : yCheck < input - 8 := by decide
  have base : growth = 10240 := rfl
  have W := B.walked
  have bound := W.high
  have lowD := W.low
  -- Keep the final 32-word copy together. Stm.list flattens its stores.
  have unroll : ∀ (xs : List Stm) (y : Stm) {u v : GuestMem},
      Runs S statements [Stm.all (xs ++ [y])] u v → Runs S statements (xs ++ [y]) u v := by
    intro xs
    induction xs with
    | nil => intro y u v h; exact h
    | cons x xs ih =>
      intro y u v h
      have seq : Stm.all ((x :: xs) ++ [y]) = .seq x (Stm.all (xs ++ [y])) := by cases xs <;> rfl
      rw [seq] at h
      obtain ⟨f, j, m, e, rest⟩ := h.seq
      exact ⟨f, j, m, e, ih y rest⟩
  let steps := take.list.take 20 ++ [copy (8 * statementLen) check (acct 1) (bw 0) (aData + 136)]
  have hlist : Runs S statements steps g g' :=
    unroll (take.list.take 20) _ (Runs.one r)
  obtain ⟨_, _, u1, e1, hlist⟩ := Runs.cons (b := must 410 (Kit.eq (at_ countAt) 3)) (k := steps.drop 1) hlist
  rw [(must_ok e1).2] at hlist
  obtain ⟨_, _, u2, e2, hlist⟩ := Runs.cons (b := must 411 (Kit.eq ixl 1)) (k := steps.drop 2) hlist
  rw [(must_ok e2).2] at hlist
  obtain ⟨_, _, u3, e3, hlist⟩ := Runs.cons (b := put yCheck (acct 2)) (k := steps.drop 3) hlist
  obtain ⟨y3, P3⟩ := put_check (Z := [tableP]) B (by decide) (by decide) (Past.refl F) (by decide +kernel) e3
  obtain ⟨_, _, u4, e4, hlist⟩ := Runs.cons (b := signer 412 (acct 0)) (k := steps.drop 4) hlist
  rw [(must_ok e4).2] at hlist
  obtain ⟨_, _, u5, e5, hlist⟩ := Runs.cons (b := owned 413 check) (k := steps.drop 5) hlist
  rw [(same_words e5).1] at hlist
  obtain ⟨_, _, u6, e6, hlist⟩ := Runs.cons (b := must 414 (.mk .ge (w8 (acct 1) aLen) 448)) (k := steps.drop 6) hlist
  obtain ⟨t414, eu6⟩ := must_ok e6; rw [eu6] at hlist
  obtain ⟨_, _, u7, e7, hlist⟩ := Runs.cons (b := must 415 (Kit.eq (w8 (acct 1) aData) 2)) (k := steps.drop 7) hlist
  obtain ⟨t415, eu7⟩ := must_ok e7; rw [eu7] at hlist
  obtain ⟨_, _, u8, e8, hlist⟩ := Runs.cons (b := same 416 32 (acct 1) (acct 0) (aData + 104) aKey) (k := steps.drop 8) hlist
  rw [(same_words e8).1] at hlist
  obtain ⟨n9, d9, u9, e9, hlist⟩ := Runs.cons (b := allZero 417 56 (acct 1) (aData + 136 + 8 * statementLen)) (k := steps.drop 9) hlist
  have hA1_u3 : wd u3 (table + 8 * 1) = some (.ofNat (A 1)) :=
    (P3.low F (o := heap) (n := 288) (by decide) (by decide)).trans (W.walk.table 1 (by decide))
  have hK3 : Keeps [(yCheck, 8)] g u3 := by obtain ⟨_, _, _, k⟩ := put_word (by decide) F e3; exact k
  have hpad : ∀ j, 32 ≤ j → j < 39 → (Acc.mk g (A 1)).w (136 + 8 * j) = some 0 := by
    have hpieces : ∀ (l : List (MemWidth × Nat)) {m1 m2 : GuestMem},
        (Stm.all (l.map fun (w, i) => must 417 (Kit.eq (.ld w (acct 1) (aData + 136 + 8 * statementLen + i)) 0))).eval S statements (n9 + 1) d9 m1 = .ok m2 →
        ∀ o, (.b8, o) ∈ l → (E.ld .b8 (acct 1) (aData + 136 + 8 * statementLen + o)).val m1 = some 0 := by
      intro l
      induction l with
      | nil => intro _ _ _ _ h; cases h
      | cons x l ih =>
        intro m1 m2 h o ho
        cases l with
        | nil =>
          cases List.mem_singleton.mp ho
          obtain ⟨a, ha, hb⟩ := eq_held (must_ok h).1
          cases hb; exact ha
        | cons y l =>
          obtain ⟨m', h1, h2⟩ := Res.bind_ok h
          obtain ⟨t, em⟩ := must_ok h1; rw [em] at h2
          rcases List.mem_cons.mp ho with rfl | ho'
          · obtain ⟨a, ha, hb⟩ := eq_held t
            cases hb; exact ha
          · exact ih h2 o ho'
    intro j hj1 hj2
    have hmem : (.b8, 8 * (j - 32)) ∈ pieces 56 := by
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨j - 32, List.mem_range.mpr (by change _ < 7; omega), rfl⟩)))
    have hv := hpieces (pieces 56) e9 (8 * (j - 32)) hmem
    rw [show acct 1 = at_ (table + 8 * 1) from rfl, ld_at hA1_u3,
      ofNat_off _ (by have : aData = 88 := rfl; have : statementLen = 32 := rfl; omega)] at hv
    have hlt1 : A 1 + (aData + 136 + 8 * statementLen + 8 * (j - 32)) = A 1 + (aData + (136 + 8 * j)) := by
      have : statementLen = 32 := rfl; omega
    rw [hlt1] at hv
    change wd g (A 1 + (aData + (136 + 8 * j))) = some 0
    exact (hK3.wd F (by have : aData = 88 := rfl; omega) (fun w hw => by
      cases List.mem_singleton.1 hw; exact .inr (Nat.le_trans (by decide : yCheck + 8 ≤ input) (by omega)))).symm.trans hv
  rw [allZero_same e9] at hlist
  have hLen1 : 448 ≤ (Acc.mk g (A 1)).len := by
    obtain ⟨x, y, a1, a2, hge⟩ := Test.held t414; cases a2
    rw [show acct 1 = at_ (table + 8 * 1) from rfl, w8, ld_at hA1_u3, ofNat_off _ (by decide),
      in_load hK3 F (by decide) (by have : aLen = 80 := rfl; omega)] at a1
    have hge' : (448 : UInt64).toNat ≤ x.toNat := by simpa [evalJcc64, UInt64.le_iff_toNat_le] using hge
    change 448 ≤ ((g.load .b8 (.ofNat (A 1 + aLen))).getD 0).toNat; rw [a1]; exact hge'
  have hStat1 : (Acc.mk g (A 1)).w 0 = some 2 := by
    obtain ⟨x, a1, a2⟩ := eq_held t415; cases a2
    rw [show acct 1 = at_ (table + 8 * 1) from rfl, w8, ld_at hA1_u3, ofNat_off _ (by decide),
      in_load hK3 F (by decide) (by have : aData = 88 := rfl; omega)] at a1
    exact a1
  have hReadS : ∀ j, j < 32 → ∃ x, (Acc.mk g (A 1)).w (136 + 8 * j) = some x := fun j hj =>
    W0.there B (i := 1) (by decide) (o := aData + (136 + 8 * j)) (by unfold growth; omega)
  have hChoose : ∀ j, ∃ x, j < 32 → (Acc.mk g (A 1)).w (136 + 8 * j) = some x := fun j => by
    by_cases q : j < 32
    · obtain ⟨x, hx⟩ := hReadS j q; exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun z => absurd z q⟩
  obtain ⟨sf_, hsf⟩ := Classical.axiomOfChoice hChoose
  let sWords : List UInt64 := (List.range 32).map sf_
  let stmt : List Nat := sWords.map UInt64.toNat
  have hstmt_len : stmt.length = 32 := by simp [stmt, sWords]
  have hsw_len : sWords.length = 32 := by simp [sWords]
  have hsw_get : ∀ j, j < 32 → sWords.getD j 0 = sf_ j := fun j hj => by
    simp [sWords, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  have hstmt_get : ∀ j, j < 32 → stmt.getD j 0 = (sf_ j).toNat := fun j hj => by
    simp [stmt, sWords, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  obtain ⟨_, _, u10, e10, hlist⟩ := Runs.cons (b := must 418 (Kit.eq (.bin .rsh (w8 check aLen) 3) (lit checkWords))) (k := steps.drop 10) hlist
  rw [(must_ok e10).2] at hlist
  obtain ⟨_, _, u11, e11, hlist⟩ := Runs.cons (b := put yI 0) (k := steps.drop 11) hlist
  obtain ⟨_, hv11, w11, K11⟩ := put_word (by decide) P3.flat e11; cases hv11
  obtain ⟨_, _, u12, e12, hlist⟩ := Runs.cons (b := .loop zeroStm (Kit.lt (at_ yI) (lit (8 * checkWords)))) (k := steps.drop 12) hlist
  obtain ⟨K12, hz⟩ := zeroed (g := u3) (a := A 2) P3.flat ha2 y3 _ _ 0 (by decide) K11 w11
    (fun _ h => absurd h (Nat.not_lt_zero _)) e12
  have L12 : Keeps later g u12 := (to_later hK3 (by decide)).trans (to_later K12 (by decide))
  obtain ⟨_, _, u13, e13, hlist⟩ := Runs.cons (b := copy 32 (lit yBlock) (acct 1) 0 (aData + 136)) (k := steps.drop 13) hlist
  obtain ⟨c13, K13⟩ := copied_ok K12.flat (by decide) (e := acct 1) (b := A 1)
    (fun q kq => by rw [show acct 1 = at_ (table + 8 * 1) from rfl, at_val]; exact later_wk F (L12.trans (to_later kq (by decide))) (by decide) (W.walk.table 1 (by decide)))
    ha1 (by decide) e13
  obtain ⟨_, _, u14, e14, hlist⟩ := Runs.cons (b := put (yBlock + 32) (w8 (acct 1) (aData + 136 + 80))) (k := steps.drop 14) hlist
  obtain ⟨v14, ev14, w14, K14⟩ := put_word (by decide) K13.flat e14
  have L13 : Keeps later g u13 := L12.trans (to_later K13 (by decide))
  have hv14 : v14 = sf_ 10 := by
    have hld := hsf 10 (by decide)
    rw [show acct 1 = at_ (table + 8 * 1) from rfl, w8,
      ld_at (later_wk F L13 (by decide) (W.walk.table 1 (by decide))),
      ofNat_off _ (by decide), later_input_load F L13 (by have : aData = 88 := rfl; omega)] at ev14
    exact Option.some.inj (ev14.symm.trans hld)
  rw [hv14] at w14
  obtain ⟨_, _, u15, e15, hlist⟩ := Runs.cons (b := putName 0 "SSQLAST1") (k := steps.drop 15) hlist
  obtain ⟨_, ev15, w15, K15⟩ := put_word (by decide) K14.flat e15; cases ev15
  obtain ⟨_, _, u16, e16, hlist⟩ := Runs.cons
    (b := hash (lit yNode) [(lit (nameAt 0), 8), (acct 1 + lit aOwner, 32), (acct 1 + lit (aData + 8), 32), (lit yBlock, 40)])
    (k := steps.drop 16) hlist
  have L15 : Keeps later g u15 := ((L13.trans (to_later K14 (by decide))).trans (to_later K15 (by decide)))
  obtain ⟨u16a, e16a, e16b⟩ := Res.bind_ok e16
  obtain ⟨ks16, ws16, -⟩ := slices_ok [(lit (nameAt 0), 8), (acct 1 + lit aOwner, 32), (acct 1 + lit (aData + 8), 32), (lit yBlock, 40)] 0
    [(.ofNat (nameAt 0), 8), (.ofNat (A 1 + aOwner), 32), (.ofNat (A 1 + (aData + 8)), 32), (.ofNat yBlock, 40)] rfl (by simp)
    (fun j x y hx hy q kq => by
      match j, hx, hy with
      | 0, hx, hy => cases hx; cases hy; exact ⟨rfl, rfl⟩
      | 1, hx, hy => cases hx; cases hy; exact ⟨add_lit aOwner ((at_val q (table + 8 * 1)).trans
          (later_wk F (L15.trans (to_later kq (by decide))) (by decide) (W.walk.table 1 (by decide)))), rfl⟩
      | 2, hx, hy => cases hx; cases hy; exact ⟨add_lit (aData + 8) ((at_val q (table + 8 * 1)).trans
          (later_wk F (L15.trans (to_later kq (by decide))) (by decide) (W.walk.table 1 (by decide)))), rfl⟩
      | 3, hx, hy => cases hx; cases hy; exact ⟨rfl, rfl⟩
      | j + 4, hx, hy => simp at hx) u15 u16a (.refl K15.flat) e16a
  obtain ⟨eh16, kh16⟩ := keccak_ok T.tidy H ks16.flat (l := [(.ofNat (nameAt 0), 8), (.ofNat (A 1 + aOwner), 32), (.ofNat (A 1 + (aData + 8)), 32), (.ofNat yBlock, 40)]) (out := yNode) (by decide) (fun i x hx => by simpa using ws16 i x hx) (k := 4) rfl e16b
  have hyNode : dgOf u16 (.ofNat yNode) =
      K4 K (tagB "SSQLAST1" ++ dgB (dgOf g (.ofNat (A 1 + aOwner))) ++
        dgB (dgOf g (.ofNat (A 1 + (aData + 8)))) ++
        leB 8 (sf_ 0) ++ leB 8 (sf_ 1) ++ leB 8 (sf_ 2) ++ leB 8 (sf_ 3) ++ leB 8 (sf_ 10)) := by
    rw [eh16]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have b40 : bytesAt u16a (.ofNat yBlock) 40 = dgB (dgOf u13 (.ofNat yBlock)) ++ leB 8 (sf_ 10) := by
      have e40 : (40 : Nat) = 32 + 8 := rfl
      rw [e40, bytes_add, bytes_dg, bytes_word, ofNat_add]
      have hK32 : Keeps [(yBlock + 32, 8), (nameAt 0, 8), (slices, 192)] u13 u16a :=
        ((K14.mono (by simp)).trans (K15.mono (by simp))).trans (ks16.mono (by simp))
      have hK8 : Keeps [(nameAt 0, 8), (slices, 192)] u14 u16a := (K15.mono (by simp)).trans (ks16.mono (by simp))
      rw [hK32.dg (by decide) (by decide), wAt_load ks16.flat ((hK8.wd K14.flat (by decide) (by decide)).trans w14)]
    have hdg03 : dgB (dgOf u13 (.ofNat yBlock)) = leB 8 (sf_ 0) ++ leB 8 (sf_ 1) ++ leB 8 (sf_ 2) ++ leB 8 (sf_ 3) := by
      rw [c13, later_input_dg L12 (by have : aData = 88 := rfl; omega)]
      have hl4 : dgOf g (.ofNat (A 1 + (aData + 136))) = dg4 sf_ := dgOf_load F fun j hj => by
        rw [ofNat_add]; have := hsf j (by omega)
        simpa only [Acc.w, dw, wd, Nat.add_assoc] using this
      rw [hl4]; rfl
    rw [show (8 : UInt64).toNat = 8 from rfl, show (32 : UInt64).toNat = 32 from rfl, show (40 : UInt64).toNat = 40 from rfl,
      bytes_word, wAt_load ks16.flat ((ks16.wd K15.flat (by decide) (by decide)).trans w15),
      bytes_dg, bytes_dg,
      later_input_dg (L15.trans (to_later ks16 (by decide))) (by have : aOwner = 40 := rfl; omega),
      later_input_dg (L15.trans (to_later ks16 (by decide))) (by have : aData = 88 := rfl; omega),
      b40, hdg03]
    simp only [List.append_assoc]; rfl
  have h12_mem_apart : A 1 + (aData + 136 + 256) ≤ A 2 ∨ A 2 + checkEnd ≤ A 1 := by
    rcases W.walk.apart 1 2 (by decide) (by decide) with ⟨heq, _⟩ | hlt | hlt
    · exfalso
      have h0 := hz 0 (by decide)
      have h0g : (Acc.mk g (A 2)).w 0 = some 0 := by
        rw [show (Acc.mk g (A 2)).w 0 = wd g (A 2 + (aData + 8 * 0)) from rfl]
        exact (hK3.wd F (by have : aData = 88 := rfl; omega) (fun w hw => by
          cases List.mem_singleton.1 hw; exact .inr (Nat.le_trans (by decide : yCheck + 8 ≤ input) (by omega)))).symm.trans h0
      rw [← heq] at h0g
      exact absurd (Option.some.inj (hStat1.symm.trans h0g)) (by decide)
    · left; have : span (L 1) ≥ aData + growth := by unfold span; omega
      have : aData + growth = 10328 := rfl; omega
    · right; have : checkEnd = 1160 := rfl; have : span (L 2) ≥ aData + growth := by unfold span; omega
      have : aData + growth = 10328 := rfl; omega
  have h12_apart : A 1 + (aData + 136) + 256 ≤ A 2 + bw 0 ∨ A 2 + bw 0 + 256 ≤ A 1 + (aData + 136) := by
    rcases h12_mem_apart with hlt | hlt
    · left; have : bw 0 = 408 := rfl; omega
    · right; have : bw 0 = 408 := rfl; have : checkEnd = 1160 := rfl; omega
  have L16 : Keeps later g u16 := (L15.trans (to_later ks16 (by decide))).trans (to_later kh16 (by decide))
  have P316 : Past (tableP :: takeFullZ) (A 2) u3 u16 :=
    past_of ha2 (W := [((false, yI), 8), ((false, yBlock), 32), ((false, yBlock + 32), 8),
        ((false, nameAt 0), 8), ((false, slices), 192), ((false, yNode), 32)])
      ((((((K12.mono (by simp [rangeAt,spotAt])).trans (K13.mono (by simp [rangeAt,spotAt]))).trans (K14.mono (by simp [rangeAt,spotAt]))).trans
        (K15.mono (by simp [rangeAt,spotAt]))).trans (ks16.mono (by simp [rangeAt,spotAt]))).trans (kh16.mono (by simp [rangeAt,spotAt]))) (by decide +kernel)
  have y16 : wd u16 yCheck = some (.ofNat (A 2)) := (P316.low P3.flat (o := yCheck) (n := 8) (by decide) (by decide)).trans y3
  obtain ⟨_, _, u17, e17, hlist⟩ := Runs.cons (b := .st .b8 check (cw 0) (.lit checkTag)) (k := steps.drop 17) hlist
  obtain ⟨_, _, _, K17⟩ := st_ck kh16.flat ha2.2 y16 (by decide) e17
  have P17 : Past (tableP :: ((false, yNode), 32) :: takeFullZ) (A 2) u16 u17 :=
    past_of ha2 (W := [((true, cw 0), 8)]) K17 (by decide +kernel)
  obtain ⟨_, _, u18, e18, hlist⟩ := Runs.cons (b := copy 32 check (acct 0) (cw kPayer) aKey) (k := steps.drop 18) hlist
  obtain ⟨P18, _⟩ := clear_ok_ (ks := ks0) (Z := tableP :: ((false, yNode), 32) :: takeFullZ) T.tidy ha2 (by decide +kernel)
    P17.flat (ks0_holds ((P17.low kh16.flat (o := yCheck) (n := 8) (by decide) (by decide)).trans y16)) e18
  have hK18 : Keeps [(A 2 + cw kPayer, 32)] u17 u18 := by
    have hsp18 := spots_keep (ks := ks0) T.tidy ha2
      (Z := [((false, yCheck), 8)])
      (kz := fun k hk => by cases List.mem_singleton.1 hk; exact ⟨by decide, by decide⟩)
      _ _ (copy 32 check (acct 0) (cw kPayer) aKey)
      (((copy 32 check (acct 0) (cw kPayer) aKey).spots ks0).getD [])
      (by decide +kernel) (by decide +kernel) u17 u18 P17.flat
      (ks0_holds ((P17.low kh16.flat (o := yCheck) (n := 8) (by decide) (by decide)).trans y16)) e18
    exact hsp18.widen fun w hw => by
      simp only [List.mem_map] at hw
      obtain ⟨x, hx, rfl⟩ := hw
      have hx' : x.1.1 = true ∧ cw kPayer ≤ x.1.2 ∧ x.1.2 + x.2 ≤ cw kPayer + 32 :=
        of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
          (((copy 32 check (acct 0) (cw kPayer) aKey).spots ks0).getD []).all
            (fun x => decide (x.1.1 = true ∧ cw kPayer ≤ x.1.2 ∧ x.1.2 + x.2 ≤ cw kPayer + 32)) = true) x hx)
      rcases x with ⟨⟨b,o⟩,len⟩
      change b = true ∧ cw kPayer ≤ o ∧ o + len ≤ cw kPayer + 32 at hx'
      obtain ⟨rfl,hlo,hhi⟩ := hx'
      refine ⟨(A 2 + cw kPayer, 32), List.mem_singleton_self _, ?_, ?_⟩ <;>
        simp only [rangeAt, spotAt] <;> omega
  have P1618 := P17.trans P18
  have y18 : wd u18 yCheck = some (.ofNat (A 2)) := (P1618.low kh16.flat (o := yCheck) (n := 8) (by decide) (by decide)).trans y16
  obtain ⟨_, _, u19, e19, hlist⟩ := Runs.cons (b := copy 32 check (lit yNode) (cw kKey)) (k := steps.drop 19) hlist
  obtain ⟨ckey19, K19⟩ := copied_to (ea := check) (eb := lit yNode) (A := A 2) (b := yNode) (oa := cw kKey) P18.flat
    (fun q kq => ⟨(at_val q yCheck).trans ((kq.wd P18.flat (by decide)
      (fun w hw => by cases List.mem_singleton.1 hw; exact .inl (Nat.le_trans (by decide : _ ≤ input) (by omega)))).trans y18), rfl⟩)
    (by have : cw kKey = 128 := rfl; omega) (by decide) (by decide)
    (.inl (Nat.le_trans (by decide : yNode + 32 ≤ input) (by omega))) e19
  have P19 : Past (tableP :: takeFullZ) (A 2) u18 u19 :=
    past_of ha2 (W := [((true, cw kKey), 32)]) K19 (by decide +kernel)
  have y19 : wd u19 yCheck = some (.ofNat (A 2)) := (P19.low P18.flat (o := yCheck) (n := 8) (by decide) (by decide)).trans y18
  obtain ⟨_, _, u20, e20, hlist⟩ := Runs.cons (b := .st .b8 check (cw kPhase) (lit kDone)) (k := steps.drop 20) hlist
  obtain ⟨_, ev20, wph20, K20⟩ := st_ck K19.flat ha2.2 y19 (by decide) e20; cases ev20
  have P20 : Past (tableP :: ((true, cw kKey), 32) :: takeFullZ) (A 2) u19 u20 :=
    past_of ha2 (W := [((true, cw kPhase), 8)]) K20 (by decide +kernel)
  have y20 : wd u20 yCheck = some (.ofNat (A 2)) := (P20.low K19.flat (o := yCheck) (n := 8) (by decide) (by decide)).trans y19
  obtain ⟨_, _, e21⟩ := Runs.single (s := copy (8 * statementLen) check (acct 1) (bw 0) (aData + 136)) hlist
  have hA1_u20 : wd u20 (table + 8 * 1) = some (.ofNat (A 1)) := by
    have Q20 : Past [tableP] (A 2) u3 u20 :=
      (((P316.less (by decide)).trans (P1618.less (by decide))).trans (P19.less (by decide))).trans (P20.less (by decide))
    exact (Q20.low P3.flat (o := heap) (n := 288) (by decide) (by decide)).trans hA1_u3
  obtain ⟨K21, hcopied⟩ := copy_32words (ea := check) (eb := acct 1) (dst := A 2) (src := A 1)
    (oa := bw 0) (ob := aData + 136) K20.flat (by have : bw 0 = 408 := rfl; omega)
    (by have : aData = 88 := rfl; omega) (by decide) (by decide) h12_apart
    (fun q kq => ⟨(at_val q yCheck).trans ((kq.wd K20.flat (by decide)
        (fun w hw => by cases List.mem_singleton.1 hw; exact .inl (Nat.le_trans (by decide : _ ≤ input) (by omega)))).trans y20),
      (at_val q (table + 8 * 1)).trans ((kq.wd K20.flat (by decide)
        (fun w hw => by cases List.mem_singleton.1 hw; exact .inl (Nat.le_trans (by decide : _ ≤ input) (by omega)))).trans hA1_u20)⟩) e21
  have P21 : Past (((true, cw kKey), 32) :: ((true, cw kPhase), 8) :: takeFullZ) (A 2) u20 g' :=
    past_of ha2 (W := [((true, bw 0), 256)]) K21 (by decide +kernel)
  have hK_all20 : Keeps [(slices, input - slices), (A 2, checkEnd)] g u20 := by
    have inA : ∀ {o k : Nat} {x y : GuestMem}, o + k ≤ checkEnd → Keeps [(A 2 + o, k)] x y → Keeps [(slices, input - slices), (A 2, checkEnd)] x y :=
      fun h K => K.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨(A 2, checkEnd), by simp, by omega, by omega⟩
    have L16b : Keeps [(slices, input - slices), (A 2, checkEnd)] g u16 :=
      L16.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨(slices, input - slices), by simp, Nat.le_refl _, Nat.le_refl _⟩
    exact (((L16b.trans (inA (by decide) K17)).trans (inA (by decide) hK18)).trans (inA (by decide) K19)).trans (inA (by decide) K20)
  have P3_all : Past takeFullZ (A 2) u3 g' :=
    ((((P316.less (by decide)).trans (P1618.less (by decide))).trans (P19.less (by decide))).trans (P20.less (by decide))).trans (P21.less (by decide))
  have hstmt_g' : ∀ j, j < 32 → ∃ x, wd g' (A 2 + bw j) = some x ∧ x.toNat = stmt.getD j 0 := fun j hj => by
    obtain ⟨v, hv1, hv2⟩ := hcopied j hj
    have hv_g : wd g (A 1 + (aData + (136 + 8 * j))) = some v := by
      have hoff : A 1 + (aData + 136) + 8 * j = A 1 + (aData + (136 + 8 * j)) := by omega
      rw [hoff] at hv1
      have hA1_unch : wd u20 (A 1 + (aData + (136 + 8 * j))) = wd g (A 1 + (aData + (136 + 8 * j))) :=
        hK_all20.wd F (by have : aData = 88 := rfl; omega) fun w hw => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · right; rw [show slices + (input - slices) = input from by decide]; omega
          · rcases h12_mem_apart with hlt | hlt
            · left; have : aData = 88 := rfl; omega
            · right; omega
      rwa [hA1_unch] at hv1
    have hvsf : v = sf_ j := Option.some.inj (hv_g.symm.trans (hsf j hj))
    have hoff2 : A 2 + bw 0 + 8 * j = A 2 + bw j := by unfold bw cw; omega
    exact ⟨v, hoff2 ▸ hv2, by rw [hvsf, hstmt_get j hj]⟩
  have hKey_g' : dgOf g' (.ofNat (A 2 + cw kKey)) =
      K4 K (tagB "SSQLAST1" ++ dgB (dgOf g (.ofNat (A 1 + aOwner))) ++
        dgB (dgOf g (.ofNat (A 1 + (aData + 8)))) ++
        leB 8 (sWords.getD 0 0) ++ leB 8 (sWords.getD 1 0) ++ leB 8 (sWords.getD 2 0) ++
        leB 8 (sWords.getD 3 0) ++ leB 8 (sWords.getD 10 0)) := by
    have hP2021 : Past [((true, cw kKey), 32)] (A 2) u19 g' :=
      (P20.less (by decide)).trans (P21.less (by decide))
    rw [hP2021.mine_dg ha2.2 (o := cw kKey) (n := 32) (by decide) (by have : cw kKey = 128 := rfl; omega),
      ckey19, P1618.low_dg (o := yNode) (n := 32) (by decide) (by decide), hyNode,
      hsw_get 0 (by decide), hsw_get 1 (by decide), hsw_get 2 (by decide), hsw_get 3 (by decide), hsw_get 10 (by decide)]
  have hPhase_g' : wd g' (A 2 + cw kPhase) = some (.ofNat kDone) :=
    (P21.mine K20.flat ha2.2 (o := cw kPhase) (n := 8) (by decide) (by have : cw kPhase = 160 := rfl; omega)).trans wph20
  have hBegun_g' : wd g' (A 2 + bw bBegun) = some 0 := by
    have h128 := hz 128 (by decide)
    have hoff : A 2 + bw bBegun = A 2 + (aData + 8 * 128) := by unfold bw cw bBegun headWords aData; omega
    rw [P3_all.mine P3.flat ha2.2 (o := 1112) (n := 8) (by decide) (by have : bw bBegun = 1112 := rfl; omega), hoff]
    exact h128
  have hZeroDg : ∀ k, k ≤ 124 → (∀ i, i < 4 → wd g' (A 2 + (aData + 8 * (k + i))) = some 0) →
      dgOf g' (.ofNat (A 2 + (aData + 8 * k))) = Dg.zero := fun k hk hzs => by
    refine (dgOf_load P21.flat (x := fun _ => 0) fun i hi => ?_).trans rfl
    rw [ofNat_add, show A 2 + (aData + 8 * k) + 8 * i = A 2 + (aData + 8 * (k + i)) by omega]
    exact hzs i hi
  have hToldIns : dgOf g' (.ofNat (A 2 + bw bTold)) = Dg.zero := by
    have hoff : bw bTold = aData + 8 * 82 := rfl
    rw [hoff]
    exact hZeroDg 82 (by decide) fun i hi => by
      have := P3_all.mine P3.flat ha2.2 (o := 744) (n := 64) (p := aData + 8 * (82 + i)) (by decide) (by have : aData = 88 := rfl; omega)
      rw [this]; exact hz (82 + i) (by omega)
  have hToldOuts : dgOf g' (.ofNat (A 2 + bw (bTold + 4))) = Dg.zero := by
    have hoff : bw (bTold + 4) = aData + 8 * 86 := rfl
    rw [hoff]
    exact hZeroDg 86 (by decide) fun i hi => by
      have := P3_all.mine P3.flat ha2.2 (o := 744) (n := 64) (p := aData + 8 * (86 + i)) (by decide) (by have : aData = 88 := rfl; omega)
      rw [this]; exact hz (86 + i) (by omega)
  have hTF_ok := hTF stmt hstmt_len hStat1 hLen1 (fun j hj => by
    rw [hstmt_get j hj, UInt64.ofNat_toNat]; exact hsf j hj) hpad
  exact ⟨rfl, stmt, hTell.long, hstmt_len, hstmt_g',
    ⟨dgOf g (.ofNat (A 1 + aOwner)), dgOf g (.ofNat (A 1 + (aData + 8))), sWords, hTF_ok,
      hsw_len, fun j hj => by rw [hsw_get j hj, hstmt_get j hj], hKey_g'⟩,
    hToldIns, hToldOuts, hTell.told, .inl ⟨rfl, rfl, hBegun_g'⟩, .inl hPhase_g'⟩

end TakeCheckProof

#assert_std_axioms copy8_words copy_32words take_full
end SolanaLift.Vault.Settle
