-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalArchiveHistory
import SolanaLift.SolanaSquared.MainnetEvalHashInputs

/-!
# Which part of an outbox survives intervening claims?

The first 80 data bytes end immediately before the claimed count and
bitmap. Check the complete handler when this is another account. On a
claim of this very outbox check the prefix up to the optional close.
Taking that close would have left the account without lamports.
-/

namespace SolanaLift.SolanaSquared.Whole.Archive.Outbox
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Clean AccountScan Clean.Watch
open PanZk.Zkvm.SolanaSquared.Book (Dg)
open Dsig.LastProof.Ext

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 300000

structure Open (I : Dg) (x : Acc) : Prop where
  own : x.own I
  len : x.hw aLen = some 344
  tag : x.w 0 = some (word "SSQOUTBX")
  funded : 0 < balance x

structure Kept (I : Dg) (x y : Acc) : Prop where
  live : Open I y
  data : ∀ o, o + 8 ≤ obClaimedCount → y.w o = x.w o

theorem Open.size {I : Dg} {x : Acc} (h : Open I x) : x.len = 344 := by
  unfold Acc.len
  rw [h.len]
  rfl

theorem Kept.trans {I : Dg} {x y z : Acc} (h : Kept I x y) (e : Kept I y z) : Kept I x z :=
  ⟨e.live, fun o ho => (e.data o ho).trans (h.data o ho)⟩

theorem Open.like {I : Dg} {x y : Acc} (h : Open I x) (lk : x.Like y)
    (le : balance x ≤ balance y) : Kept I x y := by
  have size := h.size
  exact ⟨⟨lk.own_.mpr h.own, lk.len.trans h.len, (lk.data 0 (by omega)).trans h.tag,
    Nat.lt_of_lt_of_le h.funded le⟩, fun o ho => lk.data o (Nat.le_trans ho (by rw [size]; decide))⟩

private def throughPay := Stm.all (claimExit.list.take 37)
private def refund := close (at_ cOutbox) (at_ cOpener)
private def finishing := Stm.unless (ne (at_ cClaimed) (at_ cExitsCnt)) refund
private theorem text : claimExit = Stm.all (claimExit.list.take 37 ++ [finishing]) := by decide +kernel

private def emptied (s : AccountScan.St) := s.puts.contains (1, aLamports, .lit 0)

private theorem closed : ([4,5,8].all fun c =>
    ends (vault c (some 0) [] (.ix cxAmount) [] [] false) Clean.statements
      (.seq throughPay refund) emptied) = true := by decide +kernel

private def watch (c : Nat) (no : List Nat) : Asked where
  c := c
  self := none
  no := no
  ours := true
  known := [(aLen, 344), (aData, word "SSQOUTBX")]
  fixed := [(aOwner, some 32), (aLen, some (8 + obClaimedCount))]
  amt := none_

private def scanned (op : Nat) (body : Stm) (no : List Nat := []) :=
  (accountCounts op).all fun c => ends (watch c no) Clean.statements body noLess

private theorem init_ok : scanned opInitVault initVault = true := by decide +kernel
private theorem enqueue_ok : scanned opEnqueue enqueue = true := by decide +kernel
private theorem settle_ok : scanned opSettle settle = true := by decide +kernel
private theorem claim_ok : scanned opClaimExit claimExit [1] = true := by decide +kernel
private theorem close_ok : scanned opCloseConsumedInbox closeConsumedInbox = true := by decide +kernel
private theorem reclaim_ok : scanned opReclaimUnconsumedInbox reclaimUnconsumedInbox = true := by decide +kernel
private theorem escape_ok : scanned opEscapeFrozen escapeFrozen = true := by decide +kernel

/- AccountScan bounds a right shift by its *unshifted* operand. This
would let a bitmap store reach the reserve offset. At the actual store
the bound on the checked index must be divided by eight. -/
private def first := claimExit.list.take 27
private def index := w8 ixd cxExitIdx
private def offset := put cByteOff (lit (aData + obBitmap) + .bin .rsh index 3)
private def tail := (claimExit.list.take 37).drop 28
private theorem cut : throughPay = Stm.all (first ++ offset :: tail) := by decide +kernel

private def narrowed (s : AccountScan.St) :=
  { s with cells := (.b8, cByteOff, .between (aData + obBitmap) 256) :: s.cells }

private def ready (P : Asked) (s : AccountScan.St) :=
  decide (lessThan s index s.held = some 2048) &&
  match scan P offset s with
  | some (some u) =>
    match scan P (Stm.all tail) (narrowed u) with
    | some (some t) => noLess t
    | _ => false
  | _ => false

private theorem open_ok : ([4, 5, 8].all fun c =>
    ends (watch c []) Clean.statements (Stm.all first) (ready (watch c []))) = true := by decide +kernel

private theorem narrow_ok {Γ : Ctx} {P : Asked} {s t : AccountScan.St} {g m : GuestMem} {n : Nat}
    (I : Inv P Γ s g) (J : Inv P Γ t m) (small : lessThan s index s.held = some 2048)
    (w : offset.eval Γ.S Clean.statements (n+1) 1 g = .ok m) : Inv P Γ (narrowed t) m := by
  refine ⟨{ J.core with cells := ?_ },
    fun on => ⟨(J.track on).res, (J.track on).lam, (J.track on).zero, (J.track on).covered⟩⟩
  intro width p h mem
  rcases List.mem_cons.mp mem with eq | old
  · cases eq
    obtain ⟨x, val, read, _⟩ := put_word (p := cByteOff)
      (e := lit (aData + obBitmap) + .bin .rsh index 3) (by decide) I.core.flat w
    refine ⟨by decide, x, read, ?_⟩
    obtain ⟨_, _, a, b, rfl⟩ := E.bin_some val
    obtain ⟨i, _, ix, r, rfl⟩ := E.bin_some b
    cases a
    cases r
    have bound := lessThan_ok I.core ix s.held (fun _ h => h) small
    change aData + obBitmap ≤ (UInt64.ofNat (aData + obBitmap) + (i >>> ((3 : UInt64) &&& 63))).toNat ∧
      (UInt64.ofNat (aData + obBitmap) + (i >>> ((3 : UInt64) &&& 63))).toNat ≤ aData + obBitmap + 256
    rw [UInt64.toNat_add, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
      show ((3 : UInt64) &&& 63).toNat % 64 = 3 by decide, show aData + obBitmap = 176 from rfl,
      lit_toNat (by decide), Nat.mod_eq_of_lt (by omega)]
    omega
  · exact J.core.cells _ _ _ old

private theorem through_ok {Γ : Ctx} {c n : Nat} {m : GuestMem} (T : Calls Γ.S)
    (hc : c ∈ accountCounts opClaimExit) (F : Fits (watch c []) Γ)
    (r : throughPay.eval Γ.S Clean.statements (n+1) 1 Γ.g = .ok m) :
    ∃ s, noLess s = true ∧ Inv (watch c []) Γ s m := by
  rw [cut] at r
  obtain ⟨u, pre, r⟩ := Tail.cut first (offset :: tail) r
  obtain ⟨v, w, last⟩ := all_cut (a := offset) (l := tail) (by decide +kernel) r
  obtain ⟨s, test, I⟩ := ends_ok (Γ := Γ) T (fun h => by cases h)
    (List.all_eq_true.mp open_ok c hc) (fun _ => F) pre
  rw [ready, Bool.and_eq_true, decide_eq_true_eq] at test
  obtain ⟨small, tested⟩ := test
  split at tested
  · rename_i t ht
    obtain ⟨_, eq, J⟩ := scan_ok F T (fun e => by cases e) offset I ht w
    cases eq
    have narrowed' := narrow_ok I J small w
    split at tested
    · rename_i p hp
      obtain ⟨_, eq, K⟩ := scan_ok F T (fun e => by cases e) (Stm.all tail) narrowed' hp last
      cases eq
      exact ⟨_, tested, K⟩
    · contradiction
  · contradiction

section
variable {I : Dg} {S : Runtime} {g₀ g m : GuestMem} {c op D l i n : Nat} {A L : Nat → Nat}

private theorem survived (T : Calls S) (B : Began g₀ g c A L D l)
    (r : claimExit.eval S Clean.statements (n+1) 1 g = .ok m) (pos : 0 < balance ⟨m, A 1⟩) :
    throughPay.eval S Clean.statements (n+1) 1 g = .ok m := by
  have d := Dispatched.claimExit r
  have v := d.claim_vault T.tidy.tidy B
  have hc := d.counts B
  have h0 : 0 < c := by have := (d.count B).1; omega
  rw [text] at r
  obtain ⟨u, paid, last⟩ := Tail.cut (claimExit.list.take 37) [finishing] r
  change (match (ne (at_ cClaimed) (at_ cExitsCnt)).val u with
    | none => Res.no
    | some true => Res.ok u
    | some false => refund.eval S Clean.statements (n+1) 1 u) = _ at last
  split at last
  · cases last
  · cases last; exact paid
  · have end_ : (Stm.seq throughPay refund).eval S Clean.statements (n+1) 1 g = .ok m := by
      change (throughPay.eval S Clean.statements (n+1) 1 g).bind _ = _
      change throughPay.eval _ _ _ _ _ = _ at paid
      rw [paid]; exact last
    obtain ⟨s, zero, inv⟩ := Watch.ran T B h0 v end_ (List.all_eq_true.mp closed c hc)
      (fun _ e => by cases e; exact ⟨h0, rfl⟩) (by simp) (by simp) ix_amt
    obtain ⟨_, _, _, x, hx, eq⟩ := inv.core.puts _ _ _ (List.contains_iff_mem.mp zero)
    change x = 0 at eq
    change wd m (A 1 + aLamports) = some x at hx
    change 0 < ((wd m (A 1 + aLamports)).getD 0).toNat at pos
    simp [hx, eq] at pos

/-- If account 1 on a claim remains funded, the stores at the end of
the closing branch cannot have run. Other uses have no such premise. -/
theorem outbox_step (T : Calls S) (B : Began g₀ g c A L D l)
    (run : Dispatched S g m op) (hi : i < c) (h : Open I ⟨g, A i⟩)
    (own : ∀ j, j < 4 → ∃ z, wd g (A i + (aOwner + 8*j)) = some z ∧ wd g (D + l + 8*j) = some z)
    (pos : op = opClaimExit → A 1 = A i → 0 < balance ⟨m, A 1⟩) :
    Kept I ⟨g, A i⟩ ⟨m, A i⟩ := by
  let Γ := ctx S g c A L D l i ((wd g (D + 1)).getD 0)
  have hc := run.counts B
  have eval : ∃ body n no, (scanned op body no = true ∨ (body = throughPay ∧ no = [] ∧ op = opClaimExit)) ∧
      (∀ j ∈ no, j < c → A j ≠ A i) ∧ body.eval S Clean.statements (n+1) 1 g = .ok m := by
    cases run with
    | initVault r => exact ⟨_, _, _, .inl init_ok, by simp, r⟩
    | enqueue r => exact ⟨_, _, _, .inl enqueue_ok, by simp, r⟩
    | settle r => exact ⟨_, _, _, .inl settle_ok, by simp, r⟩
    | claimExit r =>
      by_cases e : A 1 = A i
      · exact ⟨throughPay, _, [], .inr ⟨rfl,rfl,rfl⟩, by simp, survived T B r (pos rfl e)⟩
      · exact ⟨_, _, _, .inl claim_ok, fun j hj _ => by cases List.mem_singleton.mp hj; exact e, r⟩
    | closeConsumedInbox r => exact ⟨_, _, _, .inl close_ok, by simp, r⟩
    | reclaimUnconsumedInbox r => exact ⟨_, _, _, .inl reclaim_ok, by simp, r⟩
    | escapeFrozen r => exact ⟨_, _, _, .inl escape_ok, by simp, r⟩
  obtain ⟨body, n, no, ok, apart, ev⟩ := eval
  have sd : (watch c no).sound = true := by
    rcases ok with ok | ⟨_, rfl, rfl⟩
    · exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok c hc)).1
    · exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp open_ok c hc)).1
  have F : Fits (watch c no) Γ := by
    refine ⟨B.flat, B.walked, rfl, hi, (fun _ h => by cases h), fun _ => apart, ?_,
      (fun h => by cases h), ?_, (fun _ h => by cases h), ix_amt, sd⟩
    · intro _ j hj
      obtain ⟨_, a, b⟩ := own j hj
      exact a.trans b.symm
    · intro x hx
      simp only [watch, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact h.len
      · exact h.tag
  have result : ∃ s, noLess s = true ∧ Inv (watch c no) Γ s m := by
    rcases ok with ok | ⟨rfl, rfl, rfl⟩
    · exact ends_ok (Γ := Γ) T (fun h => by cases h) (List.all_eq_true.mp ok c hc) (fun _ => F) ev
    · exact through_ok T hc F ev
  obtain ⟨s, less, inv⟩ := result
  have kept : ∀ o, o + 8 ≤ obClaimedCount → (Acc.mk m (A i)).w o = (Acc.mk g (A i)).w o := by
    intro o ho
    exact has_ok F inv.core trivial (a := aLen) (n := 88) (o := aData + o)
      (by rfl) (by rw [aLen_eq, aData_eq]; omega)
      (by rw [aLen_eq, aData_eq]; unfold obClaimedCount at ho; omega)
      (by rw [least_eq, aData_eq]; unfold obClaimedCount at ho; omega)
  refine ⟨⟨?_, ?_, (kept 0 (by decide)).trans h.tag, ?_⟩, kept⟩
  · obtain ⟨y, read, eq⟩ := h.own
    refine ⟨y, fun j hj => ?_, eq⟩
    rw [← read j hj]
    exact has_ok F inv.core trivial (a := aOwner) (n := 32) (o := aOwner + 8*j)
      (by rfl) (by omega) (by omega) (by rw [aOwner_eq, least_eq]; omega)
  · exact (has_ok F inv.core trivial (a := aLen) (n := 88) (o := aLen)
      (by rfl) (by decide) (by decide) (by decide)).trans h.len
  · apply Nat.lt_of_lt_of_le h.funded
    have le := (inv.track trivial).lam
    obtain same | up := (of_decide_eq_true less : s.res = .same ∧ (s.lam = .same ∨ s.lam = .up)).2
    · rw [same] at le
      exact Nat.le_of_eq (Eq.symm le)
    · rw [up] at le
      exact le
end

/-- Only a claim on the selected key could close it. -/
def Survives (k : Dg) (r : Past_) : Prop :=
  opcode r = opClaimExit → key r 1 = k → 0 < balance (r.after k)

theorem outbox_at {ι M : Type} {d : Deployment Ext ι M} {r post : Past_}
    {front mid back : List Past_} {k : Dg} (a : CleanAssumes d)
    (slice : d.setup.runs = front ++ r :: (mid ++ post :: back))
    (made : Open d.setup.program (post.after k))
    (live : ∀ t ∈ mid, Survives k t) : Kept d.setup.program (post.after k) (r.before k) := by
  refine between a.life.life slice (fun _ W => Kept d.setup.program (post.after k) (W k))
    ⟨made, fun _ _ => rfl⟩ ?_ ?_
  · intro rs X Y old bank
    obtain ⟨lk, le⟩ := bank k old.live.own (by rw [old.live.size]; decide) (funded old.live.funded)
    exact old.trans (old.live.like lk (balance_le le))
  · intro t ht rs old
    have mem : t ∈ d.setup.runs := by rw [slice]; simp [ht]
    obtain ⟨u, z, c, B, L, J, len, op, walk, b, tag, _, _, turn, run, _⟩ :=
      (solana_squared_clean_history a).steps t mem
    by_cases occurs : ∃ i, i < c ∧ keyOf_ u B i = k
    · obtain ⟨i, hi, ki⟩ := occurs
      have was := turn.given_ i hi
      have after := turn.after i hi
      rw [ki] at was after
      have pre := old.live.like was.1 (by unfold balance; rw [was.2]; exact Nat.le_refl _)
      have own := owner_words b turn hi pre.live.own
      rw [after]
      refine (old.trans pre).trans (outbox_step (a.calls mem) b run hi pre.live own ?_)
      intro isClaim eq
      have h1 : 1 < c := by have := (run.count b).1; omega
      have read := read_page (flat_of_run a.life.life mem) walk b tag run
      have k1 : key t 1 = k := by
        rw [read.2 1 h1, ← ki]
        unfold keyOf_
        rw [eq]
      rw [eq, ← after]
      exact live t ht (read.1.trans isClaim) k1
    · rw [turn.rest k (fun i hi e => occurs ⟨i, hi, e.symm⟩)]
      exact old

#assert_std_axioms outbox_step outbox_at
end SolanaLift.SolanaSquared.Whole.Archive.Outbox
