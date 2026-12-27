-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CleanClosedWorld
import SolanaLift.Vault.CleanDispatch

/-!
# Custody events on a successful run of vault_node.so

Read values and stores at the points where the running handler tests and writes them.
`During` retains both halves of the *same* execution, including all intervening host
calls. In particular, it does not identify memory before a CPI with memory after it.
-/

namespace SolanaLift.Vault.Clean
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

section
variable {S : Runtime} {g₀ g m : GuestMem} {n d c D l op : Nat} {A L : Nat → Nat}

private theorem allowed_count (B : Began g₀ g c A L D l) (numbers : List Nat)
    (small : ∀ x ∈ numbers, x < 2 ^ 64) {err : Nat} {b : Stm} {k : List Stm}
    (h : (Stm.all (need err (numbers.map fun x => eq (at_ countAt) (lit x)) :: b :: k)).eval
      S statements (n + 1) d g = .ok m) : c ∈ numbers := by
  obtain ⟨_, a, -⟩ := all_ok h
  obtain ⟨t, ht, ok⟩ := need_held a
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
  obtain ⟨z, e1, e2⟩ := eq_held ok
  rw [at_val, B.walked.count] at e1
  cases e1
  have few := B.walked.few
  have e := congrArg UInt64.toNat (Option.some.inj e2)
  rw [lit_toNat (small _ hx), lit_toNat (n := c) (by omega)] at e
  rwa [← e]

/-- The literal account counts accepted by the first instruction of each body. -/
def accountCounts : Nat → List Nat
  | 1 => [3]
  | 2 => [4, 8]
  | 3 => [7]
  | 4 => [4, 5, 8]
  | 5 => [4]
  | 6 => [3, 7]
  | 7 => [6, 10]
  | _ => []

theorem Dispatched.counts (h : Dispatched S g m op) (B : Began g₀ g c A L D l) :
    c ∈ accountCounts op := by
  cases h with
  | initVault r => exact allowed_count B [3] (by decide) (err := 100) r
  | enqueue r => exact allowed_count B [4, 8] (by decide) (err := 200) r
  | settle r => exact allowed_count B [7] (by decide) (err := 300) r
  | claimExit r => exact allowed_count B [4, 5, 8] (by decide) (err := 400) r
  | closeConsumedInbox r => exact allowed_count B [4] (by decide) (err := 500) r
  | reclaimUnconsumedInbox r => exact allowed_count B [3, 7] (by decide) (err := 600) r
  | escapeFrozen r => exact allowed_count B [6, 10] (by decide) (err := 700) r

theorem Dispatched.count (h : Dispatched S g m op) (B : Began g₀ g c A L D l) :
    3 ≤ c ∧ (op = opClaimExit → 4 ≤ c) ∧ (op = opSettle → 7 ≤ c) ∧
      (op = opEscapeFrozen → 6 ≤ c) ∧ (op = opEnqueue → 4 ≤ c) := by
  have checks : ∀ k ∈ accountCounts op, 3 ≤ k ∧ (op = opClaimExit → 4 ≤ k) ∧
      (op = opSettle → 7 ≤ k) ∧ (op = opEscapeFrozen → 6 ≤ k) ∧ (op = opEnqueue → 4 ≤ k) := by
    cases h <;> decide
  exact checks c (h.counts B)
end

/-- The statements before and after a particular observation are from this handler.
The witness includes both runs, all the way from handler entry to handler return. -/
def During (S : Runtime) (s : Stm) (g m : GuestMem) (piece : List Stm)
    (what : GuestMem → GuestMem → Prop) : Prop :=
  ∃ left right u v, s.flat = left ++ piece ++ right ∧
    Runs S statements left g u ∧ Runs S statements piece u v ∧
    Runs S statements right v m ∧ what u v

section
variable {S : Runtime} {s : Stm} {g m : GuestMem} {n d : Nat} {xs : List Stm}

private theorem observe (h : s.eval S statements (n + 1) d g = .ok m)
    (text : xs <:+: s.flat) {P : GuestMem → GuestMem → Prop}
    (read : ∀ {u v}, Runs S statements xs u v → P u v) : During S s g m xs P := by
  obtain ⟨l, r, e⟩ := text
  have whole := Runs.flat (Runs.one h)
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, ← e] at whole
  obtain ⟨v, first, last⟩ := Runs.cut whole
  obtain ⟨u, start, middle⟩ := Runs.cut first
  exact ⟨l, r, u, v, e.symm, start, middle, last, read middle⟩

private theorem passed {t : Test} {err : Nat}
    (h : Runs S statements (must err t :: xs) g m) :
    t.val g = some true ∧ Runs S statements xs g m := by
  obtain ⟨_, _, _, a, tail⟩ := h.cons
  obtain ⟨e, rfl⟩ := must_ok a
  exact ⟨e, tail⟩

private theorem stored {w : MemWidth} {a v : E} {o : Nat} (ho : o < 32768)
    (h : Runs S statements [.st w a o v] g m) :
    ∃ p x, a.val g = some p ∧ v.val g = some x ∧ g.store w (p + .ofNat o) x = some m := by
  obtain ⟨_, _, _, a, rest⟩ := h.cons
  cases rest
  have z := Res.of_ok a
  simp only [Option.bind_eq_some_iff, off_nat ho] at z
  obtain ⟨p, hp, x, hx, put⟩ := z
  exact ⟨p, x, hp, hx, put⟩

/-- A word actually written, with the pointer read at that point. -/
def Wrote (S : Runtime) (s : Stm) (g m : GuestMem) (w : MemWidth)
    (a : E) (o : Nat) (x : UInt64) : Prop :=
  During S s g m [.st w a o (.lit x)] fun u v =>
    ∃ p, a.val u = some p ∧ u.store w (p + .ofNat o) x = some v

private theorem wrote {w : MemWidth} {a : E} {o : Nat} {x : UInt64}
    (h : s.eval S statements (n + 1) d g = .ok m) (ho : o < 32768)
    (text : [.st w a o (.lit x)] <:+: s.flat) : Wrote S s g m w a o x := by
  refine observe h text fun r => ?_
  obtain ⟨p, y, hp, hy, e⟩ := stored ho r
  cases hy
  exact ⟨p, hp, e⟩

/-- The write increments the cursor from its saved value. -/
def Incremented (S : Runtime) (s : Stm) (g m : GuestMem) (o : Nat) : Prop :=
  During S s g m [.st .b8 (acct 1) (aData + o) (at_ cSeq + 1)] fun u v =>
    ∃ p seq, (acct 1).val u = some p ∧ wd u cSeq = some seq ∧
      u.store .b8 (p + .ofNat (aData + o)) (seq + 1) = some v

private theorem incremented {o : Nat}
    (h : s.eval S statements (n + 1) d g = .ok m) (ho : aData + o < 32768)
    (text : [.st .b8 (acct 1) (aData + o) (at_ cSeq + 1)] <:+: s.flat) :
    Incremented S s g m o := by
  refine observe h text fun r => ?_
  obtain ⟨p, y, hp, hy, e⟩ := stored ho r
  obtain ⟨seq, one, saved, h1, rfl⟩ := E.bin_some hy
  cases h1
  rw [at_val] at saved
  exact ⟨p, seq, hp, saved, e⟩

/-- Initialization refuses a zero force window or a wind window shorter than it. -/
def Window (S : Runtime) (g m : GuestMem) : Prop :=
  During S initVault g m [
    must 111 (ne (w8 ixd 265) 0),
    must 111 (le (w8 ixd 265) (w8 ixd 273)),
    must 112 (le (w8 ixd 273) (lit maxWindSlots))] fun u v =>
      u = v ∧ ∃ force wind, (w8 ixd 265).val u = some force ∧
        (w8 ixd 273).val u = some wind ∧ 0 < force.toNat ∧
        force.toNat ≤ wind.toNat ∧ wind.toNat ≤ maxWindSlots

theorem init_window (h : initVault.eval S statements (n + 1) d g = .ok m) : Window S g m := by
  refine observe h (by decide +kernel) fun r => ?_
  obtain ⟨p, r⟩ := passed r
  obtain ⟨q, r⟩ := passed r
  obtain ⟨t, r⟩ := passed r
  cases r
  obtain ⟨force, zero, hf, hz, hn⟩ := ne_held p
  obtain ⟨x, wind, hx, hw, le⟩ := le_held q
  obtain ⟨y, z, hy, hm, bound⟩ := le_held t
  cases hz
  cases hm
  cases hx.symm.trans hf
  cases hy.symm.trans hw
  exact ⟨rfl, _, _, hf, hw, Nat.pos_of_ne_zero fun e => hn (UInt64.toNat_inj.mp e), le, bound⟩

/-- An enqueue has room in the sequence space when it reserves a number. -/
def RoomInInbox (S : Runtime) (g m : GuestMem) : Prop :=
  During S enqueue g m [must 208 (ne (at_ cSeq) (.lit 0xffffffffffffffff))] fun u v =>
    u = v ∧ ∃ seq, wd u cSeq = some seq ∧ seq.toNat + 1 < 2 ^ 64

theorem enqueue_room (h : enqueue.eval S statements (n + 1) d g = .ok m) :
    RoomInInbox S g m := by
  refine observe h (by decide +kernel) fun r => ?_
  obtain ⟨p, r⟩ := passed r
  cases r
  obtain ⟨seq, top, hseq, ht, hn⟩ := ne_held p
  cases ht
  rw [at_val] at hseq
  refine ⟨rfl, _, hseq, ?_⟩
  have ne : seq.toNat ≠ 0xffffffffffffffff := fun e => hn (UInt64.toNat_inj.mp e)
  have := seq.toNat_lt
  omega

/-- The settlement's cursor is within the live portion of the inbox. -/
def ConsumedInRange (S : Runtime) (g m : GuestMem) : Prop :=
  During S settle g m [must 315 (le (vf (acct 1) v3ConsumedSeq) (at_ cConsTo)),
    must 315 (le (at_ cConsTo) (vf (acct 1) v3InboxSeq))] fun u v =>
      u = v ∧ ∃ prior to tip, (vf (acct 1) v3ConsumedSeq).val u = some prior ∧
        wd u cConsTo = some to ∧ (vf (acct 1) v3InboxSeq).val u = some tip ∧
        prior.toNat ≤ to.toNat ∧ to.toNat ≤ tip.toNat

theorem settle_consumed (h : settle.eval S statements (n + 1) d g = .ok m) :
    ConsumedInRange S g m := by
  refine observe h (by decide +kernel) fun r => ?_
  obtain ⟨p, r⟩ := passed r
  obtain ⟨q, r⟩ := passed r
  cases r
  obtain ⟨prior, to, h1, h2, l⟩ := le_held p
  obtain ⟨x, tip, h3, h4, b⟩ := le_held q
  cases h3.symm.trans h2
  rw [at_val] at h2
  exact ⟨rfl, _, _, _, h1, h2, h4, l, b⟩

/-- Both kinds of receipt must have reached CHECKED. -/
def Checked (S : Runtime) (s : Stm) (g m : GuestMem) (err : Nat) : Prop :=
  During S s g m [must err (eq (w8 (acct 2) aData) 2)] fun u v =>
    u = v ∧ (w8 (acct 2) aData).val u = some 2

private theorem checked {err : Nat} (h : s.eval S statements (n + 1) d g = .ok m)
    (text : [must err (eq (w8 (acct 2) aData) 2)] <:+: s.flat) : Checked S s g m err := by
  refine observe h text fun r => ?_
  obtain ⟨p, r⟩ := passed r
  cases r
  obtain ⟨x, hx, e⟩ := eq_held p
  cases e
  exact ⟨rfl, hx⟩

/-- The claim reads a clear bit and stores the OR of the *same* byte and mask.
No call to another program or any other write can intervene. -/
def ClaimMark (S : Runtime) (g m : GuestMem) : Prop :=
  let a := at_ cOutbox + at_ cByteOff
  During S claimExit g m [
    must 412 (eq (.bin .and (w1 a) (at_ cBitMask)) 0),
    .st .b1 a 0 (.bin .or (w1 a) (at_ cBitMask))] fun u v =>
      ∃ addr old mask, a.val u = some addr ∧ (w1 a).val u = some old ∧
        wd u cBitMask = some mask ∧ old &&& mask = 0 ∧
        u.store .b1 addr (old ||| mask) = some v

theorem claim_mark (h : claimExit.eval S statements (n + 1) d g = .ok m) :
    ClaimMark S g m := by
  refine observe h (by decide +kernel) fun r => ?_
  obtain ⟨p, r⟩ := passed r
  obtain ⟨x, hx, e⟩ := eq_held p
  cases e
  obtain ⟨old, mask, h1, h2, clear⟩ := E.bin_some hx
  obtain ⟨addr, y, ha, hy, put⟩ := stored (by decide) r
  obtain ⟨o, z, ho, hz, rfl⟩ := E.bin_some hy
  cases ho.symm.trans h1
  cases hz.symm.trans h2
  rw [at_val] at h2
  rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at put
  exact ⟨_, _, _, ha, h1, h2, clear.symm, put⟩

/-- Test all the words of a refund key at the cursor check, before any payout. -/
def refundTests (before : Bool) (err : Nat) : List Stm :=
  let cursor := vf (acct 0) v3ConsumedSeq
  let gate := if before then lt (at_ cSeq) cursor else le cursor (at_ cSeq)
  must err gate :: (same (err + 1) 32 (acct 2) (acct 1) aKey (aData + inRefundTo)).flat

def RefundedTo (S : Runtime) (s : Stm) (g m : GuestMem) (before : Bool) (err : Nat) : Prop :=
  During S s g m (refundTests before err) fun u v =>
    u = v ∧ ∃ seq cursor, wd u cSeq = some seq ∧
      (vf (acct 0) v3ConsumedSeq).val u = some cursor ∧
      (if before then seq.toNat < cursor.toNat else cursor.toNat ≤ seq.toNat) ∧
      ∀ i, i < 4 → ∃ word,
        (w8 (acct 2) (aKey + 8 * i)).val u = some word ∧
        (w8 (acct 1) (aData + inRefundTo + 8 * i)).val u = some word

private theorem refund {before : Bool} {err : Nat}
    (h : s.eval S statements (n + 1) d g = .ok m) (text : refundTests before err <:+: s.flat) :
    RefundedTo S s g m before err := by
  refine observe h text fun {u v} r => ?_
  obtain ⟨p, r⟩ := passed r
  obtain ⟨q₀, r⟩ := passed r
  obtain ⟨q₁, r⟩ := passed r
  obtain ⟨q₂, r⟩ := passed r
  obtain ⟨q₃, r⟩ := passed r
  cases r
  have words : ∀ i, i < 4 → ∃ word,
      (w8 (acct 2) (aKey + 8 * i)).val u = some word ∧
      (w8 (acct 1) (aData + inRefundTo + 8 * i)).val u = some word := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact eq_held q₀
    · exact eq_held q₁
    · exact eq_held q₂
    · exact eq_held q₃
  cases before with
  | true =>
    obtain ⟨seq, cursor, h1, h2, lt⟩ := lt_held p
    rw [at_val] at h1
    exact ⟨rfl, _, _, h1, h2, lt, words⟩
  | false =>
    obtain ⟨cursor, seq, h1, h2, le⟩ := le_held p
    rw [at_val] at h2
    exact ⟨rfl, _, _, h2, h1, le, words⟩

/-- Reclaim and escape both write the freeze latch. A previously live vault
requires a successful call to the clock and a strictly expired wind window. -/
def Latched (S : Runtime) (s : Stm) (g m : GuestMem) (a : E) : Prop :=
  During S s g m ((checkFrozenOrPastWind a).flat ++ [.st .b1 a (aData + v3Frozen) 1]) fun u v =>
    ∃ p t, a.val t = some p ∧ t.store .b1 (p + .ofNat (aData + v3Frozen)) 1 = some v ∧
      ((w1 a (aData + v3Frozen)).val u = some 1 ∧ t = u ∨
       (w1 a (aData + v3Frozen)).val u = some 0 ∧
        S sysClock [.ofNat clockAt] u = some (0, t) ∧
        ∃ last wind now, (vf a v3LastSettleSlot).val t = some last ∧
          (vf a v3WindSlots).val t = some wind ∧ wd t clockAt = some now ∧
          last.toNat + wind.toNat < now.toNat)

private theorem latched {a : E}
    (h : s.eval S statements (n + 1) d g = .ok m)
    (text : (checkFrozenOrPastWind a).flat ++ [.st .b1 a (aData + v3Frozen) 1] <:+: s.flat) :
    Latched S s g m a := by
  refine observe h text fun {u v} r => ?_
  obtain ⟨frozen, r⟩ := passed r
  obtain ⟨_, _, t, guard, r⟩ := r.cons
  obtain ⟨p, x, hp, hx, put⟩ := stored (by decide) r
  cases hx
  refine ⟨p, t, hp, put, ?_⟩
  rcases unless_ok guard with ⟨yes, rfl⟩ | ⟨no, hw⟩
  · obtain ⟨x, e, he⟩ := eq_held yes
    cases he
    exact .inl ⟨e, rfl⟩
  · obtain ⟨f, lim, hf, hl, bound⟩ := le_held frozen
    obtain ⟨y, z, hy, hz, ne⟩ := eq_false no
    cases hl
    cases hz
    cases hy.symm.trans hf
    have zero : f = 0 := UInt64.toNat_inj.mp (by
      have hn : f.toNat ≠ 1 := fun he => ne (UInt64.toNat_inj.mp he)
      change _ ≤ 1 at bound
      change _ = 0
      omega)
    obtain ⟨_, clockRun, rest⟩ := all_ok hw
    obtain ⟨_, guard1, guard2⟩ := all_ok rest
    obtain ⟨fits, rfl⟩ := must_ok guard1
    obtain ⟨past, rfl⟩ := must_ok guard2
    have c := Res.of_ok clockRun
    change (S sysClock [.ofNat clockAt] u).bind (fun (r, g') => if r = 0 then some g' else none) = some _ at c
    obtain ⟨⟨ret, t⟩, call, c⟩ := Option.bind_eq_some_iff.mp c
    dsimp only at c
    split at c
    · rename_i ret0
      cases c
      subst ret
      obtain ⟨last, maxMinus, hlast, hm, bound⟩ := le_held fits
      obtain ⟨top, wind, htop, hwind, rfl⟩ := E.bin_some hm
      cases htop
      obtain ⟨sum, now, hsum, hnow, strict⟩ := lt_held past
      obtain ⟨x, y, hx, hy, rfl⟩ := E.bin_some hsum
      cases hx.symm.trans hlast
      cases hy.symm.trans hwind
      change (last + wind).toNat < now.toNat at strict
      change last.toNat ≤ (0xffffffffffffffff - wind).toNat at bound
      have hv := wind.toNat_lt
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by change _ ≤ 0xffffffffffffffff; omega))] at bound
      change last.toNat ≤ 0xffffffffffffffff - wind.toNat at bound
      rw [UInt64.toNat_add] at strict
      exact .inr ⟨zero ▸ hf, call, _, _, _, hlast, hwind, (at_val ..).symm.trans hnow, by omega⟩
    · cases c

/-- The instruction-specific part of a custody transition. Each constructor
records semantic observations of the executable handler. -/
inductive Custody (S : Runtime) (g m : GuestMem) : Nat → Prop where
  | init (window : Window S g m)
      (created : Wrote S initVault g m .b8 (acct 1) aData (word "SSQVAULT")) :
      Custody S g m opInitVault
  | enqueue (room : RoomInInbox S g m) (next : Incremented S Clean.enqueue g m v3InboxSeq)
      (record : Wrote S Clean.enqueue g m .b8 (acct 2) aData (word "SSQINBOX")) :
      Custody S g m opEnqueue
  | settle (receipt : Checked S Clean.settle g m 307) (cursor : ConsumedInRange S g m)
      (batch : Incremented S Clean.settle g m v3BatchSeq) : Custody S g m opSettle
  | claim (marked : ClaimMark S g m) : Custody S g m opClaimExit
  | close (who : RefundedTo S closeConsumedInbox g m true 505)
      (empty : Wrote S closeConsumedInbox g m .b8 (acct 1) aLen 0) :
      Custody S g m opCloseConsumedInbox
  | reclaim (frozen : Latched S reclaimUnconsumedInbox g m (acct 0))
      (who : RefundedTo S reclaimUnconsumedInbox g m false 605)
      (empty : Wrote S reclaimUnconsumedInbox g m .b8 (acct 1) aLen 0) :
      Custody S g m opReclaimUnconsumedInbox
  | escape (frozen : Latched S escapeFrozen g m (acct 1))
      (receipt : Checked S escapeFrozen g m 708)
      (used : Wrote S escapeFrozen g m .b8 (acct 3) (aData + 8) 1) :
      Custody S g m opEscapeFrozen

theorem Dispatched.custody {op : Nat} (h : Dispatched S g m op) : Custody S g m op := by
  cases h with
  | initVault r =>
    exact .init (init_window r) (wrote r (by decide) (by decide +kernel))
  | enqueue r =>
    exact .enqueue (enqueue_room r) (incremented r (by decide) (by decide +kernel))
      (wrote r (by decide) (by decide +kernel))
  | settle r =>
    exact .settle (checked r (by decide +kernel)) (settle_consumed r)
      (incremented r (by decide) (by decide +kernel))
  | claimExit r =>
    exact .claim (claim_mark r)
  | closeConsumedInbox r =>
    exact .close (refund r (by decide +kernel))
      (wrote r (by decide) (by decide +kernel))
  | reclaimUnconsumedInbox r =>
    exact .reclaim (latched r (by decide +kernel))
      (refund r (by decide +kernel)) (wrote r (by decide) (by decide +kernel))
  | escapeFrozen r =>
    exact .escape (latched r (by decide +kernel))
      (checked r (by decide +kernel)) (wrote r (by decide) (by decide +kernel))

theorem accepted_custody {out : Assembled} {h : SyscallHandler} {vm v : VmState} {k : Nat}
    (b : build = .ok out) (hS : Answers h S) (V : Entry vm) (F : Flat vm.mem)
    (e : Accepts out.prog h k vm v) :
    ∃ g c A L D l op m, Walks S vm.mem g ∧ Began vm.mem g c A L D l ∧
      wd g tagAt = some (.ofNat op) ∧ Dispatched S g m op ∧ Custody S g m op ∧
      (wd m tagAt = some (.ofNat op) → v.mem = m) := by
  obtain ⟨g, c, A, L, D, l, op, m, B, W, tag, run, fin⟩ :=
    main_dispatched F (clean_accepted b hS V e)
  exact ⟨g, c, A, L, D, l, op, m, W, B, tag, run, run.custody, fin⟩

end

#assert_std_axioms Dispatched.counts Dispatched.count init_window enqueue_room settle_consumed
  claim_mark Dispatched.custody accepted_custody
end SolanaLift.Vault.Clean
