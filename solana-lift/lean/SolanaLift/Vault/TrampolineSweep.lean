-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Trampoline
import SolanaLift.Vault.Walk

/-!
# The returned balances and inbox of the call-exit trampoline

The pre-deposit comparisons are on the memory returned by the venue. The
record checks are on the final memory, after both CPIs. Neither relies on
a venue's reported price, a success log, or the data it returns.
-/

namespace SolanaLift.Vault.Trampoline
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit Clean

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

variable {S : Runtime} {g m : GuestMem} {n d : Nat}

def Holds (g : GuestMem) (tests : List Test) : Prop :=
  ∀ t ∈ tests, t.val g = some true

theorem verifyAll_ok (tests : List Test)
    (e : (verifyAll tests).eval S statements (n + 1) d g = .ok m) :
    m = g ∧ Holds g tests := by
  induction tests generalizing g with
  | nil =>
    change Res.ok g = .ok m at e
    cases e
    exact ⟨rfl, fun t h => by cases h⟩
  | cons t ts ih =>
    change (Stm.all [must 896 t, verifyAll ts]).eval S statements (n+1) d g = .ok m at e
    obtain ⟨u, test, rest⟩ := all_ok e
    obtain ⟨h, rfl⟩ := must_ok test
    obtain ⟨rfl, ok⟩ := ih rest
    exact ⟨rfl, fun x hx => (List.mem_cons.mp hx).elim (fun eq => eq.symm ▸ h) (ok x)⟩

/-- The full fill advances exactly one record. The partial fill advances
two and the second pays the change to the other committed key. -/
def Recorded (m : GuestMem) : Prop :=
  Holds m finalTests ∧
  (((at_ sChange).val m = some 0 ∧ Holds m [cursor false]) ∨
   ((at_ sChange).val m ≠ some 0 ∧ Holds m (cursor true :: recordTests false)))

theorem checkResult_still
    (e : checkResult.eval S statements (n+1) d g = .ok m) : m = g := by
  unfold checkResult at e
  obtain ⟨u, test, rest⟩ := all_ok e
  obtain ⟨v, full, part⟩ := all_ok rest
  have h : v = u := (unless_ok full).elim (·.2) fun r => (verifyAll_ok _ r.2).1
  have k : m = v := (unless_ok part).elim (·.2) fun r => (verifyAll_ok _ r.2).1
  exact k.trans (h.trans (verifyAll_ok _ test).1)

theorem checkResult_ok
    (e : checkResult.eval S statements (n+1) d g = .ok m) : Recorded m := by
  unfold checkResult at e
  obtain ⟨u, test, rest⟩ := all_ok e
  obtain ⟨hu, ht⟩ := verifyAll_ok _ test
  subst u
  obtain ⟨v, full, part⟩ := all_ok rest
  have h : v = g ∧ ((at_ sChange).val g = some 0 → Holds g [cursor false]) := by
    rcases unless_ok full with ⟨skip, he⟩ | ⟨-, run⟩
    · refine ⟨he, fun hz => ?_⟩
      obtain ⟨_, _, hx, hy, diff⟩ := ne_held skip
      cases hy
      exact False.elim (diff (Option.some.inj (hx.symm.trans hz)))
    · exact ⟨(verifyAll_ok _ run).1, fun _ => (verifyAll_ok _ run).2⟩
  obtain ⟨hv, yes⟩ := h
  subst v
  rcases unless_ok part with ⟨skip, rfl⟩ | ⟨nz, run⟩
  · obtain ⟨x, hx, he⟩ := eq_held skip
    cases he
    exact ⟨ht, .inl ⟨hx, yes hx⟩⟩
  · obtain ⟨rfl, reads⟩ := verifyAll_ok _ run
    obtain ⟨x, y, hx, hy, hne⟩ := eq_false nz
    cases hy
    exact ⟨ht, .inr ⟨by rw [hx]; exact fun h => hne (Option.some.inj h), reads⟩⟩

/-- Split the final call from the work preparing its accounts and data.
This keeps the pre-state of each invocation attached to this execution. -/
def preparing : Stm → Stm
  | .seq a b => .seq a (preparing b)
  | _ => .skip

def terminal : Stm → Stm
  | .seq _ b => terminal b
  | s => s

theorem split_terminal {s : Stm} (e : s.eval S statements (n+1) d g = .ok m) :
    ∃ pre, (preparing s).eval S statements (n+1) d g = .ok pre ∧
      (terminal s).eval S statements (n+1) d pre = .ok m := by
  induction s generalizing g with
  | seq a b _ ih =>
    change (a.eval S statements (n+1) d g).bind (b.eval S statements (n+1) d) = .ok m at e
    obtain ⟨v, x, y⟩ := Res.bind_ok e
    obtain ⟨pre, before, last⟩ := ih y
    refine ⟨pre, ?_, last⟩
    change (a.eval S statements (n+1) d g).bind ((preparing b).eval S statements (n+1) d) = .ok pre
    rw [x]
    exact before
  | _ => exact ⟨g, rfl, e⟩

/-- The token and native branches end in the eight and four account
invocations respectively. Include all preparation, even the rent transfer. -/
def Enqueued (S : Runtime) (fuel depth : Nat) (spl : Bool) (g m : GuestMem)
    (check : Bool → GuestMem → Prop := fun _ _ => True) : Prop :=
  ∃ pre, (preparing (deposit spl)).eval S statements fuel depth g = .ok pre ∧
    S sysInvoke [.ofNat ixAt, .ofNat vInfos, .ofNat (if spl then 8 else 4), .ofNat signersAt, 1] pre = some (0, m) ∧ check spl pre

theorem deposit_invoked (spl : Bool)
    (e : (deposit spl).eval S statements (n+1) d g = .ok m) :
    Enqueued S (n+1) d spl g m := by
  obtain ⟨pre, before, invoke⟩ := split_terminal e
  change (Stm.sys sysInvoke [lit ixAt, lit vInfos, lit (if spl then 8 else 4), lit signersAt, 1]).eval
    S statements (n+1) d pre = .ok m at invoke
  have h := Res.of_ok invoke
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨vs, hv, ⟨x, v⟩, h1, h2⟩ := h
  split at h2
  · cases h2
    rename_i z
    dsimp only at z
    subst z
    change some [UInt64.ofNat ixAt, .ofNat vInfos, .ofNat (if spl then 8 else 4),
      .ofNat signersAt, 1] = some vs at hv
    cases hv
    exact ⟨pre, before, h1, trivial⟩
  · cases h2

/-- One contiguous execution from the venue's return to the last record.
For a partial fill preparation of the second record starts in exactly the
memory returned by the first enqueue. -/
def Deposited (S : Runtime) (g m : GuestMem)
    (check : Bool → GuestMem → Prop := fun _ _ => True) : Prop :=
  ∃ n d saved measured seen sized ready mid,
    (put sChange unspent).eval S statements (n+1) d g = .ok saved ∧
    (put sActual actual).eval S statements (n+1) d saved = .ok measured ∧
    checkAccounts.eval S statements (n+1) d measured = .ok seen ∧
    (must 887 (le (lit tokenMinLen) (w8 reserve aLen))).eval S statements (n+1) d seen = .ok sized ∧
    rent.eval S statements (n+1) d sized = .ok ready ∧
    Enqueued S (n+1) d true ready mid check ∧
    (((at_ sChange).val mid = some 0 ∧ mid = m) ∨
     ((at_ sChange).val mid ≠ some 0 ∧ Enqueued S (n+1) d false mid m check))

/-- Both subtractions were guarded, the change is bounded by the exit,
the venue cleared the signed floor, and the returned records were checked. -/
def Swept (S : Runtime) (g m : GuestMem) : Prop :=
  (le (at_ sInput) sol).val g = some true ∧
  (le (at_ sOutput) tokens).val g = some true ∧
  (∃ change paid floor proceeds : UInt64,
    unspent.val g = some change ∧ (w8 ixd cxAmount).val g = some paid ∧
    minimum.val g = some floor ∧ actual.val g = some proceeds ∧
    change.toNat ≤ paid.toNat ∧ floor.toNat ≤ proceeds.toNat ∧ 0 < proceeds.toNat) ∧
  Recorded m ∧ Deposited S g m

theorem sweep_ok (e : sweep.eval S statements (n+1) d g = .ok m) : Swept S g m := by
  unfold sweep at e
  obtain ⟨u0, test0, e1⟩ := all_ok e
  obtain ⟨preIn, same0⟩ := must_ok test0
  subst u0
  obtain ⟨u1, test1, e2⟩ := all_ok e1
  obtain ⟨bound, same1⟩ := must_ok test1
  subst u1
  obtain ⟨change, paid, hc, hp, lim⟩ := le_held bound
  obtain ⟨u2, test2, e3⟩ := all_ok e2
  obtain ⟨preOut, same2⟩ := must_ok test2
  subst u2
  obtain ⟨u3, test3, e4⟩ := all_ok e3
  obtain ⟨price, same3⟩ := must_ok test3
  subst u3
  obtain ⟨floor, proceeds, hf, ha, enough⟩ := le_held price
  obtain ⟨u4, test4, e5⟩ := all_ok e4
  obtain ⟨pos, same4⟩ := must_ok test4
  subst u4
  obtain ⟨_, _, z, h, positive⟩ := lt_held pos
  cases z
  rw [ha] at h
  cases h
  obtain ⟨saved, save, e6⟩ := all_ok e5
  obtain ⟨u, measure, e7⟩ := all_ok e6
  change returnFunds.eval S statements (n+1) d u = .ok m at e7
  unfold returnFunds at e7
  obtain ⟨seen, protection, e8⟩ := all_ok e7
  obtain ⟨sized, sizeOk, e9⟩ := all_ok e8
  obtain ⟨ready, rentOk, e10⟩ := all_ok e9
  obtain ⟨mid, out, e11⟩ := all_ok e10
  obtain ⟨last, back, e12⟩ := all_ok e11
  refine ⟨preIn, preOut, ⟨change, paid, floor, proceeds, hc, hp, hf, ha, lim, enough, positive⟩,
    checkResult_ok e12, n, d, saved, u, seen, sized, ready, mid, save, measure, protection, sizeOk,
    rentOk, deposit_invoked true out, ?_⟩
  have finish := checkResult_still e12
  subst last
  rcases unless_ok back with ⟨zero, same⟩ | ⟨nonzero, ran⟩
  · obtain ⟨_, hz, lit0⟩ := eq_held zero
    cases lit0
    exact .inl ⟨hz, same.symm⟩
  · obtain ⟨_, _, hn, lit0, diff⟩ := eq_false nonzero
    cases lit0
    exact .inr ⟨by rw [hn]; exact fun h => diff (Option.some.inj h), deposit_invoked false ran⟩

/-- Binary acceptance includes the vault's structural CPI restriction,
the execution of the claim/venue prefix, and the postcondition of mode 2. -/
theorem trampoline_binary_sweep {out : Assembled} (b : build = .ok out)
    {h : SyscallHandler} (hS : Answers h S) {vm v : VmState}
    (V : Entry vm) {k : Nat} (e : Accepts out.prog h k vm v) :
    Clean.statements.all Clean.outsideOnly = true ∧
    ∃ n start returned,
      (Stm.call fExecute).eval S statements (n+1) 0 start = .ok returned ∧
      ((ne mode 2).val returned = some true ∧ v.mem = returned ∨
       (ne mode 2).val returned = some false ∧ Swept S returned v.mem) := by
  have mainRun := trampoline_accepted b hS V e
  cases k with
  | zero => cases mainRun
  | succ n =>
    unfold main at mainRun
    obtain ⟨_, -, tail⟩ := all_ok mainRun
    obtain ⟨_, -, tail⟩ := all_ok tail
    obtain ⟨_, -, tail⟩ := all_ok tail
    obtain ⟨start, -, tail⟩ := all_ok tail
    obtain ⟨returned, prefixRun, afterRun⟩ := all_ok tail
    refine ⟨Clean.clean_only_system_or_token_cpi, n, start, returned, prefixRun, ?_⟩
    rcases unless_ok (t := ne mode 2) (s := sweep) afterRun with plain | ⟨mode2, run⟩
    · exact .inl plain
    · exact .inr ⟨mode2, sweep_ok run⟩

#assert_std_axioms verifyAll_ok checkResult_still checkResult_ok split_terminal deposit_invoked sweep_ok trampoline_binary_sweep

/-- The runtime publishes CPI results only into accounts and the account
info arrays. In particular it cannot change the trampoline's five saved
words. This is the part of the CPI frame needed after the venue returns. -/
def Stable (a b : GuestMem) : Prop :=
  Flat b ∧ wd b sInput = wd a sInput ∧ wd b sOutput = wd a sOutput ∧
  wd b sChange = wd a sChange ∧ wd b sActual = wd a sActual ∧ wd b sSeq = wd a sSeq

def InvocationFrame (S : Runtime) : Prop :=
  ∀ vs a b, Flat a → S sysInvoke vs a = some (0, b) → Stable a b

def below (s : Stm) : Bool :=
  match s.foot with
  | none => false
  | some ws => ws.all fun w => w.1 + w.2 ≤ sInput

def protectedWords : Stm → Bool
  | .seq a b => protectedWords a && protectedWords b
  | .unless _ b => protectedWords b
  | .sys name args => name == sysInvoke || below (.sys name args)
  | s => below s

theorem below_stable (T : Tidy S) (F : Flat g) {s : Stm} (h : below s = true)
    (e : s.eval S statements (n+1) d g = .ok m) : Stable g m := by
  unfold below at h
  split at h
  · cases h
  rename_i ws hw
  have K := foot_keeps T _ _ _ _ hw _ _ F e
  have keep (p : Nat) (lo : sInput ≤ p) (hi : p < 2^64) : wd m p = wd g p :=
    K.wd F hi (fun w hw => .inr (Nat.le_trans (of_decide_eq_true (List.all_eq_true.mp h w hw)) lo))
  exact ⟨K.flat, keep _ (by decide) (by decide), keep _ (by decide) (by decide),
    keep _ (by decide) (by decide), keep _ (by decide) (by decide), keep _ (by decide) (by decide)⟩

theorem stable_words (T : Tidy S) (I : InvocationFrame S) (F : Flat g)
    {s : Stm} (h : protectedWords s = true)
    (e : s.eval S statements (n+1) d g = .ok m) : Stable g m := by
  induction s generalizing g m with
  | seq a b ha hb =>
    change ((a.eval S statements (n+1) d g).bind (b.eval S statements (n+1) d)) = .ok m at e
    obtain ⟨u, x, y⟩ := Res.bind_ok e
    simp only [protectedWords, Bool.and_eq_true] at h
    obtain ⟨l, r⟩ := h
    obtain ⟨Fu, a1, a2, a3, a4, a5⟩ := ha F l x
    obtain ⟨Fm, b1, b2, b3, b4, b5⟩ := hb Fu r y
    exact ⟨Fm, b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩
  | «unless» t b ih =>
    rcases unless_ok e with ⟨-, rfl⟩ | ⟨-, run⟩
    · exact ⟨F, rfl, rfl, rfl, rfl, rfl⟩
    exact ih F h run
  | sys name args =>
    simp only [protectedWords, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | small
    · have a := Res.of_ok e
      simp only [Option.bind_eq_some_iff] at a
      obtain ⟨vs, _, ⟨x, v⟩, hv, z⟩ := a
      split at z
      · cases z
        rename_i zero
        dsimp only at zero
        subst x
        exact I vs g _ F hv
      · cases z
    exact below_stable T F small e
  | _ => exact below_stable T F h e

/-- The post-CPI record comparisons refer to the exact deltas measured
on return from the target. The output account lies in the input region
of the walked transaction, disjoint from scratch. -/
theorem measured_records (T : Tidy S) (I : InvocationFrame S) (F : Flat g)
    {a : Nat} (whereOut : wd g (table + 8 * (before + 1)) = some (.ofNat a))
    (lo : input ≤ a) (hi : a < 2^40)
    (e : sweep.eval S statements (n+1) d g = .ok m) :
    Recorded m ∧ wd m sActual = actual.val g ∧ wd m sChange = unspent.val g ∧
    wd m sSeq = wd g sSeq ∧ wd m sInput = wd g sInput ∧ wd m sOutput = wd g sOutput := by
  have recd := (sweep_ok e).2.2.2.1
  unfold sweep at e
  obtain ⟨z1, h, e1⟩ := all_ok e
  obtain ⟨-, hz⟩ := must_ok h
  subst z1
  obtain ⟨z2, h, e2⟩ := all_ok e1
  obtain ⟨-, hz⟩ := must_ok h
  subst z2
  obtain ⟨z3, h, e3⟩ := all_ok e2
  obtain ⟨-, hz⟩ := must_ok h
  subst z3
  obtain ⟨z4, h, e4⟩ := all_ok e3
  obtain ⟨-, hz⟩ := must_ok h
  subst z4
  obtain ⟨z5, h, e5⟩ := all_ok e4
  obtain ⟨-, hz⟩ := must_ok h
  subst z5
  obtain ⟨u, h, e6⟩ := all_ok e5
  obtain ⟨change, hc, savedC, K⟩ := put_word (by decide) F h
  obtain ⟨v, h, last⟩ := all_ok e6
  obtain ⟨amount, ha, savedA, L⟩ := put_word (by decide) K.flat h
  have same : tokens.val u = tokens.val g := by
    have addr := (K.wd F (by decide) (by decide : Off [(sChange, 8)] (table + 8 * (before + 1)) 8)).trans whereOut
    unfold tokens w8 output acct
    rw [ld_at addr, ld_at whereOut, ofNat_off _ (by decide)]
    apply K.load F
    have offset : aData + tkAmount < 32768 := by decide
    rw [lit_toNat (by omega)]
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact .inr (Nat.le_trans (by decide : sChange + 8 ≤ input) (by omega))
  have unchanged : actual.val u = actual.val g := by
    change (E.bin .sub tokens (at_ sOutput)).val u = (E.bin .sub tokens (at_ sOutput)).val g
    rw [E.bin_val (op := .sub) (by decide), E.bin_val (op := .sub) (by decide), same, at_val, at_val, K.wd F (by decide) (by decide)]
  change returnFunds.eval S statements (n+1) d v = .ok m at last
  obtain ⟨_, p, q, r, s, t⟩ := stable_words T I L.flat (by decide +kernel) last
  exact ⟨recd, s.trans (savedA.trans (ha.symm.trans unchanged)),
    r.trans ((L.wd K.flat (by decide) (by decide)).trans (savedC.trans hc.symm)),
    t.trans ((L.wd K.flat (by decide) (by decide)).trans (K.wd F (by decide) (by decide))),
    p.trans ((L.wd K.flat (by decide) (by decide)).trans (K.wd F (by decide) (by decide))),
    q.trans ((L.wd K.flat (by decide) (by decide)).trans (K.wd F (by decide) (by decide)))⟩

#assert_std_axioms below_stable stable_words measured_records

end SolanaLift.Vault.Trampoline
