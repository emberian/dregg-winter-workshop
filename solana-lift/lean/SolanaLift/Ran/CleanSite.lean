-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.CleanGuarded
import SolanaLift.Ran.ComesFirm
import SolanaLift.Ran.InvokeHeaders
import SolanaLift.Vault.CleanReplay

/-!
# An invocation that the scan found laid out is a careful one

`site_careful`: where the scan of `vault_node.so` has an invocation laid out (`Clean.Site`), and the run got an answer, the question was careful. The pointers go to keys of the input, which are different for different accounts
(`site_keys`). An account that is executable is a loader's (`Sane.flagged`), and has been since the run began (`comes_firm`), so the scan had an eye on it: it is not given to be written, but by a payer of an amount that is not zero, and
from such a one the System program takes nothing that it does not own (`transfer_owner`).
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm PanZk.Zkvm.SolanaSquared.Book
open SolanaLift.Vault hiding bytesAt
open SolanaLift.Vault.AccountScan SolanaLift.Vault.CleanClosedWorld
open Svm Svm.Sys SolanaLift.Layout SolanaLift.Refine SolanaLift.Path

set_option autoImplicit false
attribute [local irreducible] near

variable {c : Course} {out : Assembled}

section
variable {g : Sbpf.GuestMem} {n D l : Nat} {A L : Nat → Nat}

theorem place_hd (o : c.Older) (cl : c.Clean) (F : Found c g n A D l) {j : Nat} (hj : j < n) (fj : Layout.Fresh c.instr j) : A j = hd c.table c.instr j := by
  have hj' : j < c.instr.accounts.size := F.count ▸ hj
  have p := congrArg AccMeta.vmKeyAddr ((places o cl).1 j hj' fj)
  have q := (F.metas j hj).1
  rw [Array.getD_eq_getD_getElem?] at q
  cases h : c.sr.metas[j]? with
  | none =>
    rw [h] at p
    have p : (0 : Nat) = inputRegionStart.toNat + near c.table c.instr j + 8 := p
    omega
  | some x =>
    rw [h] at p q
    have p : x.vmKeyAddr = 0x400000000 + near c.table c.instr j + 8 := p
    have q : x.vmKeyAddr = A j + 8 := q
    unfold hd; omega

/-- The key of each account is still in its header, where the scan is. -/
theorem site_keys (fc : VaultCourse c out) {S : Vault.Runtime} (B : Began (guest c.start.mem) g n A L D l) (F : Found c g n A D l) {Γ : Ctx} (w : Vault.Clean.Watched S g n A L D l Γ) {M : Memory} {s : AccountScan.St}
    (I : Inv (Vault.Clean.loaders n) Γ s (guest M)) {i : Nat} (hi : i < n) : HeaderKey c M (.ofNat (A i + 8)) ∧ ∃ k, c.table.keys[idxOf c.instr i]? = some k ∧ Has M (A i + 8) k.bytes := by
  obtain ⟨one, buf, -⟩ := start_same_ fc
  obtain ⟨j, hj, fj, e⟩ : ∃ j, j < c.instr.accounts.size ∧ Layout.Fresh c.instr j ∧ idxOf c.instr j = idxOf c.instr i := by
    have h : i < c.instr.accounts.size := F.count ▸ hi
    obtain ⟨h1, h2, h3⟩ := first_is h fc.clean.named.few
    exact ⟨_, by omega, h2, h3⟩
  have hj' : j < n := F.count ▸ hj
  have ea : A i = A j := (F.one i j hi hj').2 e.symm
  have eh := place_hd fc.older fc.clean F hj' fj
  obtain ⟨_, _, rfl, -⟩ := w
  have low := F.low j hj'
  have ir : input = 17179869184 := rfl
  have ao : aOwner = 40 := rfl
  have H : HeaderKey c M (.ofNat (hd c.table c.instr j + 8)) := by
    refine header_same fc.older fc.clean hj fj (g := guest c.start.mem) (buf ▸ guest_holds one) (I.core.rd.trans B.kept.rd) fun q hq => ?_
    rw [← eh]
    have at_ : (UInt64.ofNat (A j + 8 + q)).toNat = A j + 8 + q := lit_toNat (by omega)
    refine (I.core.head j hj' _ (by rw [at_]; show A j ≤ _; omega) (by rw [at_]; show _ < A j + aOwner; omega)).trans (B.kept.byte _ ?_)
    rintro ⟨x, hx, a, b⟩
    have := (by decide +kernel : ∀ x ∈ own_, x.1 + x.2 ≤ input) x hx
    rw [at_] at b; omega
  rw [ea, eh]
  refine ⟨H, ?_⟩
  obtain ⟨j', k, hj1, fj1, hk, same, has⟩ := H
  have : j' = j := by
    have := congrArg UInt64.toNat same
    have r1 := (places fc.older fc.clean).2.1 j hj fj; have r2 := (places fc.older fc.clean).2.1 j' hj1 fj1; have := fc.older.short
    unfold hd at *
    rw [lit_toNat (by omega), lit_toNat (by omega)] at *
    refine Classical.byContradiction fun ne => ?_
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · have := near_after lt hj1 fj1 fc.clean.named.there; omega
    · have := near_after lt hj fj fc.clean.named.there; omega
  subst this
  exact ⟨k, by rw [← e]; exact hk, has⟩
where
  start_same_ (fc : VaultCourse c out) : One c.start.mem ∧ inputOf_ c.start.mem = c.sr.buffer ∧ True := by
    obtain ⟨P, -, first, -, -⟩ := alike_reads fc.alike fc.file
    rw [← fc.older.program] at P
    obtain ⟨one, buf, -⟩ := start_same c fc.older P first fc.clean.units
    exact ⟨one, buf, trivial⟩

theorem keeper_words : ∀ o ∈ [Pubkey.nativeLoader, Pubkey.bpfLoaderDeprecated, Pubkey.bpfLoader, Pubkey.bpfLoaderUpgradeable, Pubkey.loaderV4, Pubkey.sysvarOwner], ∀ key ∈ [0, 0, 0, 0] :: Crossing.tokenKeys,
    ¬ ∀ j, j < 4 → wordAt o.bytes j = key.getD j 0 := by decide +kernel

/-- A loader's account is of none of the owners that the program deals with. -/
theorem keeper_foreign (fc : VaultCourse c out) (B : Began (guest c.start.mem) g n A L D l) (F : Found c g n A D l) {i : Nat} (hi : i < n) {x : Account} (hx : c.table.accounts[idxOf c.instr i]? = some x) (kp : Keeper x.owner) :
    Vault.Stake.Foreign g (D + l) (A i) := by
  have sh := F.shows_ i x hi hx
  refine ⟨fun same => ?_, fun key hk same => ?_⟩
  · obtain ⟨k, hk, -, no⟩ := fc.clean.program
    have own := (own_iff F.whole B hi).2 fun j hj x hx y hy => by
      obtain ⟨z, h1, h2⟩ := same j hj
      cases h1.symm.trans hx; cases h2.symm.trans hy; rfl
    rw [F.prog k hk, sh.own_iff k] at own
    exact no (own ▸ kp)
  · refine keeper_words x.owner kp key hk fun j hj => ?_
    exact Option.some.inj ((sh.owner j hj).symm.trans (same j hj))

theorem Has.guest_ {m m' : Memory} (e : guest m = guest m') {a : Nat} {x : ByteArray} (h : Has m a x) : Has m' a x := fun i hi => by
  have q := h i hi
  change (memOf (guest m)).rd _ ∧ (memOf (guest m)).byte _ = _ at q
  show (memOf (guest m')).rd _ ∧ (memOf (guest m')).byte _ = _
  rw [← e]; exact q

/-- **Who pays is the System program's**, when it goes through: `T` is what that program began with. -/
theorem pays_owner {M : Memory} (one : One M) {p Mt nn cu : Nat} {ci : CpiInstr} {callee : InstrInfo} {U : TxnCtx} {env : ExecEnv} (P : Pays (guest M) p) (Q : AskedFor M ixAt ci Mt) (prog : U.programKey? callee = some ci.programId)
    (native : SystemNative U) (data : callee.data = ci.data) (ok : (executeInstrN nn env U callee cu).result = .ok ()) (ne : p = 1 → idxOf callee 1 ≠ idxOf callee 0) :
    ∃ T y, Firm U T ∧ T.accounts[idxOf callee p]? = some y ∧ y.owner = Pubkey.systemProgram := by
  obtain ⟨⟨q, q1, q2⟩, d0, ⟨v, v0, sv⟩, tg⟩ := P
  obtain ⟨pp, -, p1, p2⟩ := Q.program
  obtain ⟨dd, -, d1, d2⟩ := Q.data
  have hp := Has.at p2 (q1 _ p1)
  have hd := Has.at d2 (d0 _ d1)
  have sys : ci.programId = Pubkey.systemProgram := pubkey_of_words fun j hj => by
    have z := hp.word one (k := 8 * j) (by rw [Pubkey.size_eq]; omega)
    have := of_word (q2 j hj _ z) (loadLE8_lt _ _)
    rw [system_words j hj]
    unfold wordAt loadLE64
    rw [this]; rfl
  have sprog : U.programKey? callee = some Pubkey.systemProgram := by rw [prog, sys]
  obtain ⟨senv, T, s', run, -, first, keys, -⟩ := system_ran sprog native ok
  have tprog : T.programKey? callee = some Pubkey.systemProgram := by unfold TxnCtx.programKey? at sprog ⊢; rw [keys]; exact sprog
  have nz : v.toNat ≠ 0 := fun e => v0 (UInt64.toNat_inj.mp e)
  have amount : 12 ≤ ci.data.size → loadLE callee.data 4 8 = v.toNat := fun fit => by
    rw [data]; exact of_word (sv _ (hd.word one (k := 4) (by omega))) (loadLE8_lt _ _)
  have tag : ∀ {x : UInt64}, Says (guest M) .b4 ixData x → 4 ≤ ci.data.size → loadLE callee.data 0 4 = x.toNat := fun {x} s fit => by
    rw [data]
    have lt := loadLE_lt ci.data 0 4
    exact of_word (s _ (hd.half one (k := 0) (by omega))) (Nat.lt_of_lt_of_le lt (by decide))
  rcases tg with ⟨rfl, st, sl⟩ | ⟨rfl, st, sl⟩
  · have sz : ci.data.size = 12 := of_word (sl _ Q.len.1) Q.len.2
    have go := run_transfer (by rw [data]; exact sz) (tag st (by omega)) run
    rw [amount (by omega)] at go
    obtain ⟨y, hy, own⟩ := transfer_owner tprog nz go
    exact ⟨T, y, first, hy, own⟩
  · have sz : ci.data.size = 52 := of_word (sl _ Q.len.1) Q.len.2
    obtain ⟨U₁, x, kk, -, -, -, bt, -, next⟩ := run_create (by rw [data]; exact sz) (tag st (by omega)) run
    rw [amount (by omega)] at next
    obtain ⟨-, -, go⟩ := next.resolve_left fun e => nz e.1
    obtain ⟨y, hy, own⟩ := transfer_owner (by unfold TxnCtx.programKey? at tprog ⊢; rw [bt.keys]; exact tprog) nz go
    exact ⟨T, y, first, by rw [← bt.rest _ (ne rfl)]; exact hy, own⟩

/-- **An invocation that the scan found laid out, and that was answered, is a careful one.** -/
theorem site_careful (fc : VaultCourse c out) (tk : c.Tokens) (ok : c.done.result = .ok ()) {S : Vault.Runtime} (B : Began (guest c.start.mem) g n A L D l) (F : Found c g n A D l) (few : 0 < n)
    {m m' : Sbpf.GuestMem} {vs : List UInt64} (site : Vault.Clean.Site S g n A L D l m vs) (h : c.recorded vs m = some (0, m')) : c.CarefulAt vs m := by
  obtain ⟨-, s₀, e₀, -, -, cm₀, -, rfl, -⟩ := c.recorded_some h
  have one := (at_call fc.older fc.clean fc.hashed cm₀).one
  generalize s₀.mem = M at site one ⊢
  obtain ⟨t, site⟩ := site
  -- Where the pointers of a layout go.
  have pts : ∀ {Γ : Ctx}, Vault.Clean.Watched S g n A L D l Γ → ∀ {N : Nat} {j : Nat → Nat} {w : Nat → Bool}, N ≤ 4 → Says (guest M) .b8 (ixAt + 8) (.ofNat metasAt) → Says (guest M) .b8 (ixAt + 16) (.ofNat N) →
      (∀ i, i < N → LaidOut Γ (guest M) i (j i) ∧ Says (guest M) .b1 (metasAt + 16 * i + 8) (if w i then 1 else 0)) → (∀ i, i < N → j i < n) ∧ Points (guest M) ixAt infosAt metasAt N (fun i => A (j i)) w := fun {Γ} wa {N j w} hN h1 h2 each => by
    obtain ⟨_, _, rfl, -⟩ := wa
    exact ⟨fun i hi => (each i hi).1.lt, h1, h2, by omega, fun i hi => by have := (F.low _ (each i hi).1.lt).2; show A (j i) < _; omega, fun i hi => (each i hi).1.key, fun i hi => (each i hi).2, fun i hi => (each i hi).1.info.1⟩
  have w0 : Vault.Clean.Watched S g n A L D l ⟨S, g, n, A, L, D, l, 0, (wd g (D + 1)).getD 0, g, False⟩ := ⟨0, False, rfl, few, fun h => h.elim⟩
  obtain ⟨I0, N, j, w, len, sg, k, hN, rfl, h1, h2, h3, len0, each⟩ := site _ w0
  obtain ⟨lt, P⟩ := pts w0 hN h1 h2 fun i hi => ⟨(each i hi).1, (each i hi).2.1⟩
  have a0 : (([UInt64.ofNat ixAt, .ofNat infosAt, .ofNat N, sg, k] : List UInt64).getD 0 0).toNat = ixAt := lit_toNat (by decide)
  have D0 : Distinct [.ofNat ixAt, .ofNat infosAt, .ofNat N, sg, k] (guest M) := distinct_of_headers fc.clean a0 P fun i hi => (site_keys fc B F w0 I0 (lt i hi)).1
  refine ⟨D0, fun v hv z => ?_, fun s e s' e' callee U u cm hv hg went asks a ha wa x hx => ?_⟩
  · rw [a0] at hv
    exact len0 ((h3 v hv).symm.trans z)
  -- It is executable, and so it was at the start.
  refine Bool.eq_false_iff.2 fun ex => ?_
  have At := at_call fc.older fc.clean fc.hashed cm
  obtain ⟨ci, Mt, ks, callee', cas, U', u', m₂, Bk⟩ := came_back fc.older fc.clean At went
  obtain ⟨rfl, rfl, rfl⟩ := calls_one (show Calls _ _ _ _ _ _ _ callee U u from asks) Bk.asks
  have FE := comes_firm fc tk ok cm
  obtain ⟨lt0, -, idx⟩ := Bk.asked.allowed.first a (by simpa using ha)
  have b : a.indexInTxn < c.table.accounts.size := by rw [← FE.size]; exact (Array.getElem?_eq_some_iff.1 hx).1
  have h0 := Array.getElem?_eq_getElem b
  generalize c.table.accounts[a.indexInTxn] = x0 at h0
  obtain ⟨f1, f2⟩ := FE.each _ x0 x h0 hx
  have ex0 : x0.executable = true := f1.symm.trans ex
  have kp := fc.clean.sane.flagged _ x0 h0 ex0
  have hi0 : a.indexInCaller < n := by rw [F.count]; exact lt0
  have alien := keeper_foreign fc B F hi0 (by rw [idx]; exact h0) kp
  -- The scan had an eye on it.
  have w1 : Vault.Clean.Watched S g n A L D l ⟨S, g, n, A, L, D, l, a.indexInCaller, (wd g (D + 1)).getD 0, g, True⟩ := ⟨_, True, rfl, hi0, fun _ => alien⟩
  obtain ⟨I1, N', j', w', len', sg', k', hN', evs, i1, i2, i3, -, each'⟩ := site _ w1
  have eN : UInt64.ofNat N = .ofNat N' := by simp only [List.cons.injEq] at evs; exact evs.2.2.1
  obtain rfl : N = N' := by have := congrArg UInt64.toNat eN; rwa [lit_toNat (by omega), lit_toNat (by omega)] at this
  obtain ⟨lt', P'⟩ := pts w1 hN' i1 i2 fun i hi => ⟨(each' i hi).1, (each' i hi).2.1⟩
  have regs : ∀ i : Nat, i < 5 → s.reg[i + 1]?.getD 0 = [UInt64.ofNat ixAt, .ofNat infosAt, .ofNat N, sg, k].getD i 0 := fun i hi => by
    rw [hv]; simp [argsOf, List.getD_eq_getElem?_getD, hi]
  have rg : ∀ q : Reg, s.getReg q = s.reg[q.val]?.getD 0 := fun q => by unfold Machine.getReg; rw [Vector.getElem?_eq_getElem q.isLt]; rfl
  have r1 : s.getReg 1 = .ofNat ixAt := (rg 1).trans (regs 0 (by decide))
  have r2 : s.getReg 2 = .ofNat infosAt := (rg 2).trans (regs 1 (by decide))
  have r3 : s.getReg 3 = .ofNat N := (rg 3).trans (regs 2 (by decide))
  have D1 : Distinct [s.getReg 1] (guest s.mem) := by rw [← hg, r1]; exact D0
  obtain ⟨I, Q, -, -⟩ := named_ At.one fc.older.lower Bk r1 r2 r3 (hg ▸ P') D1
  obtain ⟨q, hq, rfl⟩ := Array.mem_iff_getElem.1 ha
  have hq' : q < N := Q.size ▸ hq
  have gq := Array.getElem?_eq_getElem hq
  generalize callee.accounts[q] = a at *
  obtain ⟨y, y1, y2, y3⟩ := Q.acct q hq'
  cases gq.symm.trans y1
  obtain ⟨p, hp, wp, ep⟩ := y3.1 wa
  -- The pointer that is given to be written goes to it.
  have same : A (j' p) = A a.indexInCaller := by
    refine (F.one _ _ (lt' p hp) hi0).2 ?_
    obtain ⟨_, k1, -, -, -, -, hk1, has1⟩ := Q.caller q hq'
    obtain ⟨-, k2, hk2, has2⟩ := site_keys fc B F w1 I1 (lt' p hp)
    rw [show e.txn.keys = c.table.keys from At.kept.1.keys] at hk1
    have ek : k1 = k2 := key_eq ((has1.at (by rw [← ep])).unique (has2.guest_ hg) (by rw [Pubkey.size_eq, Pubkey.size_eq]))
    subst ek
    rw [idx, y2]
    exact fc.clean.once _ _ _ hk2 hk1
  have ip : I p = a.indexInTxn := by rw [y2]; exact (Q.same p q hp hq').2 ep
  rcases (each' p hp).2.2 wp trivial with no | pay
  · exact no same
  -- It pays: the System program found it to be its own.
  have prog := index_found Bk.asked.prepared.prog
  rw [show (seen c s e).ctx.txn.keys = c.table.keys from At.kept.1.keys] at prog
  have key : U.programKey? callee = some ci.programId := by unfold TxnCtx.programKey?; rw [Bk.keys]; exact prog
  have asked := Bk.asked.asks
  rw [show (s.getReg 1).toNat = ixAt by rw [r1]; exact lit_toNat (by decide)] at asked
  obtain ⟨T, z, first, hz, own⟩ := pays_owner At.one (hg ▸ pay.1) asked key Bk.native Bk.asked.prepared.data Bk.ok fun p1 h => by
    subst p1
    rw [Q.idx 1 hp, Q.idx 0 (by omega)] at h
    exact pay.2 rfl (((Q.same 1 0 hp (by omega)).1 h).symm.trans same)
  rw [Q.idx p hp, ip] at hz
  obtain ⟨g1, g2⟩ := (Bk.firm.trans first).each _ x z hx hz
  rw [g2 ex, f2 ex0] at own
  exact keeper_not_system (own ▸ kp)

#assert_std_axioms site_keys keeper_foreign pays_owner site_careful
end
end SolanaLift.Ran
