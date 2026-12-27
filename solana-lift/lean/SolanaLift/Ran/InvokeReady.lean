-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.InvokeNamed
import SolanaLift.Ran.InvokeSystem
import Dsig.Tooth

/-!
# An invocation of the run, as the vault's proofs ask of it

`Careful` is what a run does not do in its invocations: it names no account by two addresses, asks for no lamports or data of an executable account, and passes on no empty instruction. `Ready` is an
invocation that came back, with the addresses by which the caller named its accounts, and `ready` that every answer that the run recorded is one.
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm
open SolanaLift.Vault hiding bytesAt
open Svm Svm.Sys SolanaLift.Layout SolanaLift.Refine SolanaLift.Path

set_option autoImplicit false
attribute [local irreducible] near

/-- The instruction has data: the word of its length is not zero. -/
def Spoken (vs : List UInt64) (g : Sbpf.GuestMem) : Prop := ∀ v, wd g ((vs.getD 0 0).toNat + 32) = some v → v ≠ 0

/-- **The invocations of the run are careful.** Of each that came back: different pointers lead to different keys (`Distinct`); the instruction has data (`Spoken`); no account that the callee may write is executable, of which the runtime would
not tell the caller what became. And the hash in the sysvar of the epoch's rewards has 32 bytes, as one that was decoded has. -/
structure Course.Careful (c : Course) : Prop where
  distinct : ∀ s e s' e', c.Comes sysInvoke s e → c.handler sysInvoke s e = ⟨.ok (), s', e'⟩ → Distinct (argsOf s 5) (guest s.mem)
  spoken : ∀ s e s' e', c.Comes sysInvoke s e → c.handler sysInvoke s e = ⟨.ok (), s', e'⟩ → Spoken (argsOf s 5) (guest s.mem)
  programs : ∀ s e s' e' callee U u, c.Comes sysInvoke s e → c.handler sysInvoke s e = ⟨.ok (), s', e'⟩ → c.Asks s e callee U u → ∀ a ∈ callee.accounts, a.isWritable = true → ∀ x, e.txn.accounts[a.indexInTxn]? = some x → x.executable = false
  hashed : c.Hashed

/-- **One question is careful**, whichever invocation of the run asked it. -/
structure Course.CarefulAt (c : Course) (vs : List UInt64) (g : Sbpf.GuestMem) : Prop where
  distinct : Distinct vs g
  spoken : Spoken vs g
  programs : ∀ s e s' e' callee U u, c.Comes sysInvoke s e → vs = argsOf s 5 → g = guest s.mem → c.handler sysInvoke s e = ⟨.ok (), s', e'⟩ → c.Asks s e callee U u → ∀ a ∈ callee.accounts, a.isWritable = true → ∀ x, e.txn.accounts[a.indexInTxn]? = some x → x.executable = false

variable {c : Course}

theorem Course.Careful.one (f : c.Careful) {vs : List UInt64} {g g' : Sbpf.GuestMem} {r : UInt64} (h : c.recorded vs g = some (r, g')) : c.CarefulAt vs g := by
  obtain ⟨-, s, e, s', e', cm, rfl, rfl, went, -⟩ := c.recorded_some h
  exact ⟨f.distinct s e s' e' cm went, f.spoken s e s' e' cm went, fun s e s' e' callee U u cm _ _ went => f.programs s e s' e' callee U u cm went⟩

/-- An invocation that came back. The callee uses the keys in the caller's table.
Each writable argument points to the header of its slot in the caller's instruction. -/
structure Ready (c : Course) (g g' : Sbpf.GuestMem) (ix infos n : Nat) (a : Nat → Nat) (w : Nat → Bool) (ci : CpiInstr) (callee : InstrInfo) (U V : TxnCtx) (I : Nat → Nat) (m m' : Memory) : Prop where
  one : One m
  before : g = guest m
  now : g' = guest m'
  data : callee.data = ci.data
  words : (∃ p, Has m p ci.programId.bytes ∧ g.load .b8 (.ofNat ix) = some (.ofNat p)) ∧ (∃ D, Has m D ci.data ∧ g.load .b8 (.ofNat (ix + 24)) = some (.ofNat D)) ∧ g.load .b8 (.ofNat (ix + 32)) = some (.ofNat ci.data.size) ∧ ci.data.size < 2 ^ 64 ∧ 0 < ci.data.size
  prog : U.programKey? callee = some ci.programId
  native : SystemNative U
  out : ∃ u, V = (executeInstrN c.n c.env U callee u).txn ∧ (executeInstrN c.n c.env U callee u).result = .ok () ∧ ∃ s e, c.Comes sysInvoke s e ∧ c.Asks s e callee U u
  is : U.keys = c.table.keys ∧ Is callee c.table c.instr n a w I m
  headers : ∀ i, i < n → (∃ j, j < n ∧ w j = true ∧ a j = a i) →
    ∃ x k, callee.accounts[i]? = some x ∧ x.indexInCaller < c.instr.accounts.size ∧
      Layout.Fresh c.instr x.indexInCaller ∧ idxOf c.instr x.indexInCaller = I i ∧
      hd c.table c.instr x.indexInCaller = a i ∧ c.table.keys[I i]? = some k ∧
      Has m (a i + 8) k.bytes
  /-- An account that is given to be written, before. -/
  given_ : ∀ i, i < n → (∃ j, j < n ∧ w j = true ∧ a j = a i) → 0x400000000 ≤ a i ∧ U.keys[I i]? ≠ some Pubkey.sysvarInstructions ∧ (∀ k, k < 88 → (memOf g).rd (.ofNat (a i + k))) ∧ ∃ y, U.accounts[I i]? = some y ∧ Agrees m (a i) y.data.size y ∧
    ∃ j, j < n ∧ a j = a i ∧ wd g (infos + 56 * j + 16) = some (.ofNat y.data.size)
  /-- And what is written of them. -/
  back : ∀ W : List (Nat × Nat), (∀ i, i < n → (∃ j, j < n ∧ w j = true ∧ a j = a i) → ∀ y, U.accounts[I i]? = some y → Agrees m (a i) y.data.size y → (∃ j, j < n ∧ a j = a i ∧ wd g (infos + 56 * j + 16) = some (.ofNat y.data.size)) → ∃ v, V.accounts[I i]? = some v ∧ Allows W m infos n (a i) y.data.size v) →
    Wr W m m' ∧ ∀ i, i < n → (∃ j, j < n ∧ w j = true ∧ a j = a i) → ∀ y v, U.accounts[I i]? = some y → V.accounts[I i]? = some v → Shown_ m' (a i) y.data.size v

/-- **An answer that the run recorded is an invocation that came back**, with the accounts that the caller's pointers name. -/
theorem ready (o : c.Older) (l : c.Clean) (hashed : c.Hashed) {ix infos metas n : Nat} {signers k r : UInt64} {g g' : Sbpf.GuestMem} {a : Nat → Nat} {w : Nat → Bool} (f : c.CarefulAt [.ofNat ix, .ofNat infos, .ofNat n, signers, k] g) (h : c.recorded [.ofNat ix, .ofNat infos, .ofNat n, signers, k] g = some (r, g')) (P : Points g ix infos metas n a w) (low : infos < 2 ^ 64) :
    ∃ ci callee U V I m m', Ready c g g' ix infos n a w ci callee U V I m m' := by
  obtain ⟨-, s, e, s', e', cm, hv, hg, went, hg'⟩ := c.recorded_some h
  subst hg hg'
  have A := at_call o l hashed cm
  obtain ⟨ci, M, keys, callee, cas, U, u, m', B⟩ := came_back o l A went
  have regs : ∀ i : Nat, (hi : i < 5) → s.reg[i + 1]?.getD 0 = [UInt64.ofNat ix, .ofNat infos, .ofNat n, signers, k].getD i 0 := fun i hi => by
    rw [hv]; simp [argsOf, List.getD_eq_getElem?_getD, hi]
  have rg : ∀ q : Reg, s.getReg q = s.reg[q.val]?.getD 0 := fun q => by unfold Machine.getReg; rw [Vector.getElem?_eq_getElem q.isLt]; rfl
  have r1 : s.getReg 1 = .ofNat ix := (rg 1).trans (regs 0 (by decide))
  have r2 : s.getReg 2 = .ofNat infos := (rg 2).trans (regs 1 (by decide))
  have r3 : s.getReg 3 = .ofNat n := (rg 3).trans (regs 2 (by decide))
  have fst_ : (argsOf s 5).getD 0 0 = s.getReg 1 := by rw [← hv, r1]; rfl
  have D : Distinct [s.getReg 1] (guest s.mem) := by
    have := f.distinct
    rw [hv] at this
    unfold Distinct at this ⊢; rw [fst_] at this; exact this
  have sp : Spoken [s.getReg 1] (guest s.mem) := by
    have := f.spoken
    rw [hv] at this
    unfold Spoken at this ⊢; rw [fst_] at this; exact this
  obtain ⟨I, Q, copies, all⟩ := named_ A.one o.lower B r1 r2 r3 P D
  have K := B.asked
  have few := P.few
  have ev : UInt64.ofNat (s.getReg 1).toNat = UInt64.ofNat ix := by rw [UInt64.ofNat_toNat, r1]
  have ei : (s.getReg 2).toNat = infos := by rw [r2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt low]
  have en : (s.getReg 3).toNat = n := by rw [r3, UInt64.toNat_ofNat']; omega
  -- The copy of an account that may be written.
  have wrote : ∀ i, i < n → (∃ j, j < n ∧ w j = true ∧ a j = a i) → ∃ ca ∈ cas, ca.writable = true ∧ idxOf c.instr ca.indexInCaller = I i ∧ hd c.table c.instr ca.indexInCaller = a i ∧ (∃ j, j < n ∧ a j = a i ∧ wd (guest s.mem) (infos + 56 * j + 16) = some (.ofNat (claimed s.mem ca))) ∧
      U.keys[I i]? ≠ some Pubkey.sysvarInstructions := fun i hi wi => by
    obtain ⟨x, x1, x2, x3⟩ := Q.acct i hi
    have mx := Array.mem_of_getElem? x1
    have wx := x3.2 wi
    rcases all i hi with ⟨z, z1, z2⟩ | ⟨ca, mem, c1, c2⟩
    · have := f.programs s e s' e' callee U u cm hv rfl went B.asks x mx wx z (by rw [x2]; exact z1)
      rw [z2] at this; cases this
    · obtain ⟨i', x', hi', y1, y2, y3, y4, y5⟩ := copies ca mem
      have ii : a i' = a i := y4.symm.trans c2
      obtain ⟨x'', z1, -, z3⟩ := Q.acct i' hi'
      rw [y1] at z1; cases z1
      refine ⟨ca, mem, by rw [y2]; exact z3.2 (by rw [ii]; exact wi), c1, c2, by rw [← ii]; exact y5, ?_⟩
      -- The runtime notes the call in the sysvar of the instructions, which nobody may write.
      have mx' : x ∈ callee.accounts.toList := by simpa using mx
      obtain ⟨-, -, ix_⟩ := K.allowed.first x mx'
      rw [B.keys]
      exact fun h => l.reserved _ (K.allowed.writes x mx' wx) (by rw [ix_, x2]; exact h)
  have progs : U.programKey? callee = some ci.programId := by
    unfold TxnCtx.programKey?
    have := index_found K.prepared.prog
    rw [show (seen c s e).ctx.txn.keys = c.table.keys from A.kept.1.keys] at this
    rw [B.keys]; exact this
  have ld : ∀ {o : Nat} {v : UInt64}, wd (guest s.mem) ((s.getReg 1).toNat + o) = some v → (guest s.mem).load .b8 (.ofNat (ix + o)) = some v := fun {o v} h => by unfold wd at h; rw [ofNat_same ev] at h; exact h
  obtain ⟨p, p1, p2, p3⟩ := K.asks.program
  obtain ⟨d, d1, d2, d3⟩ := K.asks.data
  have pos : 0 < ci.data.size := by
    rcases Nat.eq_zero_or_pos ci.data.size with z | h
    · exfalso
      refine sp (.ofNat ci.data.size) K.asks.len.1 ?_
      rw [z]; rfl
    · exact h
  have names : Is callee c.table c.instr n a w I s.mem := by
    refine ⟨Q.size, Q.idx, Q.acct, Q.same, ?_⟩
    rw [← A.kept.1.keys]
    exact Q.caller
  refine ⟨ci, callee, U, after c U callee u, I, s.mem, m', A.one, rfl, B.mem, K.prepared.data, ⟨⟨p, p3, ld (o := 0) p2⟩, ⟨d, d3, ld d2⟩, ld K.asks.len.1, K.asks.len.2, pos⟩, progs, B.native, ⟨u, rfl, B.ok, s, e, cm, B.asks⟩, ⟨B.keys, names⟩, fun i hi wi => ?_, fun i hi wi => ?_, fun W al => ?_⟩
  · obtain ⟨x, key, hx, bound, fresh, index, found, bytes⟩ := names.caller i hi
    refine ⟨x, key, hx, bound, fresh, index, ?_, found, bytes⟩
    rcases K.taken.all i x (by rw [Q.size]; exact hi) hx with ⟨z, z1, z2⟩ | ⟨ca, mem, ic⟩
    · obtain ⟨y, hy, -, writable⟩ := Q.acct i hi
      rw [hx] at hy
      cases hy
      have := f.programs s e s' e' callee U u cm hv rfl went B.asks x (Array.mem_of_getElem? hx)
        (writable.2 wi) z z1
      rw [z2] at this
      cases this
    · obtain ⟨j, _, hj, -, -, e2, e3, -⟩ := copies ca mem
      rw [ic] at e2 e3
      exact e3.trans ((Q.same j i hj hi).1 (e2.symm.trans index))
  · obtain ⟨ca, mem, c1, c2, c3, c4, c5⟩ := wrote i hi wi
    obtain ⟨y, y1, y2⟩ := B.given_ ca mem
    have e1 : claimed s.mem ca = y.data.size := y2.data.2.symm
    rw [c2] at y1; rw [c3, e1] at y2; rw [e1] at c4
    have hd_ := B.head ca mem
    rw [c3] at hd_
    exact ⟨by rw [← c3]; unfold hd; omega, c5, hd_, y, y1, y2, c4⟩
  · obtain ⟨X, sw⟩ := B.back W fun ca mem wc => by
      obtain ⟨i, x, hi, x1, x2, x3, x4, x5⟩ := copies ca mem
      obtain ⟨x', z1, -, z3⟩ := Q.acct i hi
      rw [x1] at z1; cases z1
      have wi := z3.1 (by rw [← x2]; exact wc)
      obtain ⟨y, y1, y2⟩ := B.given_ ca mem
      have e1 : claimed s.mem ca = y.data.size := y2.data.2.symm
      rw [x3] at y1; rw [x4, e1] at y2; rw [e1] at x5
      obtain ⟨v, v1, v2⟩ := al i hi wi y y1 y2 x5
      exact ⟨v, by rw [x3]; exact v1, by rw [ei, en, x4, e1]; exact v2⟩
    refine ⟨X, fun i hi wi y v hy hv => ?_⟩
    obtain ⟨ca, mem, c1, c2, c3, c4, -⟩ := wrote i hi wi
    obtain ⟨y', y1, y2⟩ := B.given_ ca mem
    rw [c2, hy] at y1; cases y1
    have := sw ca mem c1 v (by rw [c2]; exact hv)
    rw [c3, show claimed s.mem ca = y.data.size from y2.data.2.symm] at this
    exact this

/-- A table missing an invoked slot cannot witness this invocation. -/
#tooth tooth_missing_caller_key : ∀ {g g' ix infos n a w ci callee U V I m m' i},
    i < n → c.table.keys[I i]? = none → ¬ Ready c g g' ix infos n a w ci callee U V I m m' := by
  intro g g' ix infos n a w ci callee U V I m m' i hi missing R
  obtain ⟨_, _, -, -, -, -, key, -⟩ := R.is.2.caller i hi
  rw [missing] at key
  cases key

/-- Replacing a writable header by the address of a different slot fails
even if a duplicate caller entry uses the same transaction index. -/
#tooth tooth_wrong_caller_header : ∀ {g g' ix infos n a w ci} {callee : InstrInfo} {U V I m m' i} {x : InstrAccount},
    i < n → w i = true → callee.accounts[i]? = some x →
    hd c.table c.instr x.indexInCaller ≠ a i → ¬ Ready c g g' ix infos n a w ci callee U V I m m' := by
  intro g g' ix infos n a w ci callee U V I m m' i x hi wi hx wrong R
  obtain ⟨y, _, hy, -, -, -, header, -⟩ := R.headers i hi ⟨i, hi, wi, rfl⟩
  rw [hx] at hy
  cases hy
  exact wrong header

#assert_std_axioms ready tooth_missing_caller_key tooth_wrong_caller_header
end SolanaLift.Ran
