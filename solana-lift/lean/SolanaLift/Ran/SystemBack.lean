-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.InvokeWent

/-!
# Copying the System result to its caller

The copied layout has a single input region. Its resize counter may differ
between invocations. Equal memory below ignores exactly that counter. In
particular the proof includes zeroing the old suffix of a shrinking account,
the two serialized lengths and the caller's account-info array.
-/

namespace SolanaLift.Ran.CopyBack
open Svm SolanaLift.Layout SolanaLift.Refine
open Cpi (exec)
open Cpi.Kept (ok_bind)
set_option autoImplicit false
variable {s t : SysState} {U V : TxnCtx} {α β : Type}

def Same (m n : Memory) : Prop := ∃ d, n = { m with resizeDelta := d }

theorem Same.guest_eq {m n : Memory} (h : Same m n) : guest m = guest n := by
  obtain ⟨_, rfl⟩ := h
  rfl

theorem Same.bytes {m n : Memory} (h : Same m n) (r : RegionId) : m.bytes r = n.bytes r := by
  obtain ⟨_, rfl⟩ := h
  cases r <;> rfl

theorem Same.put {m n : Memory} (h : Same m n) (r : RegionId) (b : ByteArray) :
    Same (m.setBytes r b) (n.setBytes r b) := by
  obtain ⟨d, rfl⟩ := h
  exact ⟨d, by cases r <;> rfl⟩

/-- A successful operation on either state updates only memory and gives the same value on both. -/
def Sync (s t : SysState) (U V : TxnCtx) (x : SysM α) : Prop :=
  ∀ (c d : Nat) (m n : Memory) a b s' t', Same m n →
    exec x (at_ s c U m) = (.ok a, s') → exec x (at_ t d V n) = (.ok b, t') →
    a = b ∧ ∃ m' n', s' = at_ s c U m' ∧ t' = at_ t d V n' ∧ Same m' n'

namespace Sync

theorem pure (a : α) : Sync s t U V (Pure.pure a : SysM α) := by
  intro c d m n _ _ _ _ h x y
  cases x; cases y; exact ⟨rfl, m, n, rfl, rfl, h⟩
theorem fail (e : SyscallErr) : Sync s t U V (Sys.fail e : SysM α) :=
  fun _ _ _ _ _ _ _ _ _ x => by cases x
theorem fail_bind (e : SyscallErr) (f : α → SysM β) : Sync s t U V ((Sys.fail e : SysM α) >>= f) :=
  fun _ _ _ _ _ _ _ _ _ x => by cases x
theorem bind {x : SysM α} {f : α → SysM β} (hx : Sync s t U V x)
    (hf : ∀ a, Sync s t U V (f a)) : Sync s t U V (x >>= f) := by
  intro c d m n a b s' t' h p q
  obtain ⟨a₁, s₁, p₁, p₂⟩ := ok_bind p
  obtain ⟨b₁, t₁, q₁, q₂⟩ := ok_bind q
  obtain ⟨rfl, _, _, rfl, rfl, h'⟩ := hx c d m n _ _ _ _ h p₁ q₁
  exact hf _ c d _ _ _ _ _ _ h' p₂ q₂
theorem ite {p : Prop} [Decidable p] {x y : SysM α} (a : Sync s t U V x)
    (b : Sync s t U V y) : Sync s t U V (if p then x else y) := by split <;> assumption

theorem load (l : Loc) : Sync s t U V (Sys.loadU64 l) := by
  intro c d m n a b s' t' h x y
  have X := Prod.mk.inj ((at_loadU64 s c U m l).symm.trans x)
  have Y := Prod.mk.inj ((at_loadU64 t d V n l).symm.trans y)
  have same : (m.load l 8).toNat = (n.load l 8).toNat :=
    congrArg (fun bytes => (loadLE64 bytes l.off 8).toNat) (h.bytes l.region)
  exact ⟨(Except.ok.inj X.1).symm.trans (same.trans (Except.ok.inj Y.1)),
    m, n, X.2.symm, Y.2.symm, h⟩

theorem store (l : Loc) (v : Nat) : Sync s t U V (Sys.storeU64 l v) := by
  intro c d m n _ _ _ _ h x y
  rw [at_storeU64] at x y
  cases x; cases y
  obtain ⟨z, rfl⟩ := h
  exact ⟨rfl, _, _, rfl, rfl, Same.put (m := m) ⟨z, rfl⟩ _ _⟩

theorem write (l : Loc) (b : ByteArray) : Sync s t U V (Sys.writeBytes l b) := by
  intro c d m n _ _ _ _ h x y
  rw [at_writeBytes] at x y
  cases x; cases y
  obtain ⟨z, rfl⟩ := h
  exact ⟨rfl, _, _, rfl, rfl, Same.put (m := m) ⟨z, rfl⟩ _ _⟩

theorem data (l : Option Loc) (b : ByteArray) : Sync s t U V (Sys.writeSerialized l b) := by
  cases l with
  | none => exact pure _
  | some _ => exact write _ _

theorem zeros (l : Option Loc) (a b : Nat) : Sync s t U V (Sys.zeroSerialized l a b) := by
  cases l with
  | none => exact pure _
  | some l =>
    intro c d m n x y s' t' h p q
    obtain ⟨z, rfl⟩ := h
    let stop := min (l.off + b) (m.bytes l.region).size
    let op : SysM Unit := if l.off + a < stop then
      Sys.writeBytes ⟨l.region, l.off + a⟩ (Bytes.zeros (stop - (l.off + a))) else Pure.pure ()
    have k : Sync s t U V op := ite (write _ _) (pure _)
    exact k c d m {m with resizeDelta := z} x y s' t' ⟨z, rfl⟩ p q

variable (cfg : s.memCfg = t.memCfg) (flat : s.memCfg.vasAdjust = false)
include cfg flat

theorem addr (va al len : Nat) : Sync s t U V (Sys.st va al len) := by
  intro c d m n a b s' t' h x y
  obtain ⟨rfl, hx⟩ := Cpi.Kept.st_ok (s := at_ s c U m) flat x
  obtain ⟨rfl, hy⟩ := Cpi.Kept.st_ok (s := at_ t d V n) (show t.memCfg.vasAdjust = false by rw [← cfg]; exact flat) y
  refine ⟨?_, _, _, rfl, rfl, h⟩
  obtain ⟨_, rfl⟩ := h
  change m.translate s.memCfg _ _ _ = some a at hx
  rw [cfg] at hx
  exact Option.some.inj (hx.symm.trans hy)

theorem slice (va al len : Nat) : Sync s t U V (Sys.sliceSt va al len) := by
  unfold Sys.sliceSt
  exact ite (fail_bind _ _) (ite (pure _) (bind (addr cfg flat _ _ _) fun _ => pure _))

theorem older (ca : Sys.CallerAccount) (a : Account) (room : Nat) :
    Sync s t U V (olders ca a room) := by
  unfold olders
  refine bind (store _ _) fun _ => bind (write _ _) fun _ => bind (load _) fun _ => ?_
  refine ite (fail _) (ite ?_ (ite (fail _) (data _ _)))
  exact bind (ite (ite (fail _) (zeros _ _ _)) (pure _)) fun _ =>
    bind (slice cfg flat _ _ _) fun _ => bind (store _ _) fun _ =>
    bind (addr cfg flat _ _ _) fun _ => bind (store _ _) fun _ => data _ _

end Sync

variable {caller : InstrInfo}
structure Copied (s : SysState) (caller : InstrInfo) : Prop where
  instr : s.ctx.instr = caller
  dep : s.ctx.isDeprecated = false
  vas : s.ctx.features.active .virtual_address_space_adjustments = false
  flat : s.memCfg.vasAdjust = false

variable (a : Copied s caller) (b : Copied t caller) (cfg : s.memCfg = t.memCfg)
include a b cfg

theorem one {ca : Sys.CallerAccount} (hi : ca.indexInCaller < caller.accounts.size)
    {v : Account} (x : U.accounts[idxOf caller ca.indexInCaller]? = some v)
    (y : V.accounts[idxOf caller ca.indexInCaller]? = some v) :
    Sync s t U V (Sys.updateCallerAccount ca) := by
  intro c d m n r q s' t' h left right
  rw [olders_eq a.instr a.dep a.vas hi x rfl] at left
  rw [olders_eq b.instr b.dep b.vas hi y rfl] at right
  exact Sync.older cfg a.flat _ _ _ _ _ _ _ _ _ _ _ h left right

theorem many (cas : List Sys.CallerAccount)
    (read : ∀ ca ∈ cas, ca.writable = true → ca.indexInCaller < caller.accounts.size ∧
       ∃ v, U.accounts[idxOf caller ca.indexInCaller]? = some v ∧ V.accounts[idxOf caller ca.indexInCaller]? = some v) :
    Sync s t U V (forIn cas PUnit.unit fun ca _ =>
        (if ca.writable = true then Sys.updateCallerAccount ca else pure ()) >>= fun _ => pure (ForInStep.yield PUnit.unit)) := by
  induction cas with
  | nil => exact Sync.pure _
  | cons ca cas ih =>
    rw [List.forIn_cons, bind_assoc]
    refine Sync.bind ?_ fun _ => ?_
    · split
      · rename_i w
        obtain ⟨hi, v, x, y⟩ := read ca List.mem_cons_self w
        exact one a b cfg hi x y
      · exact Sync.pure _
    · rw [pure_bind]
      exact ih fun ca h => read ca (List.mem_cons_of_mem _ h)

theorem same_memory {cas : Array Sys.CallerAccount} {fl fl' : Array Bool}
    (read : ∀ ca ∈ cas, ca.writable = true → ca.indexInCaller < caller.accounts.size ∧
       ∃ v, U.accounts[idxOf caller ca.indexInCaller]? = some v ∧ V.accounts[idxOf caller ca.indexInCaller]? = some v)
    {c d : Nat} {m n : Memory} {u v : SysState} (h : Same m n)
    (x : exec (writes cas fl) (at_ s c U m) = (.ok (), u))
    (y : exec (writes cas fl') (at_ t d V n) = (.ok (), v)) :
    guest u.vm.mem = guest v.vm.mem := by
  unfold writes at x y
  rw [← Array.forIn_toList] at x y
  obtain ⟨_, _, x₁, x₂⟩ := ok_bind x
  obtain ⟨_, _, y₁, y₂⟩ := ok_bind y
  obtain ⟨_, leftMem, rightMem, rfl, rfl, final⟩ := many (U := U) (V := V) a b cfg cas.toList
    (fun ca h => read ca (by simpa using h)) c d _ _ _ _ _ _ h x₁ y₁
  rw [Cpi.Sim.run_bind, show exec Sys.getCtx (at_ s c U leftMem) = (.ok {s.ctx with txn := U}, at_ s c U leftMem) from rfl] at x₂
  rw [Cpi.Sim.run_bind, show exec Sys.getCtx (at_ t d V rightMem) = (.ok {t.ctx with txn := V}, at_ t d V rightMem) from rfl] at y₂
  simp only [a.vas, Bool.false_eq_true, ite_false] at x₂
  simp only [b.vas, Bool.false_eq_true, ite_false] at y₂
  cases x₂; cases y₂
  exact final.guest_eq

#assert_std_axioms Sync.older same_memory
end SolanaLift.Ran.CopyBack
