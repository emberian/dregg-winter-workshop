-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.SystemRequests
import SolanaLift.Ran.InvokeHeaders

/-!
# Invocation inputs of a recorded SVM course

For images without a static account scan, replay the sites of the course.
Read the key pointers in the C instruction, its data length, and the
writable flags after duplicate resolution. Both directions hold, including
for a trace ending at a failed syscall. The custody image needs no replay
of this check. Its scan proves the same conditions in CleanCareful.
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm SolanaLift.Vault
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
attribute [local irreducible] Course.handler request

namespace Invocation

def apart (g : Sbpf.GuestMem) (p q : UInt64) : Bool :=
  p == q || (List.range 32).any fun k =>
    decide ((memOf g).byte (p + .ofNat k) ≠ (memOf g).byte (q + .ofNat k))

def keys (vs : List UInt64) (g : Sbpf.GuestMem) : Bool :=
  let a := (vs.getD 0 0).toNat
  match wd g (a + 8), wd g (a + 16) with
  | some m, some n =>
    let ps := (List.range n.toNat).filterMap fun i => wd g (m.toNat + 16*i)
    ps.all fun p => ps.all (apart g p)
  | _, _ => true

theorem keys_iff (vs : List UInt64) (g : Sbpf.GuestMem) :
    keys vs g = true ↔ Distinct vs g := by
  unfold keys Distinct
  dsimp only
  cases hm : wd g ((vs.getD 0 0).toNat + 8) <;>
    cases hn : wd g ((vs.getD 0 0).toNat + 16) <;>
    simp only [List.all_eq_true, List.mem_filterMap, List.mem_range, apart,
      Bool.or_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq,
      reduceCtorEq, Option.some.injEq, false_implies, implies_true, iff_self]
  rename_i m n
  constructor
  · intro h M N em en i j hi hj p q hp hq ne
    subst M N
    exact (h p ⟨i, hi, hp⟩ q ⟨j, hj, hq⟩).resolve_left ne
  · rintro h p ⟨i, hi, hp⟩ q ⟨j, hj,hq⟩
    by_cases e : p = q
    · exact .inl e
    · exact .inr (h m n rfl rfl i j hi hj p q hp hq e)

def data (vs : List UInt64) (g : Sbpf.GuestMem) : Bool :=
  wd g ((vs.getD 0 0).toNat + 32) != some 0

theorem data_iff (vs : List UInt64) (g : Sbpf.GuestMem) :
    data vs g = true ↔ Spoken vs g := by
  rw [data, bne_iff_ne]
  exact ⟨fun h v read z => h (z ▸ read), fun h read => h 0 read rfl⟩

def writable (t : Svm.TxnCtx) (ix : Svm.InstrInfo) : Bool :=
  ix.accounts.toList.all fun a =>
    !a.isWritable || !(t.accounts[a.indexInTxn]?.any (·.executable))

theorem writable_iff (t : Svm.TxnCtx) (ix : Svm.InstrInfo) :
    writable t ix = true ↔ ∀ a ∈ ix.accounts, a.isWritable = true →
      ∀ x, t.accounts[a.indexInTxn]? = some x → x.executable = false := by
  simp only [writable, List.all_eq_true, show ∀ a, a ∈ ix.accounts.toList ↔ a ∈ ix.accounts from fun a => by simp]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  cases a.isWritable <;> cases t.accounts[a.indexInTxn]? <;> simp

def site (c : Course) (s : Svm.VmState) (e : Svm.InvokeCtx) : Bool :=
  match c.handler sysInvoke s e with
  | ⟨.ok (), _, _⟩ =>
    keys (argsOf s 5) (guest s.mem) && data (argsOf s 5) (guest s.mem) &&
      (request c s e).any fun r => writable e.txn r.callee
  | _ => true

variable {c : Course} {s s' : Svm.VmState} {e e' : Svm.InvokeCtx}

private theorem returned (o : c.Older) (l : c.Clean) (hash : c.Hashed)
    (cm : c.Comes sysInvoke s e) (went : c.handler sysInvoke s e = ⟨.ok (), s', e'⟩) :
    site c s e = true ↔ Distinct (argsOf s 5) (guest s.mem) ∧ Spoken (argsOf s 5) (guest s.mem) ∧
      ∀ ix U u, c.Asks s e ix U u → ∀ a ∈ ix.accounts, a.isWritable = true →
        ∀ x, e.txn.accounts[a.indexInTxn]? = some x → x.executable = false := by
  obtain ⟨_, _, _, ix, _, U, u, _, back⟩ := came_back o l (at_call o l hash cm) went
  simp only [site, went, back.request_eq, Option.any_some, Bool.and_eq_true, keys_iff,
    data_iff, writable_iff, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, fun h => h ix U u back.asks⟩
  intro ok i t k a
  rw [same_callee a back.asks]
  exact ok

end Invocation

def Course.inspect (c : Course) : Bool :=
  (Token.sites c.rp.program c.handler (c.start.cu + 1) c.start c.ctx).all
    fun (s,e) => Invocation.site c s e

theorem Course.inspect_iff {c : Course} (o : c.Older) (l : c.Clean) (hash : c.Hashed) :
    c.inspect = true ↔ c.Careful := by
  rw [inspect, List.all_eq_true]
  constructor
  · intro ok
    have each := fun s e s' e' cm went =>
      (Invocation.returned (s := s) (e := e) (s' := s') (e' := e') o l hash cm went).mp
        (ok (s,e) ((Token.sites_iff _ _ _ _ _ _ _).mpr cm))
    exact ⟨fun s e u v cm w => (each s e u v cm w).1,
      fun s e u v cm w => (each s e u v cm w).2.1,
      fun s e u v i t k cm w => (each s e u v cm w).2.2 i t k, hash⟩
  · rintro careful ⟨s,e⟩ mem
    have cm : c.Comes sysInvoke s e := (Token.sites_iff _ _ _ _ _ _ _).mp mem
    change Invocation.site c s e = true
    cases h : c.handler sysInvoke s e with
    | mk status u v =>
      cases status with
      | error _ => simp [Invocation.site, h]
      | ok z =>
        cases z
        exact (Invocation.returned o l hash cm h).mpr ⟨careful.distinct s e u v cm h,
          careful.spoken s e u v cm h, fun i t k => careful.programs s e u v i t k cm h⟩

/-- Two distinct input key addresses. One store over the first key makes
its bytes equal to the second key. Repeating the same pointer is legal. -/
private def mutationInput : Sbpf.GuestMem :=
  ⟨⟨0, .empty, false⟩, ⟨0x200000000, .empty, true⟩, ⟨0x300000000, .empty, true⟩,
    ⟨0x400000000, Svm.Bytes.u64le 1 ++ Svm.Bytes.zeros 56, true⟩, #[]⟩

#tooth overwritten_input_key :
    Invocation.apart mutationInput 0x400000000 0x400000020 = true ∧
    ∃ g, mutationInput.store .b8 0x400000000 0 = some g ∧
      Invocation.apart g 0x400000000 0x400000020 = false ∧
      Invocation.apart g 0x400000000 0x400000000 = true := by
  refine ⟨by decide +kernel, (mutationInput.store .b8 0x400000000 0).getD mutationInput, ?_, ?_, ?_⟩
  · rfl
  · decide +kernel
  · decide +kernel

#assert_std_axioms Invocation.keys_iff Invocation.data_iff Invocation.writable_iff
  Course.inspect_iff overwritten_input_key
end SolanaLift.Ran
