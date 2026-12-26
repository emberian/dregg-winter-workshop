-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.MachineCalls

/-!
# The assembled read-only data across calls

Each call loads the verifier's own image. The parser, selection of a continuation,
and the selected branch preserve each nonwritable byte, including the root table
and circuit commitment. Thus the memory used by the step facts has the same
roots and commitment, even when the saved account moves between calls.
-/

namespace SolanaLift.LastProof
open Trjitt Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

private def KeepsRO (m m' : Mem) : Prop :=
  ∀ z, ¬ m.wr z → ¬ m'.wr z ∧ m'.byte z = m.byte z

private theorem KeepsRO.refl (m : Mem) : KeepsRO m m := fun _ h => ⟨h, rfl⟩

private theorem KeepsRO.trans {a b c : Mem} (ab : KeepsRO a b) (bc : KeepsRO b c) :
    KeepsRO a c := by
  intro z hz
  obtain ⟨hb, eb⟩ := ab z hz
  obtain ⟨hc, ec⟩ := bc z hb
  exact ⟨hc, ec.trans eb⟩

private theorem outside_write {m : Mem} {z a n : UInt64} (w : m.writes a n) (ro : ¬ m.wr z) :
    ¬ z - a < n := by
  intro inside
  have hit := w (z - a) inside
  rw [UInt64.add_comm, UInt64.sub_add_cancel] at hit
  exact ro hit

private theorem op_keeps {i : Insn} {s t : St} (x : Op i s t) : KeepsRO s.mem t.mem := by
  cases x with
  | st64 _ _ _ _ w => exact fun _ ro => ⟨ro, put64_apart _ (outside_write w ro)⟩
  | st32 _ _ _ _ w => exact fun _ ro => ⟨ro, put32_apart _ (outside_write w ro)⟩
  | _ => exact .refl _

private theorem ops_keeps {is : List Insn} {s t : St} (x : Ops is s t) :
    KeepsRO s.mem t.mem := by
  induction x with
  | nil => exact .refl _
  | cons h _ ih => exact (op_keeps h).trans ih

private theorem put_keeps {m : Mem} {a n : UInt64} {l : List UInt8}
    (w : m.writes a n) (size : l.length = n.toNat) :
    KeepsRO m { m with byte := putBytes m.byte a l } := by
  intro z ro
  refine ⟨ro, ?_⟩
  change putBytes m.byte a l z = _
  rw [putBytes, size, ite_eq_right (mt UInt64.lt_iff_toNat_lt.mpr (outside_write w ro))]

private theorem sys_keeps {k : UInt32} {s t : St} {n : Nat} (x : Sys k s n t) :
    KeepsRO s.mem t.mem := by
  cases x with
  | sha256 _ _ _ _ _ w => exact put_keeps w (by rw [Refine.sha256_length]; rfl)
  | memcpy _ w _ _ => exact put_keeps w (by simp [bytesAt])
  | memset _ w => exact put_keeps w (by rw [List.length_replicate])
  | logUnits => exact .refl _

private theorem run_keeps {fs : List Code} {d n : Nat} {s : St} {c : Code} {o : Out}
    (x : Runs fs d c s n o) : KeepsRO s.mem o.st.mem := by
  induction x with
  | ops h => exact ops_keeps h
  | seq _ _ ih₁ ih₂ | again _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | seqRet _ ih | enter _ _ ih | done _ _ ih | loopRet _ ih | call _ _ ih
  | left _ _ ih | right _ _ ih | rightRet _ _ ih => exact ih
  | skip | pass => exact .refl _
  | sys h => exact sys_keeps h
  | ret | out _ => simp only [Out.st, leaving_mem]; exact .refl _

private theorem choice_keeps {fs : List Code} {d i j : Nat} {s t : St}
    (x : BeforeChoice fs d i j s t) : KeepsRO s.mem t.mem := by
  induction x with
  | here load _ => exact run_keeps load
  | skip load _ _ ih => exact (run_keeps load).trans ih

private theorem Installed.kept {cap : ByteArray} {s t : St} {vm : VmState}
    (h : Installed cap s.mem.byte) (R : VRel vm s) (k : KeepsRO s.mem t.mem) :
    Installed cap t.mem.byte := by
  have same (z : UInt64) (hz : z.toNat < 2^32) : t.mem.byte z = s.mem.byte z := by
    refine (k z ?_).2
    rw [← R.mem]
    simp only [memOf, inInput, inHeap, inStack]
    omega
  refine ⟨fun z hz => (same z (by omega)).trans (h.rootBytes z hz), ?_, h.fit⟩
  intro j hj
  have := h.fit
  exact (same _ (by rw [toNat_adr (by omega)]; omega)).trans (h.capBytes j hj)

namespace MachineCalls

variable {p : Plan} {cap : ByteArray} {a : Image p cap} {x : Call a.out}
    {I state : Bytes} {base : UInt64} {calls : List (Call a.out)}

theorem Call.installed (load : x.vm.mem.rodata.data = a.out.image.rodata) :
    Installed cap x.entry.mem.byte :=
  verifier_installed a.assembled (calls_checked p cap a.plan a.size).1 x.rel load

/-- The generated root table and commitment are intact at both boundaries of
the selected body and in the run's final memory. -/
theorem Visit.installed {i : Nat} {l : List Step} {s u v t : St}
    (visit : Visit a x i l s u v t) (load : x.vm.mem.rodata.data = a.out.image.rodata) :
    Installed cap u.mem.byte ∧ Installed cap v.mem.byte ∧ Installed cap t.mem.byte := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, parse, close, _, setup, hash, path⟩ :=
    visit.prefix
  obtain ⟨_, _, _, _, found, body, left⟩ := visit.selected.exec
  have ks := (((run_keeps parse).trans (run_keeps close)).trans (run_keeps setup)).trans (run_keeps hash)
  have ku := (ks.trans (choice_keeps path)).trans (run_keeps found)
  have kv := ku.trans (run_keeps body)
  have kt := kv.trans (run_keeps left)
  have start := Call.installed (a := a) (x := x) load
  exact ⟨start.kept x.rel ku, start.kept x.rel kv, start.kept x.rel kt⟩

/-- Identify the step interpreter's input with the bytes of the first machine
body and account for the segment loaded by every continuation. -/
theorem Recorded.installed (h : Recorded a calls I state base)
    (load : ∀ x ∈ calls, x.vm.mem.rodata.data = a.out.image.rodata) :
    Installed cap I ∧ ∀ x ∈ calls, Installed cap x.entry.mem.byte := by
  refine ⟨?_, fun x hx => Call.installed (a := a) (x := x) (load x hx)⟩
  unfold Recorded at h
  generalize pieces p cap = xs at h
  cases h with
  | finish req out layout obs =>
    obtain ⟨s, u, v, t, loc, _⟩ := visit a req
    have eq : u.mem.byte = I := (obs s u v t loc).2.1
    rw [← eq]
    exact (loc.installed (load _ (List.mem_cons_self))).1
  | more req writeFits readFits obs later =>
    obtain ⟨s, u, v, t, loc, _⟩ := visit a req
    have eq : u.mem.byte = I := (obs s u v t loc).2.1
    rw [← eq]
    exact (loc.installed (load _ (List.mem_cons_self))).1

attribute [local irreducible] runV mainSteps

/-- The multi-call counterpart of `verifier_accepts`, discharging the step
contracts and connecting the facts to the assembled roots and commitment. -/
theorem Recorded.accepts_installed (h : Recorded a calls I state base)
    (load : ∀ x ∈ calls, x.vm.mem.rodata.data = a.out.image.rodata)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok) :
    Installed cap I ∧ (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts :=
  ⟨(h.installed load).1, h.facts (verifier_step_ok p cap) ok⟩

/-- Changing any recorded call's loaded root breaks the required load identity,
including changes confined to a continuation. -/
#tooth changed_call_root : ∀ y ∈ calls, ∀ j, j ≤ 27 →
    (get64 y.entry.mem.byte (adr (8 * j))).toNat ≠ root j →
    ¬ (∀ x ∈ calls, x.vm.mem.rodata.data = a.out.image.rodata) := by
  intro y member j hj diff load
  exact changed_root_word cap _ j hj diff (Call.installed (a := a) (x := y) (load y member))

#tooth wrong_receipt_status : get64 state base ≠ 2 → ¬ Recorded a calls I state base := by
  intro different h
  exact different h.checked.1

#assert_std_axioms changed_call_root wrong_receipt_status Call.installed Visit.installed Recorded.installed Recorded.accepts_installed

end MachineCalls
end SolanaLift.LastProof
