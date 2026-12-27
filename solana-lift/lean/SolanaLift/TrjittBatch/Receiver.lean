-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.MappedLedgerAdapter
import Trjitt.Ir.PackedSem
import Dsig.Tooth

/-!
One permutation for all active continuations. The physical lane order is
irrelevant. A tag is the ordinal of an invocation, even for two invocations
of the same ELF with identical input. The decoded receiver still validates
the local machine steps and the installed handler. The Rust PCS verifier
alone does not supply that validation.
-/
namespace SolanaLift.TrjittBatch
open Cfg Cfg.Receiver
open Trjitt Trjitt.Ir Trjitt.Sbpf Trjitt.Backend
set_option autoImplicit false

structure Invocation where
  job : Job
  key : Codec.Key
  data : Codec.Witness
  cuts : Table

def Invocation.send (x : Invocation) :=
  root x.key x.data :: (visits x.key x.data).filterMap Visit.dst

def Invocation.recv (x : Invocation) := (visits x.key x.data).map Visit.src

def tagged {n : Nat} (f : Fin n → List Port) (ids : List (Fin n)) :=
  ids.flatMap fun i => (f i).map (Prod.mk i)

def select {n : Nat} (i : Fin n) (p : Fin n × Port) : Option Port :=
  if p.1 = i then some p.2 else none

theorem project {n : Nat} (f : Fin n → List Port) (i : Fin n)
    (ids : List (Fin n)) (hd : ids.Nodup) :
    (tagged f ids).filterMap (select i) = if i ∈ ids then f i else [] := by
  induction ids with
  | nil => simp [tagged]
  | cons a xs ih =>
    obtain ⟨ha,hxs⟩ := List.nodup_cons.mp hd
    have eq : tagged f (a :: xs) = (f a).map (Prod.mk a) ++ tagged f xs := by
      simp [tagged]
    rw [eq,List.filterMap_append,ih hxs]
    by_cases e : a = i
    · subst a
      simp [ha,List.filterMap_map,Function.comp_def,select]
    · have empty : ((f a).map (Prod.mk a)).filterMap (select i) = [] := by
        generalize f a = ys
        induction ys with
        | nil => rfl
        | cons y ys hy => simp [select,e,hy]
      simp [empty,Ne.symm e]

/-- The mapping, loading and serialization come from the runtime. prepare
checks the decoded SLBC equations, ports, Twist reads, byte permissions
and each instruction locally. It does not check continuation balance. -/
structure Checked (x : Invocation) : Prop where
  mapped : Path.Mapped x.job.env.features
  load : Svm.Elf.load (Svm.Elf.configFor x.job.env.features false) x.key.elf = .ok x.job.loaded
  valid : x.job.loaded.valid x.job.env.features false = true
  ser : Svm.serializeParameters (.ofFeatures x.job.env.features) x.job.txn x.job.ix false =
    .ok x.job.sr
  windows : x.data.accounts.size ≤ 130
  localRows : prepare x.job x.key x.data = some x.cuts

structure TrjittSlabBatch {n : Nat} (xs : Fin n → Invocation) : Prop where
  nonempty : 0 < n
  rows : ∀ i, Checked (xs i)
  links : (tagged (fun i => (xs i).send) (List.finRange n)).Perm
    (tagged (fun i => (xs i).recv) (List.finRange n))

variable {n : Nat} {xs : Fin n → Invocation}

/-- Assembly is possible for any mixture of receiver-accepted lanes,
including different deployments and repeated calls to the same ELF. -/
theorem pack (nonempty : 0 < n) (rows : ∀ i, Checked (xs i))
    (balanced : ∀ i, (xs i).send.Perm (xs i).recv) : TrjittSlabBatch xs := by
  refine ⟨nonempty,rows,?_⟩
  suffices h : ∀ ids : List (Fin n),
      (tagged (fun i => (xs i).send) ids).Perm
        (tagged (fun i => (xs i).recv) ids) from h _
  intro ids
  induction ids with
  | nil => exact .nil
  | cons a as ih =>
    exact ((balanced a).map (Prod.mk a)).append ih

theorem repeat_invocation {x : Invocation} (row : Checked x) (balance : x.send.Perm x.recv)
    {k : Nat} (positive : 0 < k) :
    TrjittSlabBatch (fun _ : Fin k => x) :=
  pack positive (fun _ => row) (fun _ => balance)

#tooth tags_preserve_multiplicity :
    ([(0, [1]),(1,[1])] : List (Nat × Port)).Perm [(1,[1]),(0,[1])] ∧
    ¬ ([(0, [1]),(1,[1])] : List (Nat × Port)).Perm [(0,[1]),(0,[1])] := by
  constructor
  · exact List.Perm.swap _ _ []
  · intro h
    have bad := h.mem_iff.mp (show (1,[1]) ∈ ([(0,[1]),(1,[1])] : List (Nat × Port)) by simp)
    simp at bad

theorem accepted (sat : TrjittSlabBatch xs) (i : Fin n) :
    AcceptedBookProof (xs i).job (xs i).key (xs i).data (xs i).cuts := by
  have h := sat.rows i
  refine ⟨prepare_sound h.mapped h.load h.valid h.ser h.localRows, ?_⟩
  have e := sat.links.filterMap (select i)
  rw [project _ i _ (List.nodup_finRange _),project _ i _ (List.nodup_finRange _),
    ite_eq_left (List.mem_finRange i),ite_eq_left (List.mem_finRange i)] at e
  exact e

#tooth cannot_swap_entry_register :
    ∀ {m : Nat} {ys : Fin m → Invocation} (i : Fin m),
      (ys i).data.initialR2 ≠ (ys i).job.start.getReg 2 → ¬ TrjittSlabBatch ys := by
  intro m ys i bad sat
  exact bad (accepted sat i).runtime.arg

#tooth cannot_swap_equal_ports_across_invocations :
    ¬ ([(0, [1]), (1, [2])] : List (Nat × Port)).Perm [(0, [2]), (1, [1])] := by
  intro h
  have := h.subset List.mem_cons_self
  simp at this

/-- Local transitions on the optimized IR. A fused op consumes the full
span even when its target jumps over part of the original text. -/
inductive Steps (p : PackedIrProg) (sys : SyscallHandler) :
    Nat → PackedIrState → VmState → Prop where
  | done {a z} (step : stepPackedIr p sys a = .halt .ok z) : Steps p sys 1 a z
  | lastSpan {a z k short} (step : stepPackedIr p sys a = .haltSpan k .ok z short) :
      Steps p sys (k+1) a z
  | next {a b z fuel} (step : stepPackedIr p sys a = .cont b) (tail : Steps p sys fuel b z) :
      Steps p sys (fuel+1) a z
  | span {a b z k short fuel} (step : stepPackedIr p sys a = .contSpan k b short)
      (tail : Steps p sys fuel b z) : Steps p sys (fuel+k+1) a z

theorem Steps.run {p : PackedIrProg} {sys : SyscallHandler} {fuel a z}
    (h : Steps p sys fuel a z) :
    packedSemantics.runState p sys fuel a = .halt .ok z := by
  induction h with
  | done step => rw [PackedSemantics.runState]; simp [packedSemantics,step]
  | lastSpan step => rw [PackedSemantics.runState]; simp [packedSemantics,step]
  | next step _ ih =>
    rw [PackedSemantics.runState]
    simp only [packedSemantics,step] at ih ⊢
    exact ih
  | span step _ ih =>
    rw [PackedSemantics.runState]
    simp only [packedSemantics,step, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at ih ⊢
    exact ih

#assert_std_axioms pack repeat_invocation tags_preserve_multiplicity project accepted cannot_swap_entry_register
  cannot_swap_equal_ports_across_invocations Steps.run
end SolanaLift.TrjittBatch
