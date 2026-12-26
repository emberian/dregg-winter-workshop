-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import SolanaLift.LastProof.MultiCall
import SolanaLift.LastProof.CallReturn

/-!
# Successive machine runs of one verifier image

The recorded inputs are successful machine executions. The frame conditions
concern the concrete parser and account layout, the caller's saved call byte,
and the bytes visible across transaction boundaries. A continuation reads
the previous machine's output, including the status. Its required value and
the equality of the restored heap follow from the emitted instructions.
-/

namespace SolanaLift.LastProof
open Trjitt Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace MachineCalls

structure Image (p : Plan) (cap : ByteArray) where
  out : Assembled
  plan : MultiPlan p
  size : ((verifier p cap).functions[0]!).len ≤ 32767
  assembled : assemble (verifier p cap).functions (verifier p cap).data = .ok out

structure Call (out : Assembled) where
  vm : VmState
  entry : St
  final : VmState
  fuel : Nat
  rel : VRel vm entry
  pc : vm.pc = 0
  fresh : vm.frames = #[]
  ran : runFuel out.prog (Refine.asmHandler (.ofProgram out.prog)) fuel vm = .halt .ok final

variable {p : Plan} {cap : ByteArray} (a : Image p cap)

structure Request (x : Call a.out) (i : Nat) (l : List Step) : Prop where
  parse : ParserFrame (verifier p cap).functions (circuitName p cap) (savedSize p cap) (pieceCodes p cap)
    (.all ((lastPiece p cap).map Step.code)) i x.entry
  index : ((pieceCodes p cap).map Prod.fst ++ [.all ((lastPiece p cap).map Step.code)])[i]? =
    some (.all (l.map Step.code))
  fits : callByte i < 2^31

def Visit (x : Call a.out) (i : Nat) (l : List Step) (s u v t : St) : Prop :=
  Located (verifier p cap).functions (circuitName p cap) (pieceCodes p cap)
    i (.all (l.map Step.code)) x.entry s u v t

theorem visit {x : Call a.out} {i : Nat} {l : List Step} (h : Request a x i l) :
    ∃ s u v t, Visit a x i l s u v t ∧ (Called i t → t.mem = memOf x.final.mem) :=
  verifier_selected_mem p cap a.plan a.size a.assembled x.rel x.pc x.fresh x.ran h.parse h.index h.fits

/-- The runtime carries the actual output account. It can move to a different
guest address in the following call. No heap equality is required here. -/
structure Saved (n : Nat) (v : St) (out : GuestMem) (next : St) : Prop where
  fits : n < 2^31
  lo : input ≤ (statePtr v).toNat
  hi : (statePtr v).toNat + stateBytes statementBytes n ≤ 2^64
  bytes : ∀ k, k < stateBytes statementBytes n →
    (memOf out).byte (statePtr v + adr k) = next.mem.byte (next.reg r9 + adr k)

private theorem Saved.frame {n : Nat} {v t next : St} {out : GuestMem}
    (h : Saved n v out next) (eq : t.mem = memOf out) : CutFrame n v t next :=
  ⟨h.fits, h.lo, h.hi, by rw [eq]; exact h.bytes⟩

/-- The observations apply to the selected positions reached from this
particular machine entry. The final receipt is read from its exit memory.
The list of machine calls has exactly one more element than the list of cuts. -/
inductive Runs (I state : Bytes) (base : UInt64) :
    List (Call a.out) → List (List Step × Nat) → VSt → Nat → (St → St → Prop) → Prop where
  | finish {x i σ} {prior : St → St → Prop}
    (req : Request a x i (lastPiece p cap))
    (out : (memOf x.final.mem).byte = state)
    (layout : input ≤ base.toNat ∧ base.toNat + savedAt statementBytes ≤ 2^64 ∧
      statementAt + statementBytes ≤ base.toNat)
    (obs : ∀ s u v t, Visit a x i (lastPiece p cap) s u v t →
      Called i t ∧ prior s u ∧ CallLayout I state base i s v ∧
      SliceReads (envOf p cap false) I u.mem.byte σ (lastPiece p cap) ∧ statePtr v = base ∧
      ∀ j, j < statementWords → get64 v.mem.byte (adr (statementAt + 8*j)) = get64 I (adr (statementAt + 8*j))) :
    Runs I state base [x] [] σ i prior
  | more {x i j σ l count tail rest} {prior : St → St → Prop}
    (req : Request a x i l)
    (writeFits : callByte (i+1) < 2^31) (readFits : callByte (j+1) < 2^31)
    (obs : ∀ s u v t, Visit a x i l s u v t →
      Called i t ∧ prior s u ∧ CallLayout I state base i s v ∧
      SliceReads (envOf p cap false) I u.mem.byte σ l)
    (later : ∀ s u v t, Visit a x i l s u v t →
      Runs I state base tail rest (runV (envOf p cap false) I l σ) (j+1) (fun next u' =>
        Saved count v x.final.mem next ∧
        ∀ b z, (runV (envOf p cap false) I l σ).elts b = some z → input ≤ b →
          ∀ k : Nat, k < 24 → u'.mem.byte (adr (b+k)) = v.mem.byte (adr (b+k)))) :
    Runs I state base (x :: tail) ((l, count) :: rest) σ i prior

variable {a} {I state : Bytes} {base : UInt64} {calls : List (Call a.out)}

/-- Copying an otherwise valid prefix to a second state account does
not meet the serialization observations of consecutive calls. -/
theorem same_accounts {i j : Nat} {s v s' v' : St}
    (h : CallLayout I state base i s v) (h' : CallLayout I state base j s' v') :
    bytesAt s.mem.byte (s.reg r9 - 80) 32 = bytesAt s'.mem.byte (s'.reg r9 - 80) 32 ∧
    bytesAt s.mem.byte (s.reg r9 - 48) 32 = bytesAt s'.mem.byte (s'.reg r9 - 48) 32 ∧
    bytesAt s.mem.byte (adr (input + 16)) 32 = bytesAt s'.mem.byte (adr (input + 16)) 32 :=
  ⟨h.stateAddress.trans h'.stateAddress.symm, h.owner.trans h'.owner.symm,
    h.proofAddress.trans h'.proofAddress.symm⟩

theorem Runs.emitted {xs : List (List Step × Nat)} {σ : VSt} {i : Nat} {prior : St → St → Prop}
    (h : Runs a I state base calls xs σ i prior) :
    ∃ s u, prior s u ∧ EmittedCalls (envOf p cap false) (verifier p cap).functions
      (circuitName p cap) (pieceCodes p cap) I state base (lastPiece p cap) xs σ i s u := by
  induction h with
  | finish req out layout obs =>
    obtain ⟨s, u, v, t, loc, eq⟩ := visit a req
    obtain ⟨called, before, accounts, reads, ptr, words⟩ := obs s u v t loc
    have selected := loc.selected
    generalize lastPiece p cap = last at selected reads ⊢
    generalize envOf p cap false = E at reads ⊢
    exact ⟨s, u, before, .finish selected accounts reads layout ptr (by rw [eq called, out]) words⟩
  | more req writeFits readFits obs _ ih =>
    obtain ⟨s, u, v, t, loc, eq⟩ := visit a req
    obtain ⟨called, before, accounts, reads⟩ := obs s u v t loc
    obtain ⟨s', u', ⟨save, known⟩, tail⟩ := ih s u v t loc
    generalize envOf p cap false = E at reads known tail ⊢
    exact ⟨s, u, before, .next loc.selected accounts reads writeFits readFits (save.frame (eq called)) known tail⟩

def Recorded (a : Image p cap) (calls : List (Call a.out)) (I state : Bytes) (base : UInt64) : Prop :=
  Runs a I state base calls (pieces p cap) (initV I) 0 (fun _ u => u.mem.byte = I)

/-- Recover an image from a bounded input segment and unchanged backing
memory. Only complete words are loaded. The trailing bytes never require a
read past the end of the input, including when there is no complete word. -/
private theorem input_of_words {M N : Bytes} {start n : Nat}
    (words : ∀ q : Nat, q < n / 8 →
      get64 M (adr (start + 8*q)) = get64 N (adr (start + 8*q)))
    (tail : ∀ k : Nat, k < n % 8 →
      M (adr (start + 8*(n/8) + k)) = N (adr (start + 8*(n/8) + k)))
    (back : ∀ b : UInt64, b.toNat < start ∨ start + n ≤ b.toNat → M b = N b) : M = N := by
  funext b
  by_cases outside : b.toNat < start ∨ start + n ≤ b.toNat
  · exact back b outside
  let q := (b.toNat - start) / 8
  let k := (b.toNat - start) % 8
  have hk : k < 8 := Nat.mod_lt _ (by decide)
  have address : start + 8*q + k = b.toNat := by unfold q k; omega
  have at_ : adr (start + 8*q + k) = b := by rw [address]; exact UInt64.ofNat_toNat
  by_cases full : q < n / 8
  · have e := congrArg (fun v : UInt64 => (v >>> UInt64.ofNat (8*k)).toUInt8) (words q full)
    simpa only [byte_of_get64 _ _ hk, ← UInt64.ofNat_add, at_] using e
  · have last : q = n / 8 := by omega
    rw [last] at at_
    rw [← at_]
    exact tail k (by omega)

/-- Check the finite statement and proof in the first selected body, with
the actual complete-word count and any remaining bytes. The backing-memory
premise applies only outside that segment. Continuations retain the separate
saved-account and restored-prefix obligations of `Runs.more`. -/
theorem recorded_of_words (fits : statementAt + (statementBytes + p.bytes) ≤ 2^64)
    (h : Runs a I state base calls (pieces p cap) (initV I) 0 (fun _ u =>
      (∀ q : Nat, q < (statementBytes + p.bytes) / 8 →
        get64 u.mem.byte (adr (statementAt + 8*q)) = get64 I (adr (statementAt + 8*q))) ∧
      (∀ k : Nat, k < (statementBytes + p.bytes) % 8 →
        u.mem.byte (adr (statementAt + 8*((statementBytes + p.bytes)/8) + k)) =
          I (adr (statementAt + 8*((statementBytes + p.bytes)/8) + k))) ∧
      ∀ b : UInt64, b.toNat < statementAt ∨ statementAt + (statementBytes + p.bytes) ≤ b.toNat → u.mem.byte b = I b)) :
    Recorded a calls I state base ∧ ∀ j : Nat, j < statementBytes + p.bytes →
      (adr (statementAt + j)).toNat = statementAt + j := by
  refine ⟨?_, fun j hj => toNat_adr (by omega)⟩
  unfold Recorded
  generalize pieces p cap = xs at h ⊢
  cases h with
  | finish req out layout obs =>
    refine .finish req out layout ?_
    intro s u v t visit
    obtain ⟨called, ⟨words, tail, back⟩, rest⟩ := obs s u v t visit
    exact ⟨called, input_of_words words tail back, rest⟩
  | more req writeFits readFits obs later =>
    refine .more req writeFits readFits ?_ later
    intro s u v t visit
    obtain ⟨called, ⟨words, tail, back⟩, rest⟩ := obs s u v t visit
    exact ⟨called, input_of_words words tail back, rest⟩

theorem Recorded.receipt (h : Recorded a calls I state base) : Receipt p cap I state base :=
  ⟨a.plan, Runs.emitted h⟩

theorem Recorded.count (h : Recorded a calls I state base) : calls.length = p.cuts.length + 1 := by
  suffices len : ∀ {xs σ i prior} {cs : List (Call a.out)},
      Runs a I state base cs xs σ i prior → cs.length = xs.length + 1 by
    exact (len h).trans (congrArg (· + 1) (pieces_length p cap a.plan))
  intro xs σ i prior cs r
  induction r with
  | finish => rfl
  | more req _ _ _ _ ih =>
    obtain ⟨_, _, _, _, loc, _⟩ := visit a req
    exact congrArg Nat.succ (ih _ _ _ _ loc)

theorem Recorded.checked (h : Recorded a calls I state base) :
    get64 state base = 2 ∧ ∀ j, j < statementWords →
      get64 state (base + adr (saidAt + 8*j)) = get64 I (adr (statementAt + 8*j)) :=
  h.receipt.checked

/-- The same machine trace supplies the complete receipt, its exact number
of calls and the actual state-account status and statement words. -/
theorem Recorded.complete (h : Recorded a calls I state base) :
    Completed p cap I ∧ calls.length = p.cuts.length + 1 ∧ get64 state base = 2 ∧
      ∀ j, j < statementWords → get64 state (base + adr (saidAt + 8*j)) = get64 I (adr (statementAt + 8*j)) :=
  ⟨⟨state, base, h.receipt⟩, h.count, h.checked⟩

/-- Copying another statement's output word into the state account is detectable. -/
#tooth wrong_receipt_word : ∀ j, j < statementWords →
    get64 state (base + adr (saidAt + 8*j)) ≠ get64 I (adr (statementAt + 8*j)) →
    ¬ Recorded a calls I state base := by
  intro j hj different h
  exact different (h.complete.2.2.2 j hj)

attribute [local irreducible] runV mainSteps

theorem Recorded.facts (h : Recorded a calls I state base)
    (K : ∀ st, st.isPart = false → StepOk (envOf p cap false) (verifier p cap).functions st)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok) :
    (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts :=
  by
    have done := h.complete.1
    have hf := done.facts
    generalize mainSteps p cap false = steps at hf ok ⊢
    generalize (verifier p cap).functions = fs at K hf
    exact hf K ok

#assert_std_axioms visit same_accounts Runs.emitted recorded_of_words Recorded.receipt Recorded.count
  Recorded.checked Recorded.complete wrong_receipt_word Recorded.facts
end MachineCalls
end SolanaLift.LastProof
