-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Refine.Records
import SolanaLift.SolanaSquaredSbpfEvidence

/-!
# Read the changed records of an aligned, copied sBPF input

Each first occurrence has a header and data cut out of the output buffer.
A repeat consumes eight bytes and makes no write. Permissions refer to the
instruction's actual account and program, before any owner change.
-/

namespace SolanaLift.SolanaSquared.SbpfGeneral

open Svm SolanaLift.Refine
open SolanaLift.SolanaSquared.SbpfEvidence (m_run_acctOf m_run_get m_run_upd m_run_pure)

set_option autoImplicit false

structure Patch where
  ia : InstrAccount
  old : Account
  lamports : Nat
  data : ByteArray
  owner : Pubkey

namespace Patch

variable (x : Patch) (t : TxnCtx)

def paid : Account := { x.old with lamports := x.lamports }
def copied : Account := { x.paid with data := x.data }
def account : Account := { x.copied with owner := x.owner }

def pay := t.setAccount x.ia.indexInTxn x.paid
def resize := t.resizeDelta + ((x.data.size : Int) - x.old.data.size)
def copy := ({ x.pay t with resizeDelta := x.resize t } : TxnCtx).setAccount x.ia.indexInTxn x.copied
def applyTo := (x.copy t).setAccount x.ia.indexInTxn x.account

def next (base : Nat) :=
  base + AlignedRecord.dataOff + (maxPermittedDataIncrease + x.old.data.size +
    (Serialize.alignUp x.old.data.size bpfAlignOfU128 - x.old.data.size)) + AlignedRecord.rentEpochSize

structure AtBytes (buf : ByteArray) (base : Nat) : Prop where
  lam : loadLE buf (base + AlignedRecord.lamportsOff) 8 = x.lamports
  len : loadLE buf (base + AlignedRecord.dataLenOff) 8 = x.data.size
  fits : base + AlignedRecord.dataOff + x.data.size ≤ buf.size
  body : buf.extract (base + AlignedRecord.dataOff) (base + AlignedRecord.dataOff + x.data.size) = x.data
  owner : buf.extract (base + AlignedRecord.ownerOff) (base + AlignedRecord.ownerOff + 32) = x.owner.bytes

structure Permitted (instr : InstrInfo) (i : Nat) : Prop where
  position : instr.accounts[i]? = some x.ia
  initial : t.accounts[x.ia.indexInTxn]? = some x.old
  writable : x.lamports ≠ x.old.lamports → x.ia.isWritable = true
  debit : x.lamports < x.old.lamports → t.programKey? instr = some x.old.owner
  growth : x.data.size - x.old.data.size ≤ maxPermittedDataIncrease
  limit : x.data.size ≤ maxPermittedDataLength
  data : x.data ≠ x.old.data → x.ia.isWritable = true ∧
    t.programKey? instr = some x.old.owner ∧ x.resize t ≤ maxAccountDataAllocsPerTxn
  assign : x.old.owner ≠ x.owner → x.ia.isWritable = true ∧
    t.programKey? instr = some x.old.owner ∧ x.data.data.any (· ≠ 0) = false

variable {x t} {instr : InstrInfo} {i : Nat}

theorem Permitted.paid_at (h : x.Permitted t instr i) :
    (x.pay t).accounts[x.ia.indexInTxn]? = some x.paid := by
  rw [pay, setAccount_get _ h.initial, if_pos rfl]

theorem Permitted.copied_at (h : x.Permitted t instr i) :
    (x.copy t).accounts[x.ia.indexInTxn]? = some x.copied := by
  have atPaid : ({ x.pay t with resizeDelta := x.resize t } : TxnCtx).accounts[x.ia.indexInTxn]? =
      some x.paid := h.paid_at
  rw [copy, setAccount_get _ atPaid, if_pos rfl]

theorem Permitted.written (h : x.Permitted t instr i) (k : Nat) :
    (x.applyTo t).accounts[k]? = if x.ia.indexInTxn = k then some x.account else t.accounts[k]? := by
  have atPaid : ({ x.pay t with resizeDelta := x.resize t } : TxnCtx).accounts[x.ia.indexInTxn]? =
      some x.paid := h.paid_at
  rw [applyTo, setAccount_get _ h.copied_at, copy, setAccount_get _ atPaid]
  change (if _ then _ else if _ then _ else (x.pay t).accounts[k]?) = _
  rw [pay, setAccount_get _ h.initial]
  split <;> rfl

private theorem pay_ok (h : x.Permitted t instr i) :
    ((if x.lamports ≠ x.old.lamports then Deserialize.upd (·.setLamports instr i x.lamports)
      else pure ()).run).run t = (.ok (), x.pay t) := by
  split
  · rename_i ne
    have enough : (!t.isOwnedByCurrentProgram instr i && decide (x.lamports < x.old.lamports)) = false := by
      by_cases lt : x.lamports < x.old.lamports
      · simp [TxnCtx.isOwnedByCurrentProgram, instrAcct_of h.position h.initial, h.debit lt]
      · simp [lt]
    apply m_run_upd
    simp [TxnCtx.setLamports, instrAcct_of h.position h.initial, enough, TxnCtx.isWritableIdx,
      h.position, h.writable ne, Ne.symm ne, pay, paid, pure, Except.pure]
  · rename_i same
    have eq := Decidable.not_not.mp same
    have keep : x.pay t = t := by
      unfold pay paid
      rw [eq]
      exact setAccount_self h.initial
    rw [keep]; rfl

private theorem assign_ok (h : x.Permitted t instr i) :
    ((if x.copied.owner ≠ x.owner then Deserialize.upd (·.setOwner instr i x.owner)
      else pure ()).run).run (x.copy t) = (.ok (), x.applyTo t) := by
  split
  · rename_i ne
    obtain ⟨wr, prog, empty⟩ := h.assign ne
    have key : (x.copy t).programKey? instr = some x.copied.owner := prog
    have clear : x.copied.data.data.any (· ≠ 0) = false := empty
    apply m_run_upd
    simp only [TxnCtx.setOwner, instrAcct_of h.position h.copied_at, clear]
    simp [TxnCtx.isOwnedByCurrentProgram, instrAcct_of h.position h.copied_at,
      key, TxnCtx.isWritableIdx, h.position, wr, ne, applyTo, account, pure, Except.pure]
  · rename_i same
    have eq := Decidable.not_not.mp same
    have keep : x.applyTo t = x.copy t := by
      unfold applyTo account
      rw [← eq]
      exact setAccount_self h.copied_at
    rw [keep]; rfl

private theorem may_copy (h : x.Permitted t instr i) (diff : x.data ≠ x.old.data) :
    (x.pay t).canDataBeResized instr i x.data.size = .ok () := by
  obtain ⟨wr, key, limit⟩ := h.data diff
  have changeable : (x.pay t).canDataBeChanged instr i = .ok () := by
    have pk : (x.pay t).programKey? instr = some x.paid.owner := key
    simp [TxnCtx.canDataBeChanged, TxnCtx.instrAccount?, h.position, h.paid_at, pk, wr]
  have allowed : (x.pay t).resizeDelta + ((x.data.size : Int) - x.paid.data.size) ≤
      maxAccountDataAllocsPerTxn := limit
  simp only [TxnCtx.canDataBeResized, instrAcct_of h.position h.paid_at, Nat.not_lt.mpr h.limit,
    Int.not_lt.mpr allowed, ↓reduceIte, changeable]

private theorem copy_ok (h : x.Permitted t instr i)
    (can : (x.pay t).canDataBeResized instr i x.data.size = .ok ()) :
    ((Deserialize.upd (·.setDataFromSlice instr i x.data)).run).run (x.pay t) = (.ok (), x.copy t) := by
  apply m_run_upd
  simp only [TxnCtx.setDataFromSlice, bind, Except.bind, can, instrAcct_of h.position h.paid_at,
    pure, Except.pure]
  rfl

private theorem after_if {α : Type} {b : Prop} [Decidable b] {act : Deserialize.M Unit}
    {s u : TxnCtx} (ok : (if b then act else pure ()).run.run s = (.ok (), u))
    (next : Deserialize.M α) :
    (if b then act >>= fun _ => next else next).run.run s = next.run.run u := by
  by_cases h : b
  · rw [ite_eq_left h] at ok ⊢
    exact M_bind_ok _ _ ok
  · rw [ite_eq_right h] at ok ⊢
    change ((.ok () : Except InstrError Unit), s) = (.ok (), u) at ok
    rw [(Prod.mk.inj ok).2]

set_option maxHeartbeats 1600000 in
theorem step {cfg : SerializeCfg} (legacy : cfg.vasAdjust = false) {lens : Array Nat}
    {buf : ByteArray} {base : Nat} {seen : Array Nat}
    (h : x.Permitted t instr i) (bytes : x.AtBytes buf base)
    (fresh : seen.contains x.ia.indexInTxn = false) (len : lens.getD i 0 = x.old.data.size) :
    (Deserialize.abiV1Step cfg instr lens buf i (base, seen)).run.run t =
      (.ok (.yield (x.next base, seen.push x.ia.indexInTxn)), x.applyTo t) := by
  have ia : instr.accounts.getD i default = x.ia := by
    rw [Array.getD_eq_getD_getElem?, h.position]; rfl
  have growth : ¬ (x.data.size - x.old.data.size > maxPermittedDataIncrease ∨
      x.data.size > maxPermittedDataLength) := not_or.mpr ⟨Nat.not_lt.mpr h.growth, Nat.not_lt.mpr h.limit⟩
  unfold Deserialize.abiV1Step
  simp only [ia, fresh, Bool.false_eq_true, ↓reduceIte, Deserialize.u64At, bytes.lam,
    bytes.len, len, growth, bytes.body, legacy, Bool.not_false, Nat.not_lt.mpr bytes.fits,
    Bool.false_and, bytes.owner, ofBytes_bytes]
  rw [M_bind_ok _ _ (m_run_acctOf instr i t (instrAcct_of h.position h.initial))]
  try dsimp only
  first | rw [M_bind_ok _ _ (pay_ok h)] | rw [after_if (pay_ok h)]
  try dsimp only
  rw [M_bind_ok _ _ (m_run_acctOf instr i _ (instrAcct_of h.position h.paid_at))]
  try dsimp only
  rw [M_bind_ok _ _ (m_run_get _)]
  try dsimp only
  cases can : (x.pay t).canDataBeResized instr i x.data.size with
  | ok u =>
    cases u
    rw [M_bind_ok _ _ (copy_ok h can)]
    try dsimp only
    rw [M_bind_ok _ _ (m_run_acctOf instr i _ (instrAcct_of h.position h.copied_at))]
    try dsimp only
    first | rw [M_bind_ok _ _ (assign_ok h)] | rw [after_if (assign_ok h)]
    rfl
  | error err =>
    have eq : x.data = x.old.data := by
      apply Classical.byContradiction
      intro diff
      rw [may_copy h diff] at can
      cases can
    have same : x.copy t = x.pay t := by
      have resizeEq : x.resize t = (x.pay t).resizeDelta := by
        change t.resizeDelta + ((x.data.size : Int) - x.old.data.size) = t.resizeDelta
        rw [eq]; omega
      have cp : x.copied = x.paid := by unfold copied; rw [eq]; rfl
      unfold copy
      rw [resizeEq, cp]
      exact setAccount_self h.paid_at
    have body : x.paid.data = x.data := eq.symm
    simp only [body, ne_eq, not_true_eq_false, or_self, ↓reduceIte]
    rw [← same]
    rw [M_bind_ok _ _ (m_run_acctOf instr i _ (instrAcct_of h.position h.copied_at))]
    try dsimp only
    first | rw [M_bind_ok _ _ (assign_ok h)] | rw [after_if (assign_ok h)]
    rfl

end Patch

/-- One record is either a checked write or an eight-byte repeat. -/
inductive Record (entry : TxnCtx) (instr : InstrInfo) (buf : ByteArray) (i : Nat) :
    Nat × Array Nat → TxnCtx → Nat × Array Nat → TxnCtx → Prop where
  | first {x : Patch} {base : Nat} {seen : Array Nat} {t : TxnCtx}
      (allow : x.Permitted t instr i) (bytes : x.AtBytes buf base)
      (fresh : seen.contains x.ia.indexInTxn = false)
      (len : legacyPreLen entry instr i = x.old.data.size) :
      Record entry instr buf i (base, seen) t (x.next base, seen.push x.ia.indexInTxn) (x.applyTo t)
  | again {base : Nat} {seen : Array Nat} {t : TxnCtx}
      (repeat_ : seen.contains (idxOf instr i) = true) :
      Record entry instr buf i (base, seen) t (base + AlignedRecord.duplicateSize, seen) t

structure Walk (entry : TxnCtx) (instr : InstrInfo) (buf : ByteArray) where
  cursor : Nat → Nat × Array Nat
  table : Nat → TxnCtx
  start : cursor 0 = (8, #[])
  initial : table 0 = entry
  records : ∀ i, i < instr.accounts.size →
    Record entry instr buf i (cursor i) (table i) (cursor (i+1)) (table (i+1))

variable {t : TxnCtx} {instr : InstrInfo} {buf : ByteArray} {cfg : SerializeCfg} {lens : Array Nat}

def Walk.result (w : Walk t instr buf) : TxnCtx := w.table instr.accounts.size

theorem Walk.deserialize (w : Walk t instr buf) (legacy : cfg.vasAdjust = false)
    (pre : ∀ i, i < instr.accounts.size → lens.getD i 0 = legacyPreLen t instr i) :
    deserializeParameters cfg t instr false lens buf = (.ok (), w.result) := by
  have step (i : Nat) (hi : i < instr.accounts.size) :
      (Deserialize.abiV1Step cfg instr lens buf i (w.cursor i)).run.run (w.table i) =
        (.ok (.yield (w.cursor (i+1))), w.table (i+1)) := by
    have one {a s b s'} (rec_ : Record t instr buf i a s b s') :
        (Deserialize.abiV1Step cfg instr lens buf i a).run.run s = (.ok (.yield b), s') := by
      cases rec_ with
      | first allow bytes fresh len => exact Patch.step legacy allow bytes fresh ((pre i hi).trans len)
      | again seen =>
        unfold idxOf at seen
        simp only [Deserialize.abiV1Step, seen, ↓reduceIte]
        rfl
    exact one (w.records i hi)
  obtain ⟨st, t', loop, _, ht'⟩ := forIn_M
    (fun i (st : Nat × Array Nat) s => st = w.cursor i ∧ s = w.table i)
    (Deserialize.abiV1Step cfg instr lens buf) instr.accounts.size
    (by
      rintro i _ _ hi ⟨rfl, rfl⟩
      exact ⟨_, _, step i hi, rfl, rfl⟩)
    instr.accounts.size 0 (8, #[]) t (by omega) ⟨w.start.symm, w.initial.symm⟩
  unfold deserializeParameters
  simp only [Bool.false_eq_true, ite_false]
  unfold Deserialize.abiV1
  rw [Std.Legacy.Range.forIn_eq_forIn_range',
    show List.range' ([0:instr.accounts.size] : Std.Legacy.Range).start
        ([0:instr.accounts.size] : Std.Legacy.Range).size ([0:instr.accounts.size] : Std.Legacy.Range).step =
        List.range' 0 instr.accounts.size 1 by simp [Std.Legacy.Range.size],
    M_bind_ok _ _ loop, ht', Nat.zero_add]
  rfl

#assert_std_axioms Patch.Permitted.written Patch.step Walk.deserialize

end SolanaLift.SolanaSquared.SbpfGeneral
