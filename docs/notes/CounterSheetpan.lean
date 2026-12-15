import CounterContinuity
import PanZk.Zkvm.SheetpanStepSound

/-!
# Projecting a Sheetpan receipt chain to the guarded four-word counter

This file links the actual receipt step relation to the arithmetic
saturation theorem. The conditional cryptographic statement keeps both
exceptional outcomes from the underlying IVC extraction theorem. It uses
its `SheetpanStepSystem`, including the step contract, and assumes the caller
authenticates the genesis and terminal chain states.

With PanZk.Zkvm.SheetpanStepSound built, run from `panzk/lean`:

    d=$(mktemp -d)
    root=../../docs/notes
    export LEAN_PATH="$d:$(lake env printenv LEAN_PATH)"
    lean -j2 -R "$root" -o "$d/RecursiveContinuity.olean" "$root/RecursiveContinuity.lean"
    lean -j2 -R "$root" -o "$d/CounterContinuity.olean" "$root/CounterContinuity.lean"
    lean -j2 -R "$root" "$root/CounterSheetpan.lean"

The pins match the counter projection in `dsig-sheetpan/src/counter.rs`.
The proof starts at the decoded nullifiers. Linking Rust's step VK,
authenticated 40-word openings, and byte codec to this model remains
an implementation assumption. The scope fixes the caller's VK, asset
`FPCTR001`, anchor era zero and the genesis root. Only the rank fields
participate in the arithmetic proof below.
-/

namespace CounterContinuity.Sheetpan
open RecursiveContinuity
open PanZk.Zkvm.StraightlineIvcReduction
open PanZk.Zkvm.SheetpanStepSound
open Dsig.Spine.SheetpanReceiptSlabEmit
open Dsig.Spine

set_option autoImplicit false

theorem batch_ascends {asset era : Word} {start : ReceiptChainState} {rs : List BushelReceipt}
    (ok : ReceiptBatchOk asset era start rs) :
    Ascends start.lastNullifier (rs.map BushelReceipt.nullifier)
      (rs.foldl chainAbsorb start).lastNullifier := by
  induction rs generalizing start with
  | nil => exact .nil
  | cons r rs ih =>
    obtain ⟨hr, hrest⟩ := ok
    exact .cons hr.1 (ih hrest)

theorem step_ascends {prev next : ReceiptChainState}
    (ok : receiptStepOk 64 prev next = true) :
    ∃ slots, slots.length = 64 ∧ Ascends prev.lastNullifier slots next.lastNullifier := by
  obtain ⟨asset, era, rs, size, valid, last⟩ := (receiptStepOk_iff _ _ _).mp ok
  subst next
  exact ⟨rs.map BushelReceipt.nullifier, by rw [List.length_map, size], batch_ascends valid⟩

theorem chain_ascends {g cur : ReceiptChainState} {tail : List ReceiptChainState}
    (ok : ChainOk (receiptStepOk 64) (g :: tail))
    (last : (g :: tail).getLast? = some cur) :
    ∃ slots, slots.length = 64 * tail.length ∧
      Ascends g.lastNullifier slots cur.lastNullifier := by
  induction tail generalizing g with
  | nil =>
    simp at last
    subst cur
    exact ⟨[], rfl, .nil⟩
  | cons b tail ih =>
    obtain ⟨step, rest⟩ := ok
    obtain ⟨xs, nx, ax⟩ := step_ascends step
    obtain ⟨ys, ny, ay⟩ := ih (g := b) rest (by simpa using last)
    exact ⟨xs ++ ys, by rw [List.length_append, nx, ny, List.length_cons]; omega, ax.join ay⟩

/-- The step height is zero-based, with exactly 64 slots per edge. -/
theorem trajectory_of_valid {g cur : ReceiptChainState} {ss : List ReceiptChainState}
    {s : State} {n : Nat} (pos : 0 < n) (cap : n ≤ 2^20)
    (genesis : g.lastNullifier = packed s 0)
    (terminal : cur.lastNullifier = packed s (64*n))
    (valid : ValidChain (receiptStepOk 64) g cur (n-1) ss) :
    ∃ slots, Trajectory s n slots := by
  obtain ⟨size, first, last, ok⟩ := valid
  cases ss with
  | nil => simp at first
  | cons h tail =>
    simp at first
    subst h
    obtain ⟨slots, len, asc⟩ := chain_ascends ok last
    rw [genesis, terminal] at asc
    rw [List.length_cons] at size
    exact ⟨slots, pos, cap, by omega, asc⟩

/-- Every actual state of any extracted chain has the exact rank.
This quantifies over the intermediate chain states of the supplied list. -/
theorem rank_at {g cur : ReceiptChainState} {tail : List ReceiptChainState}
    (ok : ChainOk (receiptStepOk 64) (g :: tail))
    (last : (g :: tail).getLast? = some cur)
    (tight : cur.lastNullifier.toNat = g.lastNullifier.toNat + 64 * tail.length) :
    ∀ i (hi : i < (g :: tail).length),
      (g :: tail)[i].lastNullifier.toNat = g.lastNullifier.toNat + 64 * i := by
  induction tail generalizing g with
  | nil =>
    intro i hi
    simp at hi
    subst i
    simp
  | cons b tail ih =>
    obtain ⟨step, rest⟩ := ok
    obtain ⟨xs, nx, ax⟩ := step_ascends step
    have last' : (b :: tail).getLast? = some cur := by simpa using last
    obtain ⟨ys, ny, ay⟩ := chain_ascends rest last'
    have h₁ := ax.lower
    have h₂ := ay.lower
    rw [List.length_cons] at tight
    have h := ih rest last' (by omega)
    intro i hi
    cases i with
    | zero => simp
    | succ i =>
      rw [List.getElem_cons_succ, h]
      omega

theorem projected_boundaries {g cur : ReceiptChainState} {ss : List ReceiptChainState}
    {s : State} {n : Nat} (pos : 0 < n) (cap : n ≤ 2^20)
    (genesis : g.lastNullifier = packed s 0)
    (terminal : cur.lastNullifier = packed s (64*n))
    (safe : s.x.toNat + n < 2^64)
    (valid : ValidChain (receiptStepOk 64) g cur (n-1) ss) :
    ∀ i (hi : i < ss.length), ss[i].lastNullifier = packed s (64*i) ∧
      Advances i s (project ss[i].lastNullifier) := by
  obtain ⟨slots, tr⟩ := trajectory_of_valid pos cap genesis terminal valid
  obtain ⟨size, first, last, ok⟩ := valid
  cases ss with
  | nil => simp at first
  | cons h tail =>
    simp at first
    subst h
    rw [List.length_cons] at size
    have tight : cur.lastNullifier.toNat = g.lastNullifier.toNat + 64 * tail.length := by
      rw [genesis, terminal, packed_exact s (by omega : 64*n < 2^64),
          packed_exact s (by decide : 0 < 2^64)]
      omega
    intro i hi
    have rank := rank_at ok last tight i hi
    rw [List.length_cons] at hi
    have eq : (g :: tail)[i].lastNullifier = packed s (64*i) := by
      rw [BitVec.toNat_eq, rank, genesis, packed_exact s (by omega : 64*i < 2^64),
          packed_exact s (by decide : 0 < 2^64)]
      omega
    have endpoint := (tr.at_block safe i (by omega)).2.2
    rw [tr.at_slot _ (by omega)] at endpoint
    exact ⟨eq, eq.symm ▸ endpoint⟩

/-- Every decoded 64th slot yields the corresponding guarded counter
state. The two cryptographic exceptions are exactly those of
`receipt_ivc_knowledge_sound`. An accepted transaction count, tag or
object proof is a distinct obligation from the counter history. -/
theorem counter_ivc_knowledge_sound {D : Type} [DecidableEq D]
    (sys : SheetpanStepSystem ReceiptChainState D) (hsys : sys.stepOk = receiptStepOk 64)
    (Xof : List Nat → D) (log : List (FramedXofQuery ReceiptChainState D × D))
    (hcons : LogConsistentWithXof Xof log)
    (coin : SheetpanCoin) (vk : D) (g cur : ReceiptChainState) (n : Nat) (root : D)
    (s t : State) (pos : 0 < n) (cap : n ≤ 2^20)
    (genesis : g.lastNullifier = packed s 0)
    (terminal : cur.lastNullifier = packed s (64*n))
    (safe : s.x.toNat + n < 2^64) (endpin : boundary s n = t)
    (hacc : sheetpanAccepts sys coin vk g cur (n-1) root) :
    ((∃ ss, ValidChain (receiptStepOk 64) g cur (n-1) ss ∧
       ∀ i (hi : i < ss.length), ss[i].lastNullifier = packed s (64*i) ∧
         Advances i s (project ss[i].lastNullifier)) ∧
      (∃ slots, Trajectory s n slots) ∧ Run Step n s t) ∨
    Nonempty (FramedXofCollision Xof) ∨
    ∃ k c r, k ≤ n-1 ∧ sheetpanRbrBad sys log coin vk g k c r := by
  rcases receipt_ivc_knowledge_sound 64 sys hsys Xof log hcons coin vk g cur (n-1) root hacc with
    ⟨ss, chain⟩ | exception
  · obtain ⟨slots, tr⟩ := trajectory_of_valid pos cap genesis terminal chain
    obtain ⟨ini, ord⟩ := unpack s (by omega : 64*n < 2^64)
    have endproj : project (packed s (64*n)) = t := by
      rw [project, ini, ord, Nat.mul_div_cancel_left _ (by decide)]
      exact endpin
    exact Or.inl ⟨⟨ss, chain, projected_boundaries pos cap genesis terminal safe chain⟩,
      ⟨slots, tr⟩, tr.history safe endproj⟩
  · exact Or.inr exception

#assert_std_axioms history_exact
#assert_std_axioms unroll_exact
#assert_std_axioms Trajectory.at_slot
#assert_std_axioms projected_boundaries
#assert_std_axioms counter_ivc_knowledge_sound

end CounterContinuity.Sheetpan
