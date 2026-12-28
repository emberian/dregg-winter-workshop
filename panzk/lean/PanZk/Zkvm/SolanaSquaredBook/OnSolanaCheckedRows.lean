-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3SpanJointSound

/-!
# Read back the checked account writes of a custody span

Region 22 reads twelve cells per record and a separate tail of flag bytes.
The caller knows the base and count. Recover the rows at those addresses
and isolate each write between its actual prefix and suffix of tree puts.
This also checks the raw flag, before any conversion to a Boolean.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.MlDsaBook (arrBytes w64_add)
open PanZk.Zkvm.SolanaSquared.DirectoryWebChild (byteW)

set_option autoImplicit false

namespace Keep

variable {H : Comp} {Q : Asked} {mem : Heap} {p n : Word} {es : List Entry} {a b : Dg}

/-- Read one record per bit. The caller below proves that the entire
packed tail equals these bits encoded as bytes. -/
def readRows (mem : Heap) : Word → List Bool → List Entry
  | _, [] => []
  | p, bit :: bits => ⟨bit, vkRecordAt mem p⟩ :: readRows mem (p + 12#64) bits

theorem readRows_at (mem : Heap) (p : Word) (bits : List Bool) :
    RowsAt mem p (readRows mem p bits) := by
  induction bits generalizing p with
  | nil => trivial
  | cons _ _ ih => exact ⟨rfl, ih _⟩

theorem RowsAt.read (rows : RowsAt mem p es) : readRows mem p (es.map Entry.new) = es := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hd, tl⟩ := rows
    rw [List.map_cons, readRows, ih tl, ← hd]

theorem RowsAt.record (rows : RowsAt mem p es) (i : Nat) (hi : i < es.length) :
    es[i].record = vkRecordAt mem (p + w64 (12 * i)) := by
  induction es generalizing p i with
  | nil => cases hi
  | cons e es ih =>
    obtain ⟨hd, tl⟩ := rows
    cases i with
    | zero =>
      rw [Nat.mul_zero, show w64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hd
    | succ i =>
      have tail := ih tl i (Nat.lt_of_succ_lt_succ hi)
      rw [Nat.mul_succ, Nat.add_comm (12 * i), w64_add, ← BitVec.add_assoc]
      exact tail

/-- Isolate a single change with both adjacent account roots. In
particular the old leaf, change test and presence flag still belong
to the very same put. -/
theorem FlagPuts.step_at (puts : FlagPuts H Q a es b) (i : Nat) (hi : i < es.length) :
    ∃ r t, FlagPuts H Q a (es.take i) r ∧
      Step H Q r t (H Dg.zero (es[i].record.headD Dg.zero))
        (w64 (flagByte es[i].new).toNat) es[i].record ∧
      FlagPuts H Q t (es.drop (i+1)) b := by
  induction puts generalizing i with
  | nil => cases hi
  | @cons a mid b e es k old hd six hashed was fresh moved put rest ih =>
    cases i with
    | zero =>
      have single : FlagPuts H Q a [e] mid :=
        .cons k old hd six hashed was fresh moved put (.nil _)
      exact ⟨a, mid, .nil _, single.single_step, rest⟩
    | succ i =>
      obtain ⟨r, t, left, step, right⟩ := ih i (Nat.lt_of_succ_lt_succ hi)
      exact ⟨r, t, .cons k old hd six hashed was fresh moved put left, step, right⟩

/-- The flag belongs to this index in the packed tail. The loop index
fits because it is strictly less than the original 64-bit count. -/
private theorem flag_at {flags : Word}
    (bytes : flagSlice mem flags 0#64 n.toNat = es.map (fun e => flagByte e.new))
    (i : Nat) (hi : i < es.length) (lt : i < n.toNat) :
    byteW mem flags (w64 i) = flagByte es[i].new := by
  have h := congrArg (fun xs : List UInt8 => xs[i]?) bytes
  simpa [flagSlice, List.getElem?_map, List.getElem?_range, lt, hi] using h

end Keep

namespace SpanHistory.Joint.Caller

/-- Read the entries from the actual return's record heap. The statement
has no supplied row list, put proof, flag array or claimed intermediate
root. The two header openings anchor the first and last account roots. -/
theorem Run.checked_rows {H : Comp} {Q : Asked} {P : Permutation} {bk : SemBook} {sp : SpongeRel}
    {mem : Heap} {fixed pre vault : Dg} {ret : Word}
    (run : Run H Q P bk sp mem fixed pre vault ret) :
    let pn := mem (mem 9#64).1
    let p := pn.1 + 8#64
    let flags := p + w64 (12 * pn.2.toNat)
    ∃ z : Keep.Payload, Keep.decodeKept (payloadBytes mem) = some z ∧
      Records H Q run.span.s run.x z.entries z.done z.registry z.counts z.sums ∧
      z.entries.length = pn.2.toNat ∧ Keep.RowsAt mem p z.entries ∧
      arrBytes mem flags pn.2.toNat = z.entries.map (fun e => Keep.flagByte e.new) ∧
      Keep.readRows mem p ((arrBytes mem flags pn.2.toNat).map (· == 1)) = z.entries ∧
      ∃ a b d r c m, Keep.Header H Q run.span.s.pre a d r c m ∧
        Keep.Header H Q run.span.s.post b z.done z.registry z.counts z.sums ∧
        Keep.FlagPuts H Q a z.entries b ∧
        ∀ i (hi : i < z.entries.length),
          let rs := vkRecordAt mem (p + w64 (12 * i))
          ∃ u v, Keep.FlagPuts H Q a (z.entries.take i) u ∧
            z.entries[i].record = rs ∧
            Keep.Step H Q u v (H Dg.zero (rs.headD Dg.zero)) (w64 (byteW mem flags (w64 i)).toNat) rs ∧
            Keep.FlagPuts H Q v (z.entries.drop (i+1)) b := by
  intro pn p flags
  obtain ⟨_, even, a, b, d, r, fees, sums, _, start, finish, updates, _⟩ := run.records
  obtain ⟨es, len, rows, bits, _, puts⟩ := updates.run
  have raw : arrBytes mem flags pn.2.toNat = es.map (fun e => Keep.flagByte e.new) := by
    rw [← bits]
    apply List.map_congr_left
    intro j hj
    simp only [byteW, BitVec.zero_add, w64_toNat (Nat.lt_trans (List.mem_range.mp hj) pn.2.isLt)]
    rfl
  have recover : Keep.readRows mem p ((arrBytes mem flags pn.2.toNat).map (· == 1)) = es := by
    rw [raw, List.map_map]
    have back : (fun e : Keep.Entry => Keep.flagByte e.new == 1) = Keep.Entry.new := by
      funext e
      cases e.new <;> rfl
    exact (congrArg (Keep.readRows mem p) (congrArg (fun f => es.map f) back)).trans rows.read
  have seen := Keep.readRows_at mem p ((arrBytes mem flags pn.2.toNat).map (· == 1))
  rw [recover] at seen
  have bytes := Keep.stream_bytes even seen (by rw [len]; exact raw)
  rw [len] at bytes
  let z : Keep.Payload := ⟨recAt mem pn.1, recAt mem (pn.1 + 2#64), recAt mem (pn.1 + 4#64),
    recAt mem (pn.1 + 6#64), es⟩
  have decoded : Keep.decodeKept (payloadBytes mem) = some z := by
    change Keep.decodeKept (arrBytes mem pn.1 (128 + 193 * pn.2.toNat)) = some z
    rw [bytes, Keep.decode_keptBytes _ _ _ _ _ puts.six]
  obtain ⟨other, read, _, proved⟩ := run.payload
  cases Option.some.inj (decoded.symm.trans read)
  refine ⟨z, decoded, proved, len, seen, raw, recover, a, b, d, r, _, sums, start, finish, puts, ?_⟩
  intro i hi rs
  have h := seen.record i hi
  have bit := Keep.flag_at bits i hi (len ▸ hi)
  obtain ⟨u, v, left, step, right⟩ := puts.step_at i hi
  rw [h, ← bit] at step
  exact ⟨u, v, left, h, step, right⟩

#assert_std_axioms Keep.readRows_at Keep.RowsAt.read Keep.RowsAt.record Keep.FlagPuts.step_at Run.checked_rows

end SpanHistory.Joint.Caller
end PanZk.Zkvm.SolanaSquared.Book
