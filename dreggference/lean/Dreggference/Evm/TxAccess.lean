-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.BlockLog

/-!
# A transaction's state accesses at frame granularity, and its net reads and writes

Inside a transaction the frames of its call tree read and write keys (`BlockLog.Key`: an
account's nonce, balance and code, or one storage slot) in execution order; a frame that reverts
or halts discards its own writes and its children's, which stay visible to what it does before it
ends. `Acc` is that access sequence: reads and writes with their words, and child frames, each
kept or discarded. `Acc.steps` replays it on a view of the state: every read must see the current
word, a write sets it, a discarded frame leaves the view as it was before it.

`Acc.chks` computes what a block-level read/write table needs of the transaction: its net reads
(each read whose word is not written earlier in the transaction where it is read: the first
read of a key, and a read after a discarded write, which sees the word from before the
transaction) and its surviving writes, in order, the writes of discarded frames removed; it
fails where a read inside the transaction does not see the transaction's own latest visible write.

`steps_iff`: replaying the accesses from a view succeeds exactly when the transaction is
consistent in itself (`chks` succeeds) and the view holds the net reads' words; the view after is
the view before updated by the surviving writes (`BlockLog.upd`). So a transaction publishes
`(netReads, writes)` to the block's table (`BlockLog.TxStmt.reads`, `.writes`, the per-key chain
of `BlockLog.memValid_iff_keys`), and its frames' accesses are checked against its own writes
inside it.
-/

namespace Dreggference.Evm.BlockLog
open Jaune
set_option autoImplicit false

/-- One access of a transaction's frames, in execution order. -/
inductive Acc where
  | rd (k : Key) (v : Val)
  | wr (k : Key) (v : Val)
  /-- A child frame's accesses; `keep = false` where it reverts or halts. -/
  | frame (evs : List Acc) (keep : Bool)

/-- The words the block's table gives a frame's accesses that the frame's own circuit does not
compute: per observation index, the word an observing instruction's key holds; per call index, the
caller's and the callee's account words before the value moves (`Sym.Tree.acc`). -/
structure Words where
  obs : Nat → Val := fun _ => .word 0
  caller : Nat → AcctW := fun _ => emptyW
  callee : Nat → AcctW := fun _ => emptyW

/-- A view with one key set. -/
def setV (f : Key → Val) (k : Key) (v : Val) : Key → Val := fun x => if x = k then v else f x

mutual
/-- Replay one access on a view: a read must see the view's word. -/
def Acc.step : (Key → Val) → Acc → Option (Key → Val)
  | f, .rd k v => if f k = v then some f else none
  | f, .wr k v => some (setV f k v)
  | f, .frame evs keep => (Acc.steps f evs).map fun g => if keep then g else f
def Acc.steps : (Key → Val) → List Acc → Option (Key → Val)
  | f, [] => some f
  | f, e :: es => (Acc.step f e).bind fun g => Acc.steps g es
end

mutual
/-- Given the writes visible so far in the transaction (`ws`, in order): the net reads of one
access and the writes visible after it, or `none` where a read does not see the visible write. -/
def Acc.chk : List (Key × Val) → Acc → Option (List (Key × Val) × List (Key × Val))
  | ws, .rd k v =>
    match look ws k with
    | some w => if w = v then some ([], ws) else none
    | none => some ([(k, v)], ws)
  | ws, .wr k v => some ([], ws ++ [(k, v)])
  | ws, .frame evs keep => (Acc.chks ws evs).map fun (r, ws') => (r, if keep then ws' else ws)
def Acc.chks : List (Key × Val) → List Acc → Option (List (Key × Val) × List (Key × Val))
  | ws, [] => some ([], ws)
  | ws, e :: es =>
    (Acc.chk ws e).bind fun (r1, ws1) => (Acc.chks ws1 es).map fun (r2, ws2) => (r1 ++ r2, ws2)
end

theorem upd_snoc (f : Key → Val) (ws : List (Key × Val)) (k : Key) (v : Val) :
    upd f (ws ++ [(k, v)]) = setV (upd f ws) k v := by
  funext x
  simp only [upd, setV, look_append, look]
  by_cases h : x = k
  · subst h; simp
  · simp [h, Ne.symm h]

mutual
/-- **Replaying a transaction's accesses is checking its net reads.** From the view `upd f ws`
(the state before the transaction, `f`, with the writes `ws` visible), the accesses replay to `g`
exactly when `chk` succeeds with net reads `r` and visible writes `ws'`, every net read's word is
`f`'s, and `g = upd f ws'`. -/
theorem Acc.step_iff : ∀ (e : Acc) (f : Key → Val) (ws : List (Key × Val)) (g : Key → Val),
    Acc.step (upd f ws) e = some g ↔
      ∃ r ws', Acc.chk ws e = some (r, ws') ∧ (∀ x ∈ r, f x.1 = x.2) ∧ g = upd f ws'
  | .rd k v, f, ws, g => by
    simp only [Acc.step, Acc.chk]
    cases hl : look ws k with
    | some w =>
      have hu : upd f ws k = w := by simp [upd, hl]
      rw [hu]
      by_cases hw : w = v
      · subst hw
        simp only [if_true, Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨[], ws, rfl, ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩⟩
        · rintro ⟨r, ws', h, _, rfl⟩; simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [h.2]
      · simp only [hw, if_false]
        constructor
        · intro h; cases h
        · rintro ⟨r, ws', h, _⟩; cases h
    | none =>
      have hu : upd f ws k = f k := by simp [upd, hl]
      rw [hu]
      constructor
      · intro h
        split at h
        · rename_i hv
          simp only [Option.some.injEq] at h
          subst h
          exact ⟨[(k, v)], ws, rfl, fun x hx => by simp at hx; subst hx; exact hv, rfl⟩
        · cases h
      · rintro ⟨r, ws', h, hr, rfl⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [if_pos (hr (k, v) (by simp))]
  | .wr k v, f, ws, g => by
    simp only [Acc.step, Acc.chk, Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨[], ws ++ [(k, v)], rfl, ⟨fun _ h => absurd h List.not_mem_nil, (upd_snoc f ws k v).symm⟩⟩
    · rintro ⟨r, ws', h, _, rfl⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact (upd_snoc f ws k v).symm
  | .frame evs keep, f, ws, g => by
    simp only [Acc.step, Acc.chk]
    constructor
    · intro h
      obtain ⟨g', hs, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨r, ws', hc, hr, rfl⟩ := (Acc.steps_iff evs f ws g').mp hs
      refine ⟨r, if keep then ws' else ws, by rw [hc]; rfl, hr, ?_⟩
      cases keep <;> rfl
    · rintro ⟨r, ws'', h, hr, rfl⟩
      obtain ⟨⟨r1, ws1⟩, hc, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [(Acc.steps_iff evs f ws (upd f ws1)).mpr ⟨r1, ws1, hc, hr, rfl⟩]
      cases keep <;> rfl
theorem Acc.steps_iff : ∀ (es : List Acc) (f : Key → Val) (ws : List (Key × Val)) (g : Key → Val),
    Acc.steps (upd f ws) es = some g ↔
      ∃ r ws', Acc.chks ws es = some (r, ws') ∧ (∀ x ∈ r, f x.1 = x.2) ∧ g = upd f ws'
  | [], f, ws, g => by
    simp only [Acc.steps, Acc.chks, Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨[], ws, rfl, ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩⟩
    · rintro ⟨r, ws', h, _, rfl⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [h.2]
  | e :: es, f, ws, g => by
    simp only [Acc.steps, Acc.chks]
    constructor
    · intro h
      obtain ⟨g1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨r1, ws1, hc1, hr1, rfl⟩ := (Acc.step_iff e f ws g1).mp h1
      obtain ⟨r2, ws2, hc2, hr2, rfl⟩ := (Acc.steps_iff es f ws1 g).mp h2
      refine ⟨r1 ++ r2, ws2, ?_, fun x hx => ?_, rfl⟩
      · rw [hc1]; simp only [Option.bind_some, hc2, Option.map_some]
      · rcases List.mem_append.mp hx with hx | hx
        · exact hr1 x hx
        · exact hr2 x hx
    · rintro ⟨r, ws', h, hr, rfl⟩
      obtain ⟨⟨r1, ws1⟩, hc1, h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨r2, ws2⟩, hc2, he⟩ := Option.map_eq_some_iff.mp h2
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have h1 := (Acc.step_iff e f ws (upd f ws1)).mpr
        ⟨r1, ws1, hc1, fun x hx => hr x (List.mem_append_left _ hx), rfl⟩
      have h2' := (Acc.steps_iff es f ws1 (upd f ws2)).mpr
        ⟨r2, ws2, hc2, fun x hx => hr x (List.mem_append_right _ hx), rfl⟩
      rw [h1]
      exact h2'
end

/-- A transaction's net reads and surviving writes, when it is consistent in itself. -/
def Acc.net (evs : List Acc) : Option (List (Key × Val) × List (Key × Val)) := Acc.chks [] evs

/-- **The reduction to the block's table.** A transaction's accesses replay on the state's view
`f` to `g` exactly when they are consistent in themselves with net reads `reads` and surviving
writes `writes` (`Acc.net`), `f` holds every net read, and `g` is `f` updated by the surviving
writes: what the transaction publishes to the block's read/write table is `(reads, writes)`, the
writes of reverted and halted frames removed. -/
theorem Acc.net_iff (evs : List Acc) (f g : Key → Val) :
    Acc.steps f evs = some g ↔
      ∃ reads writes, Acc.net evs = some (reads, writes) ∧ (∀ x ∈ reads, f x.1 = x.2) ∧
        g = upd f writes := by
  have hf : upd f [] = f := by funext x; rfl
  have := Acc.steps_iff evs f [] g
  rw [hf] at this
  exact this

#assert_std_axioms Acc.step_iff Acc.steps_iff Acc.net_iff

end Dreggference.Evm.BlockLog
