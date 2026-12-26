-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.BlockView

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
  /-- The key enters the transaction's accessed sets (EIP-2929), having been warm (`was`) or cold
  before: the warmth a price depends on, as a word of the replay (`Acc.wsteps`). The view of words
  is unchanged. -/
  | touch (k : Key) (was : Bool)

/-- The words the block's table gives a frame's accesses that the frame's own circuit does not
compute: per observation index, the word an observing instruction's key holds; per call index, the
caller's and the callee's account words before the value moves, the code address's account word and
code (the code table's bytes for its code hash), and the account word of the address that code
delegates to (`Sym.Tree.acc`). -/
structure Words where
  obs : Nat → Val := fun _ => .word 0
  caller : Nat → AcctW := fun _ => emptyW
  callee : Nat → AcctW := fun _ => emptyW
  /-- Call `i`'s code address's account word. -/
  code : Nat → AcctW := fun _ => emptyW
  /-- Call `i`'s code address's code: the bytes whose Keccak-256 is `code i`'s code hash. -/
  ccode : Nat → ByteArray := fun _ => .empty
  /-- The account word of the address call `i`'s code delegates to, where it delegates. -/
  dlg : Nat → AcctW := fun _ => emptyW
  /-- The code an observing instruction `i` of an account's code (`EXTCODESIZE`, `EXTCODEHASH`)
  reads: the bytes whose Keccak-256 is the table's code hash. -/
  ocode : Nat → ByteArray := fun _ => .empty

/-- A view with one key set. -/
def setV (f : Key → Val) (k : Key) (v : Val) : Key → Val := fun x => if x = k then v else f x

mutual
/-- Replay one access on a view: a read must see the view's word. -/
def Acc.step : (Key → Val) → Acc → Option (Key → Val)
  | f, .rd k v => if f k = v then some f else none
  | f, .wr k v => some (setV f k v)
  | f, .frame evs keep => (Acc.steps f evs).map fun g => if keep then g else f
  | f, .touch _ _ => some f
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
  | ws, .touch _ _ => some ([], ws)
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
  | .touch k b, f, ws, g => by
    simp only [Acc.step, Acc.chk, Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨[], ws, rfl, ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩⟩
    · rintro ⟨r, ws', h, _, rfl⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [h.2]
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

/-! ## A key's first access, and the word before the transaction

Jaune prices `SSTORE` against the slot's word when the transaction started
(`CallContext.tx.originalState`). That word needs no form of access of its own: where every write
of a key is preceded by an access of the key (`ReadsFirst`, which a frame's accesses satisfy
because `SSTORE` reads its slot before it writes it), the first access of every key the
transaction touches is a read, and the first read of a key is one of the transaction's net reads
(`Acc.net_first`), which the block's table checks against the state before the transaction. -/

mutual
/-- The first access of `k` in one access: `some (some v)` a read of `v`, `some none` a write,
`none` where `k` is not accessed. -/
def Acc.firstAt (k : Key) : Acc → Option (Option Val)
  | .rd k' v => if k' = k then some (some v) else none
  | .wr k' _ => if k' = k then some none else none
  | .frame evs _ => Acc.firstIn k evs
  | .touch _ _ => none
/-- The first access of `k` in a list of accesses. -/
def Acc.firstIn (k : Key) : List Acc → Option (Option Val)
  | [] => none
  | e :: es =>
    match Acc.firstAt k e with
    | some r => some r
    | none => Acc.firstIn k es
end

/-- Every key's first access is a read. -/
def Acc.ReadsFirst (evs : List Acc) : Prop := ∀ k, Acc.firstIn k evs ≠ some none

theorem Acc.firstIn_append (k : Key) : ∀ (as bs : List Acc),
    Acc.firstIn k (as ++ bs) = (Acc.firstIn k as).or (Acc.firstIn k bs)
  | [], bs => by simp [Acc.firstIn]
  | a :: as, bs => by
    simp only [List.cons_append, Acc.firstIn]
    cases Acc.firstAt k a with
    | some r => rfl
    | none => exact Acc.firstIn_append k as bs

theorem Acc.ReadsFirst.append {as bs : List Acc} (ha : Acc.ReadsFirst as) (hb : Acc.ReadsFirst bs) :
    Acc.ReadsFirst (as ++ bs) := by
  intro k h
  rw [Acc.firstIn_append] at h
  cases hk : Acc.firstIn k as with
  | none => rw [hk, Option.none_or] at h; exact hb k h
  | some r => rw [hk, Option.some_or] at h; exact ha k (by rw [hk, h])

theorem Acc.ReadsFirst.cons_rd {k : Key} {v : Val} {es : List Acc} (h : Acc.ReadsFirst es) :
    Acc.ReadsFirst (.rd k v :: es) := by
  intro x hx
  simp only [Acc.firstIn, Acc.firstAt] at hx
  by_cases hk : k = x
  · subst hk; simp at hx
  · simp only [hk, ite_false] at hx
    exact h x hx

/-- A read of `k` followed by a write of `k` and accesses whose keys' first accesses are reads. -/
theorem Acc.ReadsFirst.rd_wr {k : Key} {v w : Val} {es : List Acc} (h : Acc.ReadsFirst es) :
    Acc.ReadsFirst (.rd k v :: .wr k w :: es) := by
  intro x hx
  simp only [Acc.firstIn, Acc.firstAt] at hx
  by_cases hk : k = x
  · subst hk; simp at hx
  · simp only [hk, ite_false] at hx
    exact h x hx

theorem Acc.ReadsFirst.frame {evs es : List Acc} {keep : Bool} (h1 : Acc.ReadsFirst evs)
    (h2 : Acc.ReadsFirst es) : Acc.ReadsFirst (.frame evs keep :: es) := by
  intro x hx
  simp only [Acc.firstIn, Acc.firstAt] at hx
  cases hf : Acc.firstIn x evs with
  | none => rw [hf] at hx; exact h2 x hx
  | some r => rw [hf] at hx; exact h1 x (by rw [hf]; exact hx)

theorem Acc.ReadsFirst.nil : Acc.ReadsFirst [] := fun _ h => by cases h

theorem Acc.ReadsFirst.cons_touch {k : Key} {b : Bool} {es : List Acc} (h : Acc.ReadsFirst es) :
    Acc.ReadsFirst (.touch k b :: es) := fun x hx => h x (by simpa [Acc.firstIn, Acc.firstAt] using hx)

mutual
/-- An access that does not touch `k` leaves no visible write of `k`. -/
theorem Acc.chk_untouched : ∀ (e : Acc) (ws : List (Key × Val)) (r ws' : List (Key × Val)) (k : Key),
    Acc.chk ws e = some (r, ws') → look ws k = none → Acc.firstAt k e = none → look ws' k = none
  | .rd k' v, ws, r, ws', k, h, hl, _ => by
    simp only [Acc.chk] at h
    split at h
    · split at h
      · cases h; exact hl
      · cases h
    · cases h; exact hl
  | .wr k' v, ws, r, ws', k, h, hl, hf => by
    simp only [Acc.chk, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Acc.firstAt] at hf
    have hne : k' ≠ k := fun he => by simp [he] at hf
    rw [look_append, hl]
    simp [look, hne]
  | .frame evs keep, ws, r, ws', k, h, hl, hf => by
    simp only [Acc.chk] at h
    obtain ⟨⟨r1, ws1⟩, hc, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    cases keep
    · exact hl
    · exact Acc.chks_untouched evs ws r1 ws1 k hc hl hf
  | .touch _ _, ws, r, ws', k, h, hl, _ => by
    simp only [Acc.chk, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact hl
theorem Acc.chks_untouched : ∀ (es : List Acc) (ws : List (Key × Val)) (r ws' : List (Key × Val)) (k : Key),
    Acc.chks ws es = some (r, ws') → look ws k = none → Acc.firstIn k es = none → look ws' k = none
  | [], ws, r, ws', k, h, hl, _ => by
    simp only [Acc.chks, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hl
  | e :: es, ws, r, ws', k, h, hl, hf => by
    simp only [Acc.chks] at h
    obtain ⟨⟨r1, ws1⟩, hc1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨r2, ws2⟩, hc2, he⟩ := Option.map_eq_some_iff.mp h2
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [Acc.firstIn] at hf
    cases ha : Acc.firstAt k e with
    | some x => rw [ha] at hf; cases hf
    | none =>
      rw [ha] at hf
      exact Acc.chks_untouched es ws1 r2 ws2 k hc2 (Acc.chk_untouched e ws r1 ws1 k hc1 hl ha) hf
end

mutual
/-- A key's first access, a read with no visible write before it, is a net read. -/
theorem Acc.chk_first : ∀ (e : Acc) (ws : List (Key × Val)) (r ws' : List (Key × Val)) (k : Key) (v : Val),
    Acc.chk ws e = some (r, ws') → look ws k = none → Acc.firstAt k e = some (some v) → (k, v) ∈ r
  | .rd k' v', ws, r, ws', k, v, h, hl, hf => by
    simp only [Acc.firstAt] at hf
    split at hf
    · rename_i hk
      subst hk
      cases hf
      simp only [Acc.chk, hl, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact List.mem_singleton_self _
    · cases hf
  | .wr k' v', ws, r, ws', k, v, _, _, hf => by
    simp only [Acc.firstAt] at hf
    split at hf <;> cases hf
  | .frame evs keep, ws, r, ws', k, v, h, hl, hf => by
    simp only [Acc.chk] at h
    obtain ⟨⟨r1, ws1⟩, hc, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact Acc.chks_first evs ws r1 ws1 k v hc hl hf
  | .touch _ _, _, _, _, _, _, _, _, hf => by cases hf
theorem Acc.chks_first : ∀ (es : List Acc) (ws : List (Key × Val)) (r ws' : List (Key × Val)) (k : Key) (v : Val),
    Acc.chks ws es = some (r, ws') → look ws k = none → Acc.firstIn k es = some (some v) → (k, v) ∈ r
  | [], _, _, _, _, _, _, _, hf => by cases hf
  | e :: es, ws, r, ws', k, v, h, hl, hf => by
    simp only [Acc.chks] at h
    obtain ⟨⟨r1, ws1⟩, hc1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨r2, ws2⟩, hc2, he⟩ := Option.map_eq_some_iff.mp h2
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [Acc.firstIn] at hf
    cases ha : Acc.firstAt k e with
    | some x =>
      rw [ha] at hf
      cases hf
      exact List.mem_append_left _ (Acc.chk_first e ws r1 ws1 k v hc1 hl ha)
    | none =>
      rw [ha] at hf
      exact List.mem_append_right _
        (Acc.chks_first es ws1 r2 ws2 k v hc2 (Acc.chk_untouched e ws r1 ws1 k hc1 hl ha) hf)
end

/-- **The first read of a key is a net read.** Where a transaction's accesses are consistent in
themselves (`Acc.net`) and the first access of `k` reads `v`, the state before the transaction
holds `v` at `k` for every view the accesses replay on (`Acc.net_iff`): for a slot the transaction
stores to, this is the word Jaune prices `SSTORE` against, its original word. -/
theorem Acc.net_first {evs : List Acc} {reads writes : List (Key × Val)} {k : Key} {v : Val}
    (h : Acc.net evs = some (reads, writes)) (hf : Acc.firstIn k evs = some (some v)) : (k, v) ∈ reads :=
  Acc.chks_first evs [] reads writes k v h rfl hf

/-! ## Warmth as a word of the replay

Jaune prices an access by whether its key is in the transaction's accessed sets (EIP-2929). A
`touch` records that word: the key was warm (`was`) or cold, and is warm after. `Acc.wsteps` replays
the warmth on a view of the accessed sets (`Key → Bool`): a touch must see `was` and warms its key;
a kept frame leaves the warmth its own replay ends with, which contains its caller's
(`Acc.wsteps_mono`), so it is the union Jaune's `Substate.absorb` takes; a discarded frame's is
dropped (Jaune's `resume` keeps the caller's saved sets); reads and writes leave it. -/

mutual
/-- Replay one access on a warm view: a touch must see its `was` and warms its key. -/
def Acc.wstep : (Key → Bool) → Acc → Option (Key → Bool)
  | w, .touch k was => if w k = was then some (fun x => decide (x = k) || w x) else none
  | w, .frame evs keep => (Acc.wsteps w evs).map fun w' => if keep then w' else w
  | w, .rd _ _ => some w
  | w, .wr _ _ => some w
def Acc.wsteps : (Key → Bool) → List Acc → Option (Key → Bool)
  | w, [] => some w
  | w, e :: es => (Acc.wstep w e).bind fun w' => Acc.wsteps w' es
end

theorem Acc.wsteps_append : ∀ (w : Key → Bool) (as bs : List Acc),
    Acc.wsteps w (as ++ bs) = (Acc.wsteps w as).bind fun w' => Acc.wsteps w' bs
  | w, [], bs => by simp [Acc.wsteps]
  | w, a :: as, bs => by
    simp only [List.cons_append, Acc.wsteps]
    cases Acc.wstep w a with
    | none => rfl
    | some w' => exact Acc.wsteps_append w' as bs

mutual
/-- A replay only warms: every key warm before one access is warm after it. -/
theorem Acc.wstep_mono : ∀ (w w' : Key → Bool) (e : Acc), Acc.wstep w e = some w' → ∀ x, w x = true → w' x = true
  | w, w', .touch k b, h, x, hx => by
    simp only [Acc.wstep] at h
    split at h
    · cases h; simp [hx]
    · cases h
  | w, w', .frame evs keep, h, x, hx => by
    simp only [Acc.wstep] at h
    obtain ⟨w1, h1, he⟩ := Option.map_eq_some_iff.mp h
    subst he
    cases keep
    · simpa using hx
    · simpa using Acc.wsteps_mono w w1 evs h1 x hx
  | w, w', .rd _ _, h, x, hx => by simp only [Acc.wstep, Option.some.injEq] at h; subst h; exact hx
  | w, w', .wr _ _, h, x, hx => by simp only [Acc.wstep, Option.some.injEq] at h; subst h; exact hx
/-- A replay only warms: every key warm before the accesses is warm after them. -/
theorem Acc.wsteps_mono : ∀ (w w' : Key → Bool) (es : List Acc), Acc.wsteps w es = some w' →
    ∀ x, w x = true → w' x = true
  | w, w', [], h, x, hx => by simp only [Acc.wsteps, Option.some.injEq] at h; subst h; exact hx
  | w, w', e :: es, h, x, hx => by
    simp only [Acc.wsteps] at h
    obtain ⟨w1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact Acc.wsteps_mono w1 w' es h2 x (Acc.wstep_mono w w1 e h1 x hx)
end

#assert_std_axioms Acc.step_iff Acc.steps_iff Acc.net_iff Acc.net_first Acc.ReadsFirst.append Acc.wsteps_append
  Acc.wsteps_mono

end Dreggference.Evm.BlockLog
