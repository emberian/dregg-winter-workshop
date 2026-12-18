-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.MemCheck

/-!
# `Dsig.Piop.MemSpan` — the read/write table in program order, and spans of words

`MemCheck.Valid` says, key by key, that a trace of accesses is consistent memory. A program's
meaning reads memory in program order instead: each access sees what every earlier access left.
This module gives that reading and the range operations built on it.

**Program order** (`Run m acc m'`): starting from the memory `m` (a function `K → Option V`), each
access in list order reads its key's current value and writes its own; `m'` is the memory after
the last. `run_iff_keys`: a run is exactly one chain per key (`KChain`). `run_of_valid`: when the
accesses are listed in an order whose times never decrease, the table's `Valid` is a run from the
initial memory to the final one. Distinct keys may share a time (an operation's scalar accesses);
`Valid` itself orders each key's accesses strictly, which is why non-decreasing times suffice.
`run_append` splits a run at any point, so an operation's meaning composes with the ones around it.

**Spans.** A range operation whose length is data (EVM `CALLDATACOPY`, `RETURNDATACOPY`, `MCOPY`,
`LOG`, `KECCAK256`; sBPF `memcpy`, `memset`, `memcmp`, syscall slices) expands to one lane per word,
`n` lanes, `n` a word of the request. Word `j` is at key `src j` (or `dst j`): the lanes compute the
keys (`base + stride * j` in the request's layout); this module needs only the key functions. A
span owns the times `t0 + 1 .. t0 + 2 n` of its operation's window.

* `readSpan`: lane `j` reads `v j` at `src j` (time `t0 + j + 1`); `run_readSpan`: the run leaves
  memory unchanged and each `v j` is the memory's word at `src j`.
* `writeSpan`: lane `j` writes `w j` at `dst j`, reading the word it replaces; `run_writeSpan`: the
  memory after is `writeLoop`, the words written in lane order.
* `copySpan`: lane `j` reads `v j` at `src j` (time `t0 + 2 j + 1`) and writes it at `dst j` (time
  `t0 + 2 j + 2`); `run_copySpan`: the memory after is `copyLoop`, the forward copy loop
  `m[dst j := m(src j)]` for `j = 0 .. n - 1` (`memcpy`; `memmove` and `MCOPY` when the ranges are
  disjoint or `dst` is below `src`), and each `v j` is the word the loop copies. `copyLoop_src`:
  when no destination word is a source word, the words copied are the initial memory's.
* A compare (`memcmp`) is two read spans; its result is the lanes' rows over the words read.

`*_sorted` give each span's times, strictly increasing inside `(t0, t0 + 2 n]`, for the
consumer's proof that its whole trace is listed in time order.
-/

namespace Dsig.Piop.MemCheck

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {K V : Type} [DecidableEq K] [DecidableEq V]

/-! ## Program order -/

/-- Memory `m` with key `k` set to `x`. -/
def upd (m : K → Option V) (k : K) (x : Option V) : K → Option V := fun k' => if k' = k then x else m k'

@[simp] theorem upd_self (m : K → Option V) (k : K) (x : Option V) : upd m k x k = x := by simp [upd]

theorem upd_ne {m : K → Option V} {k k' : K} {x : Option V} (h : k' ≠ k) : upd m k x k' = m k' := by
  simp [upd, h]

theorem upd_eq_self {m : K → Option V} {k : K} {x : Option V} (h : m k = x) : upd m k x = m := by
  funext k'; by_cases hk : k' = k
  · subst hk; simp [upd, h]
  · simp [upd, hk]

/-- One key's accesses in order: each reads the current value and leaves its own. -/
def KChain : Option V → List (Access K V) → Option V → Prop
  | c, [], f => f = c
  | c, a :: t, f => c = some a.rd ∧ KChain (some a.wr) t f

/-- **Memory in program order**: each access reads its key's current value and writes its own. -/
def Run : (K → Option V) → List (Access K V) → (K → Option V) → Prop
  | m, [], m' => m' = m
  | m, a :: t, m' => m a.key = some a.rd ∧ Run (upd m a.key (some a.wr)) t m'

/-- **A run is one chain per key.** -/
theorem run_iff_keys : ∀ (acc : List (Access K V)) (m m' : K → Option V),
    Run m acc m' ↔ ∀ k, KChain (m k) (accOf acc k) (m' k)
  | [], m, m' => by
    simp only [Run, accOf, List.filter_nil, KChain]
    exact ⟨fun h k => by rw [h], fun h => funext h⟩
  | a :: t, m, m' => by
    simp only [Run]
    rw [run_iff_keys t]
    constructor
    · rintro ⟨hr, h⟩ k
      by_cases hk : a.key = k
      · subst hk
        simp only [accOf, List.filter_cons, decide_true, ite_true, KChain]
        have := h a.key
        simp only [upd_self] at this
        exact ⟨hr, this⟩
      · have := h k
        rw [upd_ne (Ne.symm hk)] at this
        simpa [accOf, List.filter_cons, hk] using this
    · intro h
      have ha := h a.key
      simp only [accOf, List.filter_cons, decide_true, ite_true, KChain] at ha
      refine ⟨ha.1, fun k => ?_⟩
      by_cases hk : a.key = k
      · subst hk
        rw [upd_self]
        exact ha.2
      · rw [upd_ne (Ne.symm hk)]
        have := h k
        simpa [accOf, List.filter_cons, hk] using this

/-- A run of an appended trace passes through the memory between the two parts. -/
theorem run_append : ∀ (a b : List (Access K V)) (m m'' : K → Option V),
    Run m (a ++ b) m'' ↔ ∃ m', Run m a m' ∧ Run m' b m''
  | [], b, m, m'' => by simp [Run]
  | x :: a, b, m, m'' => by
    simp only [List.cons_append, Run]
    rw [run_append a b]
    constructor
    · rintro ⟨h1, m', h2, h3⟩; exact ⟨m', ⟨h1, h2⟩, h3⟩
    · rintro ⟨m', ⟨h1, h2⟩, h3⟩; exact ⟨h1, m', h2, h3⟩

theorem run_single (a : Access K V) (m m' : K → Option V) :
    Run m [a] m' ↔ m a.key = some a.rd ∧ m' = upd m a.key (some a.wr) := by
  simp [Run]

/-- A chain's times rise strictly and are above its start. -/
theorem vchain_sorted : ∀ {c : Option V} {t0 : Nat} {L : List (Access K V)} {f : Option V},
    VChain c t0 L f → L.Pairwise fun a b => a.time < b.time
  | _, _, [], _, _ => List.Pairwise.nil
  | _, _, _ :: _, _, h => List.pairwise_cons.2 ⟨fun b hb => vchain_gt h.2.2 b hb, vchain_sorted h.2.2⟩

theorem kchain_of_vchain : ∀ {c : Option V} {t0 : Nat} {L : List (Access K V)} {f : Option V},
    VChain c t0 L f → KChain c L f
  | _, _, [], _, h => h
  | _, _, _ :: _, _, h => ⟨h.1, kchain_of_vchain h.2.2⟩

/-- **The table's `Valid` is a run in program order.** For accesses listed with non-decreasing
times (`hs`; distinct keys may share a time), the initial memory runs through them to the final
memory. Who discharges: `hv` the table (`valid_of_checks`, `SlabMemory.MemLayout.holds_of_sat`);
`hs` how the consumer times its records (operation windows, `*_sorted` for spans). -/
theorem run_of_valid {init fin : List (K × V)} {acc : List (Access K V)} (hv : Valid init acc fin)
    (hs : acc.Pairwise fun a b => a.time ≤ b.time) : Run (lookup init) acc (lookup fin) := by
  refine (run_iff_keys acc _ _).2 fun k => ?_
  obtain ⟨L, hL, hch⟩ := hv k
  have hLs := vchain_sorted hch
  have hnd : ((accOf acc k).map (·.time)).Nodup :=
    (hL.map _).nodup_iff.1 ((List.pairwise_map.2 hLs).imp Nat.ne_of_lt)
  have hlt : (accOf acc k).Pairwise fun a b => a.time < b.time :=
    ((hs.sublist List.filter_sublist).and (List.pairwise_map.1 hnd)).imp fun h => Nat.lt_of_le_of_ne h.1 h.2
  have heq : L = accOf acc k :=
    hL.eq_of_pairwise (fun a b _ _ h1 h2 => absurd (Nat.lt_trans h1 h2) (Nat.lt_irrefl _)) hLs hlt
  rw [← heq]
  exact kchain_of_vchain hch

/-! ## Spans -/

/-- A read span: lane `j` reads `v j` at `src j`, at time `t0 + j + 1`. -/
def readSpan (src : Nat → K) (t0 : Nat) (v : Nat → V) : Nat → List (Access K V)
  | 0 => []
  | n + 1 => readSpan src t0 v n ++ [⟨src n, t0 + n + 1, 0, v n, v n⟩]

/-- A write span: lane `j` writes `w j` at `dst j`, reading the word `old j` it replaces, at time
`t0 + j + 1`. -/
def writeSpan (dst : Nat → K) (t0 : Nat) (w old : Nat → V) : Nat → List (Access K V)
  | 0 => []
  | n + 1 => writeSpan dst t0 w old n ++ [⟨dst n, t0 + n + 1, 0, old n, w n⟩]

/-- A copy span: lane `j` reads `v j` at `src j` (time `t0 + 2 j + 1`) and writes it at `dst j`
(time `t0 + 2 j + 2`), reading the word `old j` it replaces. -/
def copySpan (src dst : Nat → K) (t0 : Nat) (v old : Nat → V) : Nat → List (Access K V)
  | 0 => []
  | n + 1 => copySpan src dst t0 v old n ++
      [⟨src n, t0 + 2 * n + 1, 0, v n, v n⟩, ⟨dst n, t0 + 2 * n + 2, 0, old n, v n⟩]

/-- The words written in lane order. -/
def writeLoop (m : K → Option V) (dst : Nat → K) (w : Nat → V) : Nat → K → Option V
  | 0 => m
  | n + 1 => upd (writeLoop m dst w n) (dst n) (some (w n))

/-- The forward copy loop: `m[dst j := m(src j)]` for `j = 0 .. n - 1`. -/
def copyLoop (m : K → Option V) (src dst : Nat → K) : Nat → K → Option V
  | 0 => m
  | n + 1 => upd (copyLoop m src dst n) (dst n) (copyLoop m src dst n (src n))

/-- **A read span's meaning**: memory is unchanged and every word read is memory's word. -/
theorem run_readSpan (src : Nat → K) (t0 : Nat) (v : Nat → V) : ∀ (n : Nat) (m m' : K → Option V),
    Run m (readSpan src t0 v n) m' ↔ m' = m ∧ ∀ j < n, m (src j) = some (v j)
  | 0, m, m' => by simp [readSpan, Run]
  | n + 1, m, m' => by
    rw [readSpan, run_append]
    simp only [run_single, run_readSpan src t0 v n]
    constructor
    · rintro ⟨m1, ⟨rfl, h⟩, hr, rfl⟩
      refine ⟨upd_eq_self hr, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact h j hj
      · exact hr
    · rintro ⟨hm, h⟩
      refine ⟨m, ⟨rfl, fun j hj => h j (by omega)⟩, h n (by omega), ?_⟩
      rw [hm, upd_eq_self (h n (by omega))]

/-- **A write span's meaning**: the memory after is the words written in lane order, and each
lane read the word it replaced. -/
theorem run_writeSpan (dst : Nat → K) (t0 : Nat) (w old : Nat → V) : ∀ (n : Nat) (m m' : K → Option V),
    Run m (writeSpan dst t0 w old n) m' ↔
      m' = writeLoop m dst w n ∧ ∀ j < n, writeLoop m dst w j (dst j) = some (old j)
  | 0, m, m' => by simp [writeSpan, writeLoop, Run]
  | n + 1, m, m' => by
    rw [writeSpan, run_append]
    simp only [run_single, run_writeSpan dst t0 w old n]
    constructor
    · rintro ⟨m1, ⟨rfl, h⟩, hr, rfl⟩
      refine ⟨rfl, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact h j hj
      · exact hr
    · rintro ⟨rfl, h⟩
      exact ⟨_, ⟨rfl, fun j hj => h j (by omega)⟩, h n (by omega), rfl⟩

/-- **A copy span's meaning**: the memory after is the forward copy loop, each word read is the
word the loop copies, and each write read the word it replaced. -/
theorem run_copySpan (src dst : Nat → K) (t0 : Nat) (v old : Nat → V) : ∀ (n : Nat) (m m' : K → Option V),
    Run m (copySpan src dst t0 v old n) m' ↔
      m' = copyLoop m src dst n ∧
        ∀ j < n, copyLoop m src dst j (src j) = some (v j) ∧ copyLoop m src dst j (dst j) = some (old j)
  | 0, m, m' => by simp [copySpan, copyLoop, Run]
  | n + 1, m, m' => by
    rw [copySpan, run_append]
    simp only [Run, run_copySpan src dst t0 v old n]
    constructor
    · rintro ⟨m1, ⟨rfl, h⟩, hr, hw, rfl⟩
      rw [upd_eq_self hr] at hw ⊢
      refine ⟨by rw [copyLoop, hr], fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact h j hj
      · exact ⟨hr, hw⟩
    · rintro ⟨rfl, h⟩
      obtain ⟨hr, hw⟩ := h n (by omega)
      refine ⟨_, ⟨rfl, fun j hj => h j (by omega)⟩, hr, ?_, ?_⟩
      · rw [upd_eq_self hr]; exact hw
      · rw [upd_eq_self hr, copyLoop, hr]

/-- With no destination word among the source words, the copy loop copies the initial memory's
words. -/
theorem copyLoop_src (m : K → Option V) (src dst : Nat → K) (n : Nat)
    (hd : ∀ i < n, ∀ j < n, dst i ≠ src j) : ∀ j < n, ∀ i ≤ j, copyLoop m src dst i (src j) = m (src j) := by
  intro j hj i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [copyLoop, upd_ne (hd i (by omega) j hj).symm]
    exact ih (by omega)

/-- **Disjoint copy**: with no destination word among the source words, every word read is the
initial memory's word at its source. -/
theorem run_copySpan_disjoint {src dst : Nat → K} {t0 : Nat} {v old : Nat → V} {n : Nat}
    {m m' : K → Option V} (hd : ∀ i < n, ∀ j < n, dst i ≠ src j)
    (h : Run m (copySpan src dst t0 v old n) m') : ∀ j < n, m (src j) = some (v j) := by
  intro j hj
  rw [← copyLoop_src m src dst n hd j hj j (Nat.le_refl _)]
  exact (((run_copySpan src dst t0 v old n m m').1 h).2 j hj).1

/-! ## Span times -/

theorem readSpan_time (src : Nat → K) (t0 : Nat) (v : Nat → V) :
    ∀ (n : Nat) (a : Access K V), a ∈ readSpan src t0 v n → t0 < a.time ∧ a.time ≤ t0 + n
  | 0, _, h => by simp [readSpan] at h
  | n + 1, a, h => by
    rw [readSpan, List.mem_append] at h
    rcases h with h | h
    · have := readSpan_time src t0 v n a h; omega
    · simp at h; subst h; simp; omega

theorem readSpan_sorted (src : Nat → K) (t0 : Nat) (v : Nat → V) :
    ∀ n, (readSpan src t0 v n).Pairwise fun a b => a.time < b.time
  | 0 => List.Pairwise.nil
  | n + 1 => by
    rw [readSpan, List.pairwise_append]
    refine ⟨readSpan_sorted src t0 v n, by simp, fun a ha b hb => ?_⟩
    have := readSpan_time src t0 v n a ha
    simp at hb; subst hb; simp; omega

theorem writeSpan_time (dst : Nat → K) (t0 : Nat) (w old : Nat → V) :
    ∀ (n : Nat) (a : Access K V), a ∈ writeSpan dst t0 w old n → t0 < a.time ∧ a.time ≤ t0 + n
  | 0, _, h => by simp [writeSpan] at h
  | n + 1, a, h => by
    rw [writeSpan, List.mem_append] at h
    rcases h with h | h
    · have := writeSpan_time dst t0 w old n a h; omega
    · simp at h; subst h; simp; omega

theorem writeSpan_sorted (dst : Nat → K) (t0 : Nat) (w old : Nat → V) :
    ∀ n, (writeSpan dst t0 w old n).Pairwise fun a b => a.time < b.time
  | 0 => List.Pairwise.nil
  | n + 1 => by
    rw [writeSpan, List.pairwise_append]
    refine ⟨writeSpan_sorted dst t0 w old n, by simp, fun a ha b hb => ?_⟩
    have := writeSpan_time dst t0 w old n a ha
    simp at hb; subst hb; simp; omega

theorem copySpan_time (src dst : Nat → K) (t0 : Nat) (v old : Nat → V) :
    ∀ (n : Nat) (a : Access K V), a ∈ copySpan src dst t0 v old n → t0 < a.time ∧ a.time ≤ t0 + 2 * n
  | 0, _, h => by simp [copySpan] at h
  | n + 1, a, h => by
    rw [copySpan, List.mem_append] at h
    rcases h with h | h
    · have := copySpan_time src dst t0 v old n a h; omega
    · simp at h; rcases h with rfl | rfl <;> simp <;> omega

theorem copySpan_sorted (src dst : Nat → K) (t0 : Nat) (v old : Nat → V) :
    ∀ n, (copySpan src dst t0 v old n).Pairwise fun a b => a.time < b.time
  | 0 => List.Pairwise.nil
  | n + 1 => by
    rw [copySpan, List.pairwise_append]
    refine ⟨copySpan_sorted src dst t0 v old n, by simp, fun a ha b hb => ?_⟩
    have := copySpan_time src dst t0 v old n a ha
    simp at hb; rcases hb with rfl | rfl <;> simp <;> omega

end Dsig.Piop.MemCheck
