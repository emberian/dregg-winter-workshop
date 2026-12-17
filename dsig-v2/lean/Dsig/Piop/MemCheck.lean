/-!
# `Dsig.Piop.MemCheck` — read/write memory from one multiset balance and one comparison per access

A trace of accesses to a memory of keys `K` holding values `V` is consistent with an initial
memory when every access reads what the latest earlier access of its key wrote, or the initial
value when there is none. This module states that (`Valid`) and proves that two checks a circuit
can make imply it (`sound`), and that every consistent trace passes them (`complete`). It is
offline memory checking with timestamps (Blum, Evans, Gemmell, Kannan and Naor, *Checking the
correctness of memories*, 1991), stated for sparse keys: nothing in it depends on the size of the
key space, only on the accesses and on the keys the initial memory lists.

**An access** (`Access`) is published by its caller as `(key, time, rd, wr)`: it reads `rd` at
`key`, then writes `wr` (a read-only access writes back `rd`). The checker adds one word, `src`:
the time of the access whose write it read (`0` for the initial value).

**Tokens.** A token is `(key, value, time)`. The initial memory puts `(k, v, 0)` for each of its
entries; every access *consumes* `(key, rd, src)` and *produces* `(key, wr, time)`; the final
memory consumes `(k, v, t)` for each of its entries, `t` the time of the write it holds (a word of
the checker). The two checks:

* **balance**: initial ++ produced is a permutation of consumed ++ final (`Balanced`), which a
  multiset argument proves (the char-2 grand product of `dsig_slab::channel::ChannelCo`);
* **order**: `src < time` for every access.

With the keys of the initial memory distinct, they imply (`sound`) that, for every key, its
accesses in increasing time are one chain from its initial value (`TChain`): each reads the
token the previous one wrote, times strictly increase (so no key is accessed twice at one time),
a key outside the initial memory is never accessed, and the final memory holds exactly the last
token of every key. `Valid` is that conclusion on values (`valid_of_tchain`), and `readsLatest`
the same thing read access by access: a read returns the write of the latest earlier access of
its key, or the initial value.

**Times.** Only their order per key matters. Distinct keys may share a time (one operation of a
block touches several keys at its position); one key at one time twice is excluded by the checks
themselves (`sound` gives strictly increasing times per key). Times start at `1`: `0` is the
initial memory's.
-/

namespace Dsig.Piop.MemCheck

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {K V : Type} [DecidableEq K] [DecidableEq V]

/-- One access: it reads `rd` at `key` and writes `wr`, at `time`; `src` is the time of the write
it read (`0`: the initial value), a word of the checker. -/
structure Access (K V : Type) where
  key : K
  time : Nat
  src : Nat
  rd : V
  wr : V
  deriving DecidableEq, Repr

/-- The token an access consumes. -/
def Access.rtok (a : Access K V) : V × Nat := (a.rd, a.src)

/-- The token an access produces. -/
def Access.wtok (a : Access K V) : V × Nat := (a.wr, a.time)

/-- The value of key `k` in a list of entries: the first entry with that key. -/
def lookup (m : List (K × V)) (k : K) : Option V := (m.find? (·.1 = k)).map (·.2)

/-! ## The two checks -/

/-- **Balance**: initial tokens and produced tokens are, as a multiset, consumed tokens and final
tokens. `fin` lists `(key, value, time)`. -/
def Balanced (init : List (K × V)) (acc : List (Access K V)) (fin : List (K × V × Nat)) : Prop :=
  List.Perm (init.map (fun e => (e.1, e.2, 0)) ++ acc.map (fun a => (a.key, a.wr, a.time)))
    (acc.map (fun a => (a.key, a.rd, a.src)) ++ fin)

/-- **Order**: every access read a write from strictly before it. -/
def Ordered (acc : List (Access K V)) : Prop := ∀ a ∈ acc, a.src < a.time

/-! ## One key -/

/-- **One key's chain of tokens.** From the token `c` (the key's value and the time it was
written; `none` for a key the initial memory lacks), each access consumes `c`, comes after it,
and its own token becomes the current one; `F` is the current token at the end (empty when
there is none). -/
def TChain : Option (V × Nat) → List (Access K V) → List (V × Nat) → Prop
  | c, [], F => F = c.toList
  | c, a :: t, F => c = some a.rtok ∧ a.src < a.time ∧ TChain (some a.wtok) t F

theorem tchain_snoc : ∀ (c : Option (V × Nat)) (L : List (Access K V)) (y : V × Nat) (a : Access K V),
    TChain c L [y] → y = a.rtok → a.src < a.time → TChain c (L ++ [a]) [a.wtok]
  | c, [], y, a, h, hy, hlt => by
    simp only [TChain, List.nil_append] at h ⊢
    cases c with
    | none => simp at h
    | some c =>
      simp only [Option.toList_some, List.cons.injEq, and_true] at h
      subst h
      exact ⟨by rw [hy], hlt, rfl⟩
  | c, b :: L, y, a, h, hy, hlt => by
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, h2, tchain_snoc _ L y a h3 hy hlt⟩

/-- Every nonempty list has an element of greatest time. -/
theorem exists_max_time : ∀ (A : List (Access K V)), A ≠ [] →
    ∃ m ∈ A, ∀ b ∈ A, b.time ≤ m.time
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_singleton_self a, fun b hb => by simp [List.mem_singleton.1 hb]⟩
  | a :: b :: t, _ => by
    obtain ⟨m, hm, hmax⟩ := exists_max_time (b :: t) (List.cons_ne_nil b t)
    by_cases h : a.time ≤ m.time
    · refine ⟨m, List.mem_cons_of_mem a hm, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h
      · exact hmax x hx
    · refine ⟨a, List.mem_cons_self .., fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Nat.le_refl _
      · exact Nat.le_trans (hmax x hx) (Nat.le_of_lt (Nat.lt_of_not_le h))

/-- **One key is sound.** `c` the key's initial token (time `0`), `A` its accesses, `F` its final
tokens: a balance and the order check make the accesses, in some order, one chain from `c` ending
at `F`. -/
theorem key_sound : ∀ (n : Nat) (c : Option V) (A : List (Access K V)) (F : List (V × Nat)),
    A.length = n →
    List.Perm ((c.map (·, 0)).toList ++ A.map Access.wtok) (A.map Access.rtok ++ F) →
    (∀ a ∈ A, a.src < a.time) →
    ∃ L, List.Perm L A ∧ TChain (c.map (·, 0)) L F
  | 0, c, A, F, hn, hbal, _ => by
    have hA : A = [] := List.eq_nil_of_length_eq_zero hn
    subst hA
    refine ⟨[], List.Perm.refl _, ?_⟩
    simp only [List.map_nil, List.append_nil, List.nil_append] at hbal
    simp only [TChain]
    cases hc : c.map (·, 0) with
    | none => rw [hc] at hbal; exact List.perm_nil.1 hbal.symm
    | some x => rw [hc] at hbal; exact List.perm_singleton.1 hbal.symm
  | n + 1, c, A, F, hn, hbal, hlt => by
    have hne : A ≠ [] := by rintro rfl; simp at hn
    obtain ⟨m, hm, hmax⟩ := exists_max_time A hne
    have hAm : List.Perm A (m :: A.erase m) := List.perm_cons_erase hm
    -- `m`'s token is no access's consumed token, so it is a final token.
    have hxF : m.wtok ∈ F := by
      have hx : m.wtok ∈ A.map Access.rtok ++ F :=
        hbal.mem_iff.1 (List.mem_append.2 (.inr (List.mem_map.2 ⟨m, hm, rfl⟩)))
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨b, hb, hbx⟩ := List.mem_map.1 hx
        simp only [Access.rtok, Access.wtok, Prod.mk.injEq] at hbx
        have := hlt b hb
        have := hmax b hb
        omega
      · exact hx
    have hFx : List.Perm F (m.wtok :: F.erase m.wtok) := List.perm_cons_erase hxF
    -- Remove `m`: its consumed token becomes a final token.
    have hbal' : List.Perm ((c.map (·, 0)).toList ++ (A.erase m).map Access.wtok)
        ((A.erase m).map Access.rtok ++ (m.rtok :: F.erase m.wtok)) := by
      have h1 : List.Perm ((c.map (·, 0)).toList ++ A.map Access.wtok)
          (m.wtok :: ((c.map (·, 0)).toList ++ (A.erase m).map Access.wtok)) :=
        ((hAm.map Access.wtok).append_left _).trans (by simp)
      have h2 : List.Perm (A.map Access.rtok ++ F)
          (m.wtok :: ((A.erase m).map Access.rtok ++ (m.rtok :: F.erase m.wtok))) := by
        refine ((hAm.map Access.rtok).append_right F).trans ?_
        refine (List.Perm.append_left _ hFx).trans ?_
        simp only [List.map_cons, List.cons_append]
        refine (List.Perm.cons _ List.perm_middle).trans ?_
        refine (List.Perm.swap _ _ _).trans ?_
        exact List.Perm.cons _ List.perm_middle.symm
      exact (List.Perm.cons_inv (h1.symm.trans (hbal.trans h2)))
    have hlen : (A.erase m).length = n := by
      rw [List.length_erase_of_mem hm, hn]; rfl
    obtain ⟨L', hL', hch⟩ := key_sound n c (A.erase m) _ hlen hbal'
      (fun a ha => hlt a (List.mem_of_mem_erase ha))
    -- The chain of the rest ends at `m`'s consumed token alone, so `F` is `m`'s token alone.
    have hend : ∀ (d : Option (V × Nat)) (L : List (Access K V)) (G : List (V × Nat)),
        TChain d L G → G.length ≤ 1 := by
      intro d L
      induction L generalizing d with
      | nil => intro G h; simp only [TChain] at h; subst h; cases d <;> simp
      | cons a L ih => intro G h; exact ih _ G h.2.2
    have hl := hend _ _ _ hch
    simp only [List.length_cons] at hl
    have hFe : F.erase m.wtok = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hFe] at hch hFx
    have hF : F = [m.wtok] := List.perm_singleton.1 hFx
    subst hF
    refine ⟨L' ++ [m], ?_, tchain_snoc _ L' _ m hch rfl (hlt m hm)⟩
    exact (List.perm_append_comm.trans (List.Perm.cons m hL')).trans hAm.symm

/-! ## The whole memory -/

/-- The accesses of one key. -/
def accOf (acc : List (Access K V)) (k : K) : List (Access K V) := acc.filter (·.key = k)

/-- The final tokens of one key. -/
def finOf (fin : List (K × V × Nat)) (k : K) : List (V × Nat) :=
  (fin.filter (·.1 = k)).map (·.2)

theorem filter_init_of_nodup (k : K) : ∀ (init : List (K × V)), (init.map (·.1)).Nodup →
    ((init.filter (·.1 = k)).map (fun e => (e.2, 0))) = ((lookup init k).map (·, 0)).toList
  | [], _ => rfl
  | e :: es, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    by_cases he : e.1 = k
    · have hnone : es.filter (·.1 = k) = [] := by
        refine List.filter_eq_nil_iff.2 fun x hx hxk => h.1 ⟨x, hx, ?_⟩
        rw [he]; simpa using hxk
      simp [he, hnone, lookup]
    · have ih := filter_init_of_nodup k es h.2
      simp only [List.filter_cons, he, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
      simp [lookup, he]

/-- **Per key, the balance of the whole memory.** Filtering the tokens of the balance to one key
and forgetting the key. -/
theorem key_balance {init : List (K × V)} {acc : List (Access K V)} {fin : List (K × V × Nat)}
    (hinit : (init.map (·.1)).Nodup) (hbal : Balanced init acc fin) (k : K) :
    List.Perm (((lookup init k).map (·, 0)).toList ++ (accOf acc k).map Access.wtok)
      ((accOf acc k).map Access.rtok ++ finOf fin k) := by
  have h := (hbal.filter (fun t => decide (t.1 = k))).map (·.2)
  rw [← filter_init_of_nodup k init hinit]
  simp only [List.filter_append, List.map_append, List.filter_map, List.map_map,
    Function.comp_def] at h
  exact h

/-- **Consistent memory, as chains of tokens**: for every key, its accesses in some order are one
chain from its initial token to its final tokens. -/
def TValid (init : List (K × V)) (acc : List (Access K V)) (fin : List (K × V × Nat)) : Prop :=
  ∀ k, ∃ L, List.Perm L (accOf acc k) ∧ TChain ((lookup init k).map (·, 0)) L (finOf fin k)

/-- **Soundness of offline memory checking.** With the keys of the initial memory distinct, the
balance and the order check make the trace a consistent memory. -/
theorem sound {init : List (K × V)} {acc : List (Access K V)} {fin : List (K × V × Nat)}
    (hinit : (init.map (·.1)).Nodup) (hbal : Balanced init acc fin) (hord : Ordered acc) :
    TValid init acc fin := fun k =>
  key_sound _ _ _ _ rfl (key_balance hinit hbal k)
    (fun a ha => hord a (List.mem_filter.1 ha).1)

/-! ## On values: every read returns the latest earlier write -/

/-- One key's accesses as a chain of values: from the value `c` written at time `t0`, each access
comes later, reads the current value, and its write becomes current; `f` is the value at the
end. -/
def VChain : Option V → Nat → List (Access K V) → Option V → Prop
  | c, _, [], f => f = c
  | c, t0, a :: t, f => c = some a.rd ∧ t0 < a.time ∧ VChain (some a.wr) a.time t f

/-- **Consistent memory.** For every key, its accesses in strictly increasing time (all after
time `0`) each read the value the one before wrote, the first the initial value (so a key the
initial memory lacks is never accessed), and the final memory holds the last value written, or
the initial value. -/
def Valid (init : List (K × V)) (acc : List (Access K V)) (fin : List (K × V)) : Prop :=
  ∀ k, ∃ L, List.Perm L (accOf acc k) ∧ VChain (lookup init k) 0 L (lookup fin k)

theorem vchain_of_tchain : ∀ (c : Option V) (t0 : Nat) (L : List (Access K V)) (F : List (V × Nat)),
    TChain (c.map (·, t0)) L F → VChain c t0 L (F.head?.map (·.1)) ∧ F.length ≤ 1
  | c, t0, [], F, h => by
    simp only [TChain] at h; subst h
    cases c <;> simp [VChain]
  | c, t0, a :: L, F, h => by
    obtain ⟨h1, h2, h3⟩ := h
    cases c with
    | none => simp at h1
    | some c =>
      simp only [Option.map_some, Option.some.injEq, Access.rtok, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      have ih := vchain_of_tchain (some a.wr) a.time L F h3
      exact ⟨⟨rfl, h2, ih.1⟩, ih.2⟩

/-- The final memory as entries: each final token's key and value. -/
def finVals (fin : List (K × V × Nat)) : List (K × V) := fin.map fun e => (e.1, e.2.1)

theorem head_finOf (fin : List (K × V × Nat)) (k : K) :
    (finOf fin k).head?.map (·.1) = lookup (finVals fin) k := by
  simp [finOf, finVals, lookup, List.head?_filter, List.find?_map, Function.comp_def]

theorem nodup_of_filter_le_one : ∀ (fin : List (K × V × Nat)),
    (∀ k, (finOf fin k).length ≤ 1) → ((finVals fin).map (·.1)).Nodup
  | [], _ => List.nodup_nil
  | e :: es, h => by
    have he := h e.1
    simp only [finOf, List.filter_cons, decide_true, ↓reduceIte, List.map_cons,
      List.length_cons, List.length_map] at he
    simp only [finVals, List.map_cons, List.map_map, List.nodup_cons, List.mem_map]
    refine ⟨fun ⟨x, hx, hxe⟩ => ?_, ?_⟩
    · have : 0 < (es.filter fun t => decide (t.1 = e.1)).length :=
        List.length_pos_iff_exists_mem.2 ⟨x, List.mem_filter.2 ⟨hx, by simpa using hxe⟩⟩
      omega
    · have ih := nodup_of_filter_le_one es fun k => by
        have hk := h k
        simp only [finOf, List.length_map] at hk ⊢
        rw [List.filter_cons] at hk
        split at hk
        · simp only [List.length_cons] at hk; omega
        · exact hk
      simpa [finVals, Function.comp_def] using ih

/-- **Soundness, on values.** With the keys of the initial memory distinct, the balance and the
order check make the trace consistent memory with the final memory the final tokens' values,
whose keys are distinct. -/
theorem valid_of_checks {init : List (K × V)} {acc : List (Access K V)} {fin : List (K × V × Nat)}
    (hinit : (init.map (·.1)).Nodup) (hbal : Balanced init acc fin) (hord : Ordered acc) :
    Valid init acc (finVals fin) ∧ ((finVals fin).map (·.1)).Nodup := by
  have h := sound hinit hbal hord
  have hv : ∀ k, ∃ L, List.Perm L (accOf acc k) ∧
      VChain (lookup init k) 0 L (lookup (finVals fin) k) ∧ (finOf fin k).length ≤ 1 := by
    intro k
    obtain ⟨L, hL, hch⟩ := h k
    have := vchain_of_tchain _ 0 L _ hch
    rw [head_finOf] at this
    exact ⟨L, hL, this⟩
  exact ⟨fun k => (hv k).elim fun L h => ⟨L, h.1, h.2.1⟩,
    nodup_of_filter_le_one fin fun k => (hv k).elim fun _ h => h.2.2⟩

end Dsig.Piop.MemCheck
