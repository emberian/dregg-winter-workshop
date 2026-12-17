import RvLift.Isa.MemLemmas
import RvLift.Arx.Lift

/-!
# Stack slots as a list of writes

The memory after a region's stores is the entry memory with one eight-byte write per slot the
region wrote (`frameMem`), the slots' offsets distinct and, being among `Cfg.slots`, pairwise
eight bytes apart. A load at a slot reads the slot's value, or the entry memory where the
region wrote nothing (`read_frameMem`); a store replaces the slot's value (`write_frameMem`);
instruction fetches, eight bytes away from every slot, read the entry memory (`read32_frameMem`).
-/

namespace RvLift.Arx

open RvLift.Isa RvLift.Isa.Mem

/-- Two eight-byte ranges do not overlap. -/
def Apart (a b : Word) : Prop := 8 ≤ (a - b).toNat ∧ 8 ≤ (b - a).toNat

theorem apartB_iff (a b : Word) : apartB a b = true ↔ Apart a b := by
  simp [apartB, Apart]

theorem Apart.symm {a b : Word} (h : Apart a b) : Apart b a := ⟨h.2, h.1⟩

theorem apart_frame {sp a b : Word} (h : Apart a b) : Apart (sp + a) (sp + b) := by
  have e : ∀ x y : Word, (sp + x) - (sp + y) = x - y := by
    intro x y
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add]
    omega
  exact ⟨by rw [e]; exact h.1, by rw [e]; exact h.2⟩

/-- `Cfg.slots` passes `slotsOk`: two offsets are equal or apart. -/
theorem slotsOk_spec {S : List Word} (h : slotsOk S = true) :
    ∀ a ∈ S, ∀ c ∈ S, a = c ∨ Apart a c := by
  intro a ha c hc
  have := List.all_eq_true.1 (List.all_eq_true.1 h a ha) c hc
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ((apartB_iff a c).1 h1)

theorem write64_comm (m : Mem) {a b : Word} (u v : Word) (h : Apart a b) :
    (m.write64 a u).write64 b v = (m.write64 b v).write64 a u := by
  funext x
  rw [write64_apply, write64_apply, write64_apply, write64_apply]
  by_cases hb : (x - b).toNat < 8 <;> by_cases ha : (x - a).toNat < 8
  · exfalso
    have h1 := h.1
    have h2 := h.2
    simp only [BitVec.toNat_sub] at *
    omega
  all_goals simp only [hb, ha, if_true, if_false]

theorem write64_write64 (m : Mem) (a : Word) (u v : Word) :
    (m.write64 a u).write64 a v = m.write64 a v := by
  funext x
  rw [write64_apply, write64_apply, write64_apply]
  split <;> rfl

/-- Byte `x` of a write of eight bytes at `a`, `x` at least eight bytes from `a`. -/
theorem write64_far (m : Mem) {a x : Word} (v : Word) (h : 8 ≤ (x - a).toNat) : m.write64 a v x = m x := by
  rw [write64_apply, if_neg (by omega)]

theorem read32_write64 (m : Mem) {a p : Word} (v : Word) (h : Apart a p) :
    (m.write64 a v).read32 p = m.read32 p := by
  have hb : ∀ k : Word, k.toNat < 8 → (m.write64 a v) (p + k) = m (p + k) := by
    intro k hk
    apply write64_far m v
    exact Nat.not_lt.1 (fun h' => (far (a := a) (b := p) (k := k) (N := 8) hk h.2 h.1).1 h')
  have h0 : m.write64 a v p = m p := by simpa using hb 0 (by decide)
  simp only [read32, read16, BitVec.add_assoc, BitVec.reduceAdd, hb 1 (by decide), hb 2 (by decide),
    h0]
  rw [hb 3#64 (by decide)]

/-- The memory after writing each slot's value at `sp + offset`, in order. -/
def frameMem (m : Mem) (sp : Word) (val : Sym → Word) (log : List (Word × Sym)) : Mem :=
  log.foldl (fun m e => m.write64 (sp + e.1) (val e.2)) m

theorem frameMem_cons (m : Mem) (sp : Word) (val : Sym → Word) (e : Word × Sym) (log : List (Word × Sym)) :
    frameMem m sp val (e :: log) = frameMem (m.write64 (sp + e.1) (val e.2)) sp val log := rfl

theorem frameMem_append (m : Mem) (sp : Word) (val : Sym → Word) (l l' : List (Word × Sym)) :
    frameMem m sp val (l ++ l') = frameMem (frameMem m sp val l) sp val l' := by
  simp [frameMem, List.foldl_append]

/-- A write apart from every slot commutes with the slots' writes. -/
theorem write_frameMem_comm (sp : Word) (val : Sym → Word) (a v : Word) :
    ∀ (log : List (Word × Sym)) (m : Mem), (∀ e ∈ log, Apart (sp + e.1) a) →
      (frameMem m sp val log).write64 a v = frameMem (m.write64 a v) sp val log
  | [], _, _ => rfl
  | e :: log, m, h => by
    rw [frameMem_cons, frameMem_cons]
    rw [write_frameMem_comm sp val a v log _ (fun e' he' => h e' (List.mem_cons_of_mem _ he')),
      write64_comm m _ _ (h e (List.mem_cons_self ..))]

/-- Offsets drawn from a set whose members are equal or apart. -/
def SlotsIn (S : List Word) (log : List (Word × Sym)) : Prop :=
  (∀ e ∈ log, e.1 ∈ S) ∧ (log.map (·.1)).Nodup

theorem read_frameMem (S : List Word) (hS : ∀ a ∈ S, ∀ c ∈ S, a = c ∨ Apart a c) (sp : Word)
    (val : Sym → Word) (o : Word) (ho : o ∈ S) :
    ∀ (log : List (Word × Sym)) (m : Mem), SlotsIn S log →
      (frameMem m sp val log).read64 (sp + o) =
        match log.find? (·.1 = o) with
        | some e => val e.2
        | none => m.read64 (sp + o)
  | [], m, _ => rfl
  | e :: log, m, ⟨h1, h2⟩ => by
    rw [frameMem_cons]
    have hlog : SlotsIn S log := ⟨fun e' he' => h1 e' (List.mem_cons_of_mem _ he'),
      (List.nodup_cons.1 h2).2⟩
    rw [read_frameMem S hS sp val o ho log _ hlog]
    by_cases he : e.1 = o
    · have hnot : log.find? (·.1 = o) = none := by
        rw [List.find?_eq_none]
        intro e' he' heq
        have : e'.1 ∈ log.map (·.1) := List.mem_map_of_mem he'
        simp only [decide_eq_true_eq] at heq
        rw [heq] at this
        exact (List.nodup_cons.1 h2).1 (by simpa [he] using this)
      rw [hnot, List.find?_cons_of_pos (by simpa using he), ← he]
      exact read64_write64 _ _ _
    · rw [List.find?_cons_of_neg (by simpa using he)]
      split
      · rfl
      · have hap := (hS e.1 (h1 e (List.mem_cons_self ..)) o ho).resolve_left he
        have := apart_frame (sp := sp) hap
        exact read64_write64_of_disjoint _ _ _ _ this.2 this.1

theorem slotsIn_upd {S : List Word} {log : List (Word × Sym)} (h : SlotsIn S log) {o : Word} (ho : o ∈ S)
    (y : Sym) : SlotsIn S (updLog log o y) := by
  unfold updLog
  split
  · refine ⟨?_, ?_⟩
    · intro e he
      simp only [List.mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      split
      · exact ho
      · exact h.1 e' he'
    · have : (log.map fun e => if e.1 = o then (o, y) else e).map (·.1) = log.map (·.1) := by
        simp only [List.map_map]
        apply List.map_congr_left
        intro e _
        simp only [Function.comp]
        split <;> simp_all
      rw [this]; exact h.2
  · rename_i hn
    refine ⟨?_, ?_⟩
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact h.1 e he
      · simp only [List.mem_singleton] at he; subst he; exact ho
    · simp only [List.map_append, List.map_cons, List.map_nil]
      rw [List.nodup_append]
      refine ⟨h.2, by simp, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      intro hab; subst hab
      simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and] at hn
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
      exact hn e he rfl

/-- A store at a slot is the log with the slot's value replaced, or added. -/
theorem write_frameMem (S : List Word) (hS : ∀ a ∈ S, ∀ c ∈ S, a = c ∨ Apart a c) (sp : Word)
    (val : Sym → Word) (o : Word) (ho : o ∈ S) (y : Sym) (log : List (Word × Sym)) (m : Mem)
    (hlog : SlotsIn S log) :
    (frameMem m sp val log).write64 (sp + o) (val y) = frameMem m sp val (updLog log o y) := by
  unfold updLog
  split
  · rename_i hany
    -- replace in place
    suffices ∀ (log : List (Word × Sym)) (m : Mem), SlotsIn S log → log.any (·.1 = o) = true →
        (frameMem m sp val log).write64 (sp + o) (val y) =
          frameMem m sp val (log.map fun e => if e.1 = o then (o, y) else e) from this log m hlog hany
    intro log
    induction log with
    | nil => intro _ _ h; simp at h
    | cons e log ih =>
      intro m hl hany
      have hl' : SlotsIn S log := ⟨fun e' he' => hl.1 e' (List.mem_cons_of_mem _ he'),
        (List.nodup_cons.1 hl.2).2⟩
      rw [List.map_cons, frameMem_cons, frameMem_cons]
      by_cases he : e.1 = o
      · have hnone : ∀ e' ∈ log, e'.1 ≠ o := by
          intro e' he' heq
          have hm : e'.1 ∈ log.map (·.1) := List.mem_map_of_mem he'
          rw [heq, ← he] at hm
          exact (List.nodup_cons.1 hl.2).1 (by simpa using hm)
        have hmap : (log.map fun e => if e.1 = o then (o, y) else e) = log := by
          conv => rhs; rw [← List.map_id log]
          apply List.map_congr_left
          intro e' he'
          simp [hnone e' he']
        simp only [he, ↓reduceIte]
        rw [hmap]
        have hap : ∀ e' ∈ log, Apart (sp + e'.1) (sp + o) := by
          intro e' he'
          exact apart_frame ((hS _ (hl.1 e' (List.mem_cons_of_mem _ he')) o ho).resolve_left (hnone e' he'))
        rw [write_frameMem_comm sp val _ _ log _ hap, ← he, write64_write64]
      · simp only [he, ↓reduceIte]
        have hany' : log.any (·.1 = o) = true := by
          simp only [List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at hany
          exact hany.resolve_left he
        exact ih _ hl' hany'
  · rw [frameMem_append]; rfl

theorem read32_frameMem (sp : Word) (val : Sym → Word) (p : Word) :
    ∀ (log : List (Word × Sym)) (m : Mem), (∀ e ∈ log, Apart (sp + e.1) p) →
      (frameMem m sp val log).read32 p = m.read32 p
  | [], _, _ => rfl
  | e :: log, m, h => by
    rw [frameMem_cons]
    rw [read32_frameMem sp val p log _ (fun e' he' => h e' (List.mem_cons_of_mem _ he')),
      read32_write64 _ _ (h e (List.mem_cons_self ..))]

theorem frameMem_congr (m : Mem) (sp : Word) (f g : Sym → Word) :
    ∀ (log : List (Word × Sym)), (∀ e ∈ log, f e.2 = g e.2) → frameMem m sp f log = frameMem m sp g log := by
  intro log h
  unfold frameMem
  induction log generalizing m with
  | nil => rfl
  | cons e log ih =>
    simp only [List.foldl_cons]
    rw [h e (List.mem_cons_self ..)]
    exact ih _ (fun e' he' => h e' (List.mem_cons_of_mem _ he'))

end RvLift.Arx
