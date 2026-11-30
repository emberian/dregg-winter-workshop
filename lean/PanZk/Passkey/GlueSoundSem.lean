import PanZk.Passkey.Program

/-! # The glue's soundness theorem: what one step does

The source semantics of the steps `lower` emits (`PanZk.Zkvm.Step.exec`), on a memory laid out
from an aligned `base`: a cell address `cellAddr c` evaluates to `base + 8 c`, so a load reads
cell `c`, a store writes it, and a call reads its input cells and writes its output cells. These
lemmas are about the semantics alone; `GlueSoundRun` applies them to the passkey plan. -/

namespace PanZk.Passkey.GlueSound

open PanZk.Pancake PanZk.Compile PanZk.Zkvm

set_option autoImplicit false

theorem ite_t {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by
  simp [h]

theorem ite_f {α : Type} {c : Prop} [Decidable c] (h : ¬c) (a b : α) : (if c then a else b) = b := by
  simp [h]

/-! ## Lists -/

theorem getD_set_eq {α : Type} (l : List α) (i j : Nat) (v d : α) (h : i < l.length) :
    (l.set i v).getD j d = if j = i then v else l.getD j d := by
  by_cases hji : j = i
  · subst hji
    simp [List.getD, h]
  · simp only [hji, ite_false]
    exact getD_set_ne d l i j v (Ne.symm hji)

/-- The values of `n` consecutive cells from `c₀`. -/
theorem map_getD_range (l : List Word) (c₀ : Nat) :
    ∀ n, c₀ + n ≤ l.length → ((List.range n).map (c₀ + ·)).map (l.getD · 0) = (l.drop c₀).take n := by
  intro n hn
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [List.getD, List.getElem_drop]
    rw [List.getElem?_eq_getElem (by omega)]
    rfl

/-! ## Addresses -/

theorem lor_eq_add (a b m : Nat) (ha : a % 2 ^ m = 0) (hb : b < 2 ^ m) : a ||| b = a + b := by
  have h := Nat.shiftLeft_add_eq_or_of_lt hb (a / 2 ^ m)
  rw [Nat.shiftLeft_eq, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ha)] at h
  exact h.symm

/-- The address of cell `c` from `base`. -/
def addrW (base : Word) (c : Nat) : Word := base + BitVec.ofNat 64 (8 * c)

/-- `base` lies so that the `n` cells from it are `base ||| 8 c = base + 8 c` and do not wrap. -/
structure Aligned (base : Word) (n : Nat) : Prop where
  or_eq : ∀ c, c < n → base ||| BitVec.ofNat 64 (8 * c) = addrW base c
  fit : base.toNat + 8 * n ≤ 2 ^ 64

theorem toNat_addrW (base : Word) (n c : Nat) (h : base.toNat + 8 * n ≤ 2 ^ 64) (hc : c < n) :
    (addrW base c).toNat = base.toNat + 8 * c := by
  simp only [addrW, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The prover's condition on `base`: a multiple of `8 · 2^k` with `n ≤ 2^k` cells, the block
inside the address space. -/
theorem aligned_of (base : Word) (n k : Nat) (hb : base.toNat % (8 * 2 ^ k) = 0) (hn : n ≤ 2 ^ k)
    (hfit : base.toNat + 8 * 2 ^ k ≤ 2 ^ 64) : Aligned base n where
  or_eq c hc := by
    have h3 : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [Nat.pow_add]; omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, toNat_addrW base n c (by omega) hc, BitVec.toNat_ofNat]
    have h8 : 8 * c % 2 ^ 64 = 8 * c := Nat.mod_eq_of_lt (by omega)
    rw [h8]
    exact lor_eq_add _ _ (k + 3) (by rw [h3]; exact hb) (by omega)
  fit := by omega

theorem Aligned.mono {base : Word} {n m : Nat} (al : Aligned base n) (h : m ≤ n) : Aligned base m :=
  ⟨fun c hc => al.or_eq c (by omega), by have := al.fit; omega⟩

theorem eval_cellAddr (L : Layout) (s : MSt) (n c : Nat) (al : Aligned L.base n) (hc : c < n)
    (h0 : s.vars.getD 0 0 = L.base) : (cellAddr c).eval L s = (addrW L.base c, true) := by
  unfold cellAddr
  split
  · rename_i h
    subst h
    simp only [FExp.eval, h0, addrW]
    simp
  · simp only [FExp.eval, binopW, h0, al.or_eq c hc]
    rfl

/-! ## Cells -/

theorem selLoad_at : ∀ (mem : List Word) (b a : Word) (c : Nat), c < mem.length →
    b.toNat + 8 * mem.length ≤ 2 ^ 64 → a.toNat = b.toNat + 8 * c →
    selLoad mem b a = (mem.getD c 0, true)
  | [], _, _, _, h, _, _ => absurd h (by simp)
  | m :: ms, b, a, c, hc, hfit, ha => by
    simp only [List.length_cons] at hc hfit
    by_cases h0 : c = 0
    · subst h0
      have : a = b := BitVec.eq_of_toNat_eq (by omega)
      simp [selLoad, this]
    · have hne : (a == b) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h
        have := congrArg BitVec.toNat h
        omega
      have hb8 : (b + 8).toNat = b.toNat + 8 := by
        simp only [BitVec.toNat_add]
        have : (8 : Word).toNat = 8 := rfl
        omega
      simp only [selLoad, hne, Bool.false_eq_true, ite_false]
      rw [selLoad_at ms (b + 8) a (c - 1) (by omega) (by omega) (by omega)]
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      rfl

theorem selStore_false : ∀ (mem : List Word) (b a v : Word), selStore false mem b a v = mem
  | [], _, _, _ => rfl
  | m :: ms, b, a, v => by
    simp only [selStore, Bool.false_and, Bool.false_eq_true, ite_false]
    rw [selStore_false ms]

theorem selStore_at : ∀ (mem : List Word) (b a v : Word) (c : Nat), c < mem.length →
    b.toNat + 8 * mem.length ≤ 2 ^ 64 → a.toNat = b.toNat + 8 * c →
    selStore true mem b a v = mem.set c v
  | [], _, _, _, _, h, _, _ => absurd h (by simp)
  | m :: ms, b, a, v, c, hc, hfit, ha => by
    simp only [List.length_cons] at hc hfit
    by_cases h0 : c = 0
    · subst h0
      have : a = b := BitVec.eq_of_toNat_eq (by omega)
      simp [selStore, this, selStore_false]
    · have hne : (a == b) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h
        have := congrArg BitVec.toNat h
        omega
      have hb8 : (b + 8).toNat = b.toNat + 8 := by
        simp only [BitVec.toNat_add]
        have : (8 : Word).toNat = 8 := rfl
        omega
      simp only [selStore, hne, Bool.and_false, Bool.false_eq_true, ite_false, Bool.not_false,
        Bool.and_true]
      rw [selStore_at ms (b + 8) a v (c - 1) (by omega) (by omega) (by omega)]
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      rfl

theorem selLoad_addrW (mem : List Word) (base : Word) (al : Aligned base mem.length) (c : Nat)
    (hc : c < mem.length) : selLoad mem base (addrW base c) = (mem.getD c 0, true) :=
  selLoad_at mem base _ c hc al.fit (toNat_addrW base mem.length c al.fit hc)

theorem selStore_addrW (mem : List Word) (base : Word) (al : Aligned base mem.length) (c : Nat)
    (hc : c < mem.length) (v : Word) : selStore true mem base (addrW base c) v = mem.set c v :=
  selStore_at mem base _ v c hc al.fit (toNat_addrW base mem.length c al.fit hc)

theorem loadCells_map (mem : List Word) (base : Word) (al : Aligned base mem.length) :
    ∀ cs : List Nat, (∀ c ∈ cs, c < mem.length) →
      loadCells mem base (cs.map (addrW base)) = (cs.map (mem.getD · 0), true)
  | [], _ => rfl
  | c :: cs, h => by
    simp only [List.map_cons, loadCells]
    rw [selLoad_addrW mem base al c (h c List.mem_cons_self),
      loadCells_map mem base al cs (fun c' hc' => h c' (List.mem_cons_of_mem c hc'))]
    rfl

/-- Write `vs` to the cells `cs`, in order. -/
def writeCells : List Word → List Nat → List Word → List Word
  | mem, c :: cs, v :: vs => writeCells (mem.set c v) cs vs
  | mem, _, _ => mem

theorem length_writeCells : ∀ (mem : List Word) (cs : List Nat) (vs : List Word),
    (writeCells mem cs vs).length = mem.length
  | _, [], _ => by simp [writeCells]
  | _, _ :: _, [] => by simp [writeCells]
  | mem, c :: cs, v :: vs => by
    simp only [writeCells]
    rw [length_writeCells, List.length_set]

theorem storeCells_map (base : Word) : ∀ (cs : List Nat) (mem vs : List Word),
    Aligned base mem.length → (∀ c ∈ cs, c < mem.length) → vs.length = cs.length →
      storeCells base mem (cs.map (addrW base)) vs = (writeCells mem cs vs, true)
  | [], _, [], _, _, _ => rfl
  | [], _, _ :: _, _, _, h => by simp at h
  | _ :: _, _, [], _, _, h => by simp at h
  | c :: cs, mem, v :: vs, al, hc, hl => by
    have hc0 : c < mem.length := hc c List.mem_cons_self
    simp only [List.map_cons, storeCells]
    rw [selStore_addrW mem base al c hc0, selLoad_addrW mem base al c hc0]
    rw [storeCells_map base cs (mem.set c v) vs (by simpa using al)
      (fun c' h' => by simpa using hc c' (List.mem_cons_of_mem c h')) (by simpa using hl)]
    rfl

theorem getD_writeCells_range : ∀ (n c₀ : Nat) (mem vs : List Word), vs.length = n →
    c₀ + n ≤ mem.length → ∀ c,
      (writeCells mem ((List.range n).map (c₀ + ·)) vs).getD c 0 =
        if c₀ ≤ c ∧ c < c₀ + n then vs.getD (c - c₀) 0 else mem.getD c 0
  | 0, c₀, mem, vs, _, _, c => by
    simp only [List.range_zero, List.map_nil, writeCells]
    rw [ite_f (by omega)]
  | n + 1, c₀, mem, [], h, _, _ => by simp at h
  | n + 1, c₀, mem, v :: vs, h, hn, c => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hf : ((c₀ + ·) ∘ Nat.succ) = ((c₀ + 1) + ·) := by funext i; simp; omega
    simp only [Nat.add_zero, writeCells, hf]
    rw [getD_writeCells_range n (c₀ + 1) (mem.set c₀ v) vs h (by simp; omega) c,
      getD_set_eq _ _ _ _ _ (by omega)]
    by_cases hc : c = c₀
    · subst hc
      rw [ite_f (by omega), ite_t rfl, ite_t (by omega)]
      simp
    · rw [ite_f hc]
      by_cases hr : c₀ + 1 ≤ c ∧ c < c₀ + 1 + n
      · rw [ite_t hr, ite_t (by omega)]
        obtain ⟨d, hd⟩ : ∃ d, c - c₀ = d + 1 := ⟨c - c₀ - 1, by omega⟩
        rw [hd]
        simp only [List.getD_cons_succ]
        congr 1
        omega
      · rw [ite_f hr, ite_f (by omega)]

/-! ## Lowering -/

theorem lower_append : ∀ (a b : List Ev) (q r : Nat),
    lower (a ++ b) q r = lower a q r ++ lower b (q + (a.map Ev.requests).sum) (r + (a.map Ev.responses).sum)
  | [], b, q, r => by simp [lower]
  | .load x c :: rest, b, q, r => by
    simp only [List.cons_append, lower, lower_append rest b, List.map_cons, List.sum_cons,
      Ev.requests, Ev.responses, List.cons.injEq, true_and]
    congr 2 <;> omega
  | .store qv c v :: rest, b, q, r => by
    simp only [List.cons_append, lower, lower_append rest b, List.map_cons, List.sum_cons,
      Ev.requests, Ev.responses, List.cons.injEq, true_and]
    congr 2 <;> omega
  | .call f ins outs :: rest, b, q, r => by
    simp only [List.cons_append, lower, lower_append rest b, List.map_cons, List.sum_cons,
      Ev.requests, Ev.responses, List.cons.injEq, true_and]
    congr 2 <;> omega

theorem execAll_append (H : Nat → List Word → List Word) (L : Layout) :
    ∀ (a b : List Step) (s : MSt), execAll H L (a ++ b) s = execAll H L b (execAll H L a s)
  | [], _, _ => rfl
  | st :: rest, b, s => execAll_append H L rest b (st.exec H L s)

/-! ## One step -/

/-- The values of the variables of `s`, as a function. -/
abbrev V (s : MSt) (j : Nat) : Word := s.vars.getD j 0

theorem exec_load (H : Nat → List Word → List Word) (L : Layout) (s : MSt) (x q r c : Nat)
    (al : Aligned L.base s.mem.length) (h0 : V s 0 = L.base) (hc : c < s.mem.length)
    (hq : q < s.vars.length) (hr : r < s.vars.length) :
    Step.exec H L (.load x q r (cellAddr c)) s =
      { s with vars := ((s.vars.set q (addrW L.base c)).set r (s.mem.getD c 0)).set x (s.mem.getD c 0) } := by
  have he := eval_cellAddr L s _ c al hc h0
  have h1 : (s.vars.set q (addrW L.base c)).getD q 0 = addrW L.base c := by
    rw [getD_set_eq _ _ _ _ _ hq, ite_t rfl]
  have h2 : ((s.vars.set q (addrW L.base c)).set r (s.mem.getD c 0)).getD r 0 = s.mem.getD c 0 := by
    rw [getD_set_eq _ _ _ _ _ (by simpa using hr), ite_t rfl]
  simp only [Step.exec, Step.src, mexec, FExp.eval, he, ite_true, Bool.not_true, Bool.false_or,
    Bool.and_true, h1, selLoad_addrW s.mem L.base al c hc, h2]

theorem exec_store (H : Nat → List Word → List Word) (L : Layout) (s : MSt) (q qv c : Nat) (v : FExp)
    (al : Aligned L.base s.mem.length) (h0 : V s 0 = L.base) (hc : c < s.mem.length)
    (hq : q < s.vars.length) (hqv : qv < s.vars.length) (hqq : q ≠ qv)
    (hv : (v.eval L { s with vars := s.vars.set q (addrW L.base c) }).2 = true) :
    Step.exec H L (.store q qv (cellAddr c) v) s =
      { s with
        vars := (s.vars.set q (addrW L.base c)).set qv
          (v.eval L { s with vars := s.vars.set q (addrW L.base c) }).1
        mem := s.mem.set c (v.eval L { s with vars := s.vars.set q (addrW L.base c) }).1 } := by
  have he := eval_cellAddr L s _ c al hc h0
  generalize hw : v.eval L { s with vars := s.vars.set q (addrW L.base c) } = w at hv ⊢
  obtain ⟨w, wok⟩ := w
  simp only at hv
  subst hv
  have h1 : ((s.vars.set q (addrW L.base c)).set qv w).getD qv 0 = w := by
    rw [getD_set_eq _ _ _ _ _ (by simpa using hqv), ite_t rfl]
  have h2 : ((s.vars.set q (addrW L.base c)).set qv w).getD q 0 = addrW L.base c := by
    rw [getD_set_eq _ _ _ _ _ (by simpa using hqv), ite_f hqq, getD_set_eq _ _ _ _ _ hq, ite_t rfl]
  simp only [Step.exec, Step.src, mexec, FExp.eval, he, ite_true, Bool.not_true, Bool.false_or,
    Bool.and_true, hw, h1, h2, selStore_addrW s.mem L.base al c hc, selLoad_addrW s.mem L.base al c hc]

theorem map_range_getD {β : Type} (l : List Nat) (f : Nat → β) :
    (List.range l.length).map (fun k => f (l.getD k 0)) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [List.getD, List.getElem?_eq_getElem h1]

theorem readVars_range (s : MSt) (q m : Nat) (g : Nat → Word) (h : ∀ k < m, V s (q + k) = g k) :
    readVars s ((List.range m).map (q + ·)) = (List.range m).map g := by
  simp only [readVars, List.map_map]
  apply List.map_congr_left
  intro k hk
  exact h k (List.mem_range.mp hk)

theorem mexec_seq (L : Layout) (a b : FStmt) (en : Bool) (s : MSt) :
    mexec L (.seq a b) en s = mexec L b en (mexec L a en s) := rfl

theorem mexec_assignCells (L : Layout) (n : Nat) (al : Aligned L.base n) :
    ∀ (cs : List Nat) (q : Nat) (s : MSt), 0 < q → q + cs.length ≤ s.vars.length →
      (∀ c ∈ cs, c < n) → V s 0 = L.base →
      (mexec L (seqAll (assignCells q cs)) true s).mem = s.mem ∧
      (mexec L (seqAll (assignCells q cs)) true s).ok = s.ok ∧
      (mexec L (seqAll (assignCells q cs)) true s).vars.length = s.vars.length ∧
      (∀ k < cs.length, V (mexec L (seqAll (assignCells q cs)) true s) (q + k) = addrW L.base (cs.getD k 0)) ∧
      (∀ j, (j < q ∨ q + cs.length ≤ j) → V (mexec L (seqAll (assignCells q cs)) true s) j = V s j)
  | [], q, s, _, _, _, _ => by simp [assignCells, seqAll, mexec]
  | c :: cs, q, s, hq, hlen, hc, h0 => by
    simp only [List.length_cons] at hlen
    have hc0 : c < n := hc c List.mem_cons_self
    have hs1 : mexec L (.assign q (cellAddr c)) true s =
        { s with vars := s.vars.set q (addrW L.base c) } := by
      simp only [mexec, eval_cellAddr L s n c al hc0 h0, ite_true, Bool.not_true, Bool.false_or,
        Bool.and_true]
    have h0' : V { s with vars := s.vars.set q (addrW L.base c) } 0 = L.base := by
      simp only [V]
      rw [getD_set_eq _ _ _ _ _ (by omega), ite_f (by omega)]
      exact h0
    obtain ⟨hm, hok, hl, hin, hout⟩ := mexec_assignCells L n al cs (q + 1)
      { s with vars := s.vars.set q (addrW L.base c) } (by omega) (by simp; omega)
      (fun c' h' => hc c' (List.mem_cons_of_mem c h')) h0'
    simp only [assignCells, seqAll]
    rw [mexec_seq, hs1]
    simp only [List.length_set] at hl
    refine ⟨hm, hok, hl, ?_, ?_⟩
    · intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        refine (hout q (by omega)).trans ?_
        simp only [V]
        rw [getD_set_eq _ _ _ _ _ (by omega), ite_t rfl]
        rfl
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have := hin k' (by simp at hk; omega)
        rw [show q + (k' + 1) = q + 1 + k' by omega, this]
        rfl
    · intro j hj
      rw [hout j (by simp at hj ⊢; omega)]
      simp only [V]
      rw [getD_set_eq _ _ _ _ _ (by omega), ite_f (by simp at hj; omega)]

/-- The step `lower` emits for a call. -/
def callStep (f : Nat) (ins outs : List Nat) (q : Nat) : Step :=
  .call f (seqAll (assignCells q (ins ++ outs))) ((List.range ins.length).map (q + ·))
    ((List.range outs.length).map (q + ins.length + ·))

theorem lower_call (f : Nat) (ins outs : List Nat) (rest : List Ev) (q r : Nat) :
    lower (.call f ins outs :: rest) q r =
      callStep f ins outs q :: lower rest (q + ins.length + outs.length) r := rfl

theorem exec_call (H : Nat → List Word → List Word) (L : Layout) (s : MSt) (f : Nat)
    (ins outs : List Nat) (q : Nat)
    (al : Aligned L.base s.mem.length) (h0 : V s 0 = L.base) (hq : 0 < q)
    (hqN : q + ins.length + outs.length ≤ s.vars.length)
    (hin : ∀ c ∈ ins, c < s.mem.length) (hout : ∀ c ∈ outs, c < s.mem.length)
    (hlen : (H f (ins.map (s.mem.getD · 0))).length = outs.length) :
    (Step.exec H L (callStep f ins outs q) s).mem =
        writeCells s.mem outs (H f (ins.map (s.mem.getD · 0))) ∧
      (Step.exec H L (callStep f ins outs q) s).ok = s.ok ∧
      (Step.exec H L (callStep f ins outs q) s).vars.length = s.vars.length ∧
      ∀ j, (j < q ∨ q + ins.length + outs.length ≤ j) →
        V (Step.exec H L (callStep f ins outs q) s) j = V s j := by
  have hio : ∀ c ∈ ins ++ outs, c < s.mem.length := by
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact hin c h
    · exact hout c h
  obtain ⟨hm, hok, hl, hset, hfr⟩ := mexec_assignCells L s.mem.length al (ins ++ outs) q s hq
    (by simp; omega) hio h0
  generalize hs1 : mexec L (seqAll (assignCells q (ins ++ outs))) true s = s1 at hm hok hl hset hfr
  have hri : readVars s1 ((List.range ins.length).map (q + ·)) = ins.map (addrW L.base) := by
    rw [readVars_range s1 q ins.length (fun k => addrW L.base (ins.getD k 0)), map_range_getD]
    intro k hk
    rw [hset k (by simp; omega)]
    simp [List.getD, List.getElem?_append_left hk]
  have hro : readVars s1 ((List.range outs.length).map (q + ins.length + ·)) =
      outs.map (addrW L.base) := by
    rw [readVars_range s1 (q + ins.length) outs.length (fun k => addrW L.base (outs.getD k 0)),
      map_range_getD]
    intro k hk
    rw [Nat.add_assoc, hset (ins.length + k) (by simp; omega)]
    simp [List.getD, List.getElem?_append_right]
  simp only [Step.exec, callStep, hs1, hri, hro, callMem]
  rw [hm, loadCells_map s.mem L.base al ins hin]
  simp only
  rw [storeCells_map L.base outs s.mem _ al hout hlen]
  simp only [Bool.and_true, hok]
  exact ⟨trivial, trivial, hl, fun j hj => hfr j (by simp only [List.length_append]; omega)⟩

theorem exec_load_spec (H : Nat → List Word → List Word) (L : Layout) (s : MSt) (x q r c : Nat)
    (al : Aligned L.base s.mem.length) (h0 : V s 0 = L.base) (hc : c < s.mem.length)
    (hq : q < s.vars.length) (hr : r < s.vars.length) (hx : x < s.vars.length) :
    (Step.exec H L (.load x q r (cellAddr c)) s).mem = s.mem ∧
      (Step.exec H L (.load x q r (cellAddr c)) s).ok = s.ok ∧
      (Step.exec H L (.load x q r (cellAddr c)) s).vars.length = s.vars.length ∧
      V (Step.exec H L (.load x q r (cellAddr c)) s) x = s.mem.getD c 0 ∧
      ∀ j, j ≠ x → j ≠ q → j ≠ r → V (Step.exec H L (.load x q r (cellAddr c)) s) j = V s j := by
  rw [exec_load H L s x q r c al h0 hc hq hr]
  refine ⟨rfl, rfl, by simp, ?_, ?_⟩
  · simp only [V]
    rw [getD_set_eq _ _ _ _ _ (by simp; omega), ite_t rfl]
  · intro j hjx hjq hjr
    simp only [V]
    rw [getD_set_eq _ _ _ _ _ (by simp; omega), ite_f hjx, getD_set_eq _ _ _ _ _ (by simp; omega),
      ite_f hjr, getD_set_eq _ _ _ _ _ hq, ite_f hjq]

/-! ## Runs of loads and stores -/

/-- Loads of the cells `C i` into the variables `X i`, `i < n`. -/
def loadsPlan (X C : Nat → Nat) (n : Nat) : List Ev := (List.range n).map fun i => .load (X i) (C i)

/-- Stores of `E i` into the cells `C i` through the value variables `X i`, `i < n`. -/
def storesPlan (X C : Nat → Nat) (E : Nat → FExp) (n : Nat) : List Ev :=
  (List.range n).map fun i => .store (X i) (C i) (E i)

theorem loadsPlan_succ (X C : Nat → Nat) (n : Nat) :
    loadsPlan X C (n + 1) = loadsPlan X C n ++ [.load (X n) (C n)] := by
  simp [loadsPlan, List.range_succ]

theorem storesPlan_succ (X C : Nat → Nat) (E : Nat → FExp) (n : Nat) :
    storesPlan X C E (n + 1) = storesPlan X C E n ++ [.store (X n) (C n) (E n)] := by
  simp [storesPlan, List.range_succ]

theorem reqs_loadsPlan (X C : Nat → Nat) : ∀ n, ((loadsPlan X C n).map Ev.requests).sum = n
  | 0 => rfl
  | n + 1 => by
    rw [loadsPlan_succ, List.map_append, List.sum_append, reqs_loadsPlan X C n]
    rfl

theorem resps_loadsPlan (X C : Nat → Nat) : ∀ n, ((loadsPlan X C n).map Ev.responses).sum = n
  | 0 => rfl
  | n + 1 => by
    rw [loadsPlan_succ, List.map_append, List.sum_append, resps_loadsPlan X C n]
    rfl

theorem reqs_storesPlan (X C : Nat → Nat) (E : Nat → FExp) :
    ∀ n, ((storesPlan X C E n).map Ev.requests).sum = n
  | 0 => rfl
  | n + 1 => by
    rw [storesPlan_succ, List.map_append, List.sum_append, reqs_storesPlan X C E n]
    rfl

theorem resps_storesPlan (X C : Nat → Nat) (E : Nat → FExp) :
    ∀ n, ((storesPlan X C E n).map Ev.responses).sum = 0
  | 0 => rfl
  | n + 1 => by
    rw [storesPlan_succ, List.map_append, List.sum_append, resps_storesPlan X C E n]
    rfl

theorem exec_loads (H : Nat → List Word → List Word) (L : Layout) (X C : Nat → Nat) (q r : Nat) :
    ∀ (n : Nat) (s : MSt), Aligned L.base s.mem.length → V s 0 = L.base →
      (∀ i < n, C i < s.mem.length) →
      (∀ i < n, X i < s.vars.length ∧ X i ≠ 0 ∧ (X i < q ∨ q + n ≤ X i) ∧ (X i < r ∨ r + n ≤ X i)) →
      (∀ i < n, ∀ i' < n, X i = X i' → i = i') →
      0 < q → 0 < r → q + n ≤ s.vars.length → r + n ≤ s.vars.length →
      (execAll H L (lower (loadsPlan X C n) q r) s).mem = s.mem ∧
      (execAll H L (lower (loadsPlan X C n) q r) s).ok = s.ok ∧
      (execAll H L (lower (loadsPlan X C n) q r) s).vars.length = s.vars.length ∧
      (∀ i < n, V (execAll H L (lower (loadsPlan X C n) q r) s) (X i) = s.mem.getD (C i) 0) ∧
      (∀ j, (∀ i < n, j ≠ X i) → (j < q ∨ q + n ≤ j) → (j < r ∨ r + n ≤ j) →
        V (execAll H L (lower (loadsPlan X C n) q r) s) j = V s j)
  | 0, s, _, _, _, _, _, _, _, _, _ => by
    simp only [loadsPlan, List.range_zero, List.map_nil, lower, execAll]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp
  | n + 1, s, al, h0, hC, hX, hinj, hq, hr, hqN, hrN => by
    obtain ⟨hm, hok, hl, hset, hfr⟩ := exec_loads H L X C q r n s al h0
      (fun i hi => hC i (by omega))
      (fun i hi => by have := hX i (by omega); omega)
      (fun i hi i' hi' => hinj i (by omega) i' (by omega)) hq hr (by omega) (by omega)
    rw [loadsPlan_succ, lower_append, execAll_append, reqs_loadsPlan, resps_loadsPlan]
    generalize hs1 : execAll H L (lower (loadsPlan X C n) q r) s = s1 at hm hok hl hset hfr
    have hXn := hX n (by omega)
    have h01 : V s1 0 = L.base := by
      rw [hfr 0 (fun i hi => by have := hX i (by omega); omega) (by omega) (by omega)]
      exact h0
    simp only [lower, execAll]
    rw [exec_load H L s1 (X n) (q + n) (r + n) (C n) (by rw [hm]; exact al) h01
      (by rw [hm]; exact hC n (by omega)) (by omega) (by omega)]
    simp only [hm]
    have e3 : ∀ j, V { s1 with vars := ((s1.vars.set (q + n) (addrW L.base (C n))).set (r + n)
        (s.mem.getD (C n) 0)).set (X n) (s.mem.getD (C n) 0) } j =
        if j = X n then s.mem.getD (C n) 0 else if j = r + n then s.mem.getD (C n) 0 else
          if j = q + n then addrW L.base (C n) else V s1 j := by
      intro j
      simp only [V]
      rw [getD_set_eq _ _ _ _ _ (by simp; omega), getD_set_eq _ _ _ _ _ (by simp; omega),
        getD_set_eq _ _ _ _ _ (by omega)]
    refine ⟨trivial, hok, by simp [hl], ?_, ?_⟩
    · intro i hi
      rw [e3]
      by_cases hin : i = n
      · subst hin
        rw [ite_t rfl]
      · have hne : X i ≠ X n := fun h => hin (hinj i hi n (by omega) h)
        have hXi := hX i hi
        rw [ite_f hne, ite_f (by omega), ite_f (by omega)]
        exact hset i (by omega)
    · intro j hj hjq hjr
      rw [e3, ite_f (hj n (by omega)), ite_f (by omega), ite_f (by omega)]
      exact hfr j (fun i hi => hj i (by omega)) (by omega) (by omega)

theorem exec_stores (H : Nat → List Word → List Word) (L : Layout) (X C : Nat → Nat) (E : Nat → FExp)
    (q : Nat) (r : Nat) (D : Nat → Prop) (s₀ : MSt) :
    ∀ (n : Nat) (s : MSt), Aligned L.base s.mem.length → V s 0 = L.base →
      (∀ i < n, ∀ s' : MSt, (∀ j, D j → V s' j = V s₀ j) → (E i).eval L s' = (E i).eval L s₀) →
      (∀ i < n, ((E i).eval L s₀).2 = true) →
      (∀ j, D j → V s j = V s₀ j) →
      (∀ i < n, ¬ D (X i)) → (∀ k < n, ¬ D (q + k)) →
      (∀ i < n, C i < s.mem.length) →
      (∀ i < n, ∀ i' < n, C i = C i' → i = i') →
      (∀ i < n, X i < s.vars.length ∧ X i ≠ 0 ∧ (X i < q ∨ q + n ≤ X i)) →
      0 < q → q + n ≤ s.vars.length →
      (execAll H L (lower (storesPlan X C E n) q r) s).ok = s.ok ∧
      (execAll H L (lower (storesPlan X C E n) q r) s).vars.length = s.vars.length ∧
      (execAll H L (lower (storesPlan X C E n) q r) s).mem.length = s.mem.length ∧
      (∀ i < n, (execAll H L (lower (storesPlan X C E n) q r) s).mem.getD (C i) 0 =
        ((E i).eval L s₀).1) ∧
      (∀ c, (∀ i < n, c ≠ C i) →
        (execAll H L (lower (storesPlan X C E n) q r) s).mem.getD c 0 = s.mem.getD c 0) ∧
      (∀ j, (∀ i < n, j ≠ X i) → (j < q ∨ q + n ≤ j) →
        V (execAll H L (lower (storesPlan X C E n) q r) s) j = V s j)
  | 0, s, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp only [storesPlan, List.range_zero, List.map_nil, lower, execAll]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  | n + 1, s, al, h0, hst, hev, hD, hXD, hqD, hC, hinj, hX, hq, hqN => by
    obtain ⟨hok, hl, hml, hset, hmfr, hfr⟩ := exec_stores H L X C E q r D s₀ n s al h0
      (fun i hi => hst i (by omega)) (fun i hi => hev i (by omega)) hD
      (fun i hi => hXD i (by omega)) (fun k hk => hqD k (by omega)) (fun i hi => hC i (by omega))
      (fun i hi i' hi' => hinj i (by omega) i' (by omega))
      (fun i hi => by have := hX i (by omega); omega) hq (by omega)
    rw [storesPlan_succ, lower_append, execAll_append, reqs_storesPlan, resps_storesPlan]
    generalize hs1 : execAll H L (lower (storesPlan X C E n) q r) s = s1 at hok hl hml hset hmfr hfr
    have hXn := hX n (by omega)
    have h01 : V s1 0 = L.base := by
      rw [hfr 0 (fun i hi => by have := hX i (by omega); omega) (by omega)]
      exact h0
    have hD1 : ∀ j, D j → V { s1 with vars := s1.vars.set (q + n) (addrW L.base (C n)) } j = V s₀ j := by
      intro j hj
      simp only [V]
      rw [getD_set_eq _ _ _ _ _ (by omega), ite_f (fun (h : j = q + n) => hqD n (by omega) (h ▸ hj))]
      have hjq : j < q ∨ q + n ≤ j := by
        rcases Nat.lt_or_ge j q with h | h
        · exact Or.inl h
        · rcases Nat.lt_or_ge j (q + n) with h' | h'
          · exact absurd (by rw [show q + (j - q) = j by omega]; exact hj) (hqD (j - q) (by omega))
          · exact Or.inr h'
      exact (hfr j (fun i hi (h : j = X i) => hXD i (by omega) (h ▸ hj)) hjq).trans (hD j hj)
    have hEn := hst n (by omega) _ hD1
    simp only [lower, execAll]
    have alm : Aligned L.base s1.mem.length := by rw [hml]; exact al
    rw [exec_store H L s1 (q + n) (X n) (C n) (E n) alm h01 (by rw [hml]; exact hC n (by omega))
      (by omega) (by omega) (by omega) (by rw [hEn]; exact hev n (by omega))]
    rw [hEn]
    refine ⟨hok, by simp [hl], by simp [hml], ?_, ?_, ?_⟩
    · intro i hi
      rw [getD_set_eq _ _ _ _ _ (by rw [hml]; exact hC n (by omega))]
      by_cases hin : i = n
      · subst hin
        rw [ite_t rfl]
      · rw [ite_f (fun h => hin (hinj i hi n (by omega) h))]
        exact hset i (by omega)
    · intro c hc
      rw [getD_set_eq _ _ _ _ _ (by rw [hml]; exact hC n (by omega)), ite_f (hc n (by omega))]
      exact hmfr c (fun i hi => hc i (by omega))
    · intro j hj hjq
      simp only [V]
      rw [getD_set_eq _ _ _ _ _ (by simp; omega), ite_f (hj n (by omega)),
        getD_set_eq _ _ _ _ _ (by omega), ite_f (by omega)]
      exact hfr j (fun i hi => hj i (by omega)) (by omega)

end PanZk.Passkey.GlueSound
