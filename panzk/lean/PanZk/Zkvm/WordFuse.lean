import PanZk.Zkvm.WordCompile

/-! # `PanZk.Zkvm.WordFuse` — values that need no committed word

An AND with a constant (`andFuse?`), a shift of a form whose own shifts compose with it (`shiftC?`)
and the bit 0 of a form moved to bit 63 (`topForm?`), which `sar 63` then spreads over the word.

A comparison's value is the mask `sar 63` of its borrow scan, and `mask & 1` is `srl 63` of the same
word: the AND of a linear form with a constant is often a linear form again, with operations the
two-byte tags carry (`ShiftOp.InWprg`). `WordLin.andFuse?` finds it when it does, and the region
compiler (`SemVmRegionsEmit.SemReg.opAnd`) then keeps the form where it would commit a word and a row.

A low mask leaves a field of the word (`ShiftOp.field`), and so does a shift right of a shift left.
`Dsig.Compiler.SlabMask` searches all operations, every `rsm` included. The rules here are the ones
regions hit, decided by comparing shift amounts so that a compiled region stays cheap to reduce. -/

namespace PanZk.Zkvm.WordCompile

set_option autoImplicit false

/-- `n` when `c` is the mask of the low `n + 1` bits. -/
def lowLen? (c : BitVec 64) : Option (Fin 64) :=
  if h : c.toNat.log2 < 64 ∧ BitVec.allOnes 64 >>> (63 - c.toNat.log2) = c then some ⟨c.toNat.log2, h.1⟩ else none

/-- `op x &&& c` as one operation: a field (`ShiftOp.field`) when `c` is a low mask, a shift when `c`
keeps what the shift leaves, and the high half of a word a 32-bit lane kept in place. -/
def ShiftOp.andC? (c : BitVec 64) : ShiftOp → Option ShiftOp
  | .id =>
    if c = 0xffffffff00000000#64 then some (.laneRot32 true true 0 false)
    else (lowLen? c).map (.field 0)
  | .sar s =>
    if s = 63 ∧ c = 1#64 then some (.srl 63)
    else (lowLen? c).map (.field ⟨min s.toNat 63, by omega⟩)
  | .srl s =>
    if s.toNat < 64 ∧ (BitVec.allOnes 64 >>> s.toNat) &&& c = BitVec.allOnes 64 >>> s.toNat then some (.srl s)
    else match lowLen? c with
      | some n => if h : s.toNat + n.val < 64 then some (.field ⟨s.toNat, by omega⟩ n) else none
      | none => none
  | .rsm r a m =>
    match ShiftOp.field? (.rsm r a m), lowLen? c with
    | some (s, l), some n => some (.field s ⟨min l.val n.val, by omega⟩)
    | _, _ => none
  | _ => none

private theorem ones_shr (s i : Nat) :
    (BitVec.allOnes 64 >>> s).getLsbD i = decide (s + i < 64) := by
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]

private theorem rotateRight_none {n : Nat} (x : BitVec n) : x.rotateRight 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_rotateRight_of_lt (by omega)]
  simp [hi]

private theorem lowLen?_bit {c : BitVec 64} {n : Fin 64} (h : lowLen? c = some n) (i : Nat) :
    c.getLsbD i = decide (i ≤ n.val) := by
  unfold lowLen? at h
  split at h
  · rename_i hc
    cases h
    have hb := ones_shr (63 - c.toNat.log2) i
    rw [hc.2] at hb
    rw [hb]
    have := hc.1
    simp only [decide_eq_decide]
    omega
  · cases h

/-- Bit `i` of a field: bit `s + i` of the word (its top bit past the end), for `i ≤ n`. -/
theorem ShiftOp.field_bit (s n : Fin 64) (x : BitVec 64) {i : Nat} (hi : i < 64) :
    ((ShiftOp.field s n).eval x).getLsbD i = (decide (i ≤ n.val) && x.getLsbD (min (s.val + i) 63)) := by
  show (((x.rotateRight 0).sshiftRight s.val) &&&
    Dsig.Compiler.SlabCircuit.MaskCode.bits ⟨6, 0, n⟩).getLsbD i = _
  have hm : (Dsig.Compiler.SlabCircuit.MaskCode.bit ⟨6, 0, n⟩ i) = decide (i ≤ n.val) := by
    show decide ((i + 64 - 0) % 2 ^ 6 ≤ n.val) = _
    rw [show (i + 64 - 0) % 2 ^ 6 = i by omega]
  rw [rotateRight_none, BitVec.getLsbD_and, Dsig.Compiler.SlabCircuit.MaskCode.getLsbD_bits, hm,
    BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
  simp only [show ¬ 64 ≤ i by omega, hi, decide_false, decide_true, Bool.not_false, Bool.true_and]
  rw [Bool.and_comm]
  congr 1
  split
  · rw [show min (s.val + i) 63 = s.val + i by omega]
  · rw [show min (s.val + i) 63 = 64 - 1 by omega]

private theorem high_half (x : BitVec 64) :
    (ShiftOp.laneRot32 true true 0 false).eval x = x &&& 0xffffffff00000000#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hc : (0xffffffff00000000#64 : BitVec 64).getLsbD i = decide (32 ≤ i) := by
    revert hi; revert i; decide
  rw [BitVec.getLsbD_and, hc]
  simp only [ShiftOp.eval, putLane32, getLane32, Bool.false_eq_true, ↓reduceIte]
  have hr : ((0 : UInt8).toNat % 32) = 0 := rfl
  rw [hr, rotateRight_none, BitVec.getLsbD_append]
  by_cases h : i < 32
  · simp [h, show ¬ 32 ≤ i by omega]
  · simp [h, show 32 ≤ i by omega, show i - 32 < 32 by omega,
      show 32 + (i - 32) = i by omega]

theorem ShiftOp.andC?_eval {op op' : ShiftOp} {c : BitVec 64} (h : op.andC? c = some op')
    (x : BitVec 64) : op'.eval x = op.eval x &&& c := by
  cases op <;> simp only [ShiftOp.andC?] at h <;> try cases h
  case id =>
    split at h
    · rename_i hc; cases h; subst hc; exact high_half x
    · obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [field_bit 0 n x hi, BitVec.getLsbD_and, lowLen?_bit hn, Bool.and_comm]
      simp only [ShiftOp.eval, show min ((0 : Fin 64).val + i) 63 = i by show min (0 + i) 63 = i; omega]
  case sar s =>
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      cases h
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have h1 : (1#64 : BitVec 64).getLsbD i = decide (i = 0) := by
        simp [BitVec.getLsbD_one]
      show (x >>> 63).getLsbD i = (x.sshiftRight 63 &&& 1#64).getLsbD i
      rw [BitVec.getLsbD_and, h1, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_sshiftRight]
      by_cases h0 : i = 0
      · subst h0; simp
      · simp only [h0, decide_false, Bool.and_false]
        exact BitVec.getLsbD_of_ge x _ (by omega)
    · obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [field_bit _ n x hi, BitVec.getLsbD_and, lowLen?_bit hn, Bool.and_comm]
      congr 1
      simp only [ShiftOp.eval]
      rw [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
      simp only [show ¬ 64 ≤ i by omega, decide_false, Bool.not_false, Bool.true_and]
      split
      · rw [show min (min s.toNat 63 + i) 63 = min s.toNat 63 + i by omega]
      · rw [show min (min s.toNat 63 + i) 63 = 64 - 1 by omega]
  case srl s =>
    split at h
    · rename_i hc
      obtain ⟨hs, hm⟩ := hc
      cases h
      simp only [ShiftOp.eval, show ¬ s.toNat ≥ 64 by omega, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
      by_cases hin : s.toNat + i < 64
      · have := congrArg (fun v => v.getLsbD i) hm
        simp only [BitVec.getLsbD_and, ones_shr, hin, decide_true, Bool.true_and] at this
        rw [this, Bool.and_true]
      · rw [BitVec.getLsbD_of_ge x _ (by omega), Bool.false_and]
    · split at h
      · rename_i n hn
        split at h
        · rename_i hlt
          cases h
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          rw [field_bit _ n x hi, BitVec.getLsbD_and, lowLen?_bit hn, Bool.and_comm]
          simp only [ShiftOp.eval, show ¬ s.toNat ≥ 64 by omega, ↓reduceIte, BitVec.getLsbD_ushiftRight]
          by_cases hin : i ≤ n.val
          · rw [show min (s.toNat + i) 63 = s.toNat + i by omega]
          · simp [hin]
        · cases h
      · cases h
  case rsm r a m =>
    split at h
    · rename_i s l n hf hn
      cases h
      rw [ShiftOp.field?_eq hf]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [field_bit _ _ x hi, BitVec.getLsbD_and, field_bit _ _ x hi, lowLen?_bit hn]
      by_cases h1 : i ≤ l.val <;> by_cases h2 : i ≤ n.val <;>
        simp [h1, h2, show (i ≤ min l.val n.val) = (i ≤ l.val ∧ i ≤ n.val) by simp only [eq_iff_iff]; omega]
    · cases h

theorem ShiftOp.andC?_inWprg {op op' : ShiftOp} {c : BitVec 64} (h : op.andC? c = some op') :
    op'.InWprg = true := by
  cases op <;> simp only [ShiftOp.andC?] at h <;> try cases h
  case id =>
    split at h
    · cases h; rfl
    · obtain ⟨n, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  case sar s =>
    split at h
    · cases h; rfl
    · obtain ⟨n, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  case srl s =>
    split at h
    · cases h; rfl
    · split at h
      · split at h <;> cases h; rfl
      · cases h
  case rsm r a m =>
    split at h
    · cases h; rfl
    · cases h

/-! ## Forms -/

/-- Each term's operation replaced by `f` of it, when `f` answers for all of them. -/
def mapOps? (f : ShiftOp → Option ShiftOp) : List (Nat × ShiftOp) → Option (List (Nat × ShiftOp))
  | [] => some []
  | t :: ts =>
    match f t.2, mapOps? f ts with
    | some op, some rest => some ((t.1, op) :: rest)
    | _, _ => none

theorem mapOps?_mem {f : ShiftOp → Option ShiftOp} :
    ∀ {ts ts' : List (Nat × ShiftOp)}, mapOps? f ts = some ts' →
      ∀ t ∈ ts', ∃ u ∈ ts, u.1 = t.1 ∧ f u.2 = some t.2
  | [], ts', h, t, ht => by cases h; cases ht
  | u :: ts, ts', h, t, ht => by
    simp only [mapOps?] at h
    split at h
    · rename_i op rest ho hr
      cases h
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨u, List.mem_cons_self, rfl, ho⟩
      · obtain ⟨v, hv, e⟩ := mapOps?_mem hr t ht
        exact ⟨v, List.mem_cons_of_mem _ hv, e⟩
    · cases h

private theorem eval_cons (c : BitVec 64) (t : Nat × ShiftOp) (ts : List (Nat × ShiftOp))
    (w : Nat → BitVec 64) :
    WordLin.eval ⟨c, t :: ts⟩ w = t.2.eval (w t.1) ^^^ WordLin.eval ⟨c, ts⟩ w := by
  have h := WordLin.eval_xor (WordLin.shift t.1 t.2) ⟨c, ts⟩ w
  rw [WordLin.eval_shift] at h
  rw [← h]
  simp [WordLin.xor, WordLin.shift]

/-- A map `g` of words that distributes over XOR, computed term by term. -/
theorem mapOps?_eval {f : ShiftOp → Option ShiftOp} {g : BitVec 64 → BitVec 64}
    (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y)
    (hf : ∀ op op', f op = some op' → ∀ x, op'.eval x = g (op.eval x)) (c : BitVec 64) :
    ∀ {ts ts' : List (Nat × ShiftOp)}, mapOps? f ts = some ts' →
      ∀ w : Nat → BitVec 64, WordLin.eval ⟨g c, ts'⟩ w = g (WordLin.eval ⟨c, ts⟩ w)
  | [], ts', h, w => by cases h; rfl
  | u :: ts, ts', h, w => by
    simp only [mapOps?] at h
    split at h
    · rename_i op rest ho hr
      cases h
      rw [eval_cons, eval_cons, hg, hf _ _ ho, mapOps?_eval hg hf c hr w]
    · cases h

/-- `l &&& c` as a form, when it needs no word. -/
def WordLin.andC? (l : WordLin) (c : BitVec 64) : Option WordLin :=
  if c = BitVec.allOnes 64 then some l
  else if c = 0#64 then some WordLin.zero
  else (mapOps? (ShiftOp.andC? c) l.terms).map fun ts => ⟨l.constWord &&& c, ts⟩

theorem WordLin.andC?_eval {l l' : WordLin} {c : BitVec 64} (h : l.andC? c = some l')
    (w : Nat → BitVec 64) : l'.eval w = l.eval w &&& c := by
  unfold WordLin.andC? at h
  split at h
  · rename_i hc; cases h; subst hc; exact BitVec.and_allOnes.symm
  · split at h
    · rename_i hc; cases h; subst hc; simp
    · obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.mp h
      refine mapOps?_eval (g := (· &&& c)) (fun x y => ?_) (fun _ _ ho x => ShiftOp.andC?_eval ho x) _ hts w
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
      cases x.getLsbD i <;> cases y.getLsbD i <;> cases c.getLsbD i <;> rfl

/-- `a &&& b` as a form, when one side is a constant and the result needs no word. -/
def WordLin.andFuse? (a b : WordLin) : Option WordLin :=
  if b.terms = [] then a.andC? b.constWord
  else if a.terms = [] then b.andC? a.constWord
  else none

private theorem eval_const_of {l : WordLin} (h : l.terms = []) (w : Nat → BitVec 64) :
    l.eval w = l.constWord := by
  obtain ⟨c, ts⟩ := l; cases h; rfl

theorem WordLin.andFuse?_eval {a b l : WordLin} (h : a.andFuse? b = some l) (w : Nat → BitVec 64) :
    l.eval w = a.eval w &&& b.eval w := by
  unfold WordLin.andFuse? at h
  split at h
  · rename_i hb; rw [WordLin.andC?_eval h, eval_const_of hb]
  · split at h
    · rename_i ha; rw [WordLin.andC?_eval h, eval_const_of ha, BitVec.and_comm]
    · cases h

/-- A fused form reads only words its arguments read. -/
theorem WordLin.andFuse?_mem {a b l : WordLin} (h : a.andFuse? b = some l) :
    ∀ t ∈ l.terms, ∃ u ∈ a.terms ++ b.terms, u.1 = t.1 := by
  have go : ∀ {x l : WordLin} {c : BitVec 64}, x.andC? c = some l → ∀ t ∈ l.terms, ∃ u ∈ x.terms, u.1 = t.1 := by
    intro x l c h t ht
    unfold WordLin.andC? at h
    split at h
    · cases h; exact ⟨t, ht, rfl⟩
    · split at h
      · cases h; cases ht
      · obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨u, hu, e, _⟩ := mapOps?_mem hts t ht
        exact ⟨u, hu, e⟩
  intro t ht
  unfold WordLin.andFuse? at h
  split at h
  · obtain ⟨u, hu, e⟩ := go h t ht; exact ⟨u, List.mem_append_left _ hu, e⟩
  · split at h
    · obtain ⟨u, hu, e⟩ := go h t ht; exact ⟨u, List.mem_append_right _ hu, e⟩
    · cases h

/-- Fusing keeps a form's words below `n` and its operations in the two-byte tags. -/
theorem WordLin.bounded_andFuse? {n : Nat} {a b l : WordLin} (h : a.andFuse? b = some l)
    (ha : a.Bounded n) (hb : b.Bounded n) : l.Bounded n := by
  have go : ∀ {x l : WordLin} {c : BitVec 64}, x.andC? c = some l → x.Bounded n → l.Bounded n := by
    intro x l c h hx
    unfold WordLin.andC? at h
    split at h
    · cases h; exact hx
    · split at h
      · cases h; exact WordLin.bounded_zero n
      · obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.mp h
        intro t ht
        obtain ⟨u, hu, e, ho⟩ := mapOps?_mem hts t ht
        exact ⟨e ▸ (hx u hu).1, ShiftOp.andC?_inWprg ho⟩
  unfold WordLin.andFuse? at h
  split at h
  · exact go h ha
  · split at h
    · exact go h hb
    · cases h

/-! ## A shift of a form -/

/-- The operation that is zero on every word. -/
def ShiftOp.nil : ShiftOp := .sll 64

theorem ShiftOp.nil_eval (x : BitVec 64) : ShiftOp.nil.eval x = 0#64 := rfl

/-- `o` after `i` as one operation. -/
def ShiftOp.comp? (o i : ShiftOp) : Option ShiftOp :=
  match o, i with
  | .sll a, .id => some (.sll a)
  | .srl a, .id => some (.srl a)
  | .sar a, .id => some (.sar a)
  | .rotr64 a, .id => some (.rotr64 a)
  | .id, x => some x
  | .sll a, .sll b => if a.toNat + b.toNat < 64 then some (.sll (UInt8.ofNat (a.toNat + b.toNat))) else some .nil
  | .srl a, .srl b => if a.toNat + b.toNat < 64 then some (.srl (UInt8.ofNat (a.toNat + b.toNat))) else some .nil
  | .srl a, .sar b => if a = 63 ∧ b = 63 then some (.srl 63) else none
  | .srl a, .sll b =>
    if h : b.toNat ≤ a.toNat ∧ a.toNat < 64 then some (.field ⟨a.toNat - b.toNat, by omega⟩ ⟨63 - a.toNat, by omega⟩)
    else none
  | .srl a, .rsm r b m =>
    match ShiftOp.field? (.rsm r b m) with
    | some (s, n) =>
      if a.toNat ≤ n.val then some (.field ⟨min (s.val + a.toNat) 63, by omega⟩ ⟨n.val - a.toNat, by omega⟩)
      else some .nil
    | none => none
  | _, _ => none

private theorem ofNat_small {n : Nat} (h : n < 64) : (UInt8.ofNat n).toNat = n := by
  rw [UInt8.toNat_ofNat']; omega

theorem ShiftOp.comp?_eval {o i r : ShiftOp} (h : o.comp? i = some r) (x : BitVec 64) :
    r.eval x = o.eval (i.eval x) := by
  unfold ShiftOp.comp? at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · rename_i a b
    split at h
    · rename_i hlt
      cases h
      simp only [ShiftOp.eval, ofNat_small hlt, show ¬ a.toNat + b.toNat ≥ 64 by omega,
        show ¬ a.toNat ≥ 64 by omega, show ¬ b.toNat ≥ 64 by omega, ↓reduceIte]
      rw [← BitVec.shiftLeft_add, Nat.add_comm]
    · rename_i hge
      cases h
      rw [ShiftOp.nil_eval]
      simp only [ShiftOp.eval]
      split
      · rfl
      · split
        · simp
        · rw [← BitVec.shiftLeft_add]
          apply BitVec.eq_of_getLsbD_eq; intro j hj
          simp [show j < b.toNat + a.toNat by omega]
  · rename_i a b
    split at h
    · rename_i hlt
      cases h
      simp only [ShiftOp.eval, ofNat_small hlt, show ¬ a.toNat + b.toNat ≥ 64 by omega,
        show ¬ a.toNat ≥ 64 by omega, show ¬ b.toNat ≥ 64 by omega, ↓reduceIte]
      rw [← BitVec.shiftRight_add, Nat.add_comm]
    · rename_i hge
      cases h
      rw [ShiftOp.nil_eval]
      simp only [ShiftOp.eval]
      split
      · rfl
      · split
        · simp
        · rw [← BitVec.shiftRight_add]
          apply BitVec.eq_of_getLsbD_eq; intro j hj
          simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
          rw [BitVec.getLsbD_of_ge x _ (by omega)]
  · split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      cases h
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      show (x >>> 63).getLsbD j = ((x.sshiftRight 63) >>> 63).getLsbD j
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_sshiftRight]
      by_cases h0 : j = 0
      · subst h0; simp [BitVec.msb_eq_getLsbD_last]
      · rw [BitVec.getLsbD_of_ge x _ (by omega)]; simp [show 64 ≤ 63 + j by omega]
    · cases h
  · rename_i a b
    split at h
    · rename_i hc
      cases h
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [field_bit _ _ x hj]
      simp only [ShiftOp.eval, show ¬ a.toNat ≥ 64 by omega, show ¬ b.toNat ≥ 64 by omega, ↓reduceIte,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
      by_cases hin : j ≤ 63 - a.toNat
      · simp only [hin, show a.toNat + j < 64 by omega, show ¬ a.toNat + j < b.toNat by omega, decide_true,
          decide_false, Bool.not_false, Bool.true_and]
        congr 1; omega
      · simp only [hin, show ¬ a.toNat + j < 64 by omega, decide_false, Bool.false_and]
    · cases h
  · rename_i a r b m
    split at h
    · rename_i s n hf
      rw [ShiftOp.field?_eq hf]
      split at h
      · rename_i hle
        cases h
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        rw [field_bit _ _ x hj]
        simp only [ShiftOp.eval.eq_3, show ¬ a.toNat ≥ 64 by omega, ↓reduceIte, BitVec.getLsbD_ushiftRight]
        by_cases hin : a.toNat + j < 64
        · rw [field_bit _ _ x hin]
          congr 1
          · simp only [decide_eq_decide]; omega
          · congr 1; omega
        · rw [BitVec.getLsbD_of_ge ((ShiftOp.field s n).eval x) _ (by omega), decide_eq_false (by omega),
            Bool.false_and]
      · rename_i hgt
        cases h
        rw [ShiftOp.nil_eval]
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        simp only [ShiftOp.eval.eq_3, BitVec.getLsbD_zero]
        split
        · simp
        · rw [BitVec.getLsbD_ushiftRight]
          by_cases hin : a.toNat + j < 64
          · rw [field_bit _ _ x hin]; simp only [show ¬ a.toNat + j ≤ n.val by omega, decide_false, Bool.false_and]
          · rw [BitVec.getLsbD_of_ge ((ShiftOp.field s n).eval x) _ (by omega)]
    · cases h
  · cases h

theorem ShiftOp.comp?_inWprg {o i r : ShiftOp} (h : o.comp? i = some r) (hi : i.InWprg = true) :
    r.InWprg = true := by
  unfold ShiftOp.comp? at h
  split at h <;> first
    | (cases h; first | rfl | exact hi)
    | (split at h <;> cases h <;> rfl)
    | (split at h <;> first | (split at h <;> cases h <;> rfl) | cases h)
    | cases h

/-- The operations `comp?` composes, each of which distributes over XOR. -/
def ShiftOp.plain : ShiftOp → Bool
  | .id | .sll _ | .srl _ | .sar _ | .rotr64 _ => true
  | _ => false

theorem ShiftOp.plain_xor {o : ShiftOp} (h : o.plain = true) (x y : BitVec 64) :
    o.eval (x ^^^ y) = o.eval x ^^^ o.eval y := by
  cases o <;> simp only [ShiftOp.plain, Bool.false_eq_true] at h
  case id => rfl
  case sll s =>
    simp only [ShiftOp.eval]
    split
    · rfl
    · exact BitVec.shiftLeft_xor_distrib x y _
  case srl s =>
    simp only [ShiftOp.eval]
    split
    · rfl
    · exact BitVec.ushiftRight_xor_distrib x y _
  case sar s => exact BitVec.sshiftRight_xor_distrib x y _
  case rotr64 s =>
    simp only [ShiftOp.eval]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm : s.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight_of_lt hm]
    split <;> first | rfl | simp [hi]

/-- Terms with the zero operation dropped, and equal terms cancelled. -/
def WordLin.tidy (l : WordLin) : WordLin :=
  WordLin.zero.xorC ⟨l.constWord, l.terms.filter fun t => t.2 != .nil⟩

private theorem eval_filter (c : BitVec 64) (w : Nat → BitVec 64) : ∀ ts : List (Nat × ShiftOp),
    WordLin.eval ⟨c, ts.filter fun t => t.2 != .nil⟩ w = WordLin.eval ⟨c, ts⟩ w
  | [] => rfl
  | t :: ts => by
    by_cases h : t.2 = .nil
    · rw [List.filter_cons_of_neg (by simp [h]), eval_filter c w ts, eval_cons, h, ShiftOp.nil_eval,
        BitVec.zero_xor]
    · rw [List.filter_cons_of_pos (by simp [h]), eval_cons, eval_cons, eval_filter c w ts]

theorem WordLin.tidy_eval (l : WordLin) (w : Nat → BitVec 64) : l.tidy.eval w = l.eval w := by
  rw [WordLin.tidy, WordLin.eval_xorC, WordLin.eval_zero, BitVec.zero_xor, eval_filter]

theorem WordLin.tidy_mem {l : WordLin} : ∀ t ∈ l.tidy.terms, t ∈ l.terms := by
  suffices ∀ (ys xs : List (Nat × ShiftOp)), (∀ t ∈ xs, t ∈ l.terms) → (∀ t ∈ ys, t ∈ l.terms) →
      ∀ t ∈ ys.foldl (fun acc u => toggleTerm u acc) xs, t ∈ l.terms from
    this _ [] (fun _ h => nomatch h) fun t ht => (List.mem_filter.mp ht).1
  intro ys
  induction ys with
  | nil => intro xs hxs _ t ht; exact hxs t ht
  | cons hd tl ih =>
    intro xs hxs hys t ht
    refine ih (toggleTerm hd xs) ?_ (fun u hu => hys u (List.mem_cons_of_mem hd hu)) t ht
    intro u hu
    rcases mem_toggleTerm hu with rfl | hmem
    · exact hys u List.mem_cons_self
    · exact hxs u hmem

/-- `o` of a form as a form: every shift in it composes with `o`. Forms of more than eight terms are
left to a committed word, which every later reader of the value then reads once. -/
def WordLin.shiftC? (o : ShiftOp) (l : WordLin) : Option WordLin :=
  if l.terms = [] then some (.const (o.eval l.constWord))
  else if o.plain && decide (l.terms.length ≤ 8) then
    (mapOps? o.comp? l.terms).map fun ts => WordLin.tidy ⟨o.eval l.constWord, ts⟩
  else none

theorem WordLin.shiftC?_eval {o : ShiftOp} {l r : WordLin} (h : l.shiftC? o = some r)
    (w : Nat → BitVec 64) : r.eval w = o.eval (l.eval w) := by
  unfold WordLin.shiftC? at h
  split at h
  · rename_i ht; cases h; rw [WordLin.eval_const, eval_const_of ht]
  · split at h
    · rename_i hp
      obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [Bool.and_eq_true] at hp
      rw [WordLin.tidy_eval]
      exact mapOps?_eval (g := o.eval) (ShiftOp.plain_xor hp.1) (fun _ _ ho x => ShiftOp.comp?_eval ho x) _ hts w
    · cases h

theorem WordLin.shiftC?_mem {o : ShiftOp} {l r : WordLin} (h : l.shiftC? o = some r) :
    ∀ t ∈ r.terms, ∃ u ∈ l.terms, u.1 = t.1 := by
  unfold WordLin.shiftC? at h
  split at h
  · cases h; exact fun _ h => nomatch h
  · split at h
    · obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.mp h
      intro t ht
      obtain ⟨u, hu, e, _⟩ := mapOps?_mem hts t (WordLin.tidy_mem t ht)
      exact ⟨u, hu, e⟩
    · cases h

/-! ## The bit 0 of a form -/

/-- An operation whose bit 63 is bit 0 of `op`. -/
def ShiftOp.top? : ShiftOp → Option ShiftOp
  | .id => some (.sll 63)
  | .srl s | .sar s => if s = 63 then some .id else if s.toNat < 63 then some (.sll (UInt8.ofNat (63 - s.toNat))) else none
  | .rotr64 s => if s.toNat < 63 then some (.sll (UInt8.ofNat (63 - s.toNat))) else none
  | .sll s => if 0 < s.toNat then some .nil else none
  | .rsm r a m =>
    match ShiftOp.field? (.rsm r a m) with
    | some (s, _) => some (if s.val = 63 then .id else .sll (UInt8.ofNat (63 - s.val)))
    | none => none
  | _ => none

private theorem sll_top {k : Nat} (h : k ≤ 63) (x : BitVec 64) : (x <<< (63 - k)).getLsbD 63 = x.getLsbD k := by
  rw [BitVec.getLsbD_shiftLeft]
  simp [show 63 - (63 - k) = k by omega]

theorem ShiftOp.top?_eval {op r : ShiftOp} (h : op.top? = some r) (x : BitVec 64) :
    (r.eval x).getLsbD 63 = (op.eval x).getLsbD 0 := by
  have go : ∀ k, k < 63 → ((ShiftOp.sll (UInt8.ofNat (63 - k))).eval x).getLsbD 63 = x.getLsbD k := by
    intro k hk
    simp only [ShiftOp.eval, ofNat_small (show 63 - k < 64 by omega), show ¬ 63 - k ≥ 64 by omega, ↓reduceIte]
    exact sll_top (by omega) x
  cases op <;> simp only [ShiftOp.top?] at h <;> try cases h
  case id => exact sll_top (k := 0) (by omega) x
  case srl s =>
    split at h
    · rename_i hs; cases h; subst hs
      show x.getLsbD 63 = (x >>> 63).getLsbD 0
      rw [BitVec.getLsbD_ushiftRight]
    · split at h
      · rename_i hs; cases h
        rw [go _ hs]
        simp only [ShiftOp.eval, show ¬ s.toNat ≥ 64 by omega, ↓reduceIte, BitVec.getLsbD_ushiftRight, Nat.add_zero]
      · cases h
  case sar s =>
    split at h
    · rename_i hs; cases h; subst hs
      show x.getLsbD 63 = (x.sshiftRight 63).getLsbD 0
      rw [BitVec.getLsbD_sshiftRight]; simp
    · split at h
      · rename_i hs; cases h
        rw [go _ hs]
        simp only [ShiftOp.eval, BitVec.getLsbD_sshiftRight, show min s.toNat 63 = s.toNat by omega]
        simp [show s.toNat < 64 by omega]
      · cases h
  case rotr64 s =>
    split at h
    · rename_i hs; cases h
      rw [go _ hs]
      have hm : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt (by omega)
      simp only [ShiftOp.eval, hm, BitVec.getLsbD_rotateRight_of_lt (show s.toNat < 64 by omega)]
      simp [show 0 < 64 - s.toNat by omega]
    · cases h
  case sll s =>
    split at h
    · rename_i hs; cases h
      rw [ShiftOp.nil_eval]
      simp only [ShiftOp.eval]
      split
      · simp
      · simp [hs]
    · cases h
  case rsm r a m =>
    split at h
    · rename_i s n hf
      cases h
      rw [ShiftOp.field?_eq hf, field_bit _ _ x (by omega)]
      have := s.isLt
      simp only [Nat.zero_le, decide_true, Bool.true_and, Nat.add_zero, show min s.val 63 = s.val by omega]
      split
      · rename_i hs; rw [hs]; rfl
      · exact go _ (by omega)
    · cases h

theorem ShiftOp.top?_inWprg {op r : ShiftOp} (h : op.top? = some r) : r.InWprg = true := by
  cases op <;> simp only [ShiftOp.top?] at h <;> first
    | cases h; rfl
    | (split at h <;> first | (cases h; rfl) | (cases h; split <;> rfl) | (split at h <;> first | (cases h; rfl) | cases h) | cases h)
    | cases h

/-- A form whose bit 63 is the bit 0 of the XOR of `l`'s terms (its constant left out). -/
def WordLin.topForm? (l : WordLin) : Option WordLin :=
  (mapOps? ShiftOp.top? l.terms).map fun ts => WordLin.tidy ⟨0#64, ts⟩

private theorem top_terms : ∀ {ts ts' : List (Nat × ShiftOp)}, mapOps? ShiftOp.top? ts = some ts' →
    ∀ (c : BitVec 64) (w : Nat → BitVec 64),
      (c.getLsbD 0 ^^ (WordLin.eval ⟨0#64, ts'⟩ w).getLsbD 63) = (WordLin.eval ⟨c, ts⟩ w).getLsbD 0
  | [], ts', h, c, w => by cases h; show (c.getLsbD 0 ^^ (0#64 : BitVec 64).getLsbD 63) = c.getLsbD 0; simp
  | u :: ts, ts', h, c, w => by
    simp only [mapOps?] at h
    split at h
    · rename_i op rest ho hr
      cases h
      rw [eval_cons, eval_cons, BitVec.getLsbD_xor, BitVec.getLsbD_xor, ShiftOp.top?_eval ho, ← top_terms hr c w]
      cases c.getLsbD 0 <;> cases (u.2.eval (w u.1)).getLsbD 0 <;>
        cases (WordLin.eval ⟨0#64, rest⟩ w).getLsbD 63 <;> rfl
    · cases h

theorem WordLin.topForm?_eval {l r : WordLin} (h : l.topForm? = some r) (w : Nat → BitVec 64) :
    (l.constWord.getLsbD 0 ^^ (r.eval w).getLsbD 63) = (l.eval w).getLsbD 0 := by
  obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [WordLin.tidy_eval]
  exact top_terms hts _ w

theorem WordLin.topForm?_mem {l r : WordLin} (h : l.topForm? = some r) :
    ∀ t ∈ r.terms, ∃ u ∈ l.terms, u.1 = t.1 := by
  obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.mp h
  intro t ht
  obtain ⟨u, hu, e, _⟩ := mapOps?_mem hts t (WordLin.tidy_mem t ht)
  exact ⟨u, hu, e⟩

#assert_std_axioms PanZk.Zkvm.WordCompile.WordLin.andFuse?_eval
#assert_std_axioms PanZk.Zkvm.WordCompile.WordLin.shiftC?_eval
#assert_std_axioms PanZk.Zkvm.WordCompile.WordLin.topForm?_eval

end PanZk.Zkvm.WordCompile
