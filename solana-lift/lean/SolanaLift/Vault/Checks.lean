-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Frame
import SolanaLift.Vault.Runtime

/-!
# What an accepted handler was given

A handler asks everything of its instruction and its accounts before it writes anywhere but in its own words of the heap. `atoms_held`: when such a list of checks and notes goes through, each
check in it held, of a memory that has the input and the tables of the accounts as the handler found them (`Found`). So a check may be read as one of what the handler was given, wherever
it stands.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit

set_option autoImplicit false

/-- The statements one after another, and each run of them as it is written. -/
def Stm.atoms : Stm → List Stm
  | .seq a b => .seq a b :: (a.atoms ++ b.atoms)
  | s => [s]

/-- It writes the heap past the tables, and there alone. -/
def Stm.quiet (s : Stm) : Bool := match s.foot with
  | some W => W.all fun w => heap + 288 ≤ w.1 && w.1 + w.2 ≤ heap + 32768
  | none => false

/-- `m` has all that `g` has outside the handler's words. -/
def Found (g m : GuestMem) : Prop := ∃ W, (∀ w ∈ W, heap + 288 ≤ w.1 ∧ w.1 + w.2 ≤ heap + 32768) ∧ Keeps W g m

/-- An address of the input, or of the tables that the walk of the accounts leaves. -/
def Given (a : UInt64) (n : Nat) : Prop := input ≤ a.toNat ∨ (heap ≤ a.toNat ∧ a.toNat + n ≤ heap + 288)

theorem Found.load {g m : GuestMem} (f : Found g m) (F : Flat g) {a : UInt64} {w : MemWidth} (h : Given a (size w)) : m.load w a = g.load w a := by
  obtain ⟨W, q, K⟩ := f
  refine K.load F fun x hx => ?_
  have := q x hx
  rcases h with h | h
  · simp only [heap, input] at *; omega
  · simp only [heap] at *; omega

theorem atoms_ok {S : Runtime} {fs : List Stm} (T : Tidy S) {n d : Nat} : ∀ (s : Stm) (W : List (Nat × Nat)), s.foot = some W → ∀ g g', Flat g → s.eval S fs (n + 1) d g = .ok g' →
    ∀ a ∈ s.atoms, ∃ m m', Keeps W g m ∧ a.eval S fs (n + 1) d m = .ok m'
  | .seq a b, W, hW, g, g', F, h, x, hx => by
    simp only [Stm.foot, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hW
    obtain ⟨u, hu, v, hv, rfl⟩ := hW
    obtain ⟨m, h1, h2⟩ := Res.bind_ok (show ((Stm.eval S fs (n + 1) d a g).bind fun g => Stm.eval S fs (n + 1) d b g) = .ok g' from h)
    have k := foot_keeps T (n + 1) d a u hu g m F h1
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨g, g', .refl F, h⟩
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨p, p', q, e⟩ := atoms_ok T a u hu g m F h1 x hx
      exact ⟨p, p', q.mono fun w hw => List.mem_append_left _ hw, e⟩
    · obtain ⟨p, p', q, e⟩ := atoms_ok T b v hv m g' k.flat h2 x hx
      exact ⟨p, p', (k.mono fun w hw => List.mem_append_left _ hw).trans (q.mono fun w hw => List.mem_append_right _ hw), e⟩
  | .skip, W, _, g, g', F, h, x, hx | .st .., W, _, g, g', F, h, x, hx | .sys .., W, _, g, g', F, h, x, hx | .refuse _, W, _, g, g', F, h, x, hx
  | .unless .., W, _, g, g', F, h, x, hx | .ite .., W, _, g, g', F, h, x, hx | .loop .., W, _, g, g', F, h, x, hx | .call _, W, _, g, g', F, h, x, hx | .raw _, W, _, g, g', F, h, x, hx | .ask .., W, _, g, g', F, h, x, hx => by
    cases List.mem_singleton.1 hx; exact ⟨g, g', .refl F, h⟩

/-- **Each of the checks held of what the handler was given.** -/
theorem atoms_held {S : Runtime} {fs : List Stm} (T : Tidy S) {n d : Nat} {s : Stm} (q : s.quiet = true) {g g' : GuestMem} (F : Flat g) (h : s.eval S fs (n + 1) d g = .ok g') {a : Stm}
    (ha : a ∈ s.atoms) : ∃ m m', Found g m ∧ Flat m ∧ a.eval S fs (n + 1) d m = .ok m' := by
  unfold Stm.quiet at q
  split at q
  · rename_i W hW
    obtain ⟨m, m', K, e⟩ := atoms_ok T s W hW g g' F h a ha
    refine ⟨m, m', ⟨W, fun w hw => ?_, K⟩, K.flat, e⟩
    have := List.all_eq_true.mp q w hw
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
  · cases q

/-! ## Reading one check -/

/-- A check that went through held. -/
theorem must_held {S : Runtime} {fs : List Stm} {n d r : Nat} {t : Test} {m m' : GuestMem} (h : (must r t).eval S fs (n + 1) d m = .ok m') : t.val m = some true := by
  change (match t.val m with | none => Res.no | some true => .ok m | some false => .no) = _ at h
  split at h
  · cases h
  · assumption
  · cases h

/-- The words of the two sides, whatever the comparison. -/
theorem Test.held {t : Test} {m : GuestMem} (h : t.val m = some true) : ∃ x y, t.a.val m = some x ∧ t.b.val m = some y ∧ evalJcc64 t.op x y = true := by
  simp only [Test.val, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact ⟨x, y, hx, hy, h⟩

theorem eq_held {a b : E} {m : GuestMem} (h : (Kit.eq a b).val m = some true) : ∃ x, a.val m = some x ∧ b.val m = some x := by
  obtain ⟨x, y, hx, hy, e⟩ := Test.held h
  have : x = y := by simpa [evalJcc64, Kit.eq] using e
  exact ⟨x, hx, this ▸ hy⟩

theorem ne_held {a b : E} {m : GuestMem} (h : (Kit.ne a b).val m = some true) : ∃ x y, a.val m = some x ∧ b.val m = some y ∧ x ≠ y := by
  obtain ⟨x, y, hx, hy, e⟩ := Test.held h
  exact ⟨x, y, hx, hy, by simpa [evalJcc64, Kit.ne] using e⟩

theorem need_held {S : Runtime} {fs : List Stm} {n d r : Nat} {m m' : GuestMem} : ∀ {ts : List Test}, (need r ts).eval S fs (n + 1) d m = .ok m' → ∃ t ∈ ts, t.val m = some true
  | [], h => by cases h
  | t :: ts, h => by
    change (match t.val m with | none => Res.no | some true => .ok m | some false => (need r ts).eval S fs (n + 1) d m) = _ at h
    split at h
    · cases h
    · exact ⟨t, List.mem_cons_self, by assumption⟩
    · obtain ⟨u, hu, e⟩ := need_held h
      exact ⟨u, List.mem_cons_of_mem _ hu, e⟩

/-! ## Words of the instruction and of the accounts -/

/-- The word at an offset from a pointer that a table has. -/
theorem table_word {g m : GuestMem} (f : Found g m) (F : Flat g) {p : Nat} (hp : heap ≤ p ∧ p + 8 ≤ heap + 288) {D : UInt64} (hD : g.load .b8 (.ofNat p) = some D) (w : MemWidth) (o : Nat)
    (far : input ≤ (D + off (.ofNat o)).toNat) : (E.ld w (at_ p) o).val m = g.load w (D + off (.ofNat o)) := by
  have e : (UInt64.ofNat p).toNat = p := by rw [UInt64.toNat_ofNat']; simp only [heap] at hp; omega
  have h1 : m.load .b8 (.ofNat p) = some D := (f.load F (.inr ⟨by rw [e]; exact hp.1, by rw [e]; exact hp.2⟩)).trans hD
  simp only [E.val, at_, w8, lit, Option.bind_some, off_zero, UInt64.add_zero, h1]
  exact f.load F (.inl far)
where off_zero : off (.ofNat 0) = 0 := by decide

/-- A constant address, as a number. -/
theorem lit_toNat {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat']; omega

/-- A pointer into the input and a small offset. -/
theorem far_add {D : UInt64} (h : input ≤ D.toNat ∧ D.toNat < 2 ^ 40) {o : Nat} (ho : o < 32768) : (D + off (.ofNat o)).toNat = D.toNat + o := by
  have e : (off (.ofNat o)).toNat = o := by
    show (Int64.toUInt64 (Int64.ofInt (Int16.ofNat o).toInt)).toNat = o
    rw [Int16.toInt_ofNat_of_lt (by omega)]
    rw [show Int64.toUInt64 (Int64.ofInt (o : Int)) = UInt64.ofNat o from by
      apply UInt64.toBitVec_inj.mp
      show BitVec.ofInt 64 (o : Int) = BitVec.ofNat 64 o
      exact BitVec.ofInt_natCast 64 o]
    exact lit_toNat (by omega)
  rw [UInt64.toNat_add, e]; omega

/-! ## Pairs of words that hold -/

/-- `same` says that each piece of the two sides is one. -/
theorem same_held {S : Runtime} {fs : List Stm} {n d r : Nat} {a b : E} {oa ob : Nat} : ∀ (l : List (MemWidth × Nat)) {m m' : GuestMem},
    (Stm.all (l.map fun (w, o) => must r (Kit.eq (.ld w a (oa + o)) (.ld w b (ob + o))))).eval S fs (n + 1) d m = .ok m' →
    m' = m ∧ ∀ w o, (w, o) ∈ l → ∃ x, (E.ld w a (oa + o)).val m = some x ∧ (E.ld w b (ob + o)).val m = some x
  | [], m, m', h => by cases h; exact ⟨rfl, fun _ _ h => by cases h⟩
  | [(w, o)], m, m', h => by
    have t := must_held (show (must r _).eval S fs (n + 1) d m = .ok m' from h)
    refine ⟨?_, fun w' o' hx => by cases List.mem_singleton.1 hx; exact eq_held t⟩
    change (match (Kit.eq (.ld w a (oa + o)) (.ld w b (ob + o))).val m with | none => Res.no | some true => .ok m | some false => .no) = _ at h
    rw [t] at h; cases h; rfl
  | (w, o) :: x :: l, m, m', h => by
    obtain ⟨p, h1, h2⟩ := Res.bind_ok (show ((must r (Kit.eq (.ld w a (oa + o)) (.ld w b (ob + o)))).eval S fs (n + 1) d m).bind (fun g => (Stm.all ((x :: l).map _)).eval S fs (n + 1) d g) = .ok m' from h)
    have t := must_held h1
    have e : p = m := by
      change (match (Kit.eq (.ld w a (oa + o)) (.ld w b (ob + o))).val m with | none => Res.no | some true => .ok m | some false => .no) = _ at h1
      rw [t] at h1; cases h1; rfl
    subst e
    obtain ⟨e, k⟩ := same_held (x :: l) h2
    exact ⟨e, fun w' o' hx => (List.mem_cons.1 hx).elim (fun q => by cases q; exact eq_held t) (k w' o')⟩

theorem same_words {S : Runtime} {fs : List Stm} {n d r : Nat} {a b : E} {oa ob : Nat} {m m' : GuestMem} (h : (same r 32 a b oa ob).eval S fs (n + 1) d m = .ok m') :
    m' = m ∧ ∀ i, i < 4 → ∃ x, (w8 a (oa + 8 * i)).val m = some x ∧ (w8 b (ob + 8 * i)).val m = some x := by
  obtain ⟨e, k⟩ := same_held (pieces 32) h
  exact ⟨e, fun i hi => k .b8 (8 * i) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))))⟩

/-- `nonzero` says that a piece is not zero. -/
theorem nonzero_held {S : Runtime} {fs : List Stm} {n d r k : Nat} {a : E} {oa : Nat} {m m' : GuestMem} (h : (nonzero r k a oa).eval S fs (n + 1) d m = .ok m') :
    ∃ w o x, (w, o) ∈ pieces k ∧ (E.ld w a (oa + o)).val m = some x ∧ x ≠ 0 := by
  obtain ⟨t, ht, e⟩ := need_held h
  obtain ⟨⟨w, o⟩, hp, rfl⟩ := List.mem_map.1 ht
  obtain ⟨x, y, hx, hy, ne⟩ := ne_held e
  cases hy
  exact ⟨w, o, x, hp, hx, ne⟩

/-! ## Hashes -/

/-- The `n` bytes from `a` on. -/
def bytesAt (g : GuestMem) (a : UInt64) (n : Nat) : List UInt8 := (List.range n).map fun i => (memOf g).byte (a + .ofNat i)

/-- `sol_keccak256` is `K`, a digest as four words: of the bytes of the slices that the `n` pointers and lengths at `p` say, one after another. -/
def Hashes (S : Runtime) (K : List UInt8 → Nat → UInt64) : Prop :=
  ∀ (g g' : GuestMem) (p out r : UInt64) (l : List (UInt64 × UInt64)), Flat g →
    (∀ (i : Nat) (x : UInt64 × UInt64), l[i]? = some x → g.load .b8 (p + .ofNat (16 * i)) = some x.1 ∧ g.load .b8 (p + .ofNat (16 * i + 8)) = some x.2) →
    S sysKeccak [p, .ofNat l.length, out] g = some (r, g') → ∀ i, i < 4 → g'.load .b8 (out + .ofNat (8 * i)) = some (K (l.flatMap fun x => bytesAt g x.1 x.2.toNat) i)

theorem off_nat {n : Nat} (h : n < 32768) : off (.ofNat n) = .ofNat n := by
  apply UInt64.toNat_inj.mp
  have := far_add (D := .ofNat input) (by rw [lit_toNat (by decide)]; decide) h
  rw [UInt64.toNat_add, lit_toNat (by decide)] at this
  have := (off (.ofNat n)).toNat_lt
  rw [lit_toNat (by omega)]; simp only [input] at *; omega

/-- A word put at a constant address. -/
theorem put_ok {S : Runtime} {fs : List Stm} {n d p : Nat} {o : Nat} {e : E} {m m' : GuestMem} (F : Flat m) (h : (Stm.st .b8 (lit p) o e).eval S fs (n + 1) d m = .ok m') :
    ∃ v, e.val m = some v ∧ m'.load .b8 (.ofNat p + off (.ofNat o)) = some v ∧ Keeps [((UInt64.ofNat p + off (.ofNat o)).toNat, 8)] m m' := by
  have h := Res.of_ok h
  simp only [E.val, lit, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨v, hv, h⟩ := h
  exact ⟨v, hv, store_load F h, store_keeps F h⟩

theorem slice_at (i : Nat) (hi : i < 200) : (UInt64.ofNat slices + UInt64.ofNat i).toNat = slices + i := by
  have e : slices = 12884902192 := rfl
  rw [e, UInt64.toNat_add, lit_toNat (by omega), lit_toNat (by omega)]; omega

/-- The slices of a hash, once they are laid out: `V` is what the expressions are, whatever is written to the slices. -/
theorem slices_ok {S : Runtime} {fs : List Stm} {n d : Nat} {g0 : GuestMem} : ∀ (l : List (E × E)) (k : Nat) (V : List (UInt64 × UInt64)), l.length = V.length → k + l.length ≤ 12 →
    (∀ (j : Nat) (x : E × E) (y : UInt64 × UInt64), l[j]? = some x → V[j]? = some y → ∀ m, Keeps [(slices, 192)] g0 m → x.1.val m = some y.1 ∧ x.2.val m = some y.2) →
    ∀ (g g' : GuestMem), Keeps [(slices, 192)] g0 g → (Stm.all ((l.zipIdx k).map fun ((a, n), i) => slice i a n)).eval S fs (n + 1) d g = .ok g' →
    Keeps [(slices, 192)] g0 g' ∧ (∀ (j : Nat) (y : UInt64 × UInt64), V[j]? = some y →
      g'.load .b8 (.ofNat slices + .ofNat (16 * (k + j))) = some y.1 ∧ g'.load .b8 (.ofNat slices + .ofNat (16 * (k + j) + 8)) = some y.2) ∧
      ∀ j, j < 2 * k → g'.load .b8 (.ofNat slices + .ofNat (8 * j)) = g.load .b8 (.ofNat slices + .ofNat (8 * j))
  | [], k, V, hl, _, _, g, g', K, h => by
    cases h
    have : V = [] := by simpa using hl.symm
    subst this
    exact ⟨K, fun j y e => by simp at e, fun _ _ => rfl⟩
  | (a, b) :: l, k, [], hl, _, _, _, _, _, _ => by simp at hl
  | (a, b) :: l, k, y :: V, hl, hk, ev, g, g', K, h => by
    simp only [List.length_cons] at hl hk
    -- The first slice, then the others.
    have cut : ∃ m, (slice k a b).eval S fs (n + 1) d g = .ok m ∧ (Stm.all ((l.zipIdx (k + 1)).map fun ((a, n), i) => slice i a n)).eval S fs (n + 1) d m = .ok g' := by
      cases l with
      | nil => exact ⟨g', h, rfl⟩
      | cons x l => exact Res.bind_ok h
    obtain ⟨m, h1, h2⟩ := cut
    obtain ⟨m1, p1, p2⟩ := Res.bind_ok (show ((Stm.st .b8 (lit slices) (16 * k) a).eval S fs (n + 1) d g).bind (fun g => (Stm.st .b8 (lit slices) (16 * k + 8) b).eval S fs (n + 1) d g) = .ok m from h1)
    have sl := slice_at
    obtain ⟨v, e1, l1, k1⟩ := put_ok K.flat p1
    rw [off_nat (by omega)] at l1 k1
    rw [sl _ (by omega)] at k1
    have w1 : Keeps [(slices, 192)] g m1 := ⟨k1.flat, k1.rd, k1.wr, fun x hx => k1.byte x fun ⟨w, hw, a, b⟩ => hx ⟨_, List.mem_singleton_self _, by
      cases List.mem_singleton.1 hw; simp only at a b ⊢; omega⟩⟩
    obtain ⟨u, e2, l2, k2⟩ := put_ok k1.flat p2
    rw [off_nat (by omega)] at l2 k2
    rw [sl _ (by omega)] at k2
    have w2 : Keeps [(slices, 192)] m1 m := ⟨k2.flat, k2.rd, k2.wr, fun x hx => k2.byte x fun ⟨w, hw, a, b⟩ => hx ⟨_, List.mem_singleton_self _, by
      cases List.mem_singleton.1 hw; simp only at a b ⊢; omega⟩⟩
    have here := ev 0 (a, b) y rfl rfl
    have v1 : v = y.1 := Option.some.inj (e1.symm.trans (here g K).1)
    have v2 : u = y.2 := Option.some.inj (e2.symm.trans (here m1 (K.trans w1)).2)
    have rest := slices_ok l (k + 1) V (by omega) (by omega) (fun j x z hx hz => ev (j + 1) x z (by simpa using hx) (by simpa using hz)) m g' ((K.trans w1).trans w2) h2
    refine ⟨rest.1, fun j z hz => ?_, fun j hj => ?_⟩
    · cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hz; subst hz
        have r1 := rest.2.2 (2 * k) (by omega)
        have r2 := rest.2.2 (2 * k + 1) (by omega)
        rw [show 8 * (2 * k) = 16 * k by omega] at r1
        rw [show 8 * (2 * k + 1) = 16 * k + 8 by omega] at r2
        simp only [Nat.add_zero]
        refine ⟨?_, by rw [r2, l2, v2]⟩
        rw [r1, k2.load k1.flat (fun w hw => ?_), l1, v1]
        cases List.mem_singleton.1 hw
        rw [sl _ (by omega)]; simp only [size]; omega
      | succ j =>
        have := rest.2.1 j z (by simpa using hz)
        rwa [show k + 1 + j = k + (j + 1) by omega] at this
    · rw [rest.2.2 j (by omega), k2.load k1.flat (fun w hw => ?_), k1.load K.flat (fun w hw => ?_)]
      all_goals
        cases List.mem_singleton.1 hw
        rw [sl _ (by omega)]; simp only [size]; omega

/-- **What `hash` leaves is the hash**: of the bytes that the slices name, as they were when it began, but for the slices themselves. -/
theorem hash_ok {S : Runtime} {K : List UInt8 → Nat → UInt64} (H : Hashes S K) {fs : List Stm} {n d out : Nat} {g0 g' : GuestMem} (F : Flat g0) {l : List (E × E)}
    {V : List (UInt64 × UInt64)} (hl : l.length = V.length) (hk : l.length ≤ 12)
    (ev : ∀ (j : Nat) (x : E × E) (y : UInt64 × UInt64), l[j]? = some x → V[j]? = some y → ∀ m, Keeps [(slices, 192)] g0 m → x.1.val m = some y.1 ∧ x.2.val m = some y.2)
    (h : (hash (lit out) l).eval S fs (n + 1) d g0 = .ok g') :
    ∃ m, Keeps [(slices, 192)] g0 m ∧ ∀ i, i < 4 → g'.load .b8 (.ofNat out + .ofNat (8 * i)) = some (K (V.flatMap fun x => bytesAt m x.1 x.2.toNat) i) := by
  obtain ⟨m, h1, h2⟩ := Res.bind_ok (show ((slicesOf l).eval S fs (n + 1) d g0).bind (fun g => (Stm.sys sysKeccak [lit slices, lit l.length, lit out]).eval S fs (n + 1) d g) = .ok g' from h)
  obtain ⟨k, a, -⟩ := slices_ok l 0 V hl (by omega) ev g0 m (.refl F) h1
  have h2 := Res.of_ok h2
  simp only [vals, E.val, lit, Option.bind_some, Option.map_some, Option.bind_eq_some_iff] at h2
  obtain ⟨⟨r, g2⟩, hs, h2⟩ := h2
  dsimp only at h2
  split at h2
  · cases h2
    rw [hl] at hs
    exact ⟨m, k, H m _ _ _ r V k.flat (fun i x hx => by simpa using a i x hx) hs⟩
  · cases h2

#assert_std_axioms atoms_held must_held need_held table_word same_words nonzero_held hash_ok

end SolanaLift.Vault
