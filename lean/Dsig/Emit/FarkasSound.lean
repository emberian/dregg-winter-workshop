import Dsig.Emit.CertLpDescriptors
import Dsig.Ir.LogUpBridge
import Dsig.Ir.IntReflect
import Dsig.Tooth

/-! # Soundness of the `farkas` descriptor generator

`compileFarkasDescriptor_sound`: if `1 ≤ logRange` and `logRows + 2 · logRange ≤ 60`, every
assignment satisfying `compileFarkasDescriptor logRows vars logRange` makes the public integer
system it carries (`farkasSystem`, row `i` is `Σ_j a{j}[i] x_j ≤ b[i]` read in the symmetric
window) infeasible over the integers. The conclusion has the shape of
`Dsig.CertCheckers.farkasUnsat_implies_infeasible`.

The proof reads the `farkas_sum` bus as a chain (`s` of row `0` is zero, `s` of row `i + 1` is
`t` of row `i`, `t` of the last row is `(0, …, 0, fb)`), so the field column sums are
`Σ_i y_i a_j[i] = 0` and `Σ_i y_i b[i] = fb`; the range bounds make them integer identities, and
`fb < 0`. A feasible `x` would give `0 = Σ_j x_j Σ_i y_i a_j[i] ≤ Σ_i y_i b[i] < 0`.

`tooth_farkas_drop_y_range`: without `y_range` a negative multiplier certifies the feasible
system `0 ≤ 1`. -/
namespace Dsig.Emit.Certs.FarkasSound

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect Dsig.CertCheckers Dsig.Emit.Certs

set_option autoImplicit false

/-! ### Integers modulo `p61` -/

/-- `a ≡ b (mod p61)`. -/
def Cong (a b : Int) : Prop := (p61 : Int) ∣ a - b

theorem cong_refl (a : Int) : Cong a a := ⟨0, by omega⟩
theorem cong_symm {a b : Int} (h : Cong a b) : Cong b a := by
  obtain ⟨k, hk⟩ := h; exact ⟨-k, by rw [Int.mul_neg]; omega⟩
theorem cong_trans {a b c : Int} (h1 : Cong a b) (h2 : Cong b c) : Cong a c := by
  obtain ⟨k, hk⟩ := h1; obtain ⟨l, hl⟩ := h2; exact ⟨k + l, by rw [Int.mul_add]; omega⟩
theorem cong_add {a b c d : Int} (h1 : Cong a b) (h2 : Cong c d) : Cong (a + c) (b + d) := by
  obtain ⟨k, hk⟩ := h1; obtain ⟨l, hl⟩ := h2; exact ⟨k + l, by rw [Int.mul_add]; omega⟩
theorem cong_mul {a b c d : Int} (h1 : Cong a b) (h2 : Cong c d) : Cong (a * c) (b * d) := by
  obtain ⟨k, hk⟩ := h1; obtain ⟨l, hl⟩ := h2
  refine ⟨k * c + b * l, ?_⟩
  have : a * c - b * d = (a - b) * c + b * (c - d) := by
    rw [Int.sub_mul, Int.mul_sub]; omega
  rw [this, hk, hl, Int.mul_add, Int.mul_assoc, Int.mul_left_comm b]

theorem cong_mod (n : Nat) : Cong ((n % p61 : Nat) : Int) n := by
  refine ⟨-((n / p61 : Nat) : Int), ?_⟩
  have := Nat.mod_add_div n p61
  rw [Int.mul_neg]
  omega

theorem cong_add_val (a b : Fp61) : Cong (CommRingOps.add a b).val (a.val + b.val) :=
  cong_mod (a.val + b.val)
theorem cong_mul_val (a b : Fp61) : Cong (CommRingOps.mul a b).val (a.val * b.val) := by
  have := cong_mod (a.val * b.val); rw [Int.natCast_mul] at this; exact this

/-- Congruent values below `p61` are equal. -/
theorem eq_of_cong_small {a b : Int} (h : Cong a b) (hab : (a - b).natAbs < p61) : a = b := by
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by simpa using hab)
  omega

/-- The integer a field element denotes in the symmetric window. -/
def readInt (x : Fp61) : Int := if 2 * x.val < p61 then x.val else (x.val : Int) - p61

theorem cong_readInt (x : Fp61) : Cong (readInt x) x.val := by
  unfold readInt
  split
  · exact cong_refl _
  · exact ⟨-1, by omega⟩

/-! ### Field facts -/

private theorem ofNat_val_lt {n : Nat} (h : n < p61) : (Fp61.ofNat n).val = n := Nat.mod_eq_of_lt h

private theorem zero_eq : (Fp61.ofNat 0 : Fp61) = CommRingOps.zero := rfl

private theorem eq_of_sub {a b : Fp61} (h : CommRingOps.sub a b = Fp61.ofNat 0) : a = b :=
  LawfulCommRing.eq_of_sub_eq_zero h

private theorem ofNat_inj {a b : Nat} (ha : a < p61) (hb : b < p61) (h : Fp61.ofNat a = Fp61.ofNat b) :
    a = b := by
  have := congrArg Fp61.val h
  rwa [ofNat_val_lt ha, ofNat_val_lt hb] at this

/-! ### The descriptor's tables -/

section Tables
variable (logRows vars logRange : Nat)

abbrev D : CanonicalDescriptor := compileFarkasDescriptor logRows vars logRange

def rowTable : EmitTable :=
  { name := "row"
    logRows := logRows
    columns := [.preprocessedIndex "i"] ++ (List.range vars).map (fun j => .pubCol s!"a{j}") ++
      [.pubCol "b", .committed "y"] ++ (List.range vars).map (fun j => .committed s!"s{j}") ++
      (List.range vars).map (fun j => .committed s!"t{j}") ++ [.committed "sb", .committed "tb"] }

def bndTable : EmitTable :=
  { name := "bnd"
    logRows := 1
    columns := [.preprocessedValues "pos" [0, 1 <<< logRows], .preprocessedValues "push" [1, 0],
      .preprocessedValues "pop" [0, 1], .committed "fb"] }

theorem find_row : (D logRows vars logRange).tables.find? (fun t => t.name == "row") =
    some (rowTable logRows vars) := rfl
theorem find_bnd : (D logRows vars logRange).tables.find? (fun t => t.name == "bnd") =
    some (bndTable logRows) := rfl

end Tables

private theorem find_of_all {s : String} {col : EmitColumn} (hc : col.name = s) : ∀ {l : List EmitColumn},
    (∀ x ∈ l, x.name = s → x = col) → col ∈ l → l.find? (fun x => x.name == s) = some col
  | [], _, hm => absurd hm List.not_mem_nil
  | x :: l, hall, hm => by
    by_cases hx : x.name = s
    · rw [List.find?_cons, show (x.name == s) = true from beq_iff_eq.mpr hx, hall x List.mem_cons_self hx]
    · rw [List.find?_cons, show (x.name == s) = false from beq_eq_false_iff_ne.mpr hx]
      refine find_of_all hc (fun y hy => hall y (List.mem_cons_of_mem _ hy)) ?_
      rcases List.mem_cons.mp hm with h | h
      · exact absurd (h ▸ hc) hx
      · exact h

private theorem head_pfx (p : String) (a : Char) (hp : p.toList.head? = some a) (n : Nat) :
    (p ++ toString n).toList.head? = some a := by
  rw [String.toList_append]
  cases hl : p.toList with
  | nil => rw [hl] at hp; cases hp
  | cons x xs => rw [hl] at hp; simpa using hp

private theorem head_ne {s t : String} {a b : Char} (hs : s.toList.head? = some a)
    (ht : t.toList.head? = some b) (hab : a ≠ b) : s ≠ t := by
  intro h; rw [h, ht] at hs; exact hab (Option.some.inj hs).symm

theorem head_a (j : Nat) : (s!"a{j}").toList.head? = some 'a' := head_pfx "a" 'a' rfl j
theorem head_s (j : Nat) : (s!"s{j}").toList.head? = some 's' := head_pfx "s" 's' rfl j
theorem head_t (j : Nat) : (s!"t{j}").toList.head? = some 't' := head_pfx "t" 't' rfl j

/-- The row table's columns: the index `i`, public columns starting with `a` or named `b`, and
committed columns starting with `y`, `s` or `t`. -/
theorem row_col_cases {logRows vars : Nat} {x : EmitColumn} (hx : x ∈ (rowTable logRows vars).columns) :
    x = .preprocessedIndex "i" ∨ (∃ n, x = .pubCol n ∧ (n.toList.head? = some 'a' ∨ n = "b")) ∨
      ∃ n, x = .committed n ∧ ∃ a, n.toList.head? = some a ∧ (a = 'y' ∨ a = 's' ∨ a = 't') := by
  simp only [rowTable, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hx
  rcases hx with (((((h | ⟨j, _, h⟩) | (h | h)) | ⟨j, _, h⟩) | ⟨j, _, h⟩) | (h | h))
  · exact .inl h
  · exact .inr (.inl ⟨_, h.symm, .inl (head_a j)⟩)
  · exact .inr (.inl ⟨_, h, .inr rfl⟩)
  · exact .inr (.inr ⟨_, h, 'y', rfl, .inl rfl⟩)
  · exact .inr (.inr ⟨_, h.symm, 's', head_s j, .inr (.inl rfl)⟩)
  · exact .inr (.inr ⟨_, h.symm, 't', head_t j, .inr (.inr rfl)⟩)
  · exact .inr (.inr ⟨_, h, 's', rfl, .inr (.inl rfl)⟩)
  · exact .inr (.inr ⟨_, h, 't', rfl, .inr (.inr rfl)⟩)

section Env
variable {logRows vars logRange : Nat} (pub w : TableAssignment)

variable (logRows vars logRange) in
abbrev envR (r : Nat) : String → Fp61 :=
  evalEmitColAt (d := D logRows vars logRange) pub w (rowTable logRows vars) r
variable (logRows vars logRange) in
abbrev envB (r : Nat) : String → Fp61 :=
  evalEmitColAt (d := D logRows vars logRange) pub w (bndTable logRows) r

theorem envR_w {s : String} {a : Char} (hs : s.toList.head? = some a) (ha : a = 'y' ∨ a = 's' ∨ a = 't')
    (hm : EmitColumn.committed s ∈ (rowTable logRows vars).columns) (r : Nat) :
    envR logRows vars logRange pub w r s = w "row" s r := by
  unfold envR evalEmitColAt
  rw [find_of_all (s := s) rfl (fun x hx hn => ?_) hm]
  · rfl
  · rcases row_col_cases hx with rfl | ⟨n, rfl, hn'⟩ | ⟨n, rfl, _⟩
    · exact absurd hn (head_ne (show ("i").toList.head? = some 'i' from rfl) hs (by
        rcases ha with rfl | rfl | rfl <;> decide))
    · rcases hn' with hn' | rfl
      · exact absurd hn (head_ne hn' hs (by rcases ha with rfl | rfl | rfl <;> decide))
      · exact absurd hn (head_ne (show ("b").toList.head? = some 'b' from rfl) hs (by
          rcases ha with rfl | rfl | rfl <;> decide))
    · exact congrArg _ hn

theorem envR_pub {s : String} (hs : s.toList.head? = some 'a' ∨ s = "b")
    (hm : EmitColumn.pubCol s ∈ (rowTable logRows vars).columns) (r : Nat) :
    envR logRows vars logRange pub w r s = pub "row" s r := by
  unfold envR evalEmitColAt
  rw [find_of_all (s := s) rfl (fun x hx hn => ?_) hm]
  · rfl
  · have hne : ∀ {n : String} {b : Char}, n.toList.head? = some b → b ≠ 'a' → b ≠ 'b' → n ≠ s := by
      intro n c hc hca hcb heq
      subst heq
      rcases hs with hs | hs
      · rw [hc] at hs; exact hca (Option.some.inj hs)
      · rw [hs] at hc
        have : some 'b' = some c := hc
        exact hcb (Option.some.inj this).symm
    rcases row_col_cases hx with rfl | ⟨n, rfl, _⟩ | ⟨n, rfl, b, hb, hb'⟩
    · exact absurd hn (hne (show ("i").toList.head? = some 'i' from rfl) (by decide) (by decide))
    · exact congrArg _ hn
    · exact absurd hn (hne hb (by rcases hb' with rfl | rfl | rfl <;> decide)
        (by rcases hb' with rfl | rfl | rfl <;> decide))

theorem mem_a {j : Nat} (hj : j < vars) : EmitColumn.pubCol s!"a{j}" ∈ (rowTable logRows vars).columns :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))))
theorem mem_s {j : Nat} (hj : j < vars) : EmitColumn.committed s!"s{j}" ∈ (rowTable logRows vars).columns :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))
theorem mem_t {j : Nat} (hj : j < vars) : EmitColumn.committed s!"t{j}" ∈ (rowTable logRows vars).columns :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))

theorem env_i (r : Nat) : envR logRows vars logRange pub w r "i" =
    Fp61.ofNat r := rfl
theorem env_a {j : Nat} (hj : j < vars) (r : Nat) :
    envR logRows vars logRange pub w r s!"a{j}" = pub "row" s!"a{j}" r :=
  envR_pub pub w (.inl (head_a j)) (mem_a hj) r
theorem env_b (r : Nat) : envR logRows vars logRange pub w r "b" =
    pub "row" "b" r :=
  envR_pub pub w (.inr rfl) (by unfold rowTable; simp) r
theorem env_y (r : Nat) : envR logRows vars logRange pub w r "y" =
    w "row" "y" r :=
  envR_w pub w rfl (.inl rfl) (by unfold rowTable; simp) r
theorem env_s {j : Nat} (hj : j < vars) (r : Nat) :
    envR logRows vars logRange pub w r s!"s{j}" = w "row" s!"s{j}" r :=
  envR_w pub w (head_s j) (.inr (.inl rfl)) (mem_s hj) r
theorem env_t {j : Nat} (hj : j < vars) (r : Nat) :
    envR logRows vars logRange pub w r s!"t{j}" = w "row" s!"t{j}" r :=
  envR_w pub w (head_t j) (.inr (.inr rfl)) (mem_t hj) r
theorem env_sb (r : Nat) : envR logRows vars logRange pub w r "sb" =
    w "row" "sb" r :=
  envR_w pub w rfl (.inr (.inl rfl)) (by unfold rowTable; simp) r
theorem env_tb (r : Nat) : envR logRows vars logRange pub w r "tb" =
    w "row" "tb" r :=
  envR_w pub w rfl (.inr (.inr rfl)) (by unfold rowTable; simp) r

end Env

/-! ### Gates, bus and bounds as row facts -/

section Rows
variable {logRows vars logRange : Nat} {pub w : TableAssignment}

private theorem pow_lt_p61 {n : Nat} (hn : n ≤ 60) : 1 <<< n < p61 := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  have : 2 ^ n ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) hn
  unfold p61; omega

private theorem one_le_T (n : Nat) : 1 ≤ 1 <<< n := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.one_le_two_pow

theorem acc_gate (h : Sat (D logRows vars logRange) pub w) {j : Nat} (hj : j < vars) {r : Nat}
    (hr : r < 1 <<< logRows) :
    w "row" s!"t{j}" r = CommRingOps.add (w "row" s!"s{j}" r) (CommRingOps.mul (w "row" "y" r) (pub "row" s!"a{j}" r)) := by
  have hg := h.1 _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
  unfold polyGateSat at hg
  dsimp only at hg
  rw [find_row logRows vars logRange] at hg
  have hz := eq_of_beq (List.all_eq_true.mp hg r (List.mem_range.mpr hr))
  change CommRingOps.sub (envR logRows vars logRange pub w r s!"t{j}")
    (CommRingOps.add (envR logRows vars logRange pub w r s!"s{j}")
      (CommRingOps.add (CommRingOps.mul (envR logRows vars logRange pub w r "y")
        (CommRingOps.mul (envR logRows vars logRange pub w r s!"a{j}") CommRingOps.one)) CommRingOps.zero)) = _ at hz
  rw [env_t pub w hj, env_s pub w hj, env_y, env_a pub w hj, LawfulCommRing.mul_one,
    LawfulCommRing.add_zero] at hz
  exact eq_of_sub hz

theorem accb_gate (h : Sat (D logRows vars logRange) pub w) {r : Nat} (hr : r < 1 <<< logRows) :
    w "row" "tb" r = CommRingOps.add (w "row" "sb" r) (CommRingOps.mul (w "row" "y" r) (pub "row" "b" r)) := by
  have hg := h.1 _ (List.mem_append_right _ List.mem_cons_self)
  unfold polyGateSat at hg
  dsimp only at hg
  rw [find_row logRows vars logRange] at hg
  have hz := eq_of_beq (List.all_eq_true.mp hg r (List.mem_range.mpr hr))
  change CommRingOps.sub (envR logRows vars logRange pub w r "tb")
    (CommRingOps.add (envR logRows vars logRange pub w r "sb")
      (CommRingOps.add (CommRingOps.mul (envR logRows vars logRange pub w r "y")
        (CommRingOps.mul (envR logRows vars logRange pub w r "b") CommRingOps.one)) CommRingOps.zero)) = _ at hz
  rw [env_tb, env_sb, env_y, env_b, LawfulCommRing.mul_one, LawfulCommRing.add_zero] at hz
  exact eq_of_sub hz

/-- The bus as a chain of `(s, sb)` and `(t, tb)` columns. -/
structure Chain (logRows vars : Nat) (w : TableAssignment) : Prop where
  start : (∀ j < vars, w "row" s!"s{j}" 0 = Fp61.ofNat 0) ∧ w "row" "sb" 0 = Fp61.ofNat 0
  step : ∀ r, r + 1 < 1 <<< logRows →
    (∀ j < vars, w "row" s!"s{j}" (r + 1) = w "row" s!"t{j}" r) ∧ w "row" "sb" (r + 1) = w "row" "tb" r
  finish : (∀ j < vars, w "row" s!"t{j}" ((1 <<< logRows) - 1) = Fp61.ofNat 0) ∧
    w "row" "tb" ((1 <<< logRows) - 1) = w "bnd" "fb" 1

private theorem tuple_split {x x' z z' : Fp61} {f g : Nat → Fp61} {n : Nat}
    (h : x :: ((List.range n).map f ++ [z]) = x' :: ((List.range n).map g ++ [z'])) :
    x = x' ∧ (∀ j < n, f j = g j) ∧ z = z' := by
  obtain ⟨h1, h2⟩ := List.cons.inj h
  obtain ⟨h3, h4⟩ := List.append_inj h2 (by simp)
  refine ⟨h1, fun j hj => ?_, (List.cons.inj h4).1⟩
  have := congrArg (fun l => l[j]?) h3
  simpa [List.getElem?_map, List.getElem?_range hj] using this

theorem chain (h : Sat (D logRows vars logRange) pub w) (hsz : logRows ≤ 60) : Chain logRows vars w := by
  have hs := h.2.2.1 _ List.mem_cons_self
  have hT := pow_lt_p61 hsz
  have hT1 := one_le_T logRows
  -- a popped row tuple is pushed by the previous row, or (row 0) by the boundary
  have pop_row : ∀ r, r < 1 <<< logRows →
      (r = 0 ∧ (∀ j < vars, w "row" s!"s{j}" r = Fp61.ofNat 0) ∧ w "row" "sb" r = Fp61.ofNat 0) ∨
      (∃ r', r = r' + 1 ∧ (∀ j < vars, w "row" s!"s{j}" r = w "row" s!"t{j}" r') ∧
        w "row" "sb" r = w "row" "tb" r') := by
    intro r hr
    obtain ⟨pushT, hmem, hop, t', ht', r', hr', hm', htup⟩ := linmemBus_pop_pushed hs
      (List.mem_cons_of_mem _ List.mem_cons_self) rfl (find_row logRows vars logRange) r hr rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · injection ht' with ht'; subst ht'
      simp only [evalEmitTuple, List.map_cons, List.map_append, List.map_map, List.map_nil] at htup
      obtain ⟨hi, hmid, hlast⟩ := tuple_split htup
      change Fp61.ofNat r = CommRingOps.add (Fp61.ofNat r') (CommRingOps.add (Fp61.ofNat 1) CommRingOps.zero) at hi
      rw [LawfulCommRing.add_zero, ← Fp61.ofNat_add_ring] at hi
      change r' < 1 <<< logRows at hr'
      have hrr := ofNat_inj (by omega) (by omega) hi
      refine .inr ⟨r', hrr, fun j hj => ?_, ?_⟩
      · have := hmid j hj
        change envR logRows vars logRange pub w r s!"s{j}" = envR logRows vars logRange pub w r' s!"t{j}" at this
        rwa [env_s pub w hj, env_t pub w hj] at this
      · change envR logRows vars logRange pub w r "sb" = envR logRows vars logRange pub w r' "tb" at hlast
        rwa [env_sb, env_tb] at hlast
    · exact absurd (show "pop" = "push" from hop) (by decide)
    · injection ht' with ht'; subst ht'
      have hr0 : r' = 0 := by
        rcases (show r' = 0 ∨ r' = 1 by change r' < 2 at hr'; omega) with h0 | h1
        · exact h0
        · subst h1; exact absurd (show Fp61.ofNat 0 = Fp61.ofNat 1 from hm') (by decide)
      subst hr0
      simp only [evalEmitTuple, List.map_cons, List.map_append, List.map_map, List.map_nil] at htup
      obtain ⟨hi, hmid, hlast⟩ := tuple_split htup
      change Fp61.ofNat r = Fp61.ofNat 0 at hi
      refine .inl ⟨ofNat_inj (by omega) (by decide) hi, fun j hj => ?_, ?_⟩
      · have := hmid j hj
        change envR logRows vars logRange pub w r s!"s{j}" = Fp61.ofNat 0 at this
        rwa [env_s pub w hj] at this
      · change envR logRows vars logRange pub w r "sb" = Fp61.ofNat 0 at hlast
        rwa [env_sb] at hlast
    · exact absurd (show "pop" = "push" from hop) (by decide)
  refine ⟨?_, fun r hr => ?_, ?_⟩
  · rcases pop_row 0 (by omega) with ⟨_, h1, h2⟩ | ⟨r', hr', _⟩
    · exact ⟨h1, h2⟩
    · omega
  · rcases pop_row (r + 1) hr with ⟨h0, _⟩ | ⟨r', hr', h1, h2⟩
    · omega
    · have : r' = r := by omega
      subst this; exact ⟨h1, h2⟩
  · obtain ⟨pushT, hmem, hop, t', ht', r', hr', hm', htup⟩ := linmemBus_pop_pushed hs
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) rfl
      (find_bnd logRows vars logRange) 1 (by show 1 < 2; decide) rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · injection ht' with ht'; subst ht'
      simp only [evalEmitTuple, List.map_cons, List.map_append, List.map_map, List.map_nil] at htup
      obtain ⟨hi, hmid, hlast⟩ := tuple_split htup
      change Fp61.ofNat (1 <<< logRows) = CommRingOps.add (Fp61.ofNat r') (CommRingOps.add (Fp61.ofNat 1) CommRingOps.zero) at hi
      rw [LawfulCommRing.add_zero, ← Fp61.ofNat_add_ring] at hi
      change r' < 1 <<< logRows at hr'
      have hrr := ofNat_inj (by omega) (by omega) hi
      have : r' = (1 <<< logRows) - 1 := by omega
      subst this
      refine ⟨fun j hj => ?_, ?_⟩
      · have := hmid j hj
        change Fp61.ofNat 0 = envR logRows vars logRange pub w _ s!"t{j}" at this
        rw [env_t pub w hj] at this; exact this.symm
      · change envB logRows vars logRange pub w 1 "fb" = envR logRows vars logRange pub w _ "tb" at hlast
        rw [env_tb] at hlast; exact hlast.symm
    · exact absurd (show "pop" = "push" from hop) (by decide)
    · injection ht' with ht'; subst ht'
      simp only [evalEmitTuple, List.map_cons, List.map_append, List.map_map, List.map_nil] at htup
      have hi := (List.cons.inj htup).1
      change Fp61.ofNat (1 <<< logRows) = Fp61.ofNat (([0, 1 <<< logRows] : List Nat)[r']?.getD 0) at hi
      have hr0 : r' = 0 := by
        rcases (show r' = 0 ∨ r' = 1 by change r' < 2 at hr'; omega) with h0 | h1
        · exact h0
        · subst h1; exact absurd (show Fp61.ofNat 0 = Fp61.ofNat 1 from hm') (by decide)
      subst hr0
      have h0 : 1 <<< logRows = 0 := ofNat_inj hT (show 0 < p61 by decide) hi
      omega
    · exact absurd (show "pop" = "push" from hop) (by decide)

private theorem sub_add_one (x : Fp61) (k : Nat) :
    CommRingOps.sub (CommRingOps.sub (CommRingOps.add x (CommRingOps.add (Fp61.ofNat (k + 1)) CommRingOps.zero))
      (Fp61.ofNat 0)) (Fp61.ofNat 1) = CommRingOps.add x (Fp61.ofNat k) := by
  rw [LawfulCommRing.add_zero, zero_eq, LawfulCommRing.sub_zero, Fp61.ofNat_add_ring]
  apply LawfulCommRing.add_right_cancel (c := Fp61.ofNat 1)
  rw [LawfulCommRing.sub_add_cancel, LawfulCommRing.add_assoc]

/-- `y_range`: every multiplier is a natural number below `2^logRange`. -/
theorem y_small (h : Sat (D logRows vars logRange) pub w) (hsz : logRows + 2 * logRange ≤ 60) {r : Nat}
    (hr : r < 1 <<< logRows) : (w "row" "y" r).val < 1 <<< logRange := by
  obtain ⟨gap, hgap, he⟩ := beforeBoundSat_sound_row (bb := rangeBound "y_range" "row" (.const 1) (.const 0)
      (.add [.col "y", .const 1]) "m_y") (find_row logRows vars logRange) rfl (fun _ _ => rfl)
    (pow_lt_p61 (n := logRows) (by omega)) (h.2.2.2 _ List.mem_cons_self) r hr rfl
  change CommRingOps.sub (CommRingOps.sub (CommRingOps.add (envR logRows vars logRange pub w r "y")
    (CommRingOps.add (Fp61.ofNat (0 + 1)) CommRingOps.zero)) (Fp61.ofNat 0)) (Fp61.ofNat 1) = _ at he
  rw [sub_add_one, env_y, zero_eq, LawfulCommRing.add_zero] at he
  change gap < 1 <<< logRange at hgap
  rw [he, ofNat_val_lt (Nat.lt_trans hgap (pow_lt_p61 (by omega)))]
  exact hgap

/-- A windowed column `x` (`windowBound`) satisfies `x + half ≡ g` for some `g < 2^logRange`. -/
theorem window_gap (h : Sat (D logRows vars logRange) pub w) (hsz : logRows + 2 * logRange ≤ 60)
    {name col mult : String}
    (hbb : windowBound name "row" col (rangeHalf logRange) mult ∈ (D logRows vars logRange).beforeBounds)
    {r : Nat} (hr : r < 1 <<< logRows) :
    ∃ g < 1 <<< logRange, Cong ((envR logRows vars logRange pub w r col).val + rangeHalf logRange) g := by
  obtain ⟨gap, hgap, he⟩ := beforeBoundSat_sound_row (bb := windowBound name "row" col (rangeHalf logRange) mult)
    (find_row logRows vars logRange) rfl (fun _ _ => rfl) (pow_lt_p61 (n := logRows) (by omega))
    (h.2.2.2 _ hbb) r hr rfl
  change gap < 1 <<< logRange at hgap
  refine ⟨gap, hgap, ?_⟩
  change CommRingOps.sub (CommRingOps.sub (CommRingOps.add (envR logRows vars logRange pub w r col)
    (CommRingOps.add (Fp61.ofNat (rangeHalf logRange + 1)) CommRingOps.zero)) (Fp61.ofNat 0)) (Fp61.ofNat 1) = _ at he
  rw [sub_add_one] at he
  have hv : ((CommRingOps.add (envR logRows vars logRange pub w r col) (Fp61.ofNat (rangeHalf logRange))).val : Int) =
      ((Fp61.ofNat gap).val : Int) := congrArg (fun x : Fp61 => (x.val : Int)) he
  have h1 := cong_add_val (envR logRows vars logRange pub w r col) (Fp61.ofNat (rangeHalf logRange))
  rw [hv, ofNat_val_lt (Nat.lt_trans hgap (pow_lt_p61 (by omega)))] at h1
  have hh : (Fp61.ofNat (rangeHalf logRange)).val = rangeHalf logRange :=
    ofNat_val_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ 1))
      (by have := pow_lt_p61 (n := logRange) (by omega); rwa [Nat.shiftLeft_eq, Nat.one_mul] at this))
  rw [hh] at h1
  exact cong_symm h1

/-- `fb_negative`: `fb ≡ -(g + 1)` for some `g < 2^logRange`. -/
theorem fb_gap (h : Sat (D logRows vars logRange) pub w) (hsz : logRows + 2 * logRange ≤ 60) :
    ∃ g < 1 <<< logRange, Cong (w "bnd" "fb" 1).val (-((g : Int) + 1)) := by
  obtain ⟨gap, hgap, he⟩ := beforeBoundSat_sound_row (bb := rangeBound "fb_negative" "bnd" (.col "pop")
      (.col "fb") (.const 0) "m_fb") (find_bnd logRows vars logRange) rfl (fun _ _ => rfl)
    (by show 2 < p61; decide) (h.2.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) 1
    (by show 1 < 2; decide) rfl
  change gap < 1 <<< logRange at hgap
  refine ⟨gap, hgap, ?_⟩
  change CommRingOps.sub (CommRingOps.sub (Fp61.ofNat 0) (envB logRows vars logRange pub w 1 "fb"))
    (Fp61.ofNat 1) = _ at he
  change CommRingOps.sub (CommRingOps.sub (Fp61.ofNat 0) (w "bnd" "fb" 1)) (Fp61.ofNat 1) = _ at he
  have hv : (CommRingOps.sub (CommRingOps.sub (Fp61.ofNat 0) (w "bnd" "fb" 1)) (Fp61.ofNat 1)).val =
      (Fp61.ofNat gap).val := congrArg Fp61.val he
  change (Fp61.sub (Fp61.sub (Fp61.ofNat 0) (w "bnd" "fb" 1)) (Fp61.ofNat 1)).val = _ at hv
  rw [Fp61.sub_val, Fp61.sub_val, ofNat_val_lt (Nat.lt_trans hgap (pow_lt_p61 (by omega)))] at hv
  have h0 : (Fp61.ofNat 0).val = 0 := rfl
  have h1 : (Fp61.ofNat 1).val = 1 := rfl
  rw [h0, h1] at hv
  have hfb := (w "bnd" "fb" 1).isLt
  have := Nat.mod_add_div ((0 + p61 - (w "bnd" "fb" 1).val) % p61 + p61 - 1) p61
  have := Nat.mod_add_div (0 + p61 - (w "bnd" "fb" 1).val) p61
  unfold Cong
  unfold p61 at *
  have hg : gap < 2 ^ 60 := by
    have := pow_lt_p61 (n := logRange) (by omega); rw [Nat.shiftLeft_eq, Nat.one_mul] at this hgap
    exact Nat.lt_of_lt_of_le hgap (Nat.pow_le_pow_right (by decide) (by omega))
  omega

/-! ### Integer readings -/

private theorem p61_big : (2 : Nat) ^ 60 < p61 := by unfold p61; decide

/-- A windowed column reads as `g - half`. -/
theorem window_read {x : Fp61} {g half : Nat} (hg : g < 2 * half) (hh : half ≤ 2 ^ 23)
    (h : Cong ((x.val : Int) + half) g) : readInt x = (g : Int) - half := by
  have hx := x.isLt
  have hp := p61_big
  obtain ⟨k, hk⟩ := h
  have hpow : (2 : Nat) ^ 23 < 2 ^ 60 := by decide
  unfold readInt
  -- `x.val + half - g` lies in `(-half, p61 + half)`, so it is `0` or `p61`
  have hk' : k = 0 ∨ k = 1 := by
    have h3 : k < 2 := by
      rcases Int.lt_or_le k 2 with h | h
      · exact h
      · have : (p61 : Int) * 2 ≤ p61 * k := Int.mul_le_mul_of_nonneg_left h (by omega)
        omega
    have h4 : -1 < k := by
      rcases Int.lt_or_le (-1) k with h | h
      · exact h
      · have : (p61 : Int) * k ≤ p61 * (-1) := Int.mul_le_mul_of_nonneg_left h (by omega)
        omega
    omega
  rcases hk' with rfl | rfl
  · rw [Int.mul_zero] at hk
    split <;> omega
  · rw [Int.mul_one] at hk
    split <;> omega

theorem cong_sum {L : List Nat} {f g : Nat → Int} (h : ∀ i ∈ L, Cong (f i) (g i)) :
    Cong (L.map f).sum (L.map g).sum := by
  induction L with
  | nil => exact cong_refl 0
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact cong_add (h a List.mem_cons_self) (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem natAbs_sum_le {L : List Nat} {f : Nat → Int} {B : Nat} (h : ∀ i ∈ L, (f i).natAbs ≤ B) :
    ((L.map f).sum).natAbs ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := Int.natAbs_add_le (f a) (L.map f).sum
    have := h a List.mem_cons_self
    have := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    omega

private theorem natAbs_sub_lt {a b : Int} {A B : Nat} (ha : a.natAbs ≤ A) (hb : b.natAbs ≤ B)
    (h : A + B < p61) : (a - b).natAbs < p61 := by
  have := Int.natAbs_sub_le a b; omega

private theorem range_succ_sum (n : Nat) (f : Nat → Int) :
    ((List.range (n + 1)).map f).sum = ((List.range n).map f).sum + f n := by
  rw [List.range_succ, List.map_append, List.sum_append]; simp

/-- `s{j}` of row `n` is the prefix sum `Σ_{i < n} y_i a_j[i]`. -/
theorem prefix_cong (h : Sat (D logRows vars logRange) pub w) (hc : Chain logRows vars w) {j : Nat}
    (hj : j < vars) :
    ∀ n, n < 1 <<< logRows → Cong (w "row" s!"s{j}" n).val
      (((List.range n).map fun i => ((w "row" "y" i).val : Int) * (pub "row" s!"a{j}" i).val).sum)
  | 0, _ => by rw [hc.start.1 j hj]; exact cong_refl 0
  | n + 1, hn => by
    rw [(hc.step n hn).1 j hj, acc_gate h hj (by omega), range_succ_sum]
    refine cong_trans (cong_add_val _ _) (cong_add (prefix_cong h hc hj n (by omega)) ?_)
    exact cong_mul_val (w "row" "y" n) (pub "row" s!"a{j}" n)

theorem prefixb_cong (h : Sat (D logRows vars logRange) pub w) (hc : Chain logRows vars w) :
    ∀ n, n < 1 <<< logRows → Cong (w "row" "sb" n).val
      (((List.range n).map fun i => ((w "row" "y" i).val : Int) * (pub "row" "b" i).val).sum)
  | 0, _ => by rw [hc.start.2]; exact cong_refl 0
  | n + 1, hn => by
    rw [(hc.step n hn).2, accb_gate h (by omega), range_succ_sum]
    refine cong_trans (cong_add_val _ _) (cong_add (prefixb_cong h hc n (by omega)) ?_)
    exact cong_mul_val (w "row" "y" n) (pub "row" "b" n)

end Rows

/-! ### Sums over finite ranges -/

private theorem sum_zero {L : List Nat} {f : Nat → Int} (h : ∀ i ∈ L, f i = 0) : (L.map f).sum = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons, List.sum_cons, h a List.mem_cons_self,
      ih fun i hi => h i (List.mem_cons_of_mem _ hi), Int.add_zero]

private theorem sum_le_sum {L : List Nat} {f g : Nat → Int} (h : ∀ i ∈ L, f i ≤ g i) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Int.add_le_add (h a List.mem_cons_self) (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

private theorem mul_sum (c : Int) (L : List Nat) (f : Nat → Int) :
    c * (L.map f).sum = (L.map fun i => c * f i).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, Int.mul_add, ih]

private theorem sum_add (L : List Nat) (f g : Nat → Int) :
    (L.map fun i => f i + g i).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_comm (L M : List Nat) (f : Nat → Nat → Int) :
    (L.map fun i => (M.map fun j => f i j).sum).sum = (M.map fun j => (L.map fun i => f i j).sum).sum := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil]; exact (sum_zero fun _ _ => rfl).symm
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, ← sum_add]

private theorem dot_eq_sum : ∀ (as xs : List Int),
    dot as xs = ((List.range as.length).map fun j => as.getD j 0 * xs.getD j 0).sum
  | [], _ => by simp [dot]
  | a :: as, [] => by
    simp only [dot]
    exact (sum_zero fun j _ => by simp).symm
  | a :: as, x :: xs => by
    simp only [dot, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.sum_cons, List.getD_cons_zero]
    rw [dot_eq_sum as xs]
    congr 1

private theorem dot_range (n : Nat) (f : Nat → Int) (xs : List Int) :
    dot ((List.range n).map f) xs = ((List.range n).map fun j => f j * xs.getD j 0).sum := by
  rw [dot_eq_sum, List.length_map, List.length_range]
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (List.mem_range.mp hj)]
  rfl

/-! ### The theorem -/

/-- The public system an assignment carries: row `i` is `Σ_j a{j}[i] x_j ≤ b[i]`, every entry read
in the symmetric window. -/
def farkasSystem (logRows vars : Nat) (pub : TableAssignment) : List Inequality :=
  (List.range (1 <<< logRows)).map fun i =>
    ⟨(List.range vars).map fun j => readInt (pub "row" s!"a{j}" i), readInt (pub "row" "b" i)⟩

private theorem budget {logRows logRange : Nat} (hR : 1 ≤ logRange) (hsz : logRows + 2 * logRange ≤ 60) :
    (1 <<< logRows) * ((1 <<< logRange) * rangeHalf logRange) ≤ 2 ^ 59 := by
  unfold rangeHalf
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul, ← Nat.pow_add, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- **Soundness.** A satisfying assignment of `compileFarkasDescriptor logRows vars logRange`
makes the public integer system it carries infeasible. -/
theorem compileFarkasDescriptor_sound {logRows vars logRange : Nat} (hR : 1 ≤ logRange)
    (hR24 : logRange ≤ 24) (hsz : logRows + 2 * logRange ≤ 60) (pub w : TableAssignment)
    (h : Sat (compileFarkasDescriptor logRows vars logRange) pub w) :
    ¬ ∃ x : List Int, ∀ r ∈ farkasSystem logRows vars pub, dot r.coeff x ≤ r.bound := by
  rintro ⟨x, hx⟩
  have hc := chain h (by omega)
  let T := 1 <<< logRows
  let half := rangeHalf logRange
  have hT1 := one_le_T logRows
  have hhalf : 2 * half = 1 <<< logRange := by
    show 2 * 2 ^ (logRange - 1) = 1 <<< logRange
    rw [Nat.shiftLeft_eq, Nat.one_mul, ← Nat.pow_succ']; congr 1; omega
  have hhalf23 : half ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by omega)
  let Y (i : Nat) : Int := (w "row" "y" i).val
  let A (i j : Nat) : Int := readInt (pub "row" s!"a{j}" i)
  let B (i : Nat) : Int := readInt (pub "row" "b" i)
  have hY : ∀ i < T, 0 ≤ Y i ∧ (Y i).natAbs < 1 <<< logRange := fun i hi =>
    ⟨Int.natCast_nonneg _, by simpa [Y] using y_small h hsz hi⟩
  -- every entry reads in [-half, half)
  have hA : ∀ i < T, ∀ j < vars, (A i j).natAbs ≤ half := by
    intro i hi j hj
    obtain ⟨g, hg, hcg⟩ := window_gap (name := s!"a{j}_range") (mult := s!"m_a{j}") h hsz
      (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)) hi
    rw [env_a pub w hj] at hcg
    have := window_read (by omega) hhalf23 hcg
    show (readInt _).natAbs ≤ half
    rw [this]; omega
  have hB : ∀ i < T, (B i).natAbs ≤ half := by
    intro i hi
    obtain ⟨g, hg, hcg⟩ := window_gap (name := "b_range") (mult := "m_b") h hsz
      (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)) hi
    rw [env_b] at hcg
    have := window_read (by omega) hhalf23 hcg
    show (readInt _).natAbs ≤ half
    rw [this]; omega
  have hterm : ∀ (F : Nat → Int), (∀ i < T, (F i).natAbs ≤ half) →
      (((List.range T).map fun i => Y i * F i).sum).natAbs ≤ 2 ^ 59 := by
    intro F hF
    refine Nat.le_trans (natAbs_sum_le (B := (1 <<< logRange) * half) fun i hi => ?_) ?_
    · rw [Int.natAbs_mul]
      have hi' := List.mem_range.mp hi
      exact Nat.mul_le_mul (Nat.le_of_lt (hY i hi').2) (hF i hi')
    · rw [List.length_range]; exact budget hR hsz
  -- the column sums vanish
  have hcol : ∀ j < vars, ((List.range T).map fun i => Y i * A i j).sum = 0 := by
    intro j hj
    have hlast := prefix_cong h hc hj (T - 1) (by omega)
    have hacc := acc_gate h hj (show T - 1 < T by omega)
    have h0 : Cong 0 (((List.range T).map fun i => ((w "row" "y" i).val : Int) * (pub "row" s!"a{j}" i).val).sum) := by
      have e1 := cong_add_val (w "row" s!"s{j}" (T - 1)) (CommRingOps.mul (w "row" "y" (T - 1)) (pub "row" s!"a{j}" (T - 1)))
      rw [← hacc, hc.finish.1 j hj, show ((Fp61.ofNat 0).val : Int) = 0 from rfl] at e1
      have e2 := cong_mul_val (w "row" "y" (T - 1)) (pub "row" s!"a{j}" (T - 1))
      have e3 := cong_trans e1 (cong_add hlast e2)
      rw [← range_succ_sum, show T - 1 + 1 = T by omega] at e3
      exact e3
    have h1 := cong_trans h0 (cong_sum (L := List.range T) fun i _ =>
      cong_mul (cong_refl (Y i)) (cong_symm (cong_readInt (pub "row" s!"a{j}" i))))
    have hb : (((List.range T).map fun i => Y i * readInt (pub "row" s!"a{j}" i)).sum).natAbs ≤ 2 ^ 59 :=
      hterm (fun i => A i j) fun i hi => hA i hi j hj
    exact (eq_of_cong_small h1 (natAbs_sub_lt (A := 0) (Nat.le_refl _) hb (by have := p61_big; omega))).symm
  -- the bound sum is fb < 0
  have hneg : ((List.range T).map fun i => Y i * B i).sum < 0 := by
    obtain ⟨g, hg, hfb⟩ := fb_gap h hsz
    have hlast := prefixb_cong h hc (T - 1) (by omega)
    have hacc := accb_gate h (show T - 1 < T by omega)
    have e1 := cong_add_val (w "row" "sb" (T - 1)) (CommRingOps.mul (w "row" "y" (T - 1)) (pub "row" "b" (T - 1)))
    rw [← hacc, hc.finish.2] at e1
    have e2 := cong_mul_val (w "row" "y" (T - 1)) (pub "row" "b" (T - 1))
    have e3 := cong_trans e1 (cong_add hlast e2)
    rw [← range_succ_sum, show T - 1 + 1 = T by omega] at e3
    have h1 := cong_trans (cong_trans (cong_symm hfb) e3) (cong_sum (L := List.range T) fun i _ =>
      cong_mul (cong_refl (Y i)) (cong_symm (cong_readInt (pub "row" "b" i))))
    have hb : (((List.range T).map fun i => Y i * readInt (pub "row" "b" i)).sum).natAbs ≤ 2 ^ 59 :=
      hterm B hB
    have hg' : g < 2 ^ 24 := by
      have : (1 <<< logRange) ≤ 2 ^ 24 := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hga : (-((g : Int) + 1)).natAbs ≤ g + 1 := by
      show (-(((g + 1 : Nat) : Int))).natAbs ≤ g + 1
      rw [Int.natAbs_neg, Int.natAbs_natCast]; exact Nat.le_refl _
    have := eq_of_cong_small h1 (natAbs_sub_lt hga hb (by have := p61_big; omega))
    show ((List.range T).map fun i => Y i * readInt (pub "row" "b" i)).sum < 0
    omega
  -- a feasible `x` would make the combination nonnegative
  have hrow : ∀ i ∈ List.range T, Y i * ((List.range vars).map fun j => A i j * x.getD j 0).sum ≤ Y i * B i := by
    intro i hi
    have hxi := hx _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
    simp only at hxi
    rw [dot_range] at hxi
    exact Int.mul_le_mul_of_nonneg_left hxi (hY i (List.mem_range.mp hi)).1
  have hle := sum_le_sum hrow
  have hzero : ((List.range T).map fun i => Y i * ((List.range vars).map fun j => A i j * x.getD j 0).sum).sum = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_zero fun j hj => ?_
    have : ((List.range T).map fun i => Y i * (A i j * x.getD j 0)).sum =
        ((List.range T).map fun i => Y i * A i j).sum * x.getD j 0 := by
      rw [Int.mul_comm, mul_sum]
      exact congrArg List.sum (List.map_congr_left fun i _ => by rw [Int.mul_comm (x.getD j 0), Int.mul_assoc])
    rw [this, hcol j (List.mem_range.mp hj), Int.zero_mul]
  omega

/-- The emitted instance is covered. -/
theorem farkasR8V3_sound (pub w : TableAssignment) (h : Sat farkasR8V3Descriptor pub w) :
    ¬ ∃ x : List Int, ∀ r ∈ farkasSystem 3 3 pub, dot r.coeff x ≤ r.bound :=
  compileFarkasDescriptor_sound (by decide) (by decide) (by decide) pub w h

/-! ### Tooth: the multipliers must be nonnegative

The feasible system `0 · x ≤ 1` (with the padding row `0 ≤ 0`) and the multiplier `y = -1`
balance every bus and satisfy every bound except `y_range`: `Σ y a = 0` and `Σ y b = -1 < 0`. -/

private def pm1 : Nat := p61 - 1

def toothPub : FinAssign := ⟨[("row", "a0", [Fp61.ofNat 0, Fp61.ofNat 0]), ("row", "b", [Fp61.ofNat 1, Fp61.ofNat 0])]⟩

def toothWit : FinAssign :=
  ⟨[("row", "y", [Fp61.ofNat pm1, Fp61.ofNat 0]),
    ("row", "s0", [Fp61.ofNat 0, Fp61.ofNat 0]), ("row", "t0", [Fp61.ofNat 0, Fp61.ofNat 0]),
    ("row", "sb", [Fp61.ofNat 0, Fp61.ofNat pm1]), ("row", "tb", [Fp61.ofNat pm1, Fp61.ofNat pm1]),
    ("bnd", "fb", [Fp61.ofNat 0, Fp61.ofNat pm1]),
    ("rng", "m_y", [Fp61.ofNat 0, Fp61.ofNat 0, Fp61.ofNat 0, Fp61.ofNat 0]),
    ("rng", "m_b", [Fp61.ofNat 0, Fp61.ofNat 0, Fp61.ofNat 1, Fp61.ofNat 1]),
    ("rng", "m_a0", [Fp61.ofNat 0, Fp61.ofNat 0, Fp61.ofNat 2, Fp61.ofNat 0]),
    ("rng", "m_fb", [Fp61.ofNat 1, Fp61.ofNat 0, Fp61.ofNat 0, Fp61.ofNat 0])]⟩

/-- `compileFarkasDescriptor` without `y_range`. -/
def dropYRange (logRows vars logRange : Nat) : CanonicalDescriptor :=
  { compileFarkasDescriptor logRows vars logRange with
    beforeBounds := (compileFarkasDescriptor logRows vars logRange).beforeBounds.filter (·.name != "y_range") }

theorem tooth_system_feasible : ∃ x : List Int, ∀ r ∈ farkasSystem 1 1 toothPub.toAssign, dot r.coeff x ≤ r.bound :=
  ⟨[0], by decide⟩

/-- Without `y_range`, a negative multiplier proves a feasible system infeasible. -/
#tooth tooth_farkas_drop_y_range :
    checkSatBool (dropYRange 1 1 2) toothPub.toAssign toothWit.toAssign = true ∧
    checkSatBool (compileFarkasDescriptor 1 1 2) toothPub.toAssign toothWit.toAssign = false ∧
    ¬ Sat (compileFarkasDescriptor 1 1 2) toothPub.toAssign toothWit.toAssign :=
  ⟨by rfl, by rfl, fun h => compileFarkasDescriptor_sound (by decide) (by decide) (by decide) _ _ h
    tooth_system_feasible⟩

end Dsig.Emit.Certs.FarkasSound
