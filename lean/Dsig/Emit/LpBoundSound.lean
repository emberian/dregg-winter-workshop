import Dsig.Emit.FarkasSound

/-! # Soundness of the `lp_bound` descriptor generator

`compileLpBoundDescriptor_certificate`: a satisfying assignment of
`compileLpBoundDescriptor logRows vars logRange` commits, in its `y` and `y0` columns, a
`Dsig.CertCheckers.LpBoundCertificate` for the system `lpRows` (public `a{j}`, public `b`), the
public objective `c{j}` and the public claim `L` (column `claim`). From it:

* `compileLpBoundDescriptor_sound`: every rational `x` with `A x ≤ b`, for the public `b`, has
  `L ≤ c · x`;
* `compileLpBoundDescriptor_objective_bounded`: for every right-hand side, `c · x` is bounded
  below on the solutions, by the committed dual point.

`lpBound_rejects_zero_objective_multiplier`: without `y0_range` (`y0 ≥ 1`) the all-zero
multipliers prove any claim.

The proof reads the `lp_sum` bus as a chain, as for `farkas`, except that the chain starts at the
objective row's contribution `(y0 · c, y0 · L)` instead of zero. -/
namespace Dsig.Emit.Certs.LpBoundSound

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect Dsig.CertCheckers Dsig.Emit.Certs
open Dsig.Emit.Certs.FarkasSound (Cong cong_refl cong_symm cong_trans cong_add cong_mul cong_add_val
  cong_mul_val eq_of_cong_small readInt cong_readInt ofNat_val_lt zero_eq eq_of_sub ofNat_inj
  find_of_all head_pfx pow_lt_p61 one_le_T tuple_split sub_add_one window_read cong_sum natAbs_sum_le
  p61_big natAbs_sub_lt range_succ_sum sum_zero budget getD_range_map)

set_option autoImplicit false

/-! ### Columns told apart by their first character -/

/-- Public names start with a character of `P`, committed names with one of `C`, preprocessed
names with neither. -/
def HeadOK (P C : List Char) : EmitColumn → Prop
  | .pubCol n => ∃ c, n.toList.head? = some c ∧ c ∈ P ∧ c ∉ C
  | .committed n => ∃ c, n.toList.head? = some c ∧ c ∈ C ∧ c ∉ P
  | .preprocessedIndex n => ∃ c, n.toList.head? = some c ∧ c ∉ P ∧ c ∉ C
  | .preprocessedValues n _ => ∃ c, n.toList.head? = some c ∧ c ∉ P ∧ c ∉ C

theorem evalCol_committed {d : CanonicalDescriptor} {pub w : TableAssignment} {t : EmitTable}
    {P C : List Char} (ht : ∀ x ∈ t.columns, HeadOK P C x) {s : String}
    (hm : EmitColumn.committed s ∈ t.columns) (r : Nat) :
    evalEmitColAt (d := d) pub w t r s = w t.name s r := by
  unfold evalEmitColAt
  obtain ⟨c, hc, hcC, _⟩ := ht _ hm
  rw [find_of_all (s := s) rfl (fun x hx hn => ?_) hm]
  have hx := ht x hx
  cases x with
  | committed n => exact congrArg _ hn
  | pubCol n =>
    obtain ⟨c', hc', _, hc'C⟩ := hx
    change n = s at hn; subst hn
    rw [hc] at hc'; cases hc'; exact absurd hcC hc'C
  | preprocessedIndex n =>
    obtain ⟨c', hc', _, hc'C⟩ := hx
    change n = s at hn; subst hn
    rw [hc] at hc'; cases hc'; exact absurd hcC hc'C
  | preprocessedValues n vs =>
    obtain ⟨c', hc', _, hc'C⟩ := hx
    change n = s at hn; subst hn
    rw [hc] at hc'; cases hc'; exact absurd hcC hc'C

theorem evalCol_pub {d : CanonicalDescriptor} {pub w : TableAssignment} {t : EmitTable}
    {P C : List Char} (ht : ∀ x ∈ t.columns, HeadOK P C x) {s : String}
    (hm : EmitColumn.pubCol s ∈ t.columns) (r : Nat) :
    evalEmitColAt (d := d) pub w t r s = pub t.name s r := by
  unfold evalEmitColAt
  obtain ⟨c, hc, hcP, _⟩ := ht _ hm
  rw [find_of_all (s := s) rfl (fun x hx hn => ?_) hm]
  have hx := ht x hx
  cases x with
  | pubCol n => exact congrArg _ hn
  | committed n =>
    obtain ⟨c', hc', _, hc'P⟩ := hx
    change n = s at hn; subst hn
    rw [hc] at hc'; cases hc'; exact absurd hcP hc'P
  | preprocessedIndex n =>
    obtain ⟨c', hc', hc'P, _⟩ := hx
    change n = s at hn; subst hn
    rw [hc] at hc'; cases hc'; exact absurd hcP hc'P
  | preprocessedValues n vs =>
    obtain ⟨c', hc', hc'P, _⟩ := hx
    change n = s at hn; subst hn
    rw [hc] at hc'; cases hc'; exact absurd hcP hc'P

/-! ### The descriptor's tables -/

section Tables
variable (logRows vars logRange : Nat)

abbrev D : CanonicalDescriptor := compileLpBoundDescriptor logRows vars logRange

def rowTable : EmitTable :=
  { name := "row"
    logRows := logRows
    columns := [.preprocessedIndex "i", .pubCol "b", .committed "y", .committed "sb",
      .committed "tb"] ++ (List.range vars).map (fun j => .pubCol s!"a{j}") ++
      (List.range vars).map (fun j => .committed s!"s{j}") ++
      (List.range vars).map (fun j => .committed s!"t{j}") }

def bndTable : EmitTable :=
  { name := "bnd"
    logRows := 1
    columns := [.preprocessedValues "pos" [0, 1 <<< logRows], .preprocessedValues "push" [1, 0],
      .preprocessedValues "pop" [0, 1], .pubCol "claim", .committed "y0", .committed "ob",
      .committed "fb"] ++ (List.range vars).map (fun j => .pubCol s!"c{j}") ++
      (List.range vars).map (fun j => .committed s!"o{j}") }

theorem find_row : (D logRows vars logRange).tables.find? (fun t => t.name == "row") =
    some (rowTable logRows vars) := rfl
theorem find_bnd : (D logRows vars logRange).tables.find? (fun t => t.name == "bnd") =
    some (bndTable logRows vars) := rfl

end Tables

theorem row_heads (logRows vars : Nat) :
    ∀ x ∈ (rowTable logRows vars).columns, HeadOK ['a', 'b'] ['y', 's', 't'] x := by
  intro x hx
  simp only [rowTable, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hx
  rcases hx with ((((h | h | h | h | h) | ⟨j, _, h⟩) | ⟨j, _, h⟩) | ⟨j, _, h⟩) <;> subst h
  · exact ⟨'i', rfl, by decide, by decide⟩
  · exact ⟨'b', rfl, by decide, by decide⟩
  · exact ⟨'y', rfl, by decide, by decide⟩
  · exact ⟨'s', rfl, by decide, by decide⟩
  · exact ⟨'t', rfl, by decide, by decide⟩
  · exact ⟨'a', head_pfx "a" 'a' rfl j, by decide, by decide⟩
  · exact ⟨'s', head_pfx "s" 's' rfl j, by decide, by decide⟩
  · exact ⟨'t', head_pfx "t" 't' rfl j, by decide, by decide⟩

theorem bnd_heads (logRows vars : Nat) :
    ∀ x ∈ (bndTable logRows vars).columns, HeadOK ['c'] ['y', 'o', 'f'] x := by
  intro x hx
  simp only [bndTable, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hx
  rcases hx with (((h | h | h | h | h | h | h) | ⟨j, _, h⟩) | ⟨j, _, h⟩) <;> subst h
  · exact ⟨'p', rfl, by decide, by decide⟩
  · exact ⟨'p', rfl, by decide, by decide⟩
  · exact ⟨'p', rfl, by decide, by decide⟩
  · exact ⟨'c', rfl, by decide, by decide⟩
  · exact ⟨'y', rfl, by decide, by decide⟩
  · exact ⟨'o', rfl, by decide, by decide⟩
  · exact ⟨'f', rfl, by decide, by decide⟩
  · exact ⟨'c', head_pfx "c" 'c' rfl j, by decide, by decide⟩
  · exact ⟨'o', head_pfx "o" 'o' rfl j, by decide, by decide⟩

section Env
variable {logRows vars logRange : Nat} (pub w : TableAssignment)

variable (logRows vars logRange) in
abbrev envR (r : Nat) : String → Fp61 :=
  evalEmitColAt (d := D logRows vars logRange) pub w (rowTable logRows vars) r
variable (logRows vars logRange) in
abbrev envB (r : Nat) : String → Fp61 :=
  evalEmitColAt (d := D logRows vars logRange) pub w (bndTable logRows vars) r

private theorem rowC {s : String} (hm : EmitColumn.committed s ∈ (rowTable logRows vars).columns)
    (r : Nat) : envR logRows vars logRange pub w r s = w "row" s r :=
  evalCol_committed (row_heads logRows vars) hm r
private theorem bndC {s : String} (hm : EmitColumn.committed s ∈ (bndTable logRows vars).columns)
    (r : Nat) : envB logRows vars logRange pub w r s = w "bnd" s r :=
  evalCol_committed (bnd_heads logRows vars) hm r
private theorem bndP {s : String} (hm : EmitColumn.pubCol s ∈ (bndTable logRows vars).columns)
    (r : Nat) : envB logRows vars logRange pub w r s = pub "bnd" s r :=
  evalCol_pub (bnd_heads logRows vars) hm r

theorem env_b (r : Nat) : envR logRows vars logRange pub w r "b" = pub "row" "b" r :=
  evalCol_pub (row_heads logRows vars) (by simp [rowTable]) r
theorem env_y (r : Nat) : envR logRows vars logRange pub w r "y" = w "row" "y" r :=
  rowC pub w (by simp [rowTable]) r
theorem env_sb (r : Nat) : envR logRows vars logRange pub w r "sb" = w "row" "sb" r :=
  rowC pub w (by simp [rowTable]) r
theorem env_tb (r : Nat) : envR logRows vars logRange pub w r "tb" = w "row" "tb" r :=
  rowC pub w (by simp [rowTable]) r
theorem env_a {j : Nat} (hj : j < vars) (r : Nat) :
    envR logRows vars logRange pub w r s!"a{j}" = pub "row" s!"a{j}" r :=
  evalCol_pub (row_heads logRows vars) (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))) r
theorem env_s {j : Nat} (hj : j < vars) (r : Nat) :
    envR logRows vars logRange pub w r s!"s{j}" = w "row" s!"s{j}" r :=
  rowC pub w (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))) r
theorem env_t {j : Nat} (hj : j < vars) (r : Nat) :
    envR logRows vars logRange pub w r s!"t{j}" = w "row" s!"t{j}" r :=
  rowC pub w (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)) r

theorem env_claim (r : Nat) : envB logRows vars logRange pub w r "claim" = pub "bnd" "claim" r :=
  bndP pub w (by simp [bndTable]) r
theorem env_y0 (r : Nat) : envB logRows vars logRange pub w r "y0" = w "bnd" "y0" r :=
  bndC pub w (by simp [bndTable]) r
theorem env_ob (r : Nat) : envB logRows vars logRange pub w r "ob" = w "bnd" "ob" r :=
  bndC pub w (by simp [bndTable]) r
theorem env_fb (r : Nat) : envB logRows vars logRange pub w r "fb" = w "bnd" "fb" r :=
  bndC pub w (by simp [bndTable]) r
theorem env_c {j : Nat} (hj : j < vars) (r : Nat) :
    envB logRows vars logRange pub w r s!"c{j}" = pub "bnd" s!"c{j}" r :=
  bndP pub w (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))) r
theorem env_o {j : Nat} (hj : j < vars) (r : Nat) :
    envB logRows vars logRange pub w r s!"o{j}" = w "bnd" s!"o{j}" r :=
  bndC pub w (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)) r

end Env

/-! ### Gates, bus and bounds as row facts -/

section Rows
variable {logRows vars logRange : Nat} {pub w : TableAssignment}

theorem acc_gate (h : Sat (D logRows vars logRange) pub w) {j : Nat} (hj : j < vars) {r : Nat}
    (hr : r < 1 <<< logRows) :
    w "row" s!"t{j}" r = CommRingOps.add (w "row" s!"s{j}" r) (CommRingOps.mul (w "row" "y" r) (pub "row" s!"a{j}" r)) := by
  have hg := h.1 _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))))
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
  have hg := h.1 _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    List.mem_cons_self)))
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

theorem obj_gate (h : Sat (D logRows vars logRange) pub w) {j : Nat} (hj : j < vars) :
    w "bnd" s!"o{j}" 0 = CommRingOps.mul (w "bnd" "y0" 0) (pub "bnd" s!"c{j}" 0) := by
  have hg := h.1 _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))
  unfold polyGateSat at hg
  dsimp only at hg
  rw [find_bnd logRows vars logRange] at hg
  have hz := eq_of_beq (List.all_eq_true.mp hg 0 (List.mem_range.mpr (show 0 < 2 by decide)))
  change CommRingOps.sub (envB logRows vars logRange pub w 0 s!"o{j}")
    (CommRingOps.mul (envB logRows vars logRange pub w 0 "y0")
      (CommRingOps.mul (envB logRows vars logRange pub w 0 s!"c{j}") CommRingOps.one)) = _ at hz
  rw [env_o pub w hj, env_y0, env_c pub w hj, LawfulCommRing.mul_one] at hz
  exact eq_of_sub hz

theorem objb_gate (h : Sat (D logRows vars logRange) pub w) :
    w "bnd" "ob" 0 = CommRingOps.mul (w "bnd" "y0" 0) (pub "bnd" "claim" 0) := by
  have hg := h.1 _ (List.mem_append_right _ List.mem_cons_self)
  unfold polyGateSat at hg
  dsimp only at hg
  rw [find_bnd logRows vars logRange] at hg
  have hz := eq_of_beq (List.all_eq_true.mp hg 0 (List.mem_range.mpr (show 0 < 2 by decide)))
  change CommRingOps.sub (envB logRows vars logRange pub w 0 "ob")
    (CommRingOps.mul (envB logRows vars logRange pub w 0 "y0")
      (CommRingOps.mul (envB logRows vars logRange pub w 0 "claim") CommRingOps.one)) = _ at hz
  rw [env_ob, env_y0, env_claim, LawfulCommRing.mul_one] at hz
  exact eq_of_sub hz

/-- The bus as a chain from the objective row's contribution to `(0, …, 0, fb)`. -/
structure Chain (logRows vars : Nat) (w : TableAssignment) : Prop where
  start : (∀ j < vars, w "row" s!"s{j}" 0 = w "bnd" s!"o{j}" 0) ∧ w "row" "sb" 0 = w "bnd" "ob" 0
  step : ∀ r, r + 1 < 1 <<< logRows →
    (∀ j < vars, w "row" s!"s{j}" (r + 1) = w "row" s!"t{j}" r) ∧ w "row" "sb" (r + 1) = w "row" "tb" r
  finish : (∀ j < vars, w "row" s!"t{j}" ((1 <<< logRows) - 1) = Fp61.ofNat 0) ∧
    w "row" "tb" ((1 <<< logRows) - 1) = w "bnd" "fb" 1

theorem chain (h : Sat (D logRows vars logRange) pub w) (hsz : logRows ≤ 60) : Chain logRows vars w := by
  have hs := h.2.2.1 _ List.mem_cons_self
  have hT := pow_lt_p61 hsz
  have hT1 := one_le_T logRows
  -- a popped row tuple is pushed by the previous row, or (row 0) by the objective row
  have pop_row : ∀ r, r < 1 <<< logRows →
      (r = 0 ∧ (∀ j < vars, w "row" s!"s{j}" r = w "bnd" s!"o{j}" 0) ∧ w "row" "sb" r = w "bnd" "ob" 0) ∨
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
        change envR logRows vars logRange pub w r s!"s{j}" = envB logRows vars logRange pub w 0 s!"o{j}" at this
        rwa [env_s pub w hj, env_o pub w hj] at this
      · change envR logRows vars logRange pub w r "sb" = envB logRows vars logRange pub w 0 "ob" at hlast
        rwa [env_sb, env_ob] at hlast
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
        rw [env_tb, env_fb] at hlast; exact hlast.symm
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

/-- `y_range`: every row multiplier is a natural number below `2^logRange`. -/
theorem y_small (h : Sat (D logRows vars logRange) pub w) (hsz : logRows + 2 * logRange ≤ 60) {r : Nat}
    (hr : r < 1 <<< logRows) : (w "row" "y" r).val < 1 <<< logRange := by
  obtain ⟨gap, hgap, he⟩ := beforeBoundSat_sound_row (bb := rangeBound "y_range" "row" (.const 1) (.const 0)
      (.add [.col "y", .const 1]) "m_y") (find_row logRows vars logRange) rfl (fun _ _ => rfl)
    (pow_lt_p61 (n := logRows) (by omega)) (h.2.2.2 _ (List.mem_append_left _ (List.mem_append_left _
      List.mem_cons_self))) r hr rfl
  change CommRingOps.sub (CommRingOps.sub (CommRingOps.add (envR logRows vars logRange pub w r "y")
    (CommRingOps.add (Fp61.ofNat (0 + 1)) CommRingOps.zero)) (Fp61.ofNat 0)) (Fp61.ofNat 1) = _ at he
  rw [sub_add_one, env_y, zero_eq, LawfulCommRing.add_zero] at he
  change gap < 1 <<< logRange at hgap
  rw [he, ofNat_val_lt (Nat.lt_trans hgap (pow_lt_p61 (by omega)))]
  exact hgap

/-- `y0_range`: the objective multiplier is in `[1, 2^logRange]`. -/
theorem y0_bounds (h : Sat (D logRows vars logRange) pub w) (hsz : logRows + 2 * logRange ≤ 60) :
    1 ≤ (w "bnd" "y0" 0).val ∧ (w "bnd" "y0" 0).val ≤ 1 <<< logRange := by
  obtain ⟨gap, hgap, he⟩ := beforeBoundSat_sound_row (bb := rangeBound "y0_range" "bnd" (.col "push")
      (.const 0) (.col "y0") "m_y0") (find_bnd logRows vars logRange) rfl (fun _ _ => rfl)
    (by show 2 < p61; decide) (h.2.2.2 _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    0 (by show 0 < 2; decide) rfl
  change gap < 1 <<< logRange at hgap
  change CommRingOps.sub (CommRingOps.sub (envB logRows vars logRange pub w 0 "y0") (Fp61.ofNat 0))
    (Fp61.ofNat 1) = _ at he
  rw [env_y0, zero_eq, LawfulCommRing.sub_zero] at he
  have hy : w "bnd" "y0" 0 = Fp61.ofNat (gap + 1) := by
    rw [Fp61.ofNat_add_ring, ← he, LawfulCommRing.sub_add_cancel]
  have hlt : gap + 1 < p61 := Nat.lt_of_le_of_lt hgap (pow_lt_p61 (by omega))
  rw [hy, ofNat_val_lt hlt]
  omega

/-- A windowed column `x` of table `t` (`windowBound`) satisfies `x + half ≡ g` for some
`g < 2^logRange`. -/
theorem window_gap (h : Sat (D logRows vars logRange) pub w) (hsz : logRows + 2 * logRange ≤ 60)
    {tn name col mult : String} {t : EmitTable}
    (hfind : (D logRows vars logRange).tables.find? (fun t => t.name == tn) = some t)
    (hT : t.logRows ≤ 60)
    (hbb : windowBound name tn col (rangeHalf logRange) mult ∈ (D logRows vars logRange).beforeBounds)
    {r : Nat} (hr : r < 1 <<< t.logRows) :
    ∃ g < 1 <<< logRange, Cong ((evalEmitColAt (d := D logRows vars logRange) pub w t r col).val +
      rangeHalf logRange) g := by
  obtain ⟨gap, hgap, he⟩ := beforeBoundSat_sound_row (bb := windowBound name tn col (rangeHalf logRange) mult)
    hfind rfl (fun _ _ => rfl) (pow_lt_p61 hT) (h.2.2.2 _ hbb) r hr rfl
  change gap < 1 <<< logRange at hgap
  refine ⟨gap, hgap, ?_⟩
  let env := evalEmitColAt (d := D logRows vars logRange) pub w t r
  change CommRingOps.sub (CommRingOps.sub (CommRingOps.add (env col)
    (CommRingOps.add (Fp61.ofNat (rangeHalf logRange + 1)) CommRingOps.zero)) (Fp61.ofNat 0)) (Fp61.ofNat 1) = _ at he
  rw [sub_add_one] at he
  have hv : ((CommRingOps.add (env col) (Fp61.ofNat (rangeHalf logRange))).val : Int) =
      ((Fp61.ofNat gap).val : Int) := congrArg (fun x : Fp61 => (x.val : Int)) he
  have h1 := cong_add_val (env col) (Fp61.ofNat (rangeHalf logRange))
  rw [hv, ofNat_val_lt (Nat.lt_trans hgap (pow_lt_p61 (by omega)))] at h1
  have hh : (Fp61.ofNat (rangeHalf logRange)).val = rangeHalf logRange :=
    ofNat_val_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ 1))
      (by have := pow_lt_p61 (n := logRange) (by omega); rwa [Nat.shiftLeft_eq, Nat.one_mul] at this))
  rw [hh] at h1
  exact cong_symm h1

/-- `fb_nonpositive`: `fb ≡ -g` for some `g < 2^logRange`. -/
theorem fb_gap (h : Sat (D logRows vars logRange) pub w) (hsz : logRows + 2 * logRange ≤ 60) :
    ∃ g < 1 <<< logRange, Cong (w "bnd" "fb" 1).val (-(g : Int)) := by
  obtain ⟨gap, hgap, he⟩ := beforeBoundSat_sound_row (bb := rangeBound "fb_nonpositive" "bnd" (.col "pop")
      (.col "fb") (.const 1) "m_fb") (find_bnd logRows vars logRange) rfl (fun _ _ => rfl)
    (by show 2 < p61; decide) (h.2.2.2 _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))) 1
    (by show 1 < 2; decide) rfl
  change gap < 1 <<< logRange at hgap
  refine ⟨gap, hgap, ?_⟩
  change CommRingOps.sub (CommRingOps.sub (Fp61.ofNat 1) (envB logRows vars logRange pub w 1 "fb"))
    (Fp61.ofNat 1) = _ at he
  rw [env_fb] at he
  have hv : (CommRingOps.sub (CommRingOps.sub (Fp61.ofNat 1) (w "bnd" "fb" 1)) (Fp61.ofNat 1)).val =
      (Fp61.ofNat gap).val := congrArg Fp61.val he
  change (Fp61.sub (Fp61.sub (Fp61.ofNat 1) (w "bnd" "fb" 1)) (Fp61.ofNat 1)).val = _ at hv
  rw [Fp61.sub_val, Fp61.sub_val, ofNat_val_lt (Nat.lt_trans hgap (pow_lt_p61 (by omega)))] at hv
  have h1 : (Fp61.ofNat 1).val = 1 := rfl
  rw [h1] at hv
  have hfb := (w "bnd" "fb" 1).isLt
  have := Nat.mod_add_div ((1 + p61 - (w "bnd" "fb" 1).val) % p61 + p61 - 1) p61
  have := Nat.mod_add_div (1 + p61 - (w "bnd" "fb" 1).val) p61
  unfold Cong
  unfold p61 at *
  have hg : gap < 2 ^ 60 := by
    have := pow_lt_p61 (n := logRange) (by omega); rw [Nat.shiftLeft_eq, Nat.one_mul] at this hgap
    exact Nat.lt_of_lt_of_le hgap (Nat.pow_le_pow_right (by decide) (by omega))
  omega

/-- `s{j}` of row `n` is `y0 · c_j` plus the prefix sum `Σ_{i < n} y_i a_j[i]`. -/
theorem prefix_cong (h : Sat (D logRows vars logRange) pub w) (hc : Chain logRows vars w) {j : Nat}
    (hj : j < vars) :
    ∀ n, n < 1 <<< logRows → Cong (w "row" s!"s{j}" n).val ((w "bnd" s!"o{j}" 0).val +
      ((List.range n).map fun i => ((w "row" "y" i).val : Int) * (pub "row" s!"a{j}" i).val).sum)
  | 0, _ => by rw [hc.start.1 j hj]; exact ⟨0, by simp⟩
  | n + 1, hn => by
    rw [(hc.step n hn).1 j hj, acc_gate h hj (by omega), range_succ_sum, ← Int.add_assoc]
    refine cong_trans (cong_add_val _ _) (cong_add (prefix_cong h hc hj n (by omega)) ?_)
    exact cong_mul_val (w "row" "y" n) (pub "row" s!"a{j}" n)

theorem prefixb_cong (h : Sat (D logRows vars logRange) pub w) (hc : Chain logRows vars w) :
    ∀ n, n < 1 <<< logRows → Cong (w "row" "sb" n).val ((w "bnd" "ob" 0).val +
      ((List.range n).map fun i => ((w "row" "y" i).val : Int) * (pub "row" "b" i).val).sum)
  | 0, _ => by rw [hc.start.2]; exact ⟨0, by simp⟩
  | n + 1, hn => by
    rw [(hc.step n hn).2, accb_gate h (by omega), range_succ_sum, ← Int.add_assoc]
    refine cong_trans (cong_add_val _ _) (cong_add (prefixb_cong h hc n (by omega)) ?_)
    exact cong_mul_val (w "row" "y" n) (pub "row" "b" n)

end Rows

/-! ### The theorems -/

/-- The constraint rows an assignment carries: row `i` is `Σ_j a{j}[i] x_j ≤ b[i]` with `a{j}`
public and `b` both public, every entry read in the symmetric window. -/
def lpRows (logRows vars : Nat) (pub : TableAssignment) : List Inequality :=
  (List.range (1 <<< logRows)).map fun i =>
    ⟨(List.range vars).map fun j => readInt (pub "row" s!"a{j}" i), readInt (pub "row" "b" i)⟩

/-- The public objective `c`, read from row `0` of `bnd`. -/
def lpObjective (vars : Nat) (pub : TableAssignment) : List Int :=
  (List.range vars).map fun j => readInt (pub "bnd" s!"c{j}" 0)

/-- The public claim `L`, read from row `0` of `bnd`. -/
def lpClaim (pub : TableAssignment) : Int := readInt (pub "bnd" "claim" 0)

private theorem lpRows_length (logRows vars : Nat) (pub : TableAssignment) :
    (lpRows logRows vars pub).length = 1 <<< logRows := by
  simp [lpRows]

private theorem lpRows_rowAt {logRows vars : Nat} {pub : TableAssignment} {i : Nat}
    (hi : i < 1 <<< logRows) :
    rowAt (lpRows logRows vars pub) i =
      ⟨(List.range vars).map fun j => readInt (pub "row" s!"a{j}" i), readInt (pub "row" "b" i)⟩ := by
  unfold rowAt lpRows
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- **The certificate.** A satisfying assignment of `compileLpBoundDescriptor logRows vars
logRange` commits, in its `y` column and in `y0` (row `0` of `bnd`), a lower-bound certificate for
the public objective and claim over the rows `A x ≤ b` with the public `b`. -/
theorem compileLpBoundDescriptor_certificate {logRows vars logRange : Nat} (hR : 1 ≤ logRange)
    (hR24 : logRange ≤ 24) (hsz : logRows + 2 * logRange ≤ 60) (pub w : TableAssignment)
    (h : Sat (compileLpBoundDescriptor logRows vars logRange) pub w) :
    LpBoundCertificate (lpRows logRows vars pub) (lpObjective vars pub) (lpClaim pub)
      (fun i => ((w "row" "y" i).val : Int)) ((w "bnd" "y0" 0).val : Int) := by
  have hc := chain h (by omega)
  let T := 1 <<< logRows
  let half := rangeHalf logRange
  have hT1 := one_le_T logRows
  have hhalf : 2 * half = 1 <<< logRange := by
    show 2 * 2 ^ (logRange - 1) = 1 <<< logRange
    rw [Nat.shiftLeft_eq, Nat.one_mul, ← Nat.pow_succ']; congr 1; omega
  have hhalf23 : half ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by omega)
  have hR24' : 1 <<< logRange ≤ 2 ^ 24 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_le_pow_right (by decide) hR24
  let Y (i : Nat) : Int := (w "row" "y" i).val
  let Y0 : Int := (w "bnd" "y0" 0).val
  let A (i j : Nat) : Int := readInt (pub "row" s!"a{j}" i)
  let B (i : Nat) : Int := readInt (pub "row" "b" i)
  let C (j : Nat) : Int := readInt (pub "bnd" s!"c{j}" 0)
  let Lc : Int := readInt (pub "bnd" "claim" 0)
  have hY : ∀ i < T, 0 ≤ Y i ∧ (Y i).natAbs < 1 <<< logRange := fun i hi =>
    ⟨Int.natCast_nonneg _, by simpa [Y] using y_small h hsz hi⟩
  have hY0 := y0_bounds h hsz
  have hY0abs : Y0.natAbs ≤ 1 <<< logRange := by simpa [Y0] using hY0.2
  -- every entry reads in [-half, half)
  have hread : ∀ {x : Fp61} {g : Nat}, g < 1 <<< logRange → Cong ((x.val : Int) + half) g →
      (readInt x).natAbs ≤ half := by
    intro x g hg hcg
    rw [window_read (by omega) hhalf23 hcg]; omega
  have hA : ∀ i < T, ∀ j < vars, (A i j).natAbs ≤ half := by
    intro i hi j hj
    obtain ⟨g, hg, hcg⟩ := window_gap (tn := "row") (name := s!"a{j}_range") (mult := s!"m_a{j}") h hsz
      (find_row logRows vars logRange) (show logRows ≤ 60 by omega)
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))) hi
    rw [show evalEmitColAt (d := D logRows vars logRange) pub w (rowTable logRows vars) i s!"a{j}" =
      pub "row" s!"a{j}" i from env_a pub w hj i] at hcg
    exact hread hg hcg
  have hB : ∀ i < T, (B i).natAbs ≤ half := by
    intro i hi
    obtain ⟨g, hg, hcg⟩ := window_gap (tn := "row") (name := "b_range") (mult := "m_b") h hsz
      (find_row logRows vars logRange) (show logRows ≤ 60 by omega)
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))) hi
    rw [show evalEmitColAt (d := D logRows vars logRange) pub w (rowTable logRows vars) i "b" =
      pub "row" "b" i from env_b pub w i] at hcg
    exact hread hg hcg
  have hC : ∀ j < vars, (C j).natAbs ≤ half := by
    intro j hj
    obtain ⟨g, hg, hcg⟩ := window_gap (tn := "bnd") (name := s!"c{j}_range") (mult := s!"m_c{j}") h hsz
      (find_bnd logRows vars logRange) (show 1 ≤ 60 by decide)
      (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)) (r := 0) (show 0 < 2 by decide)
    rw [show evalEmitColAt (d := D logRows vars logRange) pub w (bndTable logRows vars) 0 s!"c{j}" =
      pub "bnd" s!"c{j}" 0 from env_c pub w hj 0] at hcg
    exact hread hg hcg
  have hL : Lc.natAbs ≤ half := by
    obtain ⟨g, hg, hcg⟩ := window_gap (tn := "bnd") (name := "claim_range") (mult := "m_claim") h hsz
      (find_bnd logRows vars logRange) (show 1 ≤ 60 by decide)
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))) (r := 0) (show 0 < 2 by decide)
    rw [show evalEmitColAt (d := D logRows vars logRange) pub w (bndTable logRows vars) 0 "claim" =
      pub "bnd" "claim" 0 from env_claim pub w 0] at hcg
    exact hread hg hcg
  have hterm : ∀ (F : Nat → Int), (∀ i < T, (F i).natAbs ≤ half) →
      (((List.range T).map fun i => Y i * F i).sum).natAbs ≤ 2 ^ 59 := by
    intro F hF
    refine Nat.le_trans (natAbs_sum_le (B := (1 <<< logRange) * half) fun i hi => ?_) ?_
    · rw [Int.natAbs_mul]
      have hi' := List.mem_range.mp hi
      exact Nat.mul_le_mul (Nat.le_of_lt (hY i hi').2) (hF i hi')
    · rw [List.length_range]; exact budget hR hsz
  have hobj : ∀ (F : Int), F.natAbs ≤ half → (Y0 * F).natAbs ≤ 2 ^ 48 := by
    intro F hF
    rw [Int.natAbs_mul]
    have := Nat.mul_le_mul hY0abs hF
    have h48 : (1 <<< logRange) * half ≤ 2 ^ 24 * 2 ^ 23 := Nat.mul_le_mul hR24' hhalf23
    omega
  -- the column sums, started at the objective row, vanish
  have hcol : ∀ j < vars, Y0 * C j + ((List.range T).map fun i => Y i * A i j).sum = 0 := by
    intro j hj
    have hlast := prefix_cong h hc hj (T - 1) (by omega)
    have hacc := acc_gate h hj (show T - 1 < T by omega)
    have h0 : Cong 0 ((w "bnd" s!"o{j}" 0).val +
        ((List.range T).map fun i => ((w "row" "y" i).val : Int) * (pub "row" s!"a{j}" i).val).sum) := by
      have e1 := cong_add_val (w "row" s!"s{j}" (T - 1)) (CommRingOps.mul (w "row" "y" (T - 1)) (pub "row" s!"a{j}" (T - 1)))
      rw [← hacc, hc.finish.1 j hj, show ((Fp61.ofNat 0).val : Int) = 0 from rfl] at e1
      have e2 := cong_mul_val (w "row" "y" (T - 1)) (pub "row" s!"a{j}" (T - 1))
      have e3 := cong_trans e1 (cong_add hlast e2)
      rw [Int.add_assoc, ← range_succ_sum, show T - 1 + 1 = T by omega] at e3
      exact e3
    have ho : Cong (w "bnd" s!"o{j}" 0).val (Y0 * C j) := by
      rw [obj_gate h hj]
      exact cong_trans (cong_mul_val _ _) (cong_mul (cong_refl _) (cong_symm (cong_readInt _)))
    have h1 := cong_trans h0 (cong_add ho (cong_sum (L := List.range T) fun i _ =>
      cong_mul (cong_refl (Y i)) (cong_symm (cong_readInt (pub "row" s!"a{j}" i)))))
    have hb : (((List.range T).map fun i => Y i * readInt (pub "row" s!"a{j}" i)).sum).natAbs ≤ 2 ^ 59 :=
      hterm (fun i => A i j) fun i hi => hA i hi j hj
    have ha := hobj (C j) (hC j hj)
    have hs : (Y0 * C j + ((List.range T).map fun i => Y i * readInt (pub "row" s!"a{j}" i)).sum).natAbs ≤
        2 ^ 48 + 2 ^ 59 := by
      have := Int.natAbs_add_le (Y0 * C j) ((List.range T).map fun i => Y i * readInt (pub "row" s!"a{j}" i)).sum
      omega
    exact (eq_of_cong_small h1 (natAbs_sub_lt (A := 0) (Nat.le_refl _) hs (by have := p61_big; omega))).symm
  -- the bound sum, started at the objective row, is fb ≤ 0
  have hneg : Y0 * Lc + ((List.range T).map fun i => Y i * B i).sum ≤ 0 := by
    obtain ⟨g, hg, hfb⟩ := fb_gap h hsz
    have hlast := prefixb_cong h hc (T - 1) (by omega)
    have hacc := accb_gate h (show T - 1 < T by omega)
    have e1 := cong_add_val (w "row" "sb" (T - 1)) (CommRingOps.mul (w "row" "y" (T - 1)) (pub "row" "b" (T - 1)))
    rw [← hacc, hc.finish.2] at e1
    have e2 := cong_mul_val (w "row" "y" (T - 1)) (pub "row" "b" (T - 1))
    have e3 := cong_trans e1 (cong_add hlast e2)
    rw [Int.add_assoc, ← range_succ_sum, show T - 1 + 1 = T by omega] at e3
    have ho : Cong (w "bnd" "ob" 0).val (Y0 * Lc) := by
      rw [objb_gate h]
      exact cong_trans (cong_mul_val _ _) (cong_mul (cong_refl _) (cong_symm (cong_readInt _)))
    have h1 := cong_trans (cong_trans (cong_symm hfb) e3) (cong_add ho (cong_sum (L := List.range T)
      fun i _ => cong_mul (cong_refl (Y i)) (cong_symm (cong_readInt (pub "row" "b" i)))))
    have hb : (((List.range T).map fun i => Y i * readInt (pub "row" "b" i)).sum).natAbs ≤ 2 ^ 59 :=
      hterm B hB
    have ha := hobj Lc hL
    have hs : (Y0 * Lc + ((List.range T).map fun i => Y i * readInt (pub "row" "b" i)).sum).natAbs ≤
        2 ^ 48 + 2 ^ 59 := by
      have := Int.natAbs_add_le (Y0 * Lc) ((List.range T).map fun i => Y i * readInt (pub "row" "b" i)).sum
      omega
    have hga : (-(g : Int)).natAbs ≤ g := by
      rw [Int.natAbs_neg, Int.natAbs_natCast]; exact Nat.le_refl _
    have := eq_of_cong_small h1 (natAbs_sub_lt hga hs (by have := p61_big; omega))
    show Y0 * Lc + ((List.range T).map fun i => Y i * readInt (pub "row" "b" i)).sum ≤ 0
    omega
  refine ⟨fun i hi => (hY i (by rwa [lpRows_length] at hi)).1, by have := hY0.1; omega, fun j => ?_, ?_⟩
  · unfold colCombination
    rw [lpRows_length]
    by_cases hj : j < vars
    · have hsum : ((List.range (1 <<< logRows)).map fun i => Y i *
          (rowAt (lpRows logRows vars pub) i).coeff.getD j 0).sum =
          ((List.range T).map fun i => Y i * A i j).sum :=
        congrArg List.sum (List.map_congr_left fun i hi => by
          rw [lpRows_rowAt (List.mem_range.mp hi), getD_range_map]; simp [hj]; rfl)
      have hcj : (lpObjective vars pub).getD j 0 = C j := by
        unfold lpObjective; rw [getD_range_map]; simp [hj]; rfl
      rw [hsum, hcj, Int.add_comm]
      exact hcol j hj
    · have hz : ((List.range (1 <<< logRows)).map fun i => Y i *
          (rowAt (lpRows logRows vars pub) i).coeff.getD j 0).sum = 0 :=
        sum_zero fun i hi => by
          rw [lpRows_rowAt (List.mem_range.mp hi), getD_range_map]; simp [hj]
      have hcj : (lpObjective vars pub).getD j 0 = 0 := by
        unfold lpObjective; rw [getD_range_map]; simp [hj]
      rw [hz, hcj]
      simp
  · unfold boundCombination
    rw [lpRows_length]
    have hsum : ((List.range (1 <<< logRows)).map fun i => Y i *
        (rowAt (lpRows logRows vars pub) i).bound).sum = ((List.range T).map fun i => Y i * B i).sum :=
      congrArg List.sum (List.map_congr_left fun i hi => by rw [lpRows_rowAt (List.mem_range.mp hi)])
    show _ + Y0 * Lc ≤ 0
    rw [hsum, Int.add_comm]
    exact hneg

/-- **Soundness.** For a satisfying assignment of `compileLpBoundDescriptor logRows vars
logRange`, every rational `x` with `Σ_j a{j}[i] x_j ≤ b[i]` for all rows `i`, where `b` is the
public column, has objective value at least the public claim `L`. -/
theorem compileLpBoundDescriptor_sound {logRows vars logRange : Nat} (hR : 1 ≤ logRange)
    (hR24 : logRange ≤ 24) (hsz : logRows + 2 * logRange ≤ 60) (pub w : TableAssignment)
    (h : Sat (compileLpBoundDescriptor logRows vars logRange) pub w) (x : List Rat)
    (hx : ∀ i < 1 <<< logRows,
      dotRat ((List.range vars).map fun j => readInt (pub "row" s!"a{j}" i)) x ≤ (readInt (pub "row" "b" i) : Rat)) :
    (readInt (pub "bnd" "claim" 0) : Rat) ≤ dotRat ((List.range vars).map fun j => readInt (pub "bnd" s!"c{j}" 0)) x :=
  (compileLpBoundDescriptor_certificate hR hR24 hsz pub w h).lower_bound_rat x fun r hr => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    exact hx i (List.mem_range.mp hi)

/-- **The objective is bounded below.** For a satisfying assignment, the public objective is
bounded below on the solutions of `A x ≤ β` for every right-hand side `β`. -/
theorem compileLpBoundDescriptor_objective_bounded {logRows vars logRange : Nat} (hR : 1 ≤ logRange)
    (hR24 : logRange ≤ 24) (hsz : logRows + 2 * logRange ≤ 60) (pub w : TableAssignment)
    (h : Sat (compileLpBoundDescriptor logRows vars logRange) pub w) (β : Nat → Rat) :
    ∃ m : Rat, ∀ x : List Rat,
      (∀ i < 1 <<< logRows, dotRat ((List.range vars).map fun j => readInt (pub "row" s!"a{j}" i)) x ≤ β i) →
      m ≤ dotRat ((List.range vars).map fun j => readInt (pub "bnd" s!"c{j}" 0)) x := by
  obtain ⟨m, hm⟩ := (compileLpBoundDescriptor_certificate hR hR24 hsz pub w h).objective_bounded β
  refine ⟨m, fun x hx => hm x fun i hi => ?_⟩
  rw [lpRows_length] at hi
  rw [lpRows_rowAt hi]
  exact hx i hi

/-- The emitted instance `lp_bound_r16_v3` is covered. -/
theorem lpBoundR16V3_sound (pub w : TableAssignment) (h : Sat lpBoundR16V3Descriptor pub w) (x : List Rat)
    (hx : ∀ i < 1 <<< 4,
      dotRat ((List.range 3).map fun j => readInt (pub "row" s!"a{j}" i)) x ≤ (readInt (pub "row" "b" i) : Rat)) :
    (readInt (pub "bnd" "claim" 0) : Rat) ≤ dotRat ((List.range 3).map fun j => readInt (pub "bnd" s!"c{j}" 0)) x :=
  compileLpBoundDescriptor_sound (by decide) (by decide) (by decide) pub w h x hx

/-! ### The objective multiplier must be positive

`A = 0` (both rows), committed `b = 0`, objective `c = (1)`, claim `L = 1`, and no multipliers:
`y = 0`, `y0 = 0`. Every check except `y0_range` holds, and the point `x = (0)` satisfies
`A x ≤ b` with objective value `0 < 1`. -/

def zeroMultipliersAssign : FinAssign := lpBoundAssign 1 1 2 [[0], [0]] [0, 0] [1] 1 [0, 0] 0

/-- `compileLpBoundDescriptor` without `y0_range`. -/
def dropY0Range (logRows vars logRange : Nat) : CanonicalDescriptor :=
  { compileLpBoundDescriptor logRows vars logRange with
    beforeBounds := (compileLpBoundDescriptor logRows vars logRange).beforeBounds.filter (·.name != "y0_range") }

/-- The claim `1` fails at `x = (0)`. -/
theorem zeroMultipliers_claim_false :
    ¬ ∀ x : List Rat, (∀ i < 1 <<< 1,
        dotRat ((List.range 1).map fun j => readInt (zeroMultipliersAssign.toAssign "row" s!"a{j}" i)) x ≤
          (readInt (zeroMultipliersAssign.toAssign "row" "b" i) : Rat)) →
      (readInt (zeroMultipliersAssign.toAssign "bnd" "claim" 0) : Rat) ≤
        dotRat ((List.range 1).map fun j => readInt (zeroMultipliersAssign.toAssign "bnd" s!"c{j}" 0)) x := by
  intro hall
  have hrow : ∀ i < 1 <<< 1,
      (List.range 1).map (fun j => readInt (zeroMultipliersAssign.toAssign "row" s!"a{j}" i)) = [0] ∧
        readInt (zeroMultipliersAssign.toAssign "row" "b" i) = 0 := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 by change i < 2 at hi; omega) with rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hc : (List.range 1).map (fun j => readInt (zeroMultipliersAssign.toAssign "bnd" s!"c{j}" 0)) = [1] := rfl
  have hL : readInt (zeroMultipliersAssign.toAssign "bnd" "claim" 0) = 1 := rfl
  have := hall [0] fun i hi => by
    rw [(hrow i hi).1, (hrow i hi).2]; simp [dotRat, Rat.add_zero]
  rw [hc, hL] at this
  simp [dotRat] at this
  grind

/-- Without `y0_range`, the all-zero multipliers prove the false claim `1 ≤ x₀` over `0 · x ≤ 0`. -/
theorem lpBound_rejects_zero_objective_multiplier :
    checkSatBool (dropY0Range 1 1 2) zeroMultipliersAssign.toAssign zeroMultipliersAssign.toAssign = true ∧
    checkSatBool (compileLpBoundDescriptor 1 1 2) zeroMultipliersAssign.toAssign zeroMultipliersAssign.toAssign = false ∧
    ¬ Sat (compileLpBoundDescriptor 1 1 2) zeroMultipliersAssign.toAssign zeroMultipliersAssign.toAssign :=
  ⟨by rfl, by rfl, fun h => zeroMultipliers_claim_false
    (compileLpBoundDescriptor_sound (by decide) (by decide) (by decide) _ _ h)⟩

end Dsig.Emit.Certs.LpBoundSound
