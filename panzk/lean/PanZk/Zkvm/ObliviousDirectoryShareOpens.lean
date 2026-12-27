-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ObliviousDirectoryShareSound

/-!
# What the share circuit's rows give the reader

`Dreggference.ToprfShare.toprfShareCircuit_sound` says that a seat's share proof holds byte codes
`KC`, `XC` of a key and a key error, noise codes at most `2^31`, carries, a commitment to them and
one projection of 3,328 rows, lifted to `2^192`, by a challenge drawn after the commitment. This
module is the integer model of those rows, over `ObliviousDirectoryLookup.Request` and
`ObliviousDirectoryShareSound` (`panzk/lean` does not import `Dreggference`, so codes are numbers
here).

* `share_rows_open`: when the 3,072 key rows and the 256 share rows hold modulo `2^64` for the
  decoded key `K = KC - 128`, key error `e = XC - 128` and noise `E = XC - 2^30`, in the flat form
  the circuit's matrix has (`flatRow`: the coefficient of `K q d` in coefficient `c` is
  `twist (u q) d c`), then `vk ≡ Aᵀ K + e` in the ring model, the share opens (`ShareOpens B K y`,
  the premise of `quorum_lookup_correct` and `no_equivocation`), and for any dealt `(K_d, e_d)`
  within 126 with the same `vk` the difference `(K - K_d, e - e_d)` is a vector of the kernel of
  `(K, e) ↦ Aᵀ K + e` with every coefficient within 254. The vector is named; that it is zero is
  not stated (for a uniform matrix there are fewer than `2^55,251` vectors that short against
  `2^196,608` images).
* `projection_mass_le`: the challenge is a vector `λ ∈ [0, 2^128)^n`, one number of 128 bits for
  each row, so there are `(2^128)^n` challenges. For committed row values `u` and targets `c` of
  equal length that differ modulo `2^64` in some row, at most `(2^128)^n / 2^128` of them satisfy
  `Σ λ_i u_i ≡ Σ λ_i c_i (mod 2^192)`: a fraction `2^-128` of the space. It is
  `Request.lift_probe_mass_le` on the rows `u_i + (2^192 - c_i mod 2^192)` (`gap`, `dot_gap`).
* `share_projection_mass_le`: the same for the share's rows `u_i = XC_i + 2^64 TC_i + (M KC)_i` and
  `c_i = rhs_i + offset_i + 2^82 + 128 Σ_j M[i][j]`: a row that fails modulo `2^64` fails whatever
  the carries are.
* `tooth_moved_share_fails_every_carry`: with codes that open a share, the share moved by `2^63`
  fails in that row for every choice of carries, so at most that fraction of the challenges passes.

That the circuit's equation `Σ_i λ_i (XC_i + 2^64 TC_i) + Σ_j μ_j KC_j ≡ ρ` is
`Σ λ_i u_i ≡ Σ λ_i c_i` for `μ = Mᵀ λ` and `ρ = Σ λ_i c_i`, and the statement that joins these
lemmas to the circuit, are `PanZk.Zkvm.ObliviousDirectoryShareProjection`
(`projection_exchange`, `share_opens_or_challenge_is_rare`) and
`Dreggference.ToprfShareOpens`.

Taken as given, and not proved here: that the challenge is drawn after the commitment
(Fiat-Shamir over `TurboSHAKE256`), and the soundness of the proof system that shows the circuit
satisfied.
-/

namespace PanZk.Zkvm.ObliviousDirectoryShareOpens

open PanZk.Zkvm.ObliviousDirectoryLookup
open PanZk.Zkvm.ObliviousDirectoryLookup.Request
open PanZk.Zkvm.ObliviousDirectoryShareSound

set_option autoImplicit false

/-! ## The rows, decoded -/

/-- The key (or key error) that byte codes open: the code minus 128. -/
def keyOf (kc : Fin 12 → Coeff → Nat) : Vec := fun i d => (kc i d : Int) - 128

/-- The noise that noise codes open: the code minus `2^30`. -/
def noiseOf (nc : Coeff → Nat) : Poly := fun a => (nc a : Int) - 2 ^ 30

/-- Coefficient `c` of `Σ_i u_i ⋆ K_i` as the circuit's matrix has it: `K i d` is multiplied by
`twist (u i) d c`, the coefficient `(c - d) mod 256` of `u i`, negated when the product wraps. -/
def flatRow (u K : Vec) (c : Coeff) : Int :=
  sumQuorum (List.finRange 12) fun i => sumQuorum (List.finRange 256) fun d => K i d * twist (u i) d c

theorem flatRow_eq_inner (u K : Vec) (c : Coeff) : flatRow u K c = inner u K c := by
  show sumQuorum (List.finRange 12) (fun i => product (K i) (u i) c) =
    sumQuorum (List.finRange 12) (fun i => product (u i) (K i) c)
  exact sumQuorum_congr _ _ _ (fun i _ => product_comm (K i) (u i) c)

/-- **The rows open the share.** -/
theorem share_rows_open (A : Mat) (B : Vec) (vk : Vec) (y : Poly)
    (kc ec : Fin 12 → Coeff → Nat) (nc : Coeff → Nat)
    (hk : ∀ i d, kc i d < 256) (he : ∀ j c, ec j c < 256) (hn : ∀ c, nc c ≤ 2 ^ 31)
    (keyRows : ∀ j c, vk j c % (q : Int) =
      (flatRow (col A j) (keyOf kc) c + keyOf ec j c) % (q : Int))
    (shareRows : ∀ c, y c % (q : Int) = (flatRow B (keyOf kc) c + noiseOf nc c) % (q : Int))
    (Kd ed : Vec) (hKd : ∀ i, short (Kd i) 126) (hed : ∀ j, short (ed j) 126)
    (dealt : ∀ j a, vk j a % (q : Int) = row (col A j) Kd (ed j) a % (q : Int)) :
    (∀ j a, vk j a % (q : Int) = row (col A j) (keyOf kc) (keyOf ec j) a % (q : Int)) ∧
      ShareOpens B (keyOf kc) y ∧
      Kernel A (fun i b => keyOf kc i b - Kd i b) (fun j b => keyOf ec j b - ed j b) ∧
      (∀ i, short (fun b => keyOf kc i b - Kd i b) 254) ∧
      (∀ j, short (fun b => keyOf ec j b - ed j b) 254) := by
  have rows : ∀ j a, vk j a % (q : Int) =
      row (col A j) (keyOf kc) (keyOf ec j) a % (q : Int) := by
    intro j a
    have h := keyRows j a
    rw [flatRow_eq_inner] at h
    exact h
  refine ⟨rows, ⟨noiseOf nc, ?_, ?_⟩,
    two_keys_differ_by_kernel A vk (keyOf kc) (keyOf ec) Kd ed rows dealt, ?_, ?_⟩
  · intro c
    have h := hn c
    show ((nc c : Int) - 2 ^ 30).natAbs ≤ 2 ^ 30
    omega
  · intro c
    have h := shareRows c
    rw [flatRow_eq_inner] at h
    exact h
  · intro i b
    have h1 := hk i b
    have h2 : (Kd i b).natAbs ≤ 126 := hKd i b
    show ((kc i b : Int) - 128 - Kd i b).natAbs ≤ 254
    omega
  · intro j b
    have h1 := he j b
    have h2 : (ed j b).natAbs ≤ 126 := hed j b
    show ((ec j b : Int) - 128 - ed j b).natAbs ≤ 254
    omega

/-! ## One instance of the premises of `share_rows_open` -/

/-- The codes of a zero key and of a zero noise. -/
def zeroKc : Fin 12 → Coeff → Nat := fun _ _ => 128
def zeroNc : Coeff → Nat := fun _ => 2 ^ 30

theorem keyOf_zero (i : Fin 12) (d : Coeff) : keyOf zeroKc i d = 0 := by
  show ((128 : Nat) : Int) - 128 = 0
  omega

theorem noiseOf_zero (c : Coeff) : noiseOf zeroNc c = 0 := by
  show ((2 ^ 30 : Nat) : Int) - 2 ^ 30 = 0
  omega

theorem flatRow_zero (K : Vec) (c : Coeff) : flatRow zeroVec K c = 0 := by
  have inner0 : ∀ i : Fin 12,
      (sumQuorum (List.finRange 256) fun d => K i d * twist (zeroVec i) d c) = 0 := by
    intro i
    have e : (fun d => K i d * twist (zeroVec i) d c) = fun _ => (0 : Int) := by
      funext d
      show K i d * twist (zeroVec i) d c = 0
      have t : twist (zeroVec i) d c = 0 := by
        show (if d.val ≤ c.val then (0 : Int) else -0) = 0
        split <;> rfl
      rw [t, Int.mul_zero]
    rw [e]
    exact sumQuorum_zero _
  have e : (fun i => sumQuorum (List.finRange 256) fun d => K i d * twist (zeroVec i) d c) =
      fun _ => (0 : Int) := funext inner0
  show sumQuorum (List.finRange 12)
    (fun i => sumQuorum (List.finRange 256) fun d => K i d * twist (zeroVec i) d c) = 0
  rw [e]
  exact sumQuorum_zero _

/-- The premises of `share_rows_open` hold together: the zero matrix, request, public key and
share, with the codes of a zero key, key error and noise, against the zero dealt key. -/
theorem share_rows_open_zero :
    (∀ j a, zeroVec j a % (q : Int) =
        row (col zeroMat j) (keyOf zeroKc) (keyOf zeroKc j) a % (q : Int)) ∧
      ShareOpens zeroVec (keyOf zeroKc) (fun _ => 0) ∧
      Kernel zeroMat (fun i b => keyOf zeroKc i b - zeroVec i b)
        (fun j b => keyOf zeroKc j b - zeroVec j b) ∧
      (∀ i, short (fun b => keyOf zeroKc i b - zeroVec i b) 254) ∧
      (∀ j, short (fun b => keyOf zeroKc j b - zeroVec j b) 254) := by
  refine share_rows_open zeroMat zeroVec zeroVec (fun _ => 0) zeroKc zeroKc zeroNc
    (fun _ _ => by show (128 : Nat) < 256; decide) (fun _ _ => by show (128 : Nat) < 256; decide)
    (fun _ => by show (2 ^ 30 : Nat) ≤ 2 ^ 31; decide) ?_ ?_ zeroVec zeroVec
    (fun _ _ => by show (0 : Int).natAbs ≤ 126; decide)
    (fun _ _ => by show (0 : Int).natAbs ≤ 126; decide) ?_
  · intro j c
    have h : flatRow (col zeroMat j) (keyOf zeroKc) c + keyOf zeroKc j c = 0 := by
      rw [show flatRow (col zeroMat j) (keyOf zeroKc) c = 0 from flatRow_zero _ c, keyOf_zero]
      all_goals rfl
    rw [h]
    all_goals rfl
  · intro c
    have h : flatRow zeroVec (keyOf zeroKc) c + noiseOf zeroNc c = 0 := by
      rw [flatRow_zero, noiseOf_zero]
      all_goals rfl
    rw [h]
    all_goals rfl
  · intro j a
    have h : row (col zeroMat j) zeroVec (zeroVec j) a = 0 := by
      show inner zeroVec zeroVec a + 0 = 0
      rw [← flatRow_eq_inner, flatRow_zero]
      all_goals rfl
    rw [h]
    all_goals rfl

/-! ## The projection: at most one challenge in `2^128` for a row that fails -/

/-- The rows `u_i + (2^192 - c_i mod 2^192)`: their projection is zero modulo `2^192` exactly when
the projections of `u` and of `c` agree. -/
def gap : List Nat → List Nat → List Nat
  | a :: us, b :: cs => (a + (2 ^ 192 - b % 2 ^ 192)) :: gap us cs
  | _, _ => []

theorem gap_length : ∀ (u c : List Nat), u.length = c.length → (gap u c).length = u.length
  | [], [], _ => rfl
  | _ :: us, _ :: cs, h => by
    show (gap us cs).length + 1 = us.length + 1
    rw [gap_length us cs (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem dot_gap : ∀ (l u c : List Nat), u.length = c.length →
    (dotNat l (gap u c) + dotNat l c) % 2 ^ 192 = dotNat l u % 2 ^ 192
  | [], u, c, _ => by cases u <;> cases c <;> rfl
  | _ :: _, [], [], _ => rfl
  | x :: xs, a :: us, b :: cs, h => by
    have ih := dot_gap xs us cs (by simpa using h)
    have hb : 2 ^ 192 - b % 2 ^ 192 + b = 2 ^ 192 * (1 + b / 2 ^ 192) := by omega
    have h1 : x * (a + (2 ^ 192 - b % 2 ^ 192)) + x * b =
        x * a + 2 ^ 192 * (x * (1 + b / 2 ^ 192)) := by
      calc x * (a + (2 ^ 192 - b % 2 ^ 192)) + x * b
          = x * a + x * (2 ^ 192 - b % 2 ^ 192 + b) := by
            rw [Nat.mul_add, Nat.mul_add, Nat.add_assoc]
        _ = x * a + x * (2 ^ 192 * (1 + b / 2 ^ 192)) := by rw [hb]
        _ = x * a + 2 ^ 192 * (x * (1 + b / 2 ^ 192)) := by rw [Nat.mul_left_comm]
    show (x * (a + (2 ^ 192 - b % 2 ^ 192)) + dotNat xs (gap us cs) + (x * b + dotNat xs cs)) %
        2 ^ 192 = (x * a + dotNat xs us) % 2 ^ 192
    omega
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h

/-- A row in which `u` and `c` differ modulo `2^64` is a row of `gap u c` that is nonzero modulo
`2^64`. -/
theorem gap_bad : ∀ (u c : List Nat) (i : Nat), i < u.length → i < c.length →
    u.getD i 0 % 2 ^ 64 ≠ c.getD i 0 % 2 ^ 64 → ∃ a ∈ gap u c, a % 2 ^ 64 ≠ 0
  | a :: _, b :: _, 0, _, _, h => ⟨a + (2 ^ 192 - b % 2 ^ 192), List.mem_cons_self, by
      have h' : a % 2 ^ 64 ≠ b % 2 ^ 64 := h
      omega⟩
  | _ :: us, _ :: cs, i + 1, hu, hc, h => by
    have h' : us.getD i 0 % 2 ^ 64 ≠ cs.getD i 0 % 2 ^ 64 := h
    obtain ⟨x, hx, hne⟩ := gap_bad us cs i (by simpa using hu) (by simpa using hc) h'
    exact ⟨x, List.mem_cons_of_mem _ hx, hne⟩
  | [], _, _, hu, _, _ => by simp at hu
  | _ :: _, [], _, _, hc, _ => by simp at hc

/-- **The counting step.** For committed rows `u` and targets `c` that differ modulo `2^64` in some
row, of the `(2^128)^n` challenges `λ ∈ [0, 2^128)^n` at most `(2^128)^n / 2^128` satisfy
`Σ λ_i u_i ≡ Σ λ_i c_i (mod 2^192)`. -/
theorem projection_mass_le (u c : List Nat) (hlen : u.length = c.length) (i : Nat)
    (hi : i < u.length) (fails : u.getD i 0 % 2 ^ 64 ≠ c.getD i 0 % 2 ^ 64) :
    2 ^ 128 * vpirProbeMass (2 ^ 128) u.length
        (fun l => if dotNat l u % 2 ^ 192 = dotNat l c % 2 ^ 192 then 1 else 0) ≤
      (2 ^ 128) ^ u.length := by
  have h := lift_probe_mass_le (gap u c) (gap_bad u c i hi (by omega) fails) 0
  rw [gap_length u c hlen] at h
  have e : (fun l : List Nat => if dotNat l (gap u c) % 2 ^ 192 = 0 % 2 ^ 192 then 1 else 0) =
      fun l => if dotNat l u % 2 ^ 192 = dotNat l c % 2 ^ 192 then 1 else 0 := by
    funext l
    show (if dotNat l (gap u c) % 2 ^ 192 = 0 % 2 ^ 192 then 1 else 0) =
      if dotNat l u % 2 ^ 192 = dotNat l c % 2 ^ 192 then 1 else 0
    have k := dot_gap l u c hlen
    by_cases p : dotNat l u % 2 ^ 192 = dotNat l c % 2 ^ 192
    · rw [ite_eq_left p, ite_eq_left (by omega)]
    · rw [ite_eq_right p, ite_eq_right (by omega)]
  rw [e] at h
  exact h

/-! ## The share's rows -/

/-- What row `i` commits: its remainder code, its carry lifted by `2^64`, and `mk i`, the row of
the matrix against the key codes as a residue modulo `2^192`. -/
def rowU (xc tc mk : Nat → Nat) (i : Nat) : Nat := xc i + 2 ^ 64 * tc i + mk i

/-- What the statement asks of row `i`: its right-hand side, the offset of its remainder code, the
offset `2^18` of the carry lifted by `2^64`, and `ms i`, 128 times the sum of the row of the matrix
as a residue modulo `2^192`. -/
def rowC (rhs off ms : Nat → Nat) (i : Nat) : Nat := rhs i + off i + 2 ^ 82 + ms i

theorem getD_map_range (n : Nat) (f : Nat → Nat) (i : Nat) (hi : i < n) :
    ((List.range n).map f).getD i 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- **The share's projection.** If row `i` of the committed codes fails modulo `2^64`, then for
every choice of carries at most a fraction `2^-128` of the challenges `λ ∈ [0, 2^128)^n` satisfies
the projection. -/
theorem share_projection_mass_le (n : Nat) (xc tc mk rhs off ms : Nat → Nat) (i : Nat) (hi : i < n)
    (fails : (xc i + mk i) % 2 ^ 64 ≠ (rhs i + off i + ms i) % 2 ^ 64) :
    2 ^ 128 * vpirProbeMass (2 ^ 128) n (fun l =>
        if dotNat l ((List.range n).map (rowU xc tc mk)) % 2 ^ 192 =
          dotNat l ((List.range n).map (rowC rhs off ms)) % 2 ^ 192 then 1 else 0) ≤
      (2 ^ 128) ^ n := by
  have hu : ((List.range n).map (rowU xc tc mk)).length = n := by
    rw [List.length_map, List.length_range]
  have hc : ((List.range n).map (rowC rhs off ms)).length = n := by
    rw [List.length_map, List.length_range]
  have row : ((List.range n).map (rowU xc tc mk)).getD i 0 % 2 ^ 64 ≠
      ((List.range n).map (rowC rhs off ms)).getD i 0 % 2 ^ 64 := by
    rw [getD_map_range n _ i hi, getD_map_range n _ i hi]
    show (xc i + 2 ^ 64 * tc i + mk i) % 2 ^ 64 ≠ (rhs i + off i + 2 ^ 82 + ms i) % 2 ^ 64
    omega
  have h := projection_mass_le ((List.range n).map (rowU xc tc mk))
    ((List.range n).map (rowC rhs off ms)) (hu.trans hc.symm) i (by rw [hu]; exact hi) row
  rw [hu] at h
  exact h

/-- With codes that open a share in row `i`, the share moved by `2^63` fails in that row for every
choice of carries: at most a fraction `2^-128` of the challenges satisfies its projection. -/
#tooth tooth_moved_share_fails_every_carry : ∀ (n : Nat) (xc tc mk rhs off ms : Nat → Nat) (i : Nat),
    i < n → (xc i + mk i) % 2 ^ 64 = (rhs i + off i + ms i) % 2 ^ 64 →
    2 ^ 128 * vpirProbeMass (2 ^ 128) n (fun l =>
        if dotNat l ((List.range n).map (rowU xc tc mk)) % 2 ^ 192 =
          dotNat l ((List.range n).map (rowC (fun k => rhs k + 2 ^ 63) off ms)) % 2 ^ 192
        then 1 else 0) ≤ (2 ^ 128) ^ n := by
  intro n xc tc mk rhs off ms i hi holds
  apply share_projection_mass_le n xc tc mk (fun k => rhs k + 2 ^ 63) off ms i hi
  show (xc i + mk i) % 2 ^ 64 ≠ (rhs i + 2 ^ 63 + off i + ms i) % 2 ^ 64
  omega

/-- The premise of `share_projection_mass_le` is met: one row, zero codes, right-hand side one. -/
theorem share_projection_witness :
    2 ^ 128 * vpirProbeMass (2 ^ 128) 1 (fun l =>
        if dotNat l ((List.range 1).map (rowU (fun _ => 0) (fun _ => 0) (fun _ => 0))) % 2 ^ 192 =
          dotNat l ((List.range 1).map (rowC (fun _ => 1) (fun _ => 0) (fun _ => 0))) % 2 ^ 192
        then 1 else 0) ≤ (2 ^ 128) ^ 1 :=
  share_projection_mass_le 1 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0)
    (fun _ => 0) 0 (by decide) (by decide)

end PanZk.Zkvm.ObliviousDirectoryShareOpens

#assert_std_axioms
  PanZk.Zkvm.ObliviousDirectoryShareOpens.flatRow_eq_inner
  PanZk.Zkvm.ObliviousDirectoryShareOpens.share_rows_open
  PanZk.Zkvm.ObliviousDirectoryShareOpens.share_rows_open_zero
  PanZk.Zkvm.ObliviousDirectoryShareOpens.dot_gap
  PanZk.Zkvm.ObliviousDirectoryShareOpens.gap_bad
  PanZk.Zkvm.ObliviousDirectoryShareOpens.projection_mass_le
  PanZk.Zkvm.ObliviousDirectoryShareOpens.share_projection_mass_le
  PanZk.Zkvm.ObliviousDirectoryShareOpens.tooth_moved_share_fails_every_carry
  PanZk.Zkvm.ObliviousDirectoryShareOpens.share_projection_witness
