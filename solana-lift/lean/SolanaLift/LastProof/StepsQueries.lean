-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.QueryArith
import SolanaLift.LastProof.Sim
import Dsig.Tactics.StdAxioms

/-!
# `SolanaLift.LastProof.StepsQueries` — the contract of a round's rows

`stepOk_queries`: a run of `queriesF` that goes on, from a memory where `QueriesPre` holds, ends where `QueriesPost` holds. The function
draws the places from the transcript (`draws`), reads each row in the order of its place, hashes it to its leaf and climbs it by its own
siblings (`pathF_spec`), combines it by the table (`dotBaseF_spec`, or `canonF_spec` and `dotExtF_spec`), computes its point
(`rootPowerF_product`, identified with an exact root power by `query_points` when the roots are loaded),
in the last round compares the combination with the last table at the point (`hornerBaseF_spec`), and then climbs
the rows' nodes together to the commitment (`mergeF_spec`), which is `Dsig.LastProof.Multiproof.opened` of the rows at the drawn places.
-/

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist Dsig.LastProof.Multiproof

set_option autoImplicit false

/-! ## Words of bytes -/

theorem get32_toNat (B : Bytes) (A : UInt64) : (get32 B A).toNat =
    (B A).toNat + 256 * (B (A + 1)).toNat + 65536 * (B (A + 2)).toNat + 16777216 * (B (A + 3)).toNat := by
  have h0 := (B A).toNat_lt; have h1 := (B (A + 1)).toNat_lt; have h2 := (B (A + 2)).toNat_lt; have h3 := (B (A + 3)).toNat_lt
  unfold get32
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, UInt64.reduceToNat, Nat.reduceMod]
  generalize (B A).toNat = n0 at h0 ⊢
  generalize (B (A + 1)).toNat = n1 at h1 ⊢
  generalize (B (A + 2)).toNat = n2 at h2 ⊢
  generalize (B (A + 3)).toNat = n3 at h3 ⊢
  have s1 : n1 <<< 8 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; simp only [Nat.reducePow]; omega
  have s2 : n2 <<< 16 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; simp only [Nat.reducePow]; omega
  have s3 : n3 <<< 24 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; simp only [Nat.reducePow]; omega
  rw [Nat.mod_eq_of_lt s1, Nat.mod_eq_of_lt s2, Nat.mod_eq_of_lt s3, Nat.or_comm n0,
    ← Nat.shiftLeft_add_eq_or_of_lt (show n0 < 2 ^ 8 by omega)]
  rw [Nat.or_comm (n1 <<< 8 + n0) (n2 <<< 16), ← Nat.shiftLeft_add_eq_or_of_lt (show n1 <<< 8 + n0 < 2 ^ 16 by
    rw [Nat.shiftLeft_eq]; simp only [Nat.reducePow]; omega)]
  rw [Nat.or_comm (n2 <<< 16 + (n1 <<< 8 + n0)) (n3 <<< 24), ← Nat.shiftLeft_add_eq_or_of_lt (show n2 <<< 16 + (n1 <<< 8 + n0) < 2 ^ 24 by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; simp only [Nat.reducePow]; omega)]
  simp only [Nat.shiftLeft_eq]
  omega

theorem bytesAt_getD (B : Bytes) (A : UInt64) (n j : Nat) (hj : j < n) : (bytesAt B A n).getD j 0 = B (A + UInt64.ofNat j) := by
  simp [bytesAt, List.getD_eq_getElem?_getD, hj]

/-- The 32-bit word at `o` of bytes read from memory is the memory's word there. -/
theorem w32_bytes (B : Bytes) (a n o : Nat) (h : o + 4 ≤ n) : w32 (bytesAt B (adr a) n) o = (get32 B (adr (a + o))).toNat := by
  rw [get32_toNat]
  unfold w32
  show (((0 * 256 + ((bytesAt B (adr a) n).getD (o + 3) 0).toNat) * 256 + ((bytesAt B (adr a) n).getD (o + 2) 0).toNat) * 256 +
    ((bytesAt B (adr a) n).getD (o + 1) 0).toNat) * 256 + ((bytesAt B (adr a) n).getD (o + 0) 0).toNat = _
  rw [bytesAt_getD _ _ _ _ (by omega), bytesAt_getD _ _ _ _ (by omega), bytesAt_getD _ _ _ _ (by omega),
    bytesAt_getD _ _ _ _ (by omega)]
  have e : ∀ k : Nat, adr a + UInt64.ofNat (o + k) = adr (a + o) + UInt64.ofNat k := fun k => by
    rw [adr_add, adr_add, Nat.add_assoc]
  rw [e 3, e 2, e 1, e 0, show (UInt64.ofNat 0 : UInt64) = 0 from rfl, UInt64.add_zero, show (UInt64.ofNat 1 : UInt64) = 1 from rfl,
    show (UInt64.ofNat 2 : UInt64) = 2 from rfl, show (UInt64.ofNat 3 : UInt64) = 3 from rfl]
  omega

/-- Bytes read from a place inside other bytes read. -/
theorem bytesAt_sub (B : Bytes) (a N o n : Nat) (h : o + n ≤ N) :
    bytesAt B (adr (a + o)) n = ((bytesAt B (adr a) N).drop o).take n := by
  apply List.ext_getElem
  · simp [bytesAt]; omega
  · intro j h1 h2
    simp only [bytesAt, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
    rw [← adr_add, UInt64.add_assoc, ← UInt64.ofNat_add]

/-- Three equal words are an equal element. -/
theorem eltAt_of_words {B : Bytes} {a b : UInt64} (h : ∀ j, j < 3 → get64 B (a + UInt64.ofNat (8 * j)) = get64 B (b + UInt64.ofNat (8 * j))) :
    eltAt B a = eltAt B b := by
  have byte : ∀ i, i < 6 → ∀ k : UInt64, k < 4 → B (a + cOf i + k) = B (b + cOf i + k) := by
    intro i hi k hk
    have hk' := UInt64.lt_iff_toNat_lt.mp hk
    simp only [UInt64.reduceToNat] at hk'
    have e2 : cOf i + k = UInt64.ofNat (8 * ((4 * i + k.toNat) / 8)) + UInt64.ofNat ((4 * i + k.toNat) % 8) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_add, cof_toNat i hi, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
      omega
    rw [UInt64.add_assoc a, UInt64.add_assoc b, e2, ← UInt64.add_assoc, ← UInt64.add_assoc]
    exact bytes_of_get64 (h _ (by omega)) _ (by omega)
  unfold eltAt
  apply ofWords_congr
  intro l hl
  unfold wd
  have b0 : B (a + cOf l) = B (b + cOf l) := by
    have := byte l hl 0 (by decide); simpa using this
  simp only [get32, b0, byte l hl 1 (by decide), byte l hl 2 (by decide), byte l hl 3 (by decide)]

/-! ## Calls -/

theorem call_inv {fs : List Code} {f : Nat} {b : Code} (hf : fs[f]? = some b) (hs : b.straight = true) {D n : Nat} {u v : St}
    (h : Exec fs D (.call f) u n v) :
    ∃ D' m w, Exec fs D' b u.enter m w ∧ v.mem = w.mem ∧ (∀ q : Reg, 6 ≤ q ∧ q ≤ 10 → v.reg q = u.reg q) ∧
      (∀ q : Reg, ¬ (6 ≤ q ∧ q ≤ 10) → v.reg q = w.reg q) := by
  obtain ⟨d, b', m, o, -, hf', r, -, rfl⟩ := exec_call h
  rw [hf] at hf'
  cases hf'
  obtain ⟨w, rfl⟩ := r.straight hs
  exact ⟨d, m, w, r, leave_mem _ _, fun q hq => leave_hi _ _ q hq, fun q hq => leave_lo _ _ q hq⟩

/-! ## The places: the rows answer every draw once, in the order of their places -/

/-- An injective map of the numbers below `t` to themselves reaches each. -/
theorem inj_onto : ∀ (t : Nat) (f : Nat → Nat), (∀ q, q < t → f q < t) → (∀ q q', q < t → q' < t → f q = f q' → q = q') →
    ∀ a, a < t → ∃ q, q < t ∧ f q = a
  | 0, _, _, _, a, ha => absurd ha (Nat.not_lt_zero _)
  | t + 1, f, hf, hi, a, ha => by
    by_cases ht : f t = t
    · have hf' : ∀ q, q < t → f q < t := fun q hq => by
        have := hf q (by omega)
        have : f q ≠ t := fun e => absurd (hi q t (by omega) (by omega) (by rw [e, ht])) (by omega)
        omega
      rcases Nat.lt_or_ge a t with hat | hat
      · obtain ⟨q, hq, e⟩ := inj_onto t f hf' (fun q q' h1 h2 => hi q q' (by omega) (by omega)) a hat
        exact ⟨q, by omega, e⟩
      · exact ⟨t, by omega, by rw [ht]; omega⟩
    · have hct : f t < t := by have := hf t (by omega); omega
      -- some row below `t` goes to `t`
      have hq0 : ∃ q0, q0 < t ∧ f q0 = t := by
        refine Classical.byContradiction fun hn => ?_
        have hf' : ∀ q, q < t → f q < t := fun q hq => by
          have := hf q (by omega)
          have : f q ≠ t := fun e => hn ⟨q, hq, e⟩
          omega
        obtain ⟨q, hq, e⟩ := inj_onto t f hf' (fun q q' h1 h2 => hi q q' (by omega) (by omega)) (f t) hct
        exact absurd (hi q t (by omega) (by omega) e) (by omega)
      obtain ⟨q0, hq0, e0⟩ := hq0
      let g : Nat → Nat := fun q => if q = q0 then f t else f q
      have hg : ∀ q, q < t → g q < t := fun q hq => by
        show (if q = q0 then f t else f q) < t
        split
        · exact hct
        · rename_i hne
          have := hf q (by omega)
          have : f q ≠ t := fun e => hne (hi q q0 (by omega) (by omega) (by rw [e, e0]))
          omega
      have gi : ∀ q q', q < t → q' < t → g q = g q' → q = q' := by
        intro q q' h1 h2 e
        simp only [g] at e
        by_cases a1 : q = q0 <;> by_cases a2 : q' = q0
        · rw [a1, a2]
        · rw [ite_eq_left a1, ite_eq_right a2] at e
          exact absurd (hi t q' (by omega) (by omega) e) (by omega)
        · rw [ite_eq_right a1, ite_eq_left a2] at e
          exact absurd (hi q t (by omega) (by omega) e) (by omega)
        · rw [ite_eq_right a1, ite_eq_right a2] at e
          exact hi q q' (by omega) (by omega) e
      rcases Nat.lt_or_ge a t with hat | hat
      · obtain ⟨q, hq, e⟩ := inj_onto t g hg gi a hat
        by_cases a1 : q = q0
        · simp only [g, ite_eq_left a1] at e
          exact ⟨t, by omega, e⟩
        · simp only [g, ite_eq_right a1] at e
          exact ⟨q, by omega, e⟩
      · exact ⟨q0, by omega, by rw [e0]; omega⟩

/-- **The rows are the draws sorted.** Where the numbers of the rows are below `t` and the rows' keys `place · 256 + number + 1`
increase, the rows' places are the drawn places in increasing order. -/
theorem places_sorted (t : Nat) (num pl : Nat → Nat) (ht : t < 256) (hn : ∀ q, q < t → num q < t)
    (hk : ∀ q, q + 1 < t → pl (num q) * 256 + num q + 1 < pl (num (q + 1)) * 256 + num (q + 1) + 1) :
    (List.range t).map (fun q => pl (num q)) = ((List.range t).map pl).mergeSort := by
  -- the keys increase from any row to any later one
  have mono : ∀ q d, q + d + 1 < t → pl (num q) * 256 + num q + 1 < pl (num (q + d + 1)) * 256 + num (q + d + 1) + 1 := by
    intro q d
    induction d with
    | zero => intro h; exact hk q h
    | succ d ih => intro h; exact Nat.lt_trans (ih (by omega)) (hk (q + d + 1) (by omega))
  have lt : ∀ q q', q < q' → q' < t → pl (num q) * 256 + num q + 1 < pl (num q') * 256 + num q' + 1 := by
    intro q q' h h'
    obtain ⟨d, rfl⟩ : ∃ d, q' = q + d + 1 := ⟨q' - q - 1, by omega⟩
    exact mono q d h'
  have inj : ∀ q q', q < t → q' < t → num q = num q' → q = q' := by
    intro q q' h1 h2 e
    rcases Nat.lt_trichotomy q q' with h | h | h
    · have := lt q q' h h2; rw [e] at this; omega
    · exact h
    · have := lt q' q h h1; rw [e] at this; omega
  -- the numbers are a permutation of the draws
  have perm : List.Perm ((List.range t).map num) (List.range t) := by
    refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun a => ?_
    · unfold List.Nodup
      rw [List.pairwise_map]
      exact (List.pairwise_lt_range).imp_of_mem fun {a b} ha hb hab e =>
        absurd (inj a b (List.mem_range.mp ha) (List.mem_range.mp hb) e) (by omega)
    · constructor
      · intro ha
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
        exact List.mem_range.mpr (hn q (List.mem_range.mp hq))
      · intro ha
        obtain ⟨q, hq, e⟩ := inj_onto t num hn inj a (List.mem_range.mp ha)
        exact List.mem_map.mpr ⟨q, List.mem_range.mpr hq, e⟩
  have hperm : List.Perm ((List.range t).map (fun q => pl (num q))) ((List.range t).map pl) := by
    have := perm.map pl
    rwa [List.map_map] at this
  -- and the places increase
  have sorted : ((List.range t).map fun q => pl (num q)).Pairwise (fun a b => decide (a ≤ b) = true) := by
    rw [List.pairwise_map]
    refine (List.pairwise_lt_range).imp_of_mem fun {a b} ha hb hab => ?_
    have := lt a b hab (List.mem_range.mp hb)
    have h1 := hn a (List.mem_range.mp ha)
    have h2 := hn b (List.mem_range.mp hb)
    simp only [decide_eq_true_eq]
    omega
  refine List.Perm.eq_of_pairwise (le := fun a b => decide (a ≤ b) = true) (fun a b _ _ h1 h2 => by simp at h1 h2; omega)
    sorted (List.pairwise_mergeSort (le := fun a b => decide (a ≤ b)) (fun a b c h1 h2 => by simp at *; omega)
      (fun a b => by simp; omega) _) (hperm.trans (List.mergeSort_perm _ _).symm)

#assert_std_axioms get32_toNat w32_bytes bytesAt_sub eltAt_of_words call_inv inj_onto places_sorted

/-! ## `queriesF`, piece by piece -/

def qNodeOf (nodes : Nat) (d : Reg) : List Insn := [mov d r7, muli d 40, const r0 (.ofNat nodes), add d r0]

def qHalves (nodes first sec count : Nat) : Code := .seq (.ops (qNodeOf nodes r3 ++
    [addi r3 8, const r1 (.ofNat slices), mov r0 r6, addi r0 (Int32.ofNat first), st64 r1 0 r0, mov r0 r6, addi r0 (Int32.ofNat sec),
      st64 r1 16 r0, movi r0 (Int32.ofNat count), st64 r1 8 r0, st64 r1 24 r0, movi r2 2])) callHash

def qClimb (nodes levels from_ : Nat) : Code := .all
    [ .seq ([mov r1 r8, mov r2 r6, addi r2 (Int32.ofNat from_), movi r3 (Int32.ofNat levels)] ++ qNodeOf nodes r4 ++ [addi r4 8]) (.call fPath),
      .ops (qNodeOf nodes r1 ++ [mov r0 r8, rsh r0 (Int32.ofNat levels), st64 r1 0 r0]) ]

def qDrawOps (D drawn : Nat) : List Insn :=
  [mov r0 r7, andi r0 7, lsh r0 2, const r1 (.ofNat state), add r1 r0, ld32 r8 r1 0, andi r8 (Int32.ofNat (2 ^ D - 1)), lsh r8 8,
    mov r1 r7, lsh r1 3, const r0 (.ofNat drawn), add r1 r0, addi r7 1, add r8 r7, st64 r1 0 r8]

def qDraw (D drawn : Nat) : Code := .all [ .ops [mov r0 r7, andi r0 7], .unless ⟨.ne, r0, .imm 0⟩ (.call fNext), .ops (qDrawOps D drawn) ]

section Code
variable (p : Plan) (i cap at_ final : Nat) (w : Places) (second : Option Second)

def qLeaf : Code := match second with
  | none => .seq (.ops (qNodeOf w.nodes r3 ++
      [addi r3 8, const r1 (.ofNat slices), st64 r1 0 r6, const r0 (.ofNat (p.rowBytes i)), st64 r1 8 r0, movi r2 1])) callHash
  | some _ => qHalves w.nodes 0 128 108

def qSecond : Code := match second with
  | none => .ops []
  | some f => .seq (qHalves f.nodes 108 236 20) (qClimb f.nodes p.ownFixed (p.rowBytes i + 32 * Plan.own p.rounds[i]!))

def qDot : Code := if i = 0 then .seq [movi r4 (Int32.ofNat (2 ^ (p.rounds[i]!).k / 4))] (.call fDotBase)
  else .seq [st64 fp (-8) r1, mov r2 r6, movi r3 (Int32.ofNat (2 ^ (p.rounds[i]!).k))] <| .seq (.call fCanon)
    (.seq [ld64 r1 fp (-8), mov r2 r6, const r3 (.ofNat w.table), movi r4 (Int32.ofNat (2 ^ (p.rounds[i]!).k))] (.call fDotExt))

def qWord (j : Nat) : Code := .seq [ld64 r0 r1 (i16 (8 * j)), ld64 r3 fp (-40 + 8 * i16 j)] (require ⟨.eq, r0, .reg r3⟩)

def qLast : Code := if i + 1 = p.rounds.length then
    .seq [mov r3 r0, mov r1 fp, addi r1 (-40), const r2 (.ofNat final), movi r4 (Int32.ofNat (2 ^ p.fin))] <| .seq (.call fHornerBase) <|
    .seq [mov r1 r7, muli r1 24, const r0 (.ofNat w.values), add r1 r0] <| .all <| (List.range 3).map qWord
  else .ops []

def qRow : Code := .all
    [ .ops [const r1 (.ofNat at_), add r1 r7, ld8 r1 r1 0], require ⟨.lt, r1, .imm (Int32.ofNat (p.rounds[i]!).t)⟩,
      .ops [lsh r1 3, const r0 (.ofNat w.drawn), add r1 r0, ld64 r8 r1 0], require ⟨.gt, r8, .reg r9⟩,
      .ops [mov r9 r8, rsh r8 8],
      qLeaf p i w second,
      qClimb w.nodes (Plan.own p.rounds[i]!) (p.rowBytes i),
      qSecond p i second,
      .ops [mov r1 r7, muli r1 24, const r0 (.ofNat w.values), add r1 r0, mov r2 r6, const r3 (.ofNat w.table)],
      qDot p i w,
      .seq [mov r1 r8, movi r2 (Int32.ofNat (p.rounds[i]!).D)] (.call fRootPower),
      .ops [mov r1 r7, lsh r1 3, const r2 (.ofNat w.points), add r1 r2, st64 r1 0 r0],
      qLast p i final w,
      .ops [addi r6 (Int32.ofNat (p.rowBytes i + p.pathBytes i)), addi r7 1] ]

def qMerge1 (nodes levels cap : Nat) : Code :=
  .seq [const r1 (.ofNat nodes), const r2 (.ofNat (nodes + 40 * (p.rounds[i]!).t)), movi r3 (Int32.ofNat levels), const r4 (.ofNat cap)]
    (.call fMerge)

def qMerges : Code := match second with
  | none => qMerge1 p i w.nodes (p.rounds[i]!).m cap
  | some f => .seq (qMerge1 p i w.nodes (p.rounds[i]!).m cap) (qMerge1 p i f.nodes p.fixed.m f.cap)

theorem queriesF_eq : queriesF p i cap at_ final w second =
    .seq (.ops [movi r7 0]) (.seq (.loop (qDraw (p.rounds[i]!).D w.drawn) ⟨.ne, r7, .imm (Int32.ofNat (p.rounds[i]!).t)⟩)
      (.seq (.ops [const r6 (.ofNat (at_ + (p.rounds[i]!).t)), movi r7 0, movi r9 0])
        (.seq (.loop (qRow p i at_ final w second) ⟨.ne, r7, .imm (Int32.ofNat (p.rounds[i]!).t)⟩) (qMerges p i cap w second)))) := by
  cases second <;> rfl

end Code

/-! ## Words as numbers, for `queriesF` -/

theorem adr_and_low (a k : Nat) (ha : a < 2 ^ 64) (hk : k < 64) : adr a &&& UInt64.ofNat (2 ^ k - 1) = adr (a % 2 ^ k) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, adr_toNat ha, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := 2 ^ k - 1) (by
    have := Nat.pow_lt_pow_right (a := 2) (by decide) hk; omega), Nat.and_two_pow_sub_one_eq_mod,
    adr_toNat (by have := Nat.mod_lt a (Nat.two_pow_pos k); have := Nat.pow_lt_pow_right (a := 2) (by decide) hk; omega)]

theorem word_and_low (x : UInt64) (k : Nat) (hk : k < 64) : x &&& UInt64.ofNat (2 ^ k - 1) = adr (x.toNat % 2 ^ k) := by
  have := adr_and_low x.toNat k x.toNat_lt hk
  rwa [show adr x.toNat = x from UInt64.ofNat_toNat] at this

theorem adr_shl (a k : Nat) (hk : k < 64) (h : a * 2 ^ k < 2 ^ 64) : adr a <<< UInt64.ofNat k = adr (a * 2 ^ k) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftLeft, adr_toNat (by
      have : a ≤ a * 2 ^ k := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k); omega),
    adr_toNat h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := k) (by omega), Nat.mod_eq_of_lt (a := k) (by omega), Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt h]

private theorem shaN_succ' : ∀ (n : Nat) (d : List UInt8), shaN (n + 1) d = sha (shaN n d)
  | 0, _ => rfl
  | n + 1, d => by
    show shaN (n + 1) (sha d) = sha (shaN n (sha d))
    exact shaN_succ' n (sha d)

theorem digest_w32 (B : Bytes) (o : Nat) (h : o + 4 ≤ 32) : w32 (digestAt B) o = (get32 B (adr (heap + o))).toNat :=
  w32_bytes B heap 32 o h

/-! ## The draws -/

/-- The place of draw `n`, before it is cut to `D` bits. -/
def drawWord (M : Bytes) (n : Nat) : Nat := w32 (shaN (n / 8 + 1) (digestAt M)) (4 * (n % 8))

/-- After `q` draws. -/
structure DrawInv (M : Bytes) (D drawn t : Nat) (F : UInt64) (q : Nat) (u : St) : Prop where
  r7 : u.reg 7 = adr q
  fp : u.reg 10 = F
  dig : digestAt u.mem.byte = shaN ((q + 7) / 8) (digestAt M)
  tab : ∀ n, n < q → get64 u.mem.byte (adr (drawn + 8 * n)) = adr (drawWord M n % 2 ^ D * 256 + n + 1)
  frame : ∀ z, ¬ InStack z → ¬ Within heap 32 z → ¬ Within slices 32 z → ¬ Within drawn (8 * t) z → u.mem.byte z = M z

theorem qDrawOps_run (D drawn q : Nat) (u : St) (h7 : u.reg 7 = adr q) (hq : q < 255) (hD : D ≤ 27) (hdr : drawn + 8 * 255 < 2 ^ 64) :
    (run (qDrawOps D drawn) u).reg 7 = adr (q + 1) ∧ (run (qDrawOps D drawn) u).reg 10 = u.reg 10 ∧
    (run (qDrawOps D drawn) u).mem.byte = put64 u.mem.byte (adr (drawn + 8 * q))
      (adr ((get32 u.mem.byte (adr (heap + 4 * (q % 8)))).toNat % 2 ^ D * 256 + q + 1)) := by
  have hm : 2 ^ D - 1 < 2 ^ 31 := by have := Nat.pow_le_pow_right (n := 2) (by decide) hD; omega
  have ew : ∀ x : UInt64, x &&& sext32To64 (Int32.ofNat (2 ^ D - 1)) = adr (x.toNat % 2 ^ D) := fun x => by
    rw [sext_ofNat hm]; exact word_and_low x D (by omega)
  have hpl : ∀ x : UInt64, x.toNat % 2 ^ D * 256 < 2 ^ 64 := fun x => by
    have := Nat.mod_lt x.toNat (Nat.two_pow_pos D); have := Nat.pow_le_pow_right (n := 2) (by decide) hD; omega
  have e1 : adr q &&& 7 = adr (q % 8) := by
    rw [show (7 : UInt64) = UInt64.ofNat (2 ^ 3 - 1) from rfl, adr_and_low q 3 (by omega) (by decide)]
  have e2 : adr (q % 8) <<< 2 = adr (4 * (q % 8)) := by
    rw [show (2 : UInt64) = UInt64.ofNat 2 from rfl, adr_shl _ 2 (by decide) (by omega), Nat.mul_comm]
  have e3 : adr q <<< 3 = adr (8 * q) := by
    rw [show (3 : UInt64) = UInt64.ofNat 3 from rfl, adr_shl _ 3 (by decide) (by omega), Nat.mul_comm]
  refine ⟨by simp only [qDrawOps]; asm [andi_step, ld32, h7]; rw [show (1 : UInt64) = adr 1 from rfl, adr_add],
    by simp only [qDrawOps]; asm [andi_step, ld32], ?_⟩
  simp only [qDrawOps]
  asm [andi_step, ld32, h7, ew, state, heap]
  simp only [e1, e2, e3]
  rw [adr_add 12884901888]
  generalize (get32 u.mem.byte (adr (12884901888 + 4 * (q % 8)))).toNat = W
  have hW : W % 2 ^ D * 256 < 2 ^ 64 := by
    have := Nat.mod_lt W (Nat.two_pow_pos D); have := Nat.pow_le_pow_right (n := 2) (by decide) hD; omega
  rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl, adr_shl _ 8 (by decide) (by simp only [Nat.reducePow]; omega),
    show (1 : UInt64) = adr 1 from rfl, adr_add, adr_add, adr_add]
  rw [show 8 * q + drawn = drawn + 8 * q from Nat.add_comm _ _,
    show W % 2 ^ D * 2 ^ 8 + (q + 1) = W % 2 ^ D * 256 + q + 1 by simp only [Nat.reducePow]; omega]

theorem not_heap32 {z : UInt64} (h : ¬ Within heap 32 z) : ¬ (z - 0x300000000 < 32) := fun h' =>
  h (by show (z - adr heap).toNat < 32; have := UInt64.lt_iff_toNat_lt.mp h'; exact this)

theorem not_slices32 {z : UInt64} (h : ¬ Within slices 32 z) : ¬ (z - 0x300000040 < 32) := fun h' =>
  h (by show (z - adr slices).toNat < 32; have := UInt64.lt_iff_toNat_lt.mp h'; exact this)

theorem nextF_straight : nextF.straight = true := rfl

theorem holds_ne_imm (q : Reg) (k : Int32) (s : St) : Cond.holds ⟨.ne, q, .imm k⟩ s = (s.reg q != sext32To64 k) := rfl

/-- **The draws**: `t` places drawn from the transcript, eight to a step of it, each as `place · 2^8 + number + 1` at `drawn`. -/
theorem draws_spec {fs : List Code} (hN : fs[fNext]? = some nextF) {D' n : Nat} {u v : St} {t D drawn : Nat}
    (h : Exec fs D' (.seq (.ops [movi r7 0]) (.loop (qDraw D drawn) ⟨.ne, r7, .imm (Int32.ofNat t)⟩)) u n v)
    (ht : 1 ≤ t ∧ t < 255) (hD : D ≤ 27) (hdr : heap + 128 ≤ drawn ∧ drawn + 8 * 255 < 2 ^ 64) :
    DrawInv u.mem.byte D drawn t (u.reg 10) t v := by
  obtain ⟨u1, _, _, x1, x2, -⟩ := exec_seq h
  obtain ⟨-, rfl⟩ := exec_ops x1 (fun k e => by cases e)
  have hdt : drawn + 8 * t ≤ 2 ^ 64 := by omega
  have I0 : DrawInv u.mem.byte D drawn t (u.reg 10) 0 (run [movi r7 0] u) :=
    ⟨by asm []; rfl, by asm [], by rw [show (run [movi r7 0] u).mem = u.mem by asm []]; rfl, fun n hn => absurd hn (Nat.not_lt_zero _),
      fun z _ _ _ _ => by rw [show (run [movi r7 0] u).mem = u.mem by asm []]⟩
  refine every_loop (I := fun w => ∃ q, q < t ∧ DrawInv u.mem.byte D drawn t (u.reg 10) q w)
    (J := fun w => ∃ q, q < t ∧ DrawInv u.mem.byte D drawn t (u.reg 10) (q + 1) w)
    (Q := DrawInv u.mem.byte D drawn t (u.reg 10) t) ?_ ?_ ?_ D' _ _ v x2 ⟨0, by omega, I0⟩
  · intro D2 w n2 w' xb ⟨q, hq, I⟩
    obtain ⟨a, _, _, y1, y2, -⟩ := exec_seq xb
    obtain ⟨-, rfl⟩ := exec_ops y1 (fun k e => by cases e)
    obtain ⟨b, _, _, y3, y4, -⟩ := exec_seq y2
    obtain ⟨-, rfl⟩ := exec_ops y4 (fun k e => by cases e)
    have a0 : (run [mov r0 r7, andi r0 7] w).reg 0 = adr (q % 8) := by
      asm [andi_step, I.r7]; rw [show (7 : UInt64) = UInt64.ofNat (2 ^ 3 - 1) from rfl, adr_and_low q 3 (by omega) (by decide)]
    have am : (run [mov r0 r7, andi r0 7] w).mem = w.mem := by asm [andi_step]
    have a7 : (run [mov r0 r7, andi r0 7] w).reg 7 = adr q := by asm [andi_step]; exact I.r7
    have a10 : (run [mov r0 r7, andi r0 7] w).reg 10 = u.reg 10 := by asm [andi_step]; exact I.fp
    -- the transcript steps before every eighth draw
    have bs : b.reg 7 = adr q ∧ b.reg 10 = u.reg 10 ∧ digestAt b.mem.byte = shaN (q / 8 + 1) (digestAt u.mem.byte) ∧
        ∀ z, ¬ Within heap 32 z → ¬ Within slices 32 z → b.mem.byte z = w.mem.byte z := by
      cases y3 with
      | skip e =>
        rw [holds_ne_zero, a0] at e
        have e : q % 8 ≠ 0 := fun h0 => by rw [h0] at e; simp at e
        refine ⟨a7, a10, by rw [am, I.dig]; congr 1; omega, fun z _ _ => by rw [am]⟩
      | enter e r =>
        rw [holds_ne_zero, a0] at e
        have e : q % 8 = 0 := (adr_eq0 (by omega)).mp (by simpa using e)
        obtain ⟨D3, m3, w3, x3, em, ehi, -⟩ := call_inv hN nextF_straight r
        obtain ⟨d3, f3, -, -⟩ := nextF_spec x3
        rw [enter_mem, am] at d3 f3
        refine ⟨(ehi 7 (by decide)).trans a7, (ehi 10 (by decide)).trans a10, ?_, fun z h1 h2 => by
          rw [em]; exact f3 z (not_heap32 h1) (not_slices32 h2)⟩
        rw [em, d3, I.dig, shaN_succ', show (q + 7) / 8 = q / 8 by omega]
        rfl
    obtain ⟨b7, b10, bd, bf⟩ := bs
    obtain ⟨c7, c10, cm⟩ := qDrawOps_run D drawn q b b7 (by omega) hD hdr.2
    have hslot : ∀ z, Within heap 32 z → ¬ Within (drawn + 8 * q) 8 z := fun z hz =>
      within_apart (Or.inl (by unfold heap at *; omega)) (by decide) (by omega) hz
    have keepd : ∀ z, ¬ Within (drawn + 8 * q) 8 z → (run (qDrawOps D drawn) b).mem.byte z = b.mem.byte z := fun z hz => by
      rw [cm]; exact put64_out _ _ hz
    refine ⟨q, hq, ⟨c7, by rw [c10, b10], ?_, fun m hm => ?_, fun z h1 h2 h3 h4 => ?_⟩⟩
    · rw [show digestAt (run (qDrawOps D drawn) b).mem.byte = digestAt b.mem.byte from
        bytesAt_kept (a := heap) (n := 32) (fun z hz => keepd z (hslot z hz)) (by decide), bd]
      congr 1; omega
    · rcases Nat.lt_or_ge m q with hlt | hge
      · rw [get64_kept (M := w.mem.byte) (fun z hz => by
            rw [keepd z (within_apart (Or.inl (by omega)) (by omega) (by omega) hz)]
            exact bf z (within_apart (Or.inr (by unfold heap at *; omega)) (by omega) (by decide) hz)
              (within_apart (Or.inr (by unfold slices heap at *; omega)) (by omega) (by decide) hz)) (by omega)]
        exact I.tab m hlt
      · obtain rfl : m = q := by omega
        rw [cm, get64_put64]
        unfold drawWord
        rw [← bd, digest_w32 _ _ (by omega)]
    · rw [keepd z (fun hz => h4 (within_in ⟨by omega, by omega⟩ hdt hz)), bf z h2 h3]
      exact I.frame z h1 h2 h3 h4
  · intro w ⟨q, hq, I⟩ c
    rw [holds_ne_imm, I.r7, sext_ofNat (by omega)] at c
    refine ⟨q + 1, Nat.lt_of_not_le fun hle => ?_, I⟩
    have : q + 1 = t := by omega
    rw [this] at c; simp at c
  · intro w ⟨q, hq, I⟩ c
    rw [holds_ne_imm, I.r7, sext_ofNat (by omega)] at c
    have : adr (q + 1) = adr t := by simpa using c
    rw [show q + 1 = t from adr_inj (by omega) (by omega) this] at I
    exact I

#assert_std_axioms draws_spec

/-! ## The rows at the merge -/

namespace Query

structure Functions (fs : List Code) : Prop extends HasField fs where
  base : fs[fDotBase]? = some dotBaseF
  ext : fs[fDotExt]? = some (dotExtF fMulAdd)
  canon : fs[fCanon]? = some canonF
  horner : fs[fHornerBase]? = some hornerBaseF
  next : fs[fNext]? = some nextF
  path : fs[fPath]? = some pathF
  power : fs[fRootPower]? = some rootPowerF
  merge : fs[fMerge]? = some mergeF

/-- Room for the saved word and final table evaluation, plus a child frame. -/
structure Context (s : St) : Prop where
  reject : ¬ s.mem.reads rejectAt 8
  lo : 0x200000030 ≤ (s.reg 10).toNat
  hi : (s.reg 10).toNat + 4096 ≤ 0x300000000

variable {fs : List Code} {D n : Nat} {s u v : St} {p : Plan} {i : Nat}

theorem Context.after {c : Code} (a : Context s) (h : Exec fs D c s n u)
    (same : c.keepsFp = true) : Context u := by
  have rd : u.mem.rd = s.mem.rd := runs_rd h
  have reg : u.reg 10 = s.reg 10 := exec_fp h same
  refine ⟨?_, reg ▸ a.lo, reg ▸ a.hi⟩
  intro hr
  apply a.reject
  intro j hj
  have e := hr j hj
  rw [rd] at e
  exact e

theorem Context.child (a : Context s) :
    0x200000030 ≤ (s.enter.reg 10).toNat ∧ (s.enter.reg 10).toNat ≤ 0x300000000 := by
  have hi := a.hi
  have lo := a.lo
  have e : (s.enter.reg 10).toNat = (s.reg 10).toNat + 4096 := fp_enter (by exact Nat.lt_of_le_of_lt hi (by decide))
  rw [e]
  exact ⟨by omega, hi⟩

/-- A row after its private climb, ready for the common levels. -/
def raised (b : Nat) (r : Row (List UInt8)) :=
  (r.1 / 2 ^ b, climb node2 r.1 r.2.1 r.2.2)

/-- Reconstruct the exact opening, including exhaustion of the sibling
list, from the machine's common climb. -/
theorem merged {M : Bytes} {N c b m C P K : Nat} {drawn : List Nat} {row : Nat → Row (List UInt8)}
    (h : Exec fs D mergeF s n v) (h1 : s.reg 1 = adr N) (h2 : s.reg 2 = adr (N + 40 * c))
    (h3 : s.reg 3 = adr m) (h4 : s.reg 4 = adr C)
    (hp : get64 s.mem.byte (adr pool) = adr P)
    (hf : 0x200000018 ≤ (s.reg 10).toNat ∧ (s.reg 10).toNat ≤ 0x300000000)
    (hr : ¬ s.mem.reads rejectAt 8) (hc : 1 ≤ c) (hN : heap + 128 ≤ N)
    (hn : N + 40 * (c + 1) ≤ P) (hP : P + 32 * (c * m) ≤ 2 ^ 64)
    (hk : m + K ≤ 58) (hC : C + 32 * 2 ^ K ≤ 0x200000000 ∨
      N + 40 * (c + 1) ≤ C ∧ C + 32 * 2 ^ K ≤ 2 ^ 64)
    (hcaps : chunks s.mem.byte C (2 ^ K) = chunks M C (2 ^ K))
    (hsibs : ∀ j, j ≤ c * m → chunks s.mem.byte P j = chunks M P j)
    (hsort : (List.range c).map (fun j => (row j).1) = drawn.mergeSort)
    (hrows : ∀ j, j < c → (row j).2.2.length = b ∧ (row j).1 < 2 ^ (b + (m + K)) ∧
      nodeAt s.mem.byte N j = raised b (row j)) :
    ∃ used, used ≤ c * m ∧
      opened node2 (chunks M C (2 ^ K)) b m drawn ((List.range c).map row) (chunks M P used) = some [] ∧
      get64 v.mem.byte (adr pool) = adr (P + 32 * used) ∧
      ∀ z, ¬ InStack z → ¬ Within N (40 * (c + 1)) z → ¬ Within slices 32 z → ¬ Within pool 8 z →
        v.mem.byte z = s.mem.byte z := by
  have pl (j : Nat) (hj : j < c) : (get64 s.mem.byte (adr (N + 40 * j))).toNat < 2 ^ (m + K) := by
    change (nodeAt s.mem.byte N j).1 < _
    rw [(hrows j hj).2.2]
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).mpr
    rw [Nat.mul_comm, ← Nat.pow_add]
    exact (hrows j hj).2.1
  obtain ⟨used, top, hu, hl, ht, hpool, frame⟩ := mergeF_spec h h1 h2 h3 h4 hp hf hr hc hN hn hP hk pl hC
  refine ⟨used, hu, ?_, hpool, frame⟩
  have nodes : ((List.range c).map row).map (raised b) = (List.range c).map (nodeAt s.mem.byte N) := by
    rw [List.map_map]
    exact List.map_congr_left fun j hj => (hrows j (List.mem_range.mp hj)).2.2.symm
  have ok : ((List.range c).map row).map (·.1) = drawn.mergeSort ∧
      ∀ r ∈ (List.range c).map row, r.2.2.length = b := by
    refine ⟨by rw [List.map_map]; exact hsort, ?_⟩
    intro r hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    exact (hrows j (List.mem_range.mp hj)).1
  have eq : ∀ x ∈ top, (chunks M C (2 ^ K))[x.1]? = some x.2 := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := ht x hx
    rw [← hcaps, chunks, List.getElem?_map, List.getElem?_range hx1, Option.map_some, hx2]
  unfold opened
  rw [ite_eq_left ok, ← hsibs _ hu]
  unfold raised at nodes
  rw [nodes, hl]
  exact ite_eq_left eq

/-- Invoke the actual fixed function at the generator's merge slot. -/
theorem merge_call (F : Functions fs) {N m C : Nat} (h : Exec fs D (qMerge1 p i N m C) s n v)
    (a : Context s) (hm : m < 2 ^ 31) :
    ∃ d n' u v', Exec fs d mergeF u n' v' ∧
      u.reg 1 = adr N ∧ u.reg 2 = adr (N + 40 * (p.rounds[i]!).t) ∧
      u.reg 3 = adr m ∧ u.reg 4 = adr C ∧ u.mem = s.mem ∧
      (0x200000018 ≤ (u.reg 10).toNat ∧ (u.reg 10).toNat ≤ 0x300000000) ∧
      ¬ u.mem.reads rejectAt 8 ∧ v.mem = v'.mem := by
  obtain ⟨x, _, _, x1, x2, -⟩ := exec_seq h
  have ax := a.after x1 rfl
  obtain ⟨d, k, w, hw, ew, -, -⟩ := call_inv F.merge rfl x2
  obtain ⟨lo, hi⟩ := ax.child
  refine ⟨d, k, x.enter, w, hw, ?_, ?_, ?_, ?_, ?_, ⟨by omega, hi⟩, ax.reject, ew⟩
  all_goals
    obtain ⟨-, rfl⟩ := exec_ops x1 (fun k e => by cases e)
    first | (rw [enter_mem]; asm []) | (rw [enter_reg _ _ (by decide)]; asm [sext_ofNat hm])

#assert_std_axioms SolanaLift.LastProof.Query.merged SolanaLift.LastProof.Query.merge_call

/-! ## Leaves and their private climbs -/

def High (s v : St) : Prop := ∀ q : Reg, 6 ≤ q ∧ q ≤ 10 → v.reg q = s.reg q

theorem High.trans (h : High s u) (k : High u v) : High s v := fun q hq => (k q hq).trans (h q hq)

theorem node_addr (j N : Nat) : adr j * 40 + adr N = adr (N + 40 * j) := by
  rw [show (40 : UInt64) = adr 40 from rfl, ← UInt64.ofNat_mul, adr_add, Nat.mul_comm, Nat.add_comm]

theorem result_addr (j N : Nat) : adr j * 24 + adr N = adr (N + 24 * j) := by
  rw [show (24 : UInt64) = adr 24 from rfl, ← UInt64.ofNat_mul, adr_add, Nat.mul_comm, Nat.add_comm]

theorem shr_adr {x k : Nat} (hx : x < 2 ^ 64) (hk : k < 64) : adr x >>> adr k = adr (x / 2 ^ k) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight, adr_toNat hx, adr_toNat (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hk,
    Nat.shiftRight_eq_div_pow, adr_toNat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]

structure HasLeaf (s v : St) (X : Nat) (L : List UInt8) : Prop where
  high : High s v
  digest : bytesAt v.mem.byte (adr X) 32 = sha L
  frame : ∀ z, ¬ Within X 32 z → ¬ Within slices 32 z → v.mem.byte z = s.mem.byte z

theorem hash_leaf {X : Nat} {L : List UInt8} (h : Exec fs D callHash u n v)
    (hi : High s u) (out : u.reg 3 = adr X)
    (inp : hashInput u.mem.byte (u.reg 1) (u.reg 2).toNat = L)
    (keep : ∀ z, ¬ Within slices 32 z → u.mem.byte z = s.mem.byte z) :
    HasLeaf s v X L := by
  obtain ⟨_,hs⟩ := exec_sys h
  rw [sys_sha hs]
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    show (if q = r0 then _ else _) = _
    rw [ite_eq_right (by obtain ⟨h1, _⟩ := hq; intro e; subst e; simp at h1)]
    exact hi q hq
  · change bytesAt (putBytes u.mem.byte (u.reg 3) (sha (hashInput u.mem.byte (u.reg 1) (u.reg 2).toNat))) _ _ = _
    rw [out, inp, bytesAt_put_sha]
  · intro z hz hs
    change putBytes u.mem.byte (u.reg 3) (sha (hashInput u.mem.byte (u.reg 1) (u.reg 2).toNat)) z = _
    rw [out, putBytes_kept _ (sha_length _) hz, keep z hs]

theorem halves {N a b k A j : Nat} (h : Exec fs D (qHalves N a b k) s n v)
    (h6 : s.reg 6 = adr A) (h7 : s.reg 7 = adr j) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31)
    (hk : k < 2 ^ 31) (hl : input ≤ A) (hA : A + a + k ≤ 2 ^ 64) (hB : A + b + k ≤ 2 ^ 64) :
    HasLeaf s v (N + 40 * j + 8) (bytesAt s.mem.byte (adr (A + a)) k ++ bytesAt s.mem.byte (adr (A + b)) k) := by
  obtain ⟨w, _, _, x1, x2, -⟩ := exec_seq h
  have m : w.mem.byte = put64 (put64 (put64 (put64 s.mem.byte
      0x300000040 (adr (A + a))) 0x300000050 (adr (A + b))) 0x300000048 (adr k)) 0x300000058 (adr k) := by
    obtain ⟨-, rfl⟩ := exec_ops x1 (fun k e => by cases e)
    simp only [qNodeOf]
    asm [muli_next, h6, slices, heap, UInt64.reduceOfNat, sext_ofNat ha, sext_ofNat hb, sext_ofNat hk, adr_add]
  have keep (z) (hz : ¬ Within slices 32 z) : w.mem.byte z = s.mem.byte z := by
    rw [m, put64_slices _ (by simp) _ hz, put64_slices _ (by simp) _ hz,
      put64_slices _ (by simp) _ hz, put64_slices _ (by simp) _ hz]
  refine hash_leaf x2 ?_ ?_ ?_ keep
  · intro q hq
    obtain ⟨-, rfl⟩ := exec_ops x1 (fun k e => by cases e)
    rcases reg_hi q hq with rfl | rfl | rfl | rfl | rfl <;> simp only [qNodeOf] <;> asm [muli_next]
  · obtain ⟨-, rfl⟩ := exec_ops x1 (fun k e => by cases e)
    simp only [qNodeOf]
    asm [muli_next, h7, node_addr]
    exact adr_add _ 8
  · have reg : w.reg 1 = 0x300000040 ∧ w.reg 2 = 2 := by
      obtain ⟨-, rfl⟩ := exec_ops x1 (fun k e => by cases e)
      constructor <;> simp only [qNodeOf] <;> asm [muli_next, slices, heap, UInt64.reduceOfNat]
    rw [reg.1, reg.2, show (2 : UInt64).toNat = 2 from rfl]
    obtain ⟨f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12⟩ := far_slots
    have dl : slices + 32 ≤ A := Nat.le_trans (by decide) hl
    refine hash_two keep ?_ ?_ ?_ ?_ (by omega) (by omega) (.inr (by omega)) (.inr (by omega)) hA hB
    · rw [m, get64_put64_far f10, get64_put64_far f8, get64_put64_far f5, get64_put64]
    · rw [m, get64_put64_far f7, get64_put64]
    · rw [m, get64_put64_far f11, get64_put64_far f9, get64_put64]
    · rw [m, get64_put64]

theorem single {w : Places} {A j : Nat} (h : Exec fs D (qLeaf p i w none) s n v)
    (h6 : s.reg 6 = adr A) (h7 : s.reg 7 = adr j) (hl : input ≤ A) (hA : A + p.rowBytes i ≤ 2 ^ 64) :
    HasLeaf s v (w.nodes + 40 * j + 8) (bytesAt s.mem.byte (adr A) (p.rowBytes i)) := by
  obtain ⟨x, _, _, x1, x2, -⟩ := exec_seq h
  have m : x.mem.byte = put64 (put64 s.mem.byte 0x300000040 (adr A)) 0x300000048 (adr (p.rowBytes i)) := by
    obtain ⟨-, rfl⟩ := exec_ops x1 (fun k e => by cases e)
    simp only [qNodeOf]
    asm [muli_next, h6, slices, heap, UInt64.reduceOfNat]
  have keep (z) (hz : ¬ Within slices 32 z) : x.mem.byte z = s.mem.byte z := by
    rw [m, put64_slices _ (by simp) _ hz, put64_slices _ (by simp) _ hz]
  refine hash_leaf x2 ?_ ?_ ?_ keep
  · intro q hq
    obtain ⟨-, rfl⟩ := exec_ops x1 (fun k e => by cases e)
    rcases reg_hi q hq with rfl | rfl | rfl | rfl | rfl <;> simp only [qNodeOf] <;> asm [muli_next]
  · obtain ⟨-, rfl⟩ := exec_ops x1 (fun k e => by cases e)
    simp only [qNodeOf]
    asm [muli_next, h7, node_addr]
    exact adr_add _ 8
  · have reg : x.reg 1 = 0x300000040 ∧ x.reg 2 = 1 := by
      obtain ⟨-, rfl⟩ := exec_ops x1 (fun k e => by cases e)
      constructor <;> simp only [qNodeOf] <;> asm [muli_next, slices, heap, UInt64.reduceOfNat]
    rw [reg.1, reg.2, show (1 : UInt64).toNat = 1 from rfl]
    have dl : slices + 32 ≤ A := Nat.le_trans (by decide) hl
    have f8 := far_slots.2.2.2.2.2.2.2.1
    refine hash_one keep ?_ ?_ (by have : 0 < A := Nat.lt_of_lt_of_le (by decide) hl; omega) (.inr dl) hA
    · rw [m, get64_put64_far f8, get64_put64]
    · rw [m, get64_put64]


theorem chunks_same {M M' : Bytes} {A k : Nat}
    (same : ∀ z, Within A (32 * k) z → M' z = M z) (hb : A + 32 * k ≤ 2 ^ 64) :
    chunks M' A k = chunks M A k := by
  unfold chunks
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.mp hj
  exact bytesAt_kept (fun z hz => same z (within_in ⟨by omega, by omega⟩ hb hz)) (by omega)

/-- The index and digest stored together in the node array. -/
theorem climb_row (F : Functions fs) {N A j x b a : Nat}
    (h : Exec fs D (qClimb N b a) s n v) (h6 : s.reg 6 = adr A) (h7 : s.reg 7 = adr j)
    (h8 : s.reg 8 = adr x) (hx : x < 2 ^ 64) (hb : b ≤ 27) (ha : a < 2 ^ 31)
    (hN : heap + 128 ≤ N) (hNj : N + 40 * j + 40 ≤ input)
    (hl : input ≤ A) (hA : A + a + 32 * b ≤ 2 ^ 64) :
    High s v ∧ nodeAt v.mem.byte N j = (x / 2 ^ b,
      climb node2 x (bytesAt s.mem.byte (adr (N + 40 * j + 8)) 32) (chunks s.mem.byte (A + a) b)) ∧
    ∀ z, ¬ Within (N + 40 * j) 40 z → ¬ Within slices 32 z → v.mem.byte z = s.mem.byte z := by
  obtain ⟨y, _, _, y1, y2, -⟩ := exec_seq h
  obtain ⟨z, _, _, z1, z2, -⟩ := exec_seq y1
  obtain ⟨d, k, t, xt, mt, hi, -⟩ := call_inv F.path rfl z2
  have hz : High s z := by
    intro q hq
    obtain ⟨_,_,_,ya,yb,-⟩ := exec_seq z1
    obtain ⟨_,_,_,yc,yd,-⟩ := exec_seq ya
    obtain ⟨-, rfl⟩ := exec_ops yc (fun k e => by cases e)
    obtain ⟨-, rfl⟩ := exec_ops yd (fun k e => by cases e)
    obtain ⟨-, rfl⟩ := exec_ops yb (fun k e => by cases e)
    rcases reg_hi q hq with rfl | rfl | rfl | rfl | rfl <;> simp only [qNodeOf] <;> asm [muli_next]
  have hy : High s y := hz.trans hi
  have hb' : b < 2 ^ 31 := by omega
  have regs : z.enter.reg 1 = adr x ∧ z.enter.reg 2 = adr (A + a) ∧ z.enter.reg 3 = adr b ∧
      z.enter.reg 4 = adr (N + 40 * j + 8) ∧ z.enter.mem = s.mem := by
    obtain ⟨_,_,_,ya,yb,-⟩ := exec_seq z1
    obtain ⟨_,_,_,yc,yd,-⟩ := exec_seq ya
    obtain ⟨-, rfl⟩ := exec_ops yc (fun k e => by cases e)
    obtain ⟨-, rfl⟩ := exec_ops yd (fun k e => by cases e)
    obtain ⟨-, rfl⟩ := exec_ops yb (fun k e => by cases e)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [qNodeOf]
    all_goals first | rw [enter_mem] | rw [enter_reg _ _ (by decide)]
    all_goals asm [muli_next, h6, h7, h8, sext_ofNat ha, sext_ofNat hb', node_addr, adr_add]
    all_goals exact adr_add _ 8
  obtain ⟨r1', r2', r3', r4', zm⟩ := regs
  have lim : input ≤ 2 ^ 64 := by decide
  have sl : slices + 32 ≤ heap + 128 := by decide
  obtain ⟨dig, frame⟩ := pathF_spec xt r1' r2' r3' r4' hx (by omega) hA (by omega)
    (.inl (by omega)) (.inr (by omega)) (.inr (by omega))
  rw [zm] at dig frame
  have mask : adr b &&& 63 = adr b := by
    rw [show (63 : UInt64) = UInt64.ofNat (2 ^ 6 - 1) by decide, adr_and_low b 6 (by omega) (by decide),
      Nat.mod_eq_of_lt (by omega : b < 2 ^ 6)]
  have vm : v.mem.byte = put64 t.mem.byte (adr (N + 40 * j)) (adr (x / 2 ^ b)) := by
    obtain ⟨-, rfl⟩ := exec_ops y2 (fun k e => by cases e)
    simp only [qNodeOf]
    asm [muli_next, hy 7 (by decide), hy 8 (by decide), h7, h8, node_addr, mt, sext_ofNat hb', mask,
      shr_adr hx (by omega : b < 64)]
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨-, rfl⟩ := exec_ops y2 (fun k e => by cases e)
    rw [← hy q hq]
    rcases reg_hi q hq with rfl | rfl | rfl | rfl | rfl <;> simp only [qNodeOf] <;> asm [muli_next]
  · unfold nodeAt
    rw [vm, get64_put64, adr_toNat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]
    exact congrArg (Prod.mk _) ((bytesAt_kept (M := t.mem.byte)
      (fun z hz => put64_out _ _ (within_apart (.inr (by omega)) (by omega) (by omega) hz)) (by omega)).trans dig)
  · intro z hz hsl
    rw [vm, put64_out _ _ (fun hh => hz (within_in ⟨by omega, by omega⟩ (by omega) hh))]
    exact frame z (fun hh => hz (within_in ⟨by omega, by omega⟩ (by omega) hh)) hsl

#assert_std_axioms SolanaLift.LastProof.Query.halves SolanaLift.LastProof.Query.single SolanaLift.LastProof.Query.climb_row

/-! ## Decoding one row -/

def decodeRow (A N t : Nat) : Code := .all
    [ .ops [const r1 (.ofNat A), add r1 r7, ld8 r1 r1 0], require ⟨.lt, r1, .imm (Int32.ofNat t)⟩,
      .ops [lsh r1 3, const r0 (.ofNat N), add r1 r0, ld64 r8 r1 0], require ⟨.gt, r8, .reg r9⟩,
      .ops [mov r9 r8, rsh r8 8] ]

/-- Reading the draw number and checking both comparisons gives the
corresponding place and strict improvement over the previous key. -/
theorem decode {A N t j previous : Nat} {M : Bytes} {place : Nat → Nat}
    (h : Exec fs D (decodeRow A N t) s n v)
    (hr : ¬ s.mem.reads rejectAt 8) (ht : t < 255) (h7 : s.reg 7 = adr j)
    (h9 : s.reg 9 = adr previous) (hprev : previous < 2 ^ 64)
    (hnum : s.mem.byte (adr (A + j)) = M (adr (A + j)))
    (hdrawn : ∀ d, d < t → get64 s.mem.byte (adr (N + 8 * d)) = adr (place d * 256 + d + 1))
    (hrange : ∀ d, place d < 2 ^ 27) :
    let d := numOf A M j
    d < t ∧ previous < place d * 256 + d + 1 ∧ v.mem = s.mem ∧ v.reg 6 = s.reg 6 ∧
      v.reg 7 = adr j ∧ v.reg 8 = adr (place d) ∧ v.reg 9 = adr (place d * 256 + d + 1) := by
  intro d
  obtain ⟨x, _, _, x1, x2, -⟩ := exec_seq h
  obtain ⟨y, _, _, x3, x4, -⟩ := exec_seq x2
  have xm : x.mem = s.mem := by
    obtain ⟨-, rfl⟩ := exec_ops x1 (fun k e => by cases e)
    asm [ld8]
  have rx : x.reg 1 = adr d := by
    obtain ⟨-, rfl⟩ := exec_ops x1 (fun k e => by cases e)
    asm [ld8, h7, adr_add, hnum]
    apply UInt64.toNat_inj.mp
    rw [UInt8.toNat_toUInt64, adr_toNat (by unfold d numOf; have := (M (adr (A + j))).toNat_lt; omega)]
    rfl
  obtain ⟨ok, ey⟩ := require_inv x3 (by rw [xm]; exact hr)
  subst y
  have hd : d < t := by
    change decide (x.reg 1 < sext32To64 (Int32.ofNat t)) = true at ok
    have hlt := of_decide_eq_true ok
    have : d < 256 := (M (adr (A + j))).toNat_lt
    rwa [rx, sext_ofNat (by omega), UInt64.lt_iff_toNat_lt, adr_toNat (by omega), adr_toNat (by omega)] at hlt
  obtain ⟨z, _, _, x5, x6, -⟩ := exec_seq x4
  obtain ⟨z', _, _, x7, x8, -⟩ := exec_seq x6
  have zm : z.mem = s.mem := by
    obtain ⟨-, rfl⟩ := exec_ops x5 (fun k e => by cases e)
    asm [UInt64.reduceAnd]; exact xm
  have reg : z.reg 8 = adr (place d * 256 + d + 1) := by
    obtain ⟨-, rfl⟩ := exec_ops x5 (fun k e => by cases e)
    asm [UInt64.reduceAnd, rx, xm]
    rw [show (3 : UInt64) = UInt64.ofNat 3 from rfl, adr_shl _ 3 (by decide) (by omega), adr_add,
      show d * 2 ^ 3 + N = N + 8 * d by omega, hdrawn d hd]
  have same (q : Reg) (hq : q = 6 ∨ q = 7 ∨ q = 9) : z.reg q = s.reg q := by
    obtain ⟨-, rfl⟩ := exec_ops x5 (fun k e => by cases e)
    obtain ⟨-, rfl⟩ := exec_ops x1 (fun k e => by cases e)
    rcases hq with rfl | rfl | rfl <;> asm [ld8, UInt64.reduceAnd]
  obtain ⟨gt, ez⟩ := require_inv x7 (by rw [zm]; exact hr)
  subst z'
  have hkey : place d * 256 + d + 1 < 2 ^ 64 := by have := hrange d; omega
  change decide (z.reg 9 < z.reg 8) = true at gt
  have hlt := of_decide_eq_true gt
  rw [same _ (by decide), h9, reg, UInt64.lt_iff_toNat_lt, adr_toNat hprev, adr_toNat hkey] at hlt
  obtain ⟨-, rfl⟩ := exec_ops x8 (fun k e => by cases e)
  refine ⟨hd, hlt, ?_, ?_, ?_, ?_, ?_⟩
  all_goals asm [UInt64.reduceAnd, same 6 (by decide), same 7 (by decide), h7, reg, zm]
  rw [show (8 : UInt64) = adr 8 from rfl, shr_adr hkey (by decide)]
  congr 1
  omega

#assert_std_axioms SolanaLift.LastProof.Query.decode

/-! ## Row combinations -/

theorem kept_element {b b' : Bytes} {A : Nat} (ok : Ok24 A) (h : ∀ z, ¬ InStack z → b' z = b z) :
    elt b' A = elt b A ∧ (canonAt b' A ↔ canonAt b A) := by
  have eq : ∀ z, Within A 24 z → b' z = b z := fun z hz => h z (within_stack hz (.inl ok.1) ok.2)
  exact ⟨elt_kept_of eq ok.2, canon_kept (fun z hz => (eq z hz).symm) ok.2, canon_kept eq ok.2⟩

theorem base_dot (F : Functions fs) {w : Places} {A d : Nat}
    (h : Exec fs D (qDot p 0 w) s n v) (ctx : Context s)
    (h1 : s.reg 1 = adr d) (h2 : s.reg 2 = adr A) (h3 : s.reg 3 = adr w.table)
    (hk : (p.rounds[0]!).k = 6) (hd : Ok24 d)
    (hr : 0x300000000 ≤ A ∧ A + 256 ≤ 2 ^ 64)
    (ht : ∀ b, b < 64 → Ok24 (w.table + 24 * b) ∧ canonAt s.mem.byte (w.table + 24 * b)) :
    High s v ∧ (∀ b, b < 64 → wOf s.mem.byte A b < prime) ∧ canonAt v.mem.byte d ∧
      elt v.mem.byte d = sumTo (fun b => CommRingOps.mul (natToRing (wOf s.mem.byte A b))
        (elt s.mem.byte (w.table + 24 * b))) 64 ∧ Keeps s.mem.byte v.mem.byte (Within d 24) := by
  rw [qDot, ite_eq_left rfl, hk] at h
  obtain ⟨x, _, _, x1, x2, -⟩ := exec_seq h
  have cx := ctx.after x1 rfl
  obtain ⟨dd, nn, u, xu, vm, high, -⟩ := call_inv F.base rfl x2
  have htab : 0x300000000 ≤ w.table ∧ w.table + 96 * 16 ≤ 2 ^ 64 := by
    have := (ht 0 (by decide)).1.1
    have := (ht 63 (by decide)).1.2
    omega
  obtain ⟨-, rfl⟩ := exec_ops x1 (fun k e => by cases e)
  have e := dotBaseF_spec xu (row := A) (tab := w.table) (G := 16)
    (by rw [enter_reg _ _ (by decide)]; asm [h2])
    (by rw [enter_reg _ _ (by decide)]; asm [h3]) (by rfl) (by decide) (by decide)
    cx.child cx.reject hr htab (fun b hb => (ht b hb).2) (by
      rw [enter_reg _ _ (by decide)]; asm [h1]
      rw [adr_toNat (by have := hd.2; omega)]
      exact hd)
  rw [enter_reg _ 1 (by decide), enter_mem] at e
  asm [h1] at e
  obtain ⟨words, canonical, value, frame⟩ := e
  rw [vm]
  refine ⟨?_, words, canonical, value, fun z hns hout => frame z hns ?_⟩
  · intro q hq
    rw [high _ hq]
    rcases reg_hi q hq with rfl | rfl | rfl | rfl | rfl <;> asm []
  · exact fun hz => hout ((within_iff d 24 z (by decide)).mpr hz)

theorem ext_dot (F : Functions fs) {w : Places} {A d : Nat}
    (h : Exec fs D (qDot p i w) s n v) (ctx : Context s)
    (h1 : s.reg 1 = adr d) (h6 : s.reg 6 = adr A) (hi : i ≠ 0)
    (hk : 2 ^ (p.rounds[i]!).k < 2 ^ 31) (hd : Ok24 d)
    (ht : ∀ b, b < 2 ^ (p.rounds[i]!).k →
      Ok24 (A + 24 * b) ∧ Ok24 (w.table + 24 * b) ∧ canonAt s.mem.byte (w.table + 24 * b) ∧
      SepN d (A + 24 * b) ∧ SepN d (w.table + 24 * b)) :
    High s v ∧ (∀ b, b < 2 ^ (p.rounds[i]!).k → canonAt s.mem.byte (A + 24 * b)) ∧
      canonAt v.mem.byte d ∧ elt v.mem.byte d =
        sumTo (fun b => CommRingOps.mul (elt s.mem.byte (A + 24 * b))
          (elt s.mem.byte (w.table + 24 * b))) (2 ^ (p.rounds[i]!).k) ∧ Keeps s.mem.byte v.mem.byte (Within d 24) := by
  rw [qDot, ite_eq_right hi] at h
  let B := 2 ^ (p.rounds[i]!).k
  have bpos : 1 ≤ B := Nat.two_pow_pos _
  obtain ⟨x, _, _, x1, x2, -⟩ := exec_seq h
  have cx := ctx.after x1 rfl
  obtain ⟨y, _, _, x3, x4, -⟩ := exec_seq x2
  obtain ⟨z, _, _, x5, x6, -⟩ := exec_seq x4
  obtain ⟨_, _, u, xu, ym, hiy, -⟩ := call_inv F.canon rfl x3
  obtain ⟨_, _, t, xt, vm, hiv, -⟩ := call_inv F.ext rfl x6
  have hx : High s x ∧ x.reg 2 = adr A ∧ x.reg 3 = adr B ∧
      x.mem.byte = put64 s.mem.byte (s.reg 10 + 0xfffffffffffffff8) (adr d) := by
    obtain ⟨-, rfl⟩ := exec_ops x1 (fun k e => by cases e)
    refine ⟨?_, by asm [h6], by asm [sext_ofNat hk, B], by asm [h1]⟩
    intro q hq
    rcases reg_hi q hq with rfl | rfl | rfl | rfl | rfl <;> asm []
  have hy : High s y := hx.1.trans hiy
  obtain ⟨checked, um⟩ := canonF_spec (B - 1) xu (by
    rw [enter_reg _ _ (by decide), hx.2.2.1, adr_toNat (by unfold B; omega)]; omega) cx.reject
  rw [enter_mem, enter_reg _ _ (by decide), hx.2.1] at checked
  rw [um, enter_mem] at ym
  have valid (j : Nat) (hj : j < B) : canonAt x.mem.byte (A + 24 * j) := by
    have e := checked j (by omega)
    rw [adr_add] at e
    exact e
  have kept (z : UInt64) (hn : ¬ InStack z) : x.mem.byte z = s.mem.byte z := by
    rw [hx.2.2.2]
    have := ctx.lo
    have := ctx.hi
    exact put64_slot_out _ ⟨by omega, by omega⟩ (.inl rfl) _ hn
  have hz : High y z ∧ z.enter.reg 1 = adr d ∧ z.enter.reg 2 = adr A ∧ z.enter.reg 3 = adr w.table ∧
      z.enter.reg 4 = adr B ∧ z.enter.mem = x.mem := by
    obtain ⟨-, rfl⟩ := exec_ops x5 (fun k e => by cases e)
    refine ⟨?_, ?_, ?_, ?_, ?_, by rw [enter_mem]; asm [ym]⟩
    · intro q hq
      rcases reg_hi q hq with rfl | rfl | rfl | rfl | rfl <;> asm []
    · rw [enter_reg _ _ (by decide)]
      asm [hy 10 (by decide), ym, hx.2.2.2, get64_put64]
    · rw [enter_reg _ _ (by decide)]; asm [hy 6 (by decide), h6]
    · rw [enter_reg _ _ (by decide)]; asm []
    · rw [enter_reg _ _ (by decide)]; asm [sext_ofNat hk, B]
  obtain ⟨high, e1, e2, e3, e4, em⟩ := hz
  have ex := dotExtF_spec F.toHasField xt e1 e2 e3 e4 bpos (by unfold B; omega) hd (by
    rw [em]
    intro j hj
    obtain ⟨a,b,c,d1,d2⟩ := ht j hj
    exact ⟨a,b,valid j hj,(kept_element b kept).2.mpr c,d1,d2⟩)
  rw [em] at ex
  obtain ⟨can, eq, frame⟩ := ex
  rw [vm]
  refine ⟨(hy.trans high).trans hiv, fun j hj => (kept_element (ht j hj).1 kept).2.mp (valid j hj), can, ?_, ?_⟩
  · rw [eq]
    exact sumTo_congr _ fun j hj => by
      rw [(kept_element (ht j hj).1 kept).1, (kept_element (ht j hj).2.1 kept).1]
  · intro z hn hz
    rw [frame _ (fun h => hz ((within_iff d 24 z (by decide)).mpr h)), kept z hn]

#assert_std_axioms SolanaLift.LastProof.Query.base_dot SolanaLift.LastProof.Query.ext_dot

/-! ## The last check -/

def temp (s : St) := s.reg 10 + 0xffffffffffffffd8

theorem temp_bounds (ctx : Context s) :
    0x200000000 ≤ (temp s).toNat ∧ (temp s).toNat + 24 ≤ 0x300000000 := by
  have := ctx.lo; have := ctx.hi
  unfold temp
  rw [UInt64.toNat_add]
  simp only [UInt64.reduceToNat]
  omega

theorem temp_stack (ctx : Context s) {z : UInt64} (h : z - temp s < 24) : InStack z := by
  obtain ⟨lo, hi⟩ := temp_bounds ctx
  have hz := UInt64.lt_iff_toNat_lt.mp h
  rw [sub_toNat] at hz
  simp only [UInt64.reduceToNat] at hz
  have := z.toNat_lt
  unfold InStack
  split at hz <;> omega

theorem compared {j : Nat} (h : Exec fs D (qWord j) s n v) (a : Context s) (hj : j < 3) :
    High s v ∧ v.mem = s.mem ∧ v.reg 1 = s.reg 1 ∧
    get64 s.mem.byte (s.reg 1 + adr (8 * j)) = get64 s.mem.byte (temp s + adr (8 * j)) := by
  obtain ⟨u, _, _, h1, h2, -⟩ := exec_seq h
  obtain ⟨ok, rfl⟩ := require_inv h2 (a.after h1 rfl).reject
  obtain ⟨-, rfl⟩ := exec_ops h1 (fun k e => by cases e)
  refine ⟨?_, by asm [], by asm [], ?_⟩
  · intro r hr
    rcases reg_hi r hr with rfl | rfl | rfl | rfl | rfl <;> asm []
  · have eq : ∀ x : St, Cond.holds ⟨.eq, r0, .reg r3⟩ x = true → x.reg 0 = x.reg 3 :=
      fun x hx => eq_of_beq (a := x.reg 0) (b := x.reg 3) hx
    have e := eq _ ok
    have off' : off (-40 + 8 * i16 j) = 0xffffffffffffffd8 + adr (8 * j) := by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> decide
    asm [] at e
    unfold temp
    rw [UInt64.add_assoc]
    rw [off', off_i16 (by omega)] at e
    exact e

theorem compared_three (h : Exec fs D (.all ((List.range 3).map qWord)) s n v) (ctx : Context s) :
    High s v ∧ v.mem = s.mem ∧ eltAt s.mem.byte (s.reg 1) = eltAt s.mem.byte (temp s) := by
  change Exec _ _ (.seq (qWord 0) (.seq (qWord 1) (qWord 2))) _ _ _ at h
  obtain ⟨a, _, _, x0, x, -⟩ := exec_seq h
  obtain ⟨b, _, _, x1, x2, -⟩ := exec_seq x
  have ca := ctx.after x0 rfl
  obtain ⟨h0,m0,r0',e0⟩ := compared x0 ctx (by decide)
  obtain ⟨h1,m1,r1',e1⟩ := compared x1 ca (by decide)
  obtain ⟨h2,m2,r2',e2⟩ := compared x2 (ca.after x1 rfl) (by decide)
  unfold temp at e1 e2
  rw [m1, r1', h1 10 (by decide), m0, r0', h0 10 (by decide)] at e2
  rw [m0, r0', h0 10 (by decide)] at e1
  refine ⟨(h0.trans h1).trans h2, (m2.trans m1).trans m0, eltAt_of_words ?_⟩
  intro j hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · exact e0
  · exact e1
  · exact e2

theorem last (F : Functions fs) {A j y : Nat} {w : Places} (h : Exec fs D (qLast p i A w) s n v)
    (ctx : Context s) (h0 : s.reg 0 = adr y) (h7 : s.reg 7 = adr j) (hy : y < prime)
    (hd : Ok24 (w.values + 24 * j))
    (hf : i + 1 = p.rounds.length → 2 ≤ 2 ^ p.fin ∧ 2 ^ p.fin < 2 ^ 31 ∧
      ∀ b, b < 2 ^ p.fin → Ok24 (A + 24 * b) ∧ canonAt s.mem.byte (A + 24 * b)) :
    High s v ∧ (∀ z, ¬ InStack z → v.mem.byte z = s.mem.byte z) ∧
      (i + 1 = p.rounds.length → elt s.mem.byte (w.values + 24 * j) =
        sumTo (fun b => CommRingOps.mul (elt s.mem.byte (A + 24 * b)) (ringPow (natToRing y) b)) (2 ^ p.fin)) := by
  unfold qLast at h
  split at h
  · rename_i hl
    obtain ⟨hlow,hhigh,table⟩ := hf hl
    obtain ⟨a, _, _, x1, x2, -⟩ := exec_seq h
    obtain ⟨b, _, _, x3, x4, -⟩ := exec_seq x2
    obtain ⟨c, _, _, x5, x6, -⟩ := exec_seq x4
    obtain ⟨_, _, t, xt, bm, hi, -⟩ := call_inv F.horner rfl x3
    have ha : High s a ∧ a.enter.mem = s.mem ∧ a.enter.reg 1 = temp s ∧
        a.enter.reg 2 = adr A ∧ a.enter.reg 3 = adr y ∧ a.enter.reg 4 = adr (2 ^ p.fin) := by
      obtain ⟨-, rfl⟩ := exec_ops x1 (fun k e => by cases e)
      refine ⟨?_, by rw [enter_mem]; asm [], ?_, ?_, ?_, ?_⟩
      · intro r hr
        rcases reg_hi r hr with rfl | rfl | rfl | rfl | rfl <;> asm []
      all_goals rw [enter_reg _ _ (by decide)]; asm [temp, h0, sext_ofNat hhigh]
    obtain ⟨hsa,am,a1,a2,a3,a4⟩ := ha
    have big : A + 24 * 2 ^ p.fin ≤ 2 ^ 64 := by
      have := (table (2 ^ p.fin - 1) (by omega)).1.2
      omega
    have ex := hornerBaseF_spec xt a2 a3 a4 hlow hhigh hy big (by
      rw [am, a1]
      intro l hll
      obtain ⟨ok, can⟩ := table l hll
      obtain ⟨lo,hi⟩ := temp_bounds ctx
      refine ⟨can, ?_⟩
      unfold Sep
      rw [adr_toNat (by have := ok.2; omega)]
      exact ⟨.inr (Nat.le_trans hi ok.1), ok.2, Nat.le_trans hi (by decide)⟩)
    rw [am, a1] at ex
    obtain ⟨-, val, frame⟩ := ex
    have hsb := hsa.trans hi
    have hc : High b c ∧ c.mem = b.mem ∧ c.reg 1 = adr (w.values + 24 * j) := by
      obtain ⟨-, rfl⟩ := exec_ops x5 (fun k e => by cases e)
      refine ⟨?_, by asm [muli_next], by asm [muli_next, hsb 7 (by decide), h7, result_addr]⟩
      intro r hr
      rcases reg_hi r hr with rfl | rfl | rfl | rfl | rfl <;> asm [muli_next]
    have cc := ((ctx.after x1 rfl).after x3 rfl).after x5 rfl
    obtain ⟨hv,vm,ev⟩ := compared_three x6 cc
    have hsc := hsb.trans hc.1
    have kept (z : UInt64) (hn : ¬ InStack z) : t.mem.byte z = s.mem.byte z :=
      frame z (fun h => hn (temp_stack ctx h))
    refine ⟨hsc.trans hv, fun z hn => by rw [vm, hc.2.1, bm]; exact kept z hn, fun _ => ?_⟩
    rw [hc.2.1, bm, hc.2.2, show temp c = temp s by unfold temp; rw [hsc 10 (by decide)]] at ev
    exact ((kept_element hd kept).1.symm.trans ev).trans val
  · rename_i hne
    obtain ⟨-, rfl⟩ := exec_ops h (fun k e => by cases e)
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun he => absurd he hne⟩

#assert_std_axioms SolanaLift.LastProof.Query.last

/-- The point at this draw, including the actual store to the points array. -/
def pointCode (w : Places) (depth : Nat) : Code := .seq
  (.seq [mov r1 r8, movi r2 (Int32.ofNat depth)] (.call fRootPower))
  (.ops [mov r1 r7, lsh r1 3, const r2 (.ofNat w.points), add r1 r2, st64 r1 0 r0])

theorem point (F : Functions fs) {w : Places} {d j x : Nat} (h : Exec fs D (pointCode w d) s n v)
    (h7 : s.reg 7 = adr j) (h8 : s.reg 8 = adr x) (hj : j < 255) (hx : x < 2 ^ d)
    (hd : 1 ≤ d) (hd' : d ≤ 27) (hroot : ∀ b, b ≤ 27 → (get64 s.mem.byte (adr (8 * b))).toNat < prime) :
    High s v ∧ v.reg 0 = adr (rootPowN s.mem.byte d x) ∧
      v.mem.byte = put64 s.mem.byte (adr (w.points + 8 * j)) (adr (rootPowN s.mem.byte d x)) := by
  obtain ⟨a, _, _, ha, hb, -⟩ := exec_seq h
  obtain ⟨b, _, _, h1, h2, -⟩ := exec_seq ha
  obtain ⟨_, _, t, ht, am, hi, lo⟩ := call_inv F.power rfl h2
  have hb' : High s b ∧ b.enter.mem = s.mem ∧ b.enter.reg 1 = adr x ∧ b.enter.reg 2 = adr d := by
    obtain ⟨-, rfl⟩ := exec_ops h1 (fun k e => by cases e)
    refine ⟨?_, by rw [enter_mem]; asm [], ?_, ?_⟩
    · intro r hr
      rcases reg_hi r hr with rfl | rfl | rfl | rfl | rfl <;> asm []
    · rw [enter_reg _ _ (by decide)]; asm [h8]
    · rw [enter_reg _ _ (by decide)]; asm [sext_ofNat (show d < 2 ^ 31 by omega)]
  obtain ⟨high, bm, b1, b2⟩ := hb'
  have ex := rootPowerF_product ht b1 b2 hx hd hd' (by rw [bm]; exact hroot)
  rw [bm] at ex
  have ah := high.trans hi
  have a0 := (lo 0 (by decide)).trans ex.1
  have a7 := (ah 7 (by decide)).trans h7
  have e : adr j <<< 3 = adr (8 * j) := by
    rw [show (3 : UInt64) = UInt64.ofNat 3 from rfl, adr_shl _ 3 (by decide) (by omega), Nat.mul_comm]
  obtain ⟨-, rfl⟩ := exec_ops hb (fun k e => by cases e)
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    rw [← ah r hr]
    rcases reg_hi r hr with rfl | rfl | rfl | rfl | rfl <;> asm [UInt64.reduceAnd]
  · asm [UInt64.reduceAnd, a0]
  · asm [UInt64.reduceAnd, a0, a7, e, am, ex.2]
    rw [adr_add, Nat.add_comm (8 * j)]

#assert_std_axioms SolanaLift.LastProof.Query.point

/-- The numeric preconditions imposed by the instruction widths hold at
every emitted round of all seven supported plans. -/
theorem plans_query_shape (p : Plan) (hp : p ∈ plans) (i : Nat) (hi : i < p.rounds.length)
    (second : Option Second) (hf : ∀ f, second = some f → i = 0) : QueryShape p i second := by
  have checked : plans.all (fun x => (List.range x.rounds.length).all fun j =>
      let r := x.rounds[j]!
      decide (r.k ≤ 26 ∧ r.cap + r.m ≤ r.D ∧ (j = 0 → x.fixed.cap + x.fixed.m ≤ r.D ∧ r.k = 6) ∧
        2 ≤ 2 ^ x.fin ∧ 2 ^ x.fin < 2 ^ 31)) = true := by decide +kernel
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked p hp) i (List.mem_range.mpr hi)
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true h
  exact ⟨a,b,fun f e => ⟨hf f e, (c (hf f e)).1⟩, fun e => (c e).2, fun _ => d⟩

#assert_std_axioms SolanaLift.LastProof.Query.plans_query_shape

/-! ## Disjoint regions of a round -/

namespace RoundData

abbrev r (q : RoundData) := q.plan.rounds[q.idx]!
abbrev pos (q : RoundData) (j : Nat) := placeOf q.plan q.idx q.initial (numOf q.start q.initial j)
abbrev addr (q : RoundData) (j : Nat) := rowAt q.plan q.idx q.start j
abbrev key (q : RoundData) (j : Nat) := keyOf q.plan q.idx q.start q.initial j
abbrev len (q : RoundData) := q.plan.rowBytes q.idx
abbrev post (q : RoundData) (M : Bytes) := QueriesPost q.plan q.idx q.cap q.start q.final q.w q.snd q.initial M
abbrev pt (q : RoundData) (j : Nat) := rootPowN q.initial q.r.D (q.pos j)
abbrev valAt (q : RoundData) (j : Nat) := q.w.values + 24 * j
abbrev ptAt (q : RoundData) (j : Nat) := q.w.points + 8 * j
abbrev firstRow (q : RoundData) (j : Nat) : Row (List UInt8) :=
  (q.pos j, leafOf q.plan q.idx q.start q.initial false q.snd.isSome j,
    chunks q.initial (q.addr j + q.len) (Plan.own q.r))
abbrev secondRow (q : RoundData) (j : Nat) : Row (List UInt8) :=
  (q.pos j, leafOf q.plan q.idx q.start q.initial true true j,
    chunks q.initial (q.addr j + q.len + 32 * Plan.own q.r) q.plan.ownFixed)

def rooms (q : RoundData) : List (Nat × Nat) :=
  [(q.w.values, 24 * q.r.t), (q.w.points, 8 * q.r.t), (q.w.drawn, 8 * q.r.t),
    (q.w.nodes, 40 * (q.r.t + 1))] ++
    match q.snd with | some f => [(f.nodes, 40 * (q.r.t + 1))] | none => []

def separate (q : RoundData) (a n : Nat) : Prop :=
  ∀ x ∈ q.rooms, a + n ≤ x.1 ∨ x.1 + x.2 ≤ a

abbrev P (q : RoundData) := (get64 q.initial (adr pool)).toNat

structure Setup (q : RoundData) : Prop where
  pos : 1 ≤ q.r.t
  count : q.r.t < 255
  lo : 1 ≤ q.r.D
  hi : q.r.D ≤ 27
  apart : Apart q.rooms
  fits : ∀ x ∈ q.rooms, heap + 128 ≤ x.1 ∧ x.1 + x.2 ≤ input
  table : ∀ b, b < 2 ^ q.r.k → Ok24 (q.w.table + 24 * b) ∧ heap + 128 ≤ q.w.table + 24 * b ∧
    canonAt q.initial (q.w.table + 24 * b) ∧ q.separate (q.w.table + 24 * b) 24
  last : q.idx + 1 = q.plan.rounds.length → ∀ j, j < 2 ^ q.plan.fin → Ok24 (q.final + 24 * j) ∧
    heap + 128 ≤ q.final + 24 * j ∧ canonAt q.initial (q.final + 24 * j) ∧ q.separate (q.final + 24 * j) 24
  start : input ≤ q.start
  cap : input ≤ q.cap
  pool : input ≤ q.P
  endStart : q.start + 2 ^ 40 ≤ 2 ^ 63
  endCap : q.cap + 2 ^ 40 ≤ 2 ^ 63
  endPool : q.P + 2 ^ 40 ≤ 2 ^ 63
  roots : ∀ j, j ≤ 27 → (get64 q.initial (adr (8 * j))).toNat < prime
  cap2 : ∀ f, q.snd = some f → f.cap + 32 * 2 ^ q.plan.fixed.cap ≤ 0x200000000
  shape : QueryShape q.plan q.idx q.snd

variable {q : RoundData} {j k : Nat} {f : Second} {M M' : Bytes}

theorem setup (h : q.pre) : Setup q := by
  obtain ⟨a,b,c,d,e,g,h,i,l,m,n,r,t,u,v,w,y⟩ := h
  refine ⟨a,b,c,d,e,g,fun b hb => ?_,i,l,m,n,r,t,u,v,?_,y⟩
  · obtain ⟨oa,ha,ca,sa⟩ := h b hb
    exact ⟨oa, ha, ca, fun x hx => (sa x hx).2⟩
  · intro f hf
    rw [hf] at w
    exact w

theorem vMem (q : RoundData) : (q.w.values, 24 * q.r.t) ∈ q.rooms := by simp [rooms]
theorem pMem (q : RoundData) : (q.w.points, 8 * q.r.t) ∈ q.rooms := by simp [rooms]
theorem dMem (q : RoundData) : (q.w.drawn, 8 * q.r.t) ∈ q.rooms := by simp [rooms]
theorem nMem (q : RoundData) : (q.w.nodes, 40 * (q.r.t + 1)) ∈ q.rooms := by simp [rooms]
theorem fMem (hf : q.snd = some f) : (f.nodes, 40 * (q.r.t + 1)) ∈ q.rooms := by simp [rooms, hf]

def Rng (a n : Nat) : Prop := heap + 128 ≤ a ∧ a + n ≤ input
theorem Rng.bound {a n : Nat} (h : Rng a n) : a + n ≤ 2 ^ 64 := Nat.le_trans h.2 (by decide)

theorem Setup.values (a : Setup q) : Rng q.w.values (24 * q.r.t) := a.fits _ q.vMem
theorem Setup.points (a : Setup q) : Rng q.w.points (8 * q.r.t) := a.fits _ q.pMem
theorem Setup.drawn (a : Setup q) : Rng q.w.drawn (8 * q.r.t) := a.fits _ q.dMem
theorem Setup.nodes (a : Setup q) : Rng q.w.nodes (40 * (q.r.t + 1)) := a.fits _ q.nMem
theorem Setup.nodes2 (a : Setup q) (hf : q.snd = some f) : Rng f.nodes (40 * (q.r.t + 1)) := a.fits _ (fMem hf)

theorem Setup.vOK (a : Setup q) (hj : j < q.r.t) : Ok24 (q.valAt j) :=
  ⟨Nat.le_trans (by decide : 0x300000000 ≤ heap + 128) (Nat.le_trans a.values.1 (Nat.le_add_right _ _)),
    by have := a.values.bound; unfold valAt; omega⟩

theorem Setup.vp (a : Setup q) : q.w.values + 24 * q.r.t ≤ q.w.points ∨ q.w.points + 8 * q.r.t ≤ q.w.values :=
  (List.pairwise_cons.mp a.apart).1 (q.w.points, 8 * q.r.t) List.mem_cons_self

theorem Setup.vd (a : Setup q) : q.w.values + 24 * q.r.t ≤ q.w.drawn ∨ q.w.drawn + 8 * q.r.t ≤ q.w.values :=
  (List.pairwise_cons.mp a.apart).1 (q.w.drawn, 8 * q.r.t) (by simp)

theorem Setup.pd (a : Setup q) : q.w.points + 8 * q.r.t ≤ q.w.drawn ∨ q.w.drawn + 8 * q.r.t ≤ q.w.points :=
  (List.pairwise_cons.mp (List.pairwise_cons.mp a.apart).2).1 (q.w.drawn, 8 * q.r.t) List.mem_cons_self

def Tree (q : RoundData) (N : Nat) : Prop := N = q.w.nodes ∨ ∃ f, q.snd = some f ∧ N = f.nodes

theorem Setup.tree {N : Nat} (a : Setup q) (hn : q.Tree N) :
    Rng N (40 * (q.r.t + 1)) ∧
    (q.w.values + 24 * q.r.t ≤ N ∨ N + 40 * (q.r.t + 1) ≤ q.w.values) ∧
    (q.w.points + 8 * q.r.t ≤ N ∨ N + 40 * (q.r.t + 1) ≤ q.w.points) ∧
    (q.w.drawn + 8 * q.r.t ≤ N ∨ N + 40 * (q.r.t + 1) ≤ q.w.drawn) := by
  have A := List.pairwise_cons.mp a.apart
  have B := List.pairwise_cons.mp A.2
  have C := List.pairwise_cons.mp B.2
  have hm : (N, 40 * (q.r.t + 1)) ∈
      ((q.w.nodes, 40 * (q.r.t + 1)) :: match q.snd with | some f => [(f.nodes, 40 * (q.r.t + 1))] | none => []) := by
    rcases hn with rfl | ⟨f, hf, rfl⟩
    · exact List.mem_cons_self
    · simp [hf]
  have hm' := List.mem_cons_of_mem (q.w.drawn, 8 * q.r.t) hm
  have hm'' := List.mem_cons_of_mem (q.w.points, 8 * q.r.t) hm'
  exact ⟨a.fits _ (List.mem_cons_of_mem _ hm''), A.1 _ hm'', B.1 _ hm', C.1 _ hm⟩

theorem Setup.twins (a : Setup q) (hf : q.snd = some f) :
    q.w.nodes + 40 * (q.r.t + 1) ≤ f.nodes ∨ f.nodes + 40 * (q.r.t + 1) ≤ q.w.nodes := by
  have A := List.pairwise_cons.mp a.apart
  have B := List.pairwise_cons.mp A.2
  have C := List.pairwise_cons.mp B.2
  exact (List.pairwise_cons.mp C.2).1 (f.nodes, 40 * (q.r.t + 1)) (by simp [hf])

theorem Setup.rng (a : Setup q) (hj : j < q.r.t) :
    input ≤ q.addr j ∧ q.addr j + q.len + q.plan.pathBytes q.idx ≤ 2 ^ 63 :=
  ⟨Nat.le_trans a.start (rowAt_ge _ _ _ _),
    Nat.le_trans (rows_fit _ _ _ _ a.count a.shape.width a.hi hj) a.endStart⟩

theorem Setup.place_lt (a : Setup q) (j : Nat) : placeOf q.plan q.idx q.initial j < 2 ^ 27 :=
  Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) a.hi)

theorem Setup.step (a : Setup q) : q.len + q.plan.pathBytes q.idx < 2 ^ 31 := by
  have h1 : q.len ≤ 24 * 2 ^ 26 := rowBytes_le _ _ a.shape.width
  have h2 := pathBytes_le q.plan q.idx a.hi
  omega

theorem Setup.own (a : Setup q) : Plan.own q.r ≤ 27 := by
  have := a.hi
  unfold Plan.own
  omega

theorem Setup.own2 (a : Setup q) (hf : q.snd = some f) : q.plan.ownFixed ≤ 27 := by
  have e := (a.shape.fixed f hf).1
  have h : (q.plan.rounds[q.idx]!).D ≤ 27 := a.hi
  rw [e] at h
  unfold Plan.ownFixed
  omega

end RoundData

namespace RoundData
variable {q : RoundData} {j k : Nat} {f : Second} {M M' : Bytes}

/-- The queries never write the input, the read-only data, or either
coefficient table. Their only working memory is the named scratch space. -/
def touched (q : RoundData) (z : UInt64) : Prop :=
  Within heap 32 z ∨ Within slices 32 z ∨ Within pool 8 z ∨ ∃ x ∈ q.rooms, Within x.1 x.2 z

abbrev Stable (q : RoundData) (M : Bytes) := Keeps q.initial M q.touched

theorem Stable.next (h : q.Stable M) (step : Keeps M M' q.touched) : q.Stable M' :=
  fun z hs hz => (step z hs hz).trans (h z hs hz)

theorem Stable.read (h : q.Stable M) (a : q.Setup) {x n : Nat}
    (hx : heap + 128 ≤ x) (hb : x + n ≤ 2 ^ 64) (sep : q.separate x n) :
    ∀ z, Within x n z → M z = q.initial z := by
  have hh : heap ≤ x := by omega
  refine kept_of h (.inl hh) hb ?_
  rintro z hz (hh | hs | hp | ⟨r,hr,hz'⟩)
  · exact within_apart (.inr (by omega)) hb (by decide) hz hh
  · exact within_apart (.inr (by unfold slices; omega)) hb (by decide) hz hs
  · exact within_apart (.inr (by unfold pool; omega)) hb (by decide) hz hp
  · exact within_apart (sep r hr) hb (Nat.le_trans (a.fits r hr).2 (by decide)) hz hz'

/-- Every input region starts after all query rooms, including the fixed
tree's nodes if present. -/
theorem Setup.separate_input (a : q.Setup) {x : Nat} (hx : input ≤ x) (n : Nat) :
    q.separate x n :=
  fun r hr => .inr (Nat.le_trans (a.fits r hr).2 hx)

#assert_std_axioms SolanaLift.LastProof.Query.RoundData.Setup.separate_input

theorem Stable.input (h : q.Stable M) (a : q.Setup) {x n : Nat}
    (hx : input ≤ x) (hb : x + n ≤ 2 ^ 64) :
    ∀ z, Within x n z → M z = q.initial z :=
  h.read a (Nat.le_trans (by decide) hx) hb (a.separate_input hx n)

theorem Stable.fixed (h : q.Stable M) (a : q.Setup) {x n : Nat} (hx : x + n ≤ 0x200000000) :
    ∀ z, Within x n z → M z = q.initial z := by
  have hb : x + n ≤ 2 ^ 64 := Nat.le_trans hx (by decide)
  refine kept_of h (.inr hx) hb ?_
  rintro z hz (hh | hs | hp | ⟨r,hr,hz'⟩)
  · exact within_apart (.inl (Nat.le_trans hx (by decide))) hb (by decide) hz hh
  · exact within_apart (.inl (Nat.le_trans hx (by decide))) hb (by decide) hz hs
  · exact within_apart (.inl (Nat.le_trans hx (by decide))) hb (by decide) hz hp
  · have := (a.fits r hr).1
    exact within_apart (.inl (Nat.le_trans hx (Nat.le_trans (by decide) this))) hb
      (Nat.le_trans (a.fits r hr).2 (by decide)) hz hz'

theorem Stable.coeff (h : q.Stable M) (a : q.Setup) {x : Nat}
    (hx : Ok24 x ∧ heap + 128 ≤ x ∧ canonAt q.initial x ∧ q.separate x 24) :
    canonAt M x ∧ elt M x = elt q.initial x :=
  have eq := h.read a hx.2.1 hx.1.2 hx.2.2.2
  ⟨canon_kept eq hx.1.2 hx.2.2.1, elt_kept_of eq hx.1.2⟩

theorem Stable.roots (h : q.Stable M) (a : q.Setup) (j : Nat) (hj : j ≤ 27) :
    get64 M (adr (8 * j)) = get64 q.initial (adr (8 * j)) :=
  get64_kept (h.fixed a (by omega)) (by omega)

theorem Stable.point (h : q.Stable M) (a : q.Setup) (x : Nat) :
    rootPowN M q.r.D x = rootPowN q.initial q.r.D x := by
  unfold rootPowN
  exact foldl_congr' _ _ _ _ fun j _ y => by rw [h.roots a _ (by have := a.hi; omega)]

theorem Stable.rows (h : q.Stable M) (a : q.Setup) (hj : j < q.r.t) :
    bytesAt M (adr (q.addr j)) q.len = rowBytesOf q.plan q.idx q.start q.initial j := by
  obtain ⟨start,last⟩ := a.rng hj
  exact bytesAt_kept (h.input a start (by omega)) (by omega)

theorem Stable.byte (h : q.Stable M) (a : q.Setup) (hj : j < q.r.t) :
    M (adr (q.start + j)) = q.initial (adr (q.start + j)) := by
  have := a.endStart
  have := a.count
  exact h.input a (x := q.start + j) (n := 1) (by have := a.start; omega) (by omega) _
    (by unfold Within; simp)

theorem Stable.chunks (h : q.Stable M) (a : q.Setup) {x n : Nat} (hx : LastProof.input ≤ x) (hb : x + 32 * n ≤ 2 ^ 64) :
    LastProof.chunks M x n = LastProof.chunks q.initial x n :=
  chunks_same (h.input a hx hb) hb

theorem Stable.export_frame (h : q.Stable M) : Keeps q.initial M fun z =>
    Within heap 32 z ∨ Within slices 32 z ∨ Within pool 8 z ∨ Within q.w.values (24 * q.r.t) z ∨
    Within q.w.points (8 * q.r.t) z ∨ Within q.w.drawn (8 * q.r.t) z ∨ Within q.w.nodes (40 * (q.r.t + 1)) z ∨
    ∃ f, q.snd = some f ∧ Within f.nodes (40 * (q.r.t + 1)) z := by
  intro z hs hn
  apply h z hs
  intro ht
  apply hn
  rcases ht with hh | hs | hp | ⟨x, hx, hz⟩
  · exact .inl hh
  · exact .inr (.inl hs)
  · exact .inr (.inr (.inl hp))
  · right; right; right
    simp only [rooms, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with (rfl | rfl | rfl | rfl) | other
    · exact .inl hz
    · exact .inr (.inl hz)
    · exact .inr (.inr (.inl hz))
    · exact .inr (.inr (.inr (.inl hz)))
    · cases he : q.snd with
      | none => rw [he] at other; cases other
      | some f =>
        rw [he] at other
        obtain rfl := List.mem_singleton.mp other
        exact .inr (.inr (.inr (.inr ⟨f, rfl, hz⟩)))

end RoundData

namespace RoundData
variable {q : RoundData} {j k N : Nat} {f : Second} {M M' M'' : Bytes}

/-- One iteration may update its own slots and the SHA descriptors. -/
def slot (q : RoundData) (j : Nat) (z : UInt64) : Prop :=
  Within slices 32 z ∨ Within (q.valAt j) 24 z ∨ Within (q.ptAt j) 8 z ∨
    ∃ N, q.Tree N ∧ Within (N + 40 * j) 40 z

abbrev Frame (q : RoundData) (j : Nat) (M M' : Bytes) := Keeps M M' (q.slot j)

theorem Frame.chain (h : q.Frame j M M') (k : q.Frame j M' M'') : q.Frame j M M'' :=
  fun z hs hz => (k z hs hz).trans (h z hs hz)

theorem Frame.next (h : q.Frame j M M') (a : q.Setup) (hj : j < q.r.t) (st : q.Stable M) : q.Stable M' := by
  apply st.next
  intro z hz hn
  apply h z hz
  rintro (hs | hv | hp | ⟨N,htree,hN⟩)
  · exact hn (.inr (.inl hs))
  · apply hn
    right; right; right
    exact ⟨_, q.vMem, within_in (by unfold valAt; omega) a.values.bound hv⟩
  · apply hn
    right; right; right
    exact ⟨_, q.pMem, within_in (by unfold ptAt; omega) a.points.bound hp⟩
  · apply hn
    right; right; right
    refine ⟨(N, 40 * (q.r.t + 1)), ?_, within_in (by dsimp; omega) (a.tree htree).1.bound hN⟩
    rcases htree with rfl | ⟨f,hf,rfl⟩
    · exact q.nMem
    · exact fMem hf

theorem Frame.read (h : q.Frame j M M') (a : q.Setup) (hj : j < q.r.t) {x n : Nat}
    (hx : heap ≤ x) (hb : x + n ≤ 2 ^ 64)
    (hs : x + n ≤ slices ∨ slices + 32 ≤ x)
    (hv : x + n ≤ q.valAt j ∨ q.valAt j + 24 ≤ x)
    (hp : x + n ≤ q.ptAt j ∨ q.ptAt j + 8 ≤ x)
    (ht : ∀ N, q.Tree N → x + n ≤ N + 40 * j ∨ N + 40 * j + 40 ≤ x) :
    ∀ z, Within x n z → M' z = M z := by
  refine kept_of h (.inl hx) hb ?_
  rintro z hz (h1 | h2 | h3 | ⟨N,hn,h4⟩)
  · exact within_apart hs hb (by decide) hz h1
  · exact within_apart hv hb (a.vOK hj).2 hz h2
  · exact within_apart hp hb (by have := a.points.bound; unfold ptAt; omega) hz h3
  · exact within_apart (ht _ hn) hb (by have := (a.tree hn).1.bound; omega) hz h4

theorem Frame.low (h : q.Frame j M M') (a : q.Setup) (hj : j < q.r.t) {x n : Nat}
    (hx : heap ≤ x) (hb : x + n ≤ heap + 128) (hs : x + n ≤ slices ∨ slices + 32 ≤ x) :
    ∀ z, Within x n z → M' z = M z :=
  h.read a hj hx (Nat.le_trans hb (by decide)) hs
    (.inl (Nat.le_trans hb (Nat.le_trans a.values.1 (Nat.le_add_right _ _))))
    (.inl (Nat.le_trans hb (Nat.le_trans a.points.1 (Nat.le_add_right _ _))))
    (fun N hn => .inl (Nat.le_trans hb (Nat.le_trans (a.tree hn).1.1 (Nat.le_add_right _ _))))

theorem Frame.drawn (h : q.Frame j M M') (a : q.Setup) (hj : j < q.r.t) (hk : k < q.r.t) :
    get64 M' (adr (q.w.drawn + 8 * k)) = get64 M (adr (q.w.drawn + 8 * k)) := by
  obtain ⟨lo,hi⟩ := a.drawn
  have hb : q.w.drawn + 8 * k + 8 ≤ 2 ^ 64 := by have := a.drawn.bound; omega
  refine get64_kept (h.read a hj (by omega) hb (by unfold slices; omega)
    (by have := a.vd; unfold valAt; omega) (by have := a.pd; unfold ptAt; omega) ?_) hb
  intro N hn
  have := (a.tree hn).2.2.2
  omega

theorem Frame.value (h : q.Frame j M M') (a : q.Setup) (hj : j < q.r.t) (hk : k < j) :
    ∀ z, Within (q.valAt k) 24 z → M' z = M z := by
  obtain ⟨lo,hi⟩ := a.values
  refine h.read a hj (by unfold valAt; omega) (a.vOK (by omega : k < q.r.t)).2
    (by unfold valAt slices; omega) (by unfold valAt; omega) (by have := a.vp; unfold valAt ptAt; omega) ?_
  intro N hn
  have := (a.tree hn).2.1
  unfold valAt
  omega

theorem Frame.point (h : q.Frame j M M') (a : q.Setup) (hj : j < q.r.t) (hk : k < j) :
    get64 M' (adr (q.ptAt k)) = get64 M (adr (q.ptAt k)) := by
  obtain ⟨lo,hi⟩ := a.points
  have hb : q.ptAt k + 8 ≤ 2 ^ 64 := by have := a.points.bound; unfold ptAt; omega
  refine get64_kept (h.read a hj (by unfold ptAt; omega) hb (by unfold ptAt slices; omega)
    (by have := a.vp; unfold valAt ptAt; omega) (by unfold ptAt; omega) ?_) hb
  intro N hn
  have := (a.tree hn).2.2.1
  unfold ptAt
  omega

theorem Setup.trees {N L : Nat} (a : q.Setup) (hn : q.Tree N) (hl : q.Tree L) :
    N = L ∨ N + 40 * (q.r.t + 1) ≤ L ∨ L + 40 * (q.r.t + 1) ≤ N := by
  rcases hn with rfl | ⟨f,hf,rfl⟩ <;> rcases hl with rfl | ⟨g,hg,rfl⟩
  · exact .inl rfl
  · exact .inr (a.twins hg)
  · exact .inr (Or.symm (a.twins hf))
  · rw [hf] at hg
    cases hg
    exact .inl rfl

theorem Frame.node (h : q.Frame j M M') (a : q.Setup) (hj : j < q.r.t) (hk : k < j) (hn : q.Tree N) :
    nodeAt M' N k = nodeAt M N k := by
  obtain ⟨hr,hv,hp,_⟩ := a.tree hn
  have h1 := hr.1
  have hb : N + 40 * k + 40 ≤ 2 ^ 64 := by have := hr.bound; omega
  refine nodeAt_kept (h.read a hj (by omega) hb (by unfold slices; omega)
    (by unfold valAt; omega) (by unfold ptAt; omega) ?_) hb
  intro L hl
  have := a.trees hn hl
  omega

end RoundData

namespace RoundData
variable {q : RoundData} {j N : Nat} {f : Second} {M : Bytes}

structure Registers (q : RoundData) (j : Nat) (s : St) : Prop where
  row : s.reg 6 = adr (q.addr j)
  index : s.reg 7 = adr j
  place : s.reg 8 = adr (q.pos j)
  key : s.reg 9 = adr (q.key j)

theorem Registers.after (r : q.Registers j s) (h : High s v) : q.Registers j v :=
  ⟨(h 6 (by decide)).trans r.row, (h 7 (by decide)).trans r.index,
    (h 8 (by decide)).trans r.place, (h 9 (by decide)).trans r.key⟩

theorem Setup.length (a : q.Setup) (e : q.idx = 0) : q.len = 256 := by
  have hk := a.shape.first e
  unfold len Plan.rowBytes
  rw [hk,e]
  rfl

theorem leaf (a : q.Setup) (hj : j < q.r.t) (st : q.Stable s.mem.byte) (r : q.Registers j s)
    (h : Exec fs D (qLeaf q.plan q.idx q.w q.snd) s n v) :
    High s v ∧ bytesAt v.mem.byte (adr (q.w.nodes + 40 * j + 8)) 32 = (q.firstRow j).2.1 ∧
    ∀ z, ¬ Within (q.w.nodes + 40 * j + 8) 32 z → ¬ Within slices 32 z → v.mem.byte z = s.mem.byte z := by
  obtain ⟨lo,hi⟩ := a.rng hj
  change _ ∧ _ = leafOf _ _ _ _ _ _ _ ∧ _
  cases e : q.snd with
  | none =>
    rw [e] at h
    have l := single h r.row r.index lo (by change q.addr j + q.len ≤ _; omega)
    refine ⟨l.high, ?_, l.frame⟩
    exact l.digest.trans (congrArg sha (st.rows a hj))
  | some f =>
    rw [e] at h
    have len := a.length (a.shape.fixed f e).1
    have l := halves (N := q.w.nodes) (a := 0) (b := 128) (k := 108)
      h r.row r.index (by decide) (by decide) (by decide) lo (by omega) (by omega)
    refine ⟨l.high, ?_, l.frame⟩
    rw [l.digest, bytesAt_sub _ _ q.len 0 108 (by omega), bytesAt_sub _ _ q.len 128 108 (by omega),
      st.rows a hj, List.drop_zero]
    rfl

theorem climb (F : Functions fs) (a : q.Setup) (hj : j < q.r.t) (st : q.Stable s.mem.byte)
    (r : q.Registers j s) (hn : q.Tree N) {L : List UInt8} {b offset : Nat}
    (h : Exec fs D (qClimb N b offset) u n v) (hu : High s u)
    (hash : bytesAt u.mem.byte (adr (N + 40 * j + 8)) 32 = L)
    (before : ∀ z, ¬ Within (N + 40 * j + 8) 32 z → ¬ Within slices 32 z → u.mem.byte z = s.mem.byte z)
    (hb : b ≤ 27) (ho : offset + 32 * b ≤ q.len + q.plan.pathBytes q.idx) :
    High s v ∧ nodeAt v.mem.byte N j =
      raised b (q.pos j, L, chunks q.initial (q.addr j + offset) b) ∧
      ∀ z, ¬ Within (N + 40 * j) 40 z → ¬ Within slices 32 z → v.mem.byte z = s.mem.byte z := by
  obtain ⟨lo,hi⟩ := a.rng hj
  obtain ⟨nlo,nhi⟩ := (a.tree hn).1
  have nbound := (a.tree hn).1.bound
  have frame (z : UInt64) (hz : ¬ Within (N + 40 * j) 40 z) (hs : ¬ Within slices 32 z) :=
    before z (fun h' => hz (within_in (by omega) (by omega) h')) hs
  have step : q.Frame j s.mem.byte u.mem.byte := fun z _ hz =>
    frame z (fun h' => hz (.inr (.inr (.inr ⟨_,hn,h'⟩)))) (fun h' => hz (.inl h'))
  have after := step.next a hj st
  have ru := r.after hu
  have hpos : q.pos j < 2 ^ 64 := Nat.lt_trans (a.place_lt _) (by decide)
  obtain ⟨high, node, keep⟩ := climb_row F h ru.row ru.index ru.place hpos hb (by have := a.step; omega)
    nlo (by omega) lo (by omega)
  rw [hash, after.chunks a (x := q.addr j + offset) (n := b) (by omega) (by omega)] at node
  refine ⟨hu.trans high, node, ?_⟩
  exact fun z hz hs => (keep z hz hs).trans (frame z hz hs)

theorem first (F : Functions fs) (a : q.Setup) (hj : j < q.r.t) (st : q.Stable s.mem.byte)
    (r : q.Registers j s) (h : Exec fs D (qLeaf q.plan q.idx q.w q.snd) s n u) {m : Nat}
    (hc : Exec fs D (qClimb q.w.nodes (Plan.own q.r) q.len) u m v) :
    High s v ∧ nodeAt v.mem.byte q.w.nodes j = raised (Plan.own q.r) (q.firstRow j) ∧
      q.Frame j s.mem.byte v.mem.byte := by
  obtain ⟨hu,hash,keep⟩ := leaf a hj st r h
  obtain ⟨high,node,fr⟩ := climb F a hj st r (.inl rfl) hc hu hash keep a.own
    (by unfold Plan.pathBytes; unfold RoundData.r; omega)
  exact ⟨high, node, fun z _ hz => fr z (fun h' => hz (.inr (.inr (.inr ⟨_,.inl rfl,h'⟩))))
    (fun h' => hz (.inl h'))⟩

theorem second (F : Functions fs) (a : q.Setup) (hj : j < q.r.t) (st : q.Stable s.mem.byte)
    (r : q.Registers j s) (h : Exec fs D (qSecond q.plan q.idx q.snd) s n v) :
    High s v ∧ nodeAt v.mem.byte q.w.nodes j = nodeAt s.mem.byte q.w.nodes j ∧
    (∀ f, q.snd = some f → nodeAt v.mem.byte f.nodes j = raised q.plan.ownFixed (q.secondRow j)) ∧
    q.Frame j s.mem.byte v.mem.byte := by
  cases e : q.snd with
  | none =>
    rw [e] at h
    obtain ⟨-,rfl⟩ := exec_ops h (fun k e => by cases e)
    exact ⟨fun _ _ => rfl, rfl, (fun _ he => by cases he), fun _ _ _ => rfl⟩
  | some f =>
    rw [e] at h
    obtain ⟨w,_,_,ha,hb,-⟩ := exec_seq h
    obtain ⟨lo,hi⟩ := a.rng hj
    have eq := (a.shape.fixed f e).1
    have len := a.length eq
    have l := halves ha r.row r.index (by decide) (by decide) (by decide) lo (by omega) (by omega)
    have hash : bytesAt w.mem.byte (adr (f.nodes + 40 * j + 8)) 32 = (q.secondRow j).2.1 := by
      rw [l.digest, bytesAt_sub _ _ q.len 108 20 (by omega), bytesAt_sub _ _ q.len 236 20 (by omega), st.rows a hj]
      rfl
    have ho : q.plan.rowBytes q.idx + 32 * Plan.own q.plan.rounds[q.idx]! + 32 * q.plan.ownFixed ≤
        q.len + q.plan.pathBytes q.idx := by
      unfold RoundData.len Plan.pathBytes
      rw [ite_eq_left eq]
      omega
    obtain ⟨high,node,fr⟩ := climb F a hj st r (.inr ⟨f,e,rfl⟩) hb l.high hash l.frame (a.own2 e) ho
    refine ⟨high, ?_, ?_, ?_⟩
    · have h1 := a.nodes.1
      have h2 := a.nodes.bound
      have h3 := (a.nodes2 e).bound
      have h4 := a.twins e
      refine nodeAt_kept (fun z hz => fr z ?_ ?_) (by omega)
      · exact within_apart (by omega) (by omega) (by omega) hz
      · exact within_apart (by unfold slices; omega) (by omega) (by decide) hz
    · intro g hg
      cases hg
      rw [← Nat.add_assoc] at node
      exact node
    · exact fun z _ hz => fr z (fun h' => hz (.inr (.inr (.inr ⟨_,.inr ⟨f,e,rfl⟩,h'⟩))))
        (fun h' => hz (.inl h'))

end RoundData

namespace RoundData
variable {q : RoundData} {j k N : Nat} {f : Second} {M M' : Bytes}

def Combo (q : RoundData) (j : Nat) (M : Bytes) : Prop :=
  canonAt M (q.valAt j) ∧ elt M (q.valAt j) =
    sumTo (fun b => CommRingOps.mul (symOf q.plan q.idx q.start q.initial j b)
      (elt q.initial (q.w.table + 24 * b))) (2 ^ q.r.k) ∧
  (q.idx = 0 → ∀ b, b < 2 ^ q.r.k → w32 (rowBytesOf q.plan q.idx q.start q.initial j) (4 * b) < prime) ∧
  (q.idx ≠ 0 → ∀ b, b < 2 ^ q.r.k → canonAt q.initial (q.addr j + 24 * b))

def Answer (q : RoundData) (j : Nat) (M : Bytes) : Prop :=
  canonAt M (q.valAt j) ∧ elt M (q.valAt j) =
    sumTo (fun b => CommRingOps.mul (symOf q.plan q.idx q.start q.initial j b)
      (elt q.initial (q.w.table + 24 * b))) (2 ^ q.r.k) ∧
  (q.idx = 0 → ∀ b, b < 2 ^ q.r.k → w32 (rowBytesOf q.plan q.idx q.start q.initial j) (4 * b) < prime) ∧
  (q.idx ≠ 0 → ∀ b, b < 2 ^ q.r.k → canonAt q.initial (q.addr j + 24 * b)) ∧
  (get64 M (adr (q.ptAt j))).toNat = q.pt j ∧
  (q.idx + 1 = q.plan.rounds.length → elt M (q.valAt j) =
    sumTo (fun b => CommRingOps.mul (elt q.initial (q.final + 24 * b))
      (ringPow (natToRing (q.pt j)) b)) (2 ^ q.plan.fin))

theorem Combo.move (h : q.Combo j M) (a : q.Setup) (hj : j < q.r.t)
    (hv : ∀ z, Within (q.valAt j) 24 z → M' z = M z) : q.Combo j M' :=
  ⟨canon_kept hv (a.vOK hj).2 h.1, (elt_kept_of hv (a.vOK hj).2).trans h.2.1, h.2.2⟩

theorem Answer.move (h : q.Answer j M) (a : q.Setup) (hj : j < q.r.t)
    (hv : ∀ z, Within (q.valAt j) 24 z → M' z = M z)
    (hp : get64 M' (adr (q.ptAt j)) = get64 M (adr (q.ptAt j))) : q.Answer j M' := by
  obtain ⟨can,elt',words,syms,pt',last'⟩ := h
  have ve := elt_kept_of hv (a.vOK hj).2
  exact ⟨canon_kept hv (a.vOK hj).2 can, ve.trans elt', words, syms,
    (congrArg UInt64.toNat hp).trans pt', fun hl => ve.trans (last' hl)⟩

theorem dot (F : Functions fs) (a : q.Setup) (hj : j < q.r.t) (st : q.Stable s.mem.byte)
    (r : q.Registers j s) (ctx : Context s) (h : Exec fs D (qDot q.plan q.idx q.w) s n v)
    (h1 : s.reg 1 = adr (q.valAt j)) (h2 : s.reg 2 = adr (q.addr j)) (h3 : s.reg 3 = adr q.w.table) :
    High s v ∧ q.Combo j v.mem.byte ∧ Keeps s.mem.byte v.mem.byte (Within (q.valAt j) 24) := by
  obtain ⟨lo,hi⟩ := a.rng hj
  by_cases e : q.idx = 0
  · have len := a.length e
    have hk := a.shape.first e
    have size : 2 ^ q.r.k = 64 := by unfold RoundData.r; rw [hk]
    have table (b) (hb : b < 64) := a.table b (by rw [size]; exact hb)
    rw [e] at h hk
    obtain ⟨high,words,can,eq,fr⟩ := base_dot F h ctx h1 h2 h3 hk (a.vOK hj)
      ⟨Nat.le_trans (by decide) lo,by omega⟩ (fun b hb => ⟨(table b hb).1,(st.coeff a (table b hb)).1⟩)
    have we (b) (hb : b < 64) : w32 (rowBytesOf q.plan q.idx q.start q.initial j) (4 * b) =
        wOf s.mem.byte (q.addr j) b := by
      rw [← st.rows a hj]
      exact w32_bytes _ _ _ _ (by omega)
    refine ⟨high, ⟨can, ?_, ?_, fun hn => absurd e hn⟩, fr⟩
    · rw [size, eq]
      exact sumTo_congr _ fun b hb => by
        rw [symOf, ite_eq_left e, we b hb, (st.coeff a (table b hb)).2]
    · rw [size]
      intro _ b hb
      rw [we b hb]; exact words b hb
  · have len : q.len = 24 * 2 ^ q.r.k := by
      unfold len Plan.rowBytes Plan.symbol
      rw [Nat.shiftLeft_eq, ite_eq_right e]; rfl
    have bound : 2 ^ q.r.k < 2 ^ 31 :=
      Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) a.shape.width) (by decide)
    have row (b) (hb : b < 2 ^ q.r.k) : Ok24 (q.addr j + 24 * b) :=
      ⟨Nat.le_trans (by decide) (Nat.le_trans lo (Nat.le_add_right _ _)), by omega⟩
    have keep (b) (hb : b < 2 ^ q.r.k) := st.input a
      (Nat.le_trans lo (Nat.le_add_right _ (24 * b))) (row b hb).2
    obtain ⟨high,syms,can,eq,fr⟩ := ext_dot F h ctx h1 r.row e bound (a.vOK hj) (by
      intro b hb
      have t := a.table b hb
      have sep : q.w.table + 24 * b + 24 ≤ q.w.values ∨
          q.w.values + 24 * q.r.t ≤ q.w.table + 24 * b := t.2.2.2 _ q.vMem
      have := a.values.2
      exact ⟨row b hb,t.1,(st.coeff a t).1, by unfold SepN valAt; omega, by unfold SepN valAt; omega⟩)
    refine ⟨high, ⟨can, ?_, fun he => absurd he e, ?_⟩, fr⟩
    · rw [eq]
      exact sumTo_congr _ fun b hb => by
        rw [symOf, ite_eq_right e, elt_kept_of (keep b hb) (row b hb).2, (st.coeff a (a.table b hb)).2]
    · exact fun _ b hb => canon_kept (fun z hz => (keep b hb z hz).symm) (row b hb).2 (syms b hb)

theorem finish (F : Functions fs) (a : q.Setup) (hj : j < q.r.t) (st : q.Stable s.mem.byte)
    (r : q.Registers j s) (ctx : Context s) (val : q.Combo j s.mem.byte)
    (h : Exec fs D (pointCode q.w q.r.D) s n u) {m : Nat}
    (hl : Exec fs D (qLast q.plan q.idx q.final q.w) u m v) :
    High s v ∧ q.Answer j v.mem.byte ∧ Keeps s.mem.byte v.mem.byte (Within (q.ptAt j) 8) := by
  have hx : q.pos j < 2 ^ q.r.D := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨high,ret,mem⟩ := point F h r.index r.place (by have := a.count; omega) hx a.lo a.hi
    (fun b hb => by rw [st.roots a b hb]; exact a.roots b hb)
  rw [st.point a (q.pos j)] at ret mem
  have fr : Keeps s.mem.byte u.mem.byte (Within (q.ptAt j) 8) := by
    intro z _ hz
    rw [mem]
    exact put64_out _ _ hz
  have fr' : q.Frame j s.mem.byte u.mem.byte := fun z hs hz => fr z hs (fun h' => hz (.inr (.inr (.inl h'))))
  have st' := fr'.next a hj st
  have hp : q.pt j < prime := powStep_lt _ _ _ _
  obtain ⟨hv,keep,eq⟩ := last F hl (ctx.after h rfl) ret (r.after high).index hp (a.vOK hj) (by
    intro end_
    obtain ⟨lo,hi⟩ := a.shape.last end_
    exact ⟨lo,hi,fun b hb => ⟨(a.last end_ b hb).1,(st'.coeff a (a.last end_ b hb)).1⟩⟩)
  have hb : q.ptAt j + 8 ≤ 2 ^ 64 := by have := a.points.bound; unfold ptAt; omega
  have ok := a.vOK hj
  have c : q.Combo j u.mem.byte := val.move a hj (kept_of fr (.inl ok.1) ok.2
    (fun _ hz => within_apart (by have := a.vp; unfold valAt ptAt; omega) ok.2 hb hz))
  have ans : q.Answer j u.mem.byte := by
    refine ⟨c.1,c.2.1,c.2.2.1,c.2.2.2,?_,?_⟩
    · unfold ptAt pt
      rw [mem, get64_put64, adr_toNat (Nat.lt_trans hp (by decide))]
    · intro end_
      exact (eq end_).trans (sumTo_congr _ fun b h' => by rw [(st'.coeff a (a.last end_ b h')).2])
  refine ⟨high.trans hv, ans.move a hj (fun z hz => keep z (within_stack hz (.inl ok.1) ok.2)) ?_,
    fun z hs hz => (keep z hs).trans (fr z hs hz)⟩
  exact get64_kept (fun z hz => keep z (within_stack hz
    (.inl (Nat.le_trans (by decide) (Nat.le_trans a.points.1 (Nat.le_add_right _ _)))) hb)) hb

end RoundData

theorem Context.high {c : Code} (a : Context s) (h : Exec fs D c s n u) (same : High s u) : Context u := by
  have rd : u.mem.rd = s.mem.rd := runs_rd h
  have reg := same 10 (by decide)
  refine ⟨?_, by rw [reg]; exact a.lo, by rw [reg]; exact a.hi⟩
  intro hr
  apply a.reject
  intro j hj
  have e := hr j hj
  rw [rd] at e
  exact e

namespace RoundData
variable {q : RoundData} {j k N : Nat} {f : Second} {M M' : Bytes}

structure Response (q : RoundData) (j : Nat) (M : Bytes) : Prop where
  answer : q.Answer j M
  node : nodeAt M q.w.nodes j = raised (Plan.own q.r) (q.firstRow j)
  node2 : ∀ f, q.snd = some f → nodeAt M f.nodes j = raised q.plan.ownFixed (q.secondRow j)

theorem Response.move (h : q.Response k M) (a : q.Setup) (hj : j < q.r.t) (hk : k < j)
    (fr : q.Frame j M M') : q.Response k M' :=
  ⟨h.answer.move a (by omega) (fr.value a hj hk) (fr.point a hj hk),
    (fr.node a hj hk (.inl rfl)).trans h.node,
    fun f hf => (fr.node a hj hk (.inr ⟨f,hf,rfl⟩)).trans (h.node2 f hf)⟩

def previous (q : RoundData) : Nat → Nat
  | 0 => 0
  | j + 1 => q.key j

structure Inv (q : RoundData) (j : Nat) (s : St) : Prop where
  ctx : Context s
  stable : q.Stable s.mem.byte
  digest : digestAt s.mem.byte = shaN ((q.r.t + 7) / 8) (digestAt q.initial)
  pooled : get64 s.mem.byte (adr pool) = adr q.P
  drawn : ∀ b, b < q.r.t →
    get64 s.mem.byte (adr (q.w.drawn + 8 * b)) = adr (placeOf q.plan q.idx q.initial b * 256 + b + 1)
  row : s.reg 6 = adr (q.addr j)
  index : s.reg 7 = adr j
  lastKey : s.reg 9 = adr (q.previous j)
  nums : ∀ k, k < j → numOf q.start q.initial k < q.r.t
  keys : ∀ k, k + 1 < j → q.key k < q.key (k + 1)
  answers : ∀ k, k < j → q.Response k s.mem.byte

theorem Inv.prev (h : q.Inv j s) (a : q.Setup) : q.previous j < 2 ^ 64 := by
  cases j with
  | zero => exact Nat.zero_lt_succ _
  | succ j =>
    have := a.count
    have := a.place_lt (numOf q.start q.initial j)
    have := h.nums j (by omega)
    change q.key j < 2 ^ 64
    unfold key keyOf
    omega

theorem Inv.next (h : q.Inv j s) (a : q.Setup) (hj : j < q.r.t) (ctx : Context v)
    (h6 : v.reg 6 = adr (q.addr (j + 1))) (h7 : v.reg 7 = adr (j + 1))
    (h9 : v.reg 9 = adr (q.key j)) (hn : numOf q.start q.initial j < q.r.t)
    (hk : q.previous j < q.key j) (ans : q.Response j v.mem.byte)
    (fr : q.Frame j s.mem.byte v.mem.byte) : q.Inv (j + 1) v := by
  refine ⟨ctx, fr.next a hj h.stable, ?_, ?_, ?_, h6, h7, h9, ?_, ?_, ?_⟩
  · exact (bytesAt_kept (a := heap) (n := 32)
      (fr.low a hj (by decide) (by decide) (by decide)) (by decide)).trans h.digest
  · exact (get64_kept (a := pool)
      (fr.low a hj (by decide) (by decide) (by decide)) (by decide)).trans h.pooled
  · exact fun b hb => (fr.drawn a hj hb).trans (h.drawn b hb)
  · intro k h'
    rcases Nat.lt_or_ge k j with hlt | hge
    · exact h.nums k hlt
    · rwa [show k = j by omega]
  · intro k h'
    rcases Nat.lt_or_ge (k + 1) j with hlt | hge
    · exact h.keys k hlt
    · rw [show j = k + 1 by omega] at hk
      exact hk
  · intro k h'
    rcases Nat.lt_or_ge k j with hlt | hge
    · exact (h.answers k hlt).move a hj hlt fr
    · rwa [show k = j by omega]

theorem preserve_node (a : q.Setup) (hj : j < q.r.t) (hn : q.Tree N)
    (fr : Keeps M M' (fun z => Within (q.valAt j) 24 z ∨ Within (q.ptAt j) 8 z)) :
    nodeAt M' N j = nodeAt M N j := by
  obtain ⟨rng,hv,hp,_⟩ := a.tree hn
  have h1 := rng.1
  have hb : N + 40 * j + 40 ≤ 2 ^ 64 := by have := rng.bound; omega
  refine nodeAt_kept (kept_of fr (.inl (by unfold heap at *; omega)) hb ?_) hb
  rintro z hz (h | h)
  · exact within_apart (by unfold valAt; omega) hb (a.vOK hj).2 hz h
  · exact within_apart (by unfold ptAt; omega) hb (by have := a.points.bound; unfold ptAt; omega) hz h

def args (w : Places) : List Insn :=
  [mov r1 r7, muli r1 24, const r0 (.ofNat w.values), add r1 r0, mov r2 r6, const r3 (.ofNat w.table)]

theorem arithmetic (F : Functions fs) (a : q.Setup) (hj : j < q.r.t) (st : q.Stable s.mem.byte)
    (r : q.Registers j s) (ctx : Context s) {x y : St} {n₁ n₂ n₃ : Nat}
    (ha : Exec fs D (.ops (args q.w)) s n x) (hd : Exec fs D (qDot q.plan q.idx q.w) x n₁ y)
    (hp : Exec fs D (pointCode q.w q.r.D) y n₂ u) (hl : Exec fs D (qLast q.plan q.idx q.final q.w) u n₃ v) :
    High s v ∧ q.Answer j v.mem.byte ∧
    Keeps s.mem.byte v.mem.byte (fun z => Within (q.valAt j) 24 z ∨ Within (q.ptAt j) 8 z) := by
  have reg : High s x ∧ x.mem = s.mem ∧ x.reg 1 = adr (q.valAt j) ∧
      x.reg 2 = adr (q.addr j) ∧ x.reg 3 = adr q.w.table := by
    obtain ⟨-,rfl⟩ := exec_ops ha (fun k e => by cases e)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro b hb
      rcases reg_hi b hb with rfl | rfl | rfl | rfl | rfl <;> unfold args <;> asm [muli_next]
    all_goals unfold args; asm [muli_next, r.index, result_addr, r.row, valAt]
  obtain ⟨high,mem,h1,h2,h3⟩ := reg
  have sx : q.Stable x.mem.byte := by rw [mem]; exact st
  have cx := ctx.high ha high
  obtain ⟨hi,combo,fr⟩ := dot F a hj sx (r.after high) cx hd h1 h2 h3
  have fr' : q.Frame j x.mem.byte y.mem.byte := fun z hs hz => fr z hs (fun h' => hz (.inr (.inl h')))
  obtain ⟨hu,ans,kept⟩ := finish F a hj (fr'.next a hj sx) (r.after (high.trans hi)) (cx.high hd hi) combo hp hl
  refine ⟨(high.trans hi).trans hu, ans, ?_⟩
  rw [← mem]
  exact fun z hs hz => (kept z hs (fun h' => hz (.inr h'))).trans (fr z hs (fun h' => hz (.inl h')))

set_option maxHeartbeats 1200000 in
theorem row (F : Functions fs) (a : q.Setup) (hj : j < q.r.t) (inv : q.Inv j s)
    (h : Exec fs D (qRow q.plan q.idx q.start q.final q.w q.snd) s n v) : q.Inv (j + 1) v := by
  obtain ⟨_,_,_,x1,y1,-⟩ := exec_seq h
  obtain ⟨_,_,_,x2,y2,-⟩ := exec_seq y1
  obtain ⟨_,_,_,x3,y3,-⟩ := exec_seq y2
  obtain ⟨_,_,_,x4,y4,-⟩ := exec_seq y3
  obtain ⟨d,_,_,x5,y5,-⟩ := exec_seq y4
  have xd : Exec fs D (decodeRow q.start q.w.drawn q.r.t) s _ d :=
    Exec.seq x1 (Exec.seq x2 (Exec.seq x3 (Exec.seq x4 x5)))
  obtain ⟨hn,hk,mem,rd,d7,d8,d9⟩ := decode xd inv.ctx.reject a.count inv.index inv.lastKey
    (inv.prev a) (inv.stable.byte a hj) inv.drawn a.place_lt
  have rd' : q.Registers j d := ⟨rd.trans inv.row,d7,d8,d9⟩
  have sd : q.Stable d.mem.byte := by rw [mem]; exact inv.stable
  obtain ⟨_,_,_,x6,y6,-⟩ := exec_seq y5
  obtain ⟨e,_,_,x7,y7,-⟩ := exec_seq y6
  obtain ⟨f,_,_,x8,y8,-⟩ := exec_seq y7
  obtain ⟨he,firstNode,fr⟩ := first F a hj sd rd' x6 x7
  obtain ⟨hf,keep,secNode,fr'⟩ := second F a hj (fr.next a hj sd) (rd'.after he) x8
  have rf := rd'.after (he.trans hf)
  have cf := (inv.ctx.after xd rfl).high (Exec.seq x6 (Exec.seq x7 x8)) (he.trans hf)
  obtain ⟨_,_,_,x9,y9,-⟩ := exec_seq y8
  obtain ⟨_,_,_,x10,y10,-⟩ := exec_seq y9
  obtain ⟨_,_,_,x11,y11,-⟩ := exec_seq y10
  obtain ⟨_,_,_,x12,y12,-⟩ := exec_seq y11
  obtain ⟨w,_,_,x13,x14,-⟩ := exec_seq y12
  obtain ⟨hw,ans,fr2⟩ := arithmetic F a hj ((fr.chain fr').next a hj sd) rf cf x9 x10 (Exec.seq x11 x12) x13
  have rw' := rf.after hw
  have cw := cf.high (Exec.seq x9 (Exec.seq x10 (Exec.seq x11 (Exec.seq x12 x13)))) hw
  have cv := cw.after x14 rfl
  have next : v.mem = w.mem ∧ v.reg 6 = adr (q.addr (j + 1)) ∧ v.reg 7 = adr (j + 1) ∧ v.reg 9 = adr (q.key j) := by
    obtain ⟨-,rfl⟩ := exec_ops x14 (fun k e => by cases e)
    refine ⟨by asm [], ?_, ?_, by asm [rw'.key]⟩
    · asm [rw'.row, sext_ofNat a.step]
      rw [adr_add]
      unfold addr rowAt
      rw [Nat.succ_mul, Nat.add_assoc]
    · asm [rw'.index]
      exact adr_add _ 1
  refine inv.next a hj cv next.2.1 next.2.2.1 next.2.2.2 hn hk ?_ ?_
  · rw [next.1]
    exact ⟨ans,(preserve_node a hj (.inl rfl) fr2).trans (keep.trans firstNode),
      fun g hg => (preserve_node a hj (.inr ⟨g,hg,rfl⟩) fr2).trans (secNode g hg)⟩
  · rw [next.1, ← mem]
    exact (fr.chain fr').chain (fun z hs hz => fr2 z hs
      (fun h' => hz (h'.elim (fun l => .inr (.inl l)) (fun r => .inr (.inr (.inl r))))))

end RoundData

namespace RoundData
variable {q : RoundData} {j N P : Nat} {f : Second} {M M' : Bytes}

abbrev draws (q : RoundData) := (List.range q.r.t).map (placeOf q.plan q.idx q.initial)

structure Common (q : RoundData) (P : Nat) (s : St) : Prop where
  ctx : Context s
  stable : q.Stable s.mem.byte
  digest : digestAt s.mem.byte = shaN ((q.r.t + 7) / 8) (digestAt q.initial)
  pooled : get64 s.mem.byte (adr pool) = adr P
  answers : ∀ k, k < q.r.t → q.Answer k s.mem.byte

def mergedFrame (q : RoundData) (N : Nat) (M M' : Bytes) :=
  Keeps M M' fun z => Within N (40 * (q.r.t + 1)) z ∨ Within slices 32 z ∨ Within pool 8 z

theorem mergedFrame.move (h : q.mergedFrame N M M') (a : q.Setup) (hn : q.Tree N)
    {x n : Nat} (lo : heap + 128 ≤ x) (hi : x + n ≤ 2 ^ 64)
    (sep : x + n ≤ N ∨ N + 40 * (q.r.t + 1) ≤ x) :
    ∀ z, Within x n z → M' z = M z := by
  refine kept_of h (.inl (Nat.le_trans (by decide) lo)) hi ?_
  rintro z hz (ht | hs | hp)
  · exact within_apart sep hi (a.tree hn).1.bound hz ht
  · exact within_apart (by unfold slices; omega) hi (by decide) hz hs
  · exact within_apart (by unfold pool; omega) hi (by decide) hz hp

theorem Common.after (a : q.Setup) (hn : q.Tree N) {P' : Nat} (h : q.Common P s)
    (ctx : Context v) (pool' : get64 v.mem.byte (adr pool) = adr P')
    (fr : q.mergedFrame N s.mem.byte v.mem.byte) : q.Common P' v := by
  obtain ⟨rng,hv,hp,_⟩ := a.tree hn
  refine ⟨ctx, h.stable.next ?_, ?_, pool', ?_⟩
  · intro z hs hz
    apply fr z hs
    rintro (ht | hsl | hpo)
    · apply hz
      right; right; right
      refine ⟨(N, 40 * (q.r.t + 1)), ?_, ht⟩
      rcases hn with rfl | ⟨f,hf,rfl⟩
      · exact q.nMem
      · exact fMem hf
    · exact hz (.inr (.inl hsl))
    · exact hz (.inr (.inr (.inl hpo)))
  · apply Eq.trans _ h.digest
    refine bytesAt_kept (a := heap) (n := 32) (kept_of fr (.inl (by decide)) (by decide) ?_) (by decide)
    rintro z hz (ht | hs | hp)
    · exact within_apart (.inl (Nat.le_trans (by decide) rng.1)) (by decide) rng.bound hz ht
    · exact within_apart (by decide) (by decide) (by decide) hz hs
    · exact within_apart (by decide) (by decide) (by decide) hz hp
  · intro j hj
    have bound : q.ptAt j + 8 ≤ 2 ^ 64 := by have := a.points.bound; unfold ptAt; omega
    refine (h.answers j hj).move a hj (fr.move a hn ?_ (a.vOK hj).2 ?_)
      (get64_kept (fr.move a hn ?_ bound ?_) bound)
    · exact Nat.le_trans a.values.1 (Nat.le_add_right _ _)
    · unfold valAt; omega
    · exact Nat.le_trans a.points.1 (Nat.le_add_right _ _)
    · unfold ptAt; omega

theorem common_merge (F : Functions fs) (a : q.Setup) (hn : q.Tree N)
    {C K m b : Nat} (h : Exec fs D (qMerge1 q.plan q.idx N m C) s n v)
    (st : q.Common P s) (hp : input ≤ P) (hb : P + 32 * (255 * 27) ≤ 2 ^ 64)
    (hwidth : m + K ≤ 27) (cap : C + 32 * 2 ^ K ≤ 0x200000000 ∨ input ≤ C ∧ C + 32 * 2 ^ K ≤ 2 ^ 64)
    (row : Nat → Row (List UInt8))
    (sorted : (List.range q.r.t).map (fun j => (row j).1) = q.draws.mergeSort)
    (nodes : ∀ j, j < q.r.t → (row j).2.2.length = b ∧ (row j).1 < 2 ^ (b + (m + K)) ∧
      nodeAt s.mem.byte N j = raised b (row j)) :
    ∃ used, used ≤ 255 * 27 ∧ opened node2 (chunks q.initial C (2 ^ K)) b m q.draws
      ((List.range q.r.t).map row) (chunks q.initial P used) = some [] ∧
      q.Common (P + 32 * used) v ∧ q.mergedFrame N s.mem.byte v.mem.byte := by
  obtain ⟨_,_,x,y,hx,h1,h2,h3,h4,mx,hf,hr,my⟩ := merge_call F h st.ctx (by omega)
  have ht := (a.tree hn).1
  have used : q.r.t * m ≤ 255 * 27 := Nat.mul_le_mul (Nat.le_of_lt a.count) (by omega)
  have caps : chunks x.mem.byte C (2 ^ K) = chunks q.initial C (2 ^ K) := by
    rw [mx]
    rcases cap with low | ⟨lo,hi⟩
    · exact chunks_same (st.stable.fixed a low) (Nat.le_trans low (by decide))
    · exact st.stable.chunks a lo hi
  obtain ⟨u,hu,op,pp,frame⟩ := merged (M := q.initial) (c := q.r.t) (P := P) (K := K) (b := b) (row := row)
    hx h1 h2 h3 h4 (by rw [mx]; exact st.pooled) hf hr a.pos ht.1
    (Nat.le_trans ht.2 hp) (by omega) (by omega) (cap.imp_right fun h' => ⟨Nat.le_trans ht.2 h'.1,h'.2⟩)
    caps (by rw [mx]; exact fun j hj => st.stable.chunks a hp (by omega)) sorted (by rw [mx]; exact nodes)
  have fr : q.mergedFrame N s.mem.byte v.mem.byte := by
    rw [my, ← mx]
    exact fun z hs hz => frame z hs (fun h' => hz (.inl h')) (fun h' => hz (.inr (.inl h')))
      (fun h' => hz (.inr (.inr h')))
  exact ⟨u,Nat.le_trans hu used,op,Common.after a hn st (st.ctx.after h rfl) (by rw [my]; exact pp) fr,fr⟩

theorem first_merge (F : Functions fs) (a : q.Setup) (inv : q.Inv q.r.t s)
    (h : Exec fs D (qMerge1 q.plan q.idx q.w.nodes q.r.m q.cap) s n v) :
    ∃ used, used ≤ 255 * 27 ∧ opened node2 (chunks q.initial q.cap (2 ^ q.r.cap)) (Plan.own q.r)
      q.r.m q.draws (rowsOf q.plan q.idx q.start q.initial false q.snd.isSome) (chunks q.initial q.P used) = some [] ∧
      q.Common (q.P + 32 * used) v ∧ q.mergedFrame q.w.nodes s.mem.byte v.mem.byte := by
  have dep : q.r.cap + q.r.m ≤ q.r.D := a.shape.depth
  have hi := a.hi
  have top : q.cap + 32 * 2 ^ q.r.cap ≤ 2 ^ 64 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : q.r.cap ≤ 27)
    have := a.endCap
    omega
  have st : q.Common q.P s := ⟨inv.ctx,inv.stable,inv.digest,inv.pooled,fun j hj => (inv.answers j hj).answer⟩
  refine common_merge (K := q.r.cap) (b := Plan.own q.r) F a (.inl rfl) h st a.pool (by have := a.endPool; omega)
    (by omega) (.inr ⟨a.cap,top⟩) q.firstRow ?_ ?_
  · exact places_sorted _ _ _ (by have := a.count; omega) inv.nums inv.keys
  · intro j hj
    refine ⟨chunks_length _ _ _, ?_, (inv.answers j hj).node⟩
    rw [show Plan.own q.r + (q.r.m + q.r.cap) = q.r.D by unfold Plan.own; omega]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem merges (F : Functions fs) (a : q.Setup) (inv : q.Inv q.r.t s)
    (h : Exec fs D (qMerges q.plan q.idx q.cap q.w q.snd) s n v) : q.post v.mem.byte := by
  have ep := a.endPool
  refine ⟨inv.nums,inv.keys,?_⟩
  cases e : q.snd with
  | none =>
    rw [e] at h
    obtain ⟨used,hu,op,after,_⟩ := first_merge F a inv h
    have frame := after.stable.export_frame
    rw [e] at op frame
    exact ⟨after.digest,⟨used,op,by rw [after.pooled, adr_toNat (by omega)]⟩,after.answers,frame⟩
  | some f =>
    rw [e] at h
    obtain ⟨x,_,_,h1,h2,_⟩ := exec_seq h
    obtain ⟨used,hu,op,after,fr⟩ := first_merge F a inv h1
    have dep : q.plan.fixed.cap + q.plan.fixed.m ≤ q.r.D := (a.shape.fixed f e).2
    have hi := a.hi
    have own : q.plan.ownFixed + (q.plan.fixed.m + q.plan.fixed.cap) = q.r.D := by
      have d : q.r.D = (q.plan.rounds[0]!).D := by unfold RoundData.r; rw [(a.shape.fixed f e).1]
      unfold Plan.ownFixed
      omega
    have sorted : (List.range q.r.t).map (fun j => (q.secondRow j).1) = q.draws.mergeSort :=
      places_sorted _ _ _ (by have := a.count; omega) inv.nums inv.keys
    have nodes (j) (hj : j < q.r.t) : (q.secondRow j).2.2.length = q.plan.ownFixed ∧
        (q.secondRow j).1 < 2 ^ (q.plan.ownFixed + (q.plan.fixed.m + q.plan.fixed.cap)) ∧
        nodeAt x.mem.byte f.nodes j = raised q.plan.ownFixed (q.secondRow j) := by
      refine ⟨chunks_length _ _ _, by rw [own]; exact Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
      have hb : f.nodes + 40 * j + 40 ≤ 2 ^ 64 := by have := (a.nodes2 e).bound; omega
      refine Eq.trans (nodeAt_kept (fr.move a (.inl rfl) ?_ hb ?_) hb) ((inv.answers j hj).node2 f e)
      · exact Nat.le_trans (a.nodes2 e).1 (Nat.le_add_right _ _)
      · have := a.twins e; omega
    obtain ⟨used',hu',op',final,_⟩ := common_merge F a (.inr ⟨f,e,rfl⟩) h2 after
      (Nat.le_trans a.pool (Nat.le_add_right _ _)) (by omega) (by omega) (.inl (a.cap2 f e)) q.secondRow sorted nodes
    have frame := final.stable.export_frame
    rw [e] at op frame
    refine ⟨final.digest,⟨used,op,used',op',?_⟩,final.answers,frame⟩
    rw [final.pooled, adr_toNat (by omega), Nat.add_assoc, Nat.mul_add]

end RoundData

namespace RoundData
variable {q : RoundData}

theorem loop (F : Functions fs) (a : q.Setup) (h : Exec fs D
    (.loop (qRow q.plan q.idx q.start q.final q.w q.snd) ⟨.ne,r7,.imm (Int32.ofNat q.r.t)⟩) s n v)
    (init : q.Inv 0 s) : q.Inv q.r.t v := by
  have ht := a.count
  have hp := a.pos
  refine every_loop (I := fun w => ∃ j, j < q.r.t ∧ q.Inv j w)
    (J := fun w => ∃ j, j < q.r.t ∧ q.Inv (j + 1) w)
    (Q := q.Inv q.r.t) ?_ ?_ ?_ D s n v h ⟨0, hp, init⟩
  · intro d x k y ex inv
    obtain ⟨j,hj,I⟩ := inv
    exact ⟨j,hj,row F a hj I ex⟩
  · intro w inv c
    obtain ⟨j,hj,I⟩ := inv
    rw [holds_ne_imm,I.index,sext_ofNat (by omega)] at c
    refine ⟨j + 1,Nat.lt_of_not_le fun hle => ?_,I⟩
    rw [show j + 1 = q.r.t by omega] at c
    simp at c
  · intro w inv c
    obtain ⟨j,hj,I⟩ := inv
    rw [holds_ne_imm,I.index,sext_ofNat (by omega)] at c
    have : adr (j + 1) = adr q.r.t := by simpa using c
    rw [show j + 1 = q.r.t from adr_inj (by omega) (by omega) this] at I
    exact I

theorem start_loop (a : q.Setup) (h : Exec fs D (.ops
    [const r6 (.ofNat (q.start + q.r.t)), movi r7 0, movi r9 0]) s n v)
    (ctx : Context s) {fp : UInt64} (inv : DrawInv q.initial q.r.D q.w.drawn q.r.t fp q.r.t s) :
    q.Inv 0 v := by
  have mem : v.mem = s.mem := by
    obtain ⟨-,rfl⟩ := exec_ops h (fun k e => by cases e)
    asm []
  refine ⟨ctx.after h rfl,?_,by rw [mem]; exact inv.dig,?_,by rw [mem]; exact inv.tab,?_,?_,?_,
    (fun k hk => absurd hk (Nat.not_lt_zero _)),(fun k hk => absurd hk (Nat.not_lt_zero _)),
    (fun k hk => absurd hk (Nat.not_lt_zero _))⟩
  · rw [mem]
    exact fun z hs hz => inv.frame z hs (fun h' => hz (.inl h')) (fun h' => hz (.inr (.inl h')))
      (fun h' => hz (.inr (.inr (.inr ⟨_,q.dMem,h'⟩))))
  · rw [mem]
    apply Eq.trans _ UInt64.ofNat_toNat.symm
    refine get64_kept (fun z hz => inv.frame z (within_stack hz (.inl (by decide)) (by decide)) ?_ ?_ ?_) (by decide)
    · exact within_apart (by decide) (by decide) (by decide) hz
    · exact within_apart (by decide) (by decide) (by decide) hz
    · exact within_apart (.inl (Nat.le_trans (by decide) a.drawn.1)) (by decide) a.drawn.bound hz
  all_goals
    obtain ⟨-,rfl⟩ := exec_ops h (fun k e => by cases e)
    asm [addr,rowAt,previous,Nat.zero_mul]
    try rfl

theorem run (F : Functions fs) (a : q.Setup)
    (h : Exec fs D (queriesF q.plan q.idx q.cap q.start q.final q.w q.snd) s n v)
    (mem : s.mem.byte = q.initial) (ctx : Context s) : q.post v.mem.byte := by
  rw [queriesF_eq] at h
  obtain ⟨_,_,_,x1,y1,-⟩ := exec_seq h
  obtain ⟨u,_,_,x2,y2,-⟩ := exec_seq y1
  obtain ⟨_,_,_,x3,y3,-⟩ := exec_seq y2
  obtain ⟨_,_,_,x4,x5,-⟩ := exec_seq y3
  have hd := draws_spec F.next (Exec.seq x1 x2) ⟨a.pos,a.count⟩ a.hi
    ⟨a.drawn.1,by have := a.drawn.2; unfold input at *; omega⟩
  rw [mem] at hd
  have initial := start_loop a x3 (ctx.after (Exec.seq x1 x2) rfl) hd
  exact merges F a (loop F a x4 initial) x5

end RoundData

theorem straight (p : Plan) (i cap at_ final : Nat) (w : Places) (second : Option Second) :
    (queriesF p i cap at_ final w second).straight = true := by
  rw [queriesF_eq]
  unfold qRow qLast qDot
  cases second <;> split <;> split <;> rfl

end Query

/-- The generated query call meets its complete contract. The proof follows
both loops, the fixed and variable Merkle trees and every row check. -/
theorem stepOk_queries (E : Env) {fs : List Code} (F : Query.Functions fs)
    (f i cap at_ final : Nat) (w : Places) (second : Option Second) :
    StepOk E fs (.queries f i cap at_ final w second) := by
  intro placed D s n v h ctx pre
  let q : Query.RoundData := ⟨E.p,i,cap,at_,final,w,second,s.mem.byte⟩
  have pos : fs[f]? = some (queriesF E.p i cap at_ final w second) := placed
  obtain ⟨d,m,t,body,eq,_,_⟩ := call_inv pos (Query.straight _ _ _ _ _ _ _) h
  have lo := ctx.2.1
  have hi := ctx.2.2
  have enter := fp_enter (s := s) (by omega)
  have a : Query.Context s.enter := by
    change (s.enter.reg 10).toNat = (s.reg fp).toNat + 4096 at enter
    exact ⟨ctx.1,by omega,by omega⟩
  change q.post v.mem.byte
  rw [eq]
  exact Query.RoundData.run F (Query.RoundData.setup (q := q) pre) body rfl a

/-- Little-endian encoding of the root words on the read-only segment.
Only offsets below 224 are inspected by the query routine. -/
def rootWordByte (z : UInt64) : UInt8 :=
  UInt8.ofNat (rootWord (z.toNat / 8) >>> (8 * (z.toNat % 8)))

/-- The table relation is inhabited, and is preserved by arbitrary changes to
bytes outside the 28 words. -/
theorem loadedRoots_of_bytes {M : Bytes} (h : ∀ z : UInt64, z.toNat < 224 → M z = rootWordByte z) :
    LoadedRoots M := by
  have words : (List.range 28).all (fun j =>
      decide ((get64 rootWordByte (adr (8 * j))).toNat = rootWord j)) = true := by decide +kernel
  intro j hj
  have he : get64 M (adr (8 * j)) = get64 rootWordByte (adr (8 * j)) :=
    get64_bytes (fun k hk => h _ (by rw [adr_toNat_add (by omega)]; omega))
  rw [he]
  exact of_decide_eq_true (List.all_eq_true.mp words j (List.mem_range.mpr (by omega)))

theorem rootWordByte_loaded : LoadedRoots rootWordByte :=
  loadedRoots_of_bytes (fun _ _ => rfl)

#assert_std_axioms SolanaLift.LastProof.loadedRoots_of_bytes SolanaLift.LastProof.rootWordByte_loaded

/-- With the mathematical root table in the input state, the point stored
for each accepted row is the power at its drawn place. All those powers
use the very same generator of order `2^D`. -/
theorem query_points {p : Plan} {i cap at_ final : Nat} {w : Places}
    {second : Option Second} {M M' : Bytes}
    (ok : QueriesPost p i cap at_ final w second M M')
    (roots : LoadedRoots M) (depth : (p.rounds[i]!).D ≤ 27) :
    let r := p.rounds[i]!
    (∀ n, rootWord r.D ^ n % prime = 1 ↔ 2 ^ r.D ∣ n) ∧
    ∀ j, j < r.t → (get64 M' (adr (w.points + 8 * j))).toNat =
      rootWord r.D ^ placeOf p i M (numOf at_ M j) % prime := by
  refine ⟨rootWord_order _ depth, ?_⟩
  intro j hj
  have pt := (ok.2.2.2.2.1 j hj).2.2.2.2.1
  exact pt.trans (rootPowN_power roots depth (Nat.mod_lt _ (Nat.two_pow_pos _)))

#assert_std_axioms SolanaLift.LastProof.stepOk_queries SolanaLift.LastProof.query_points

/-- A changed draw number that duplicates its predecessor cannot occur in
a successful query. The key must strictly increase even when two places agree. -/
#tooth tooth_duplicate_draw :
    ∀ {p : Plan} {i cap at_ final : Nat} {w : Places} {second : Option Second} {M M' : Bytes} {j : Nat},
      j + 1 < (p.rounds[i]!).t → numOf at_ M (j + 1) = numOf at_ M j →
      ¬ QueriesPost p i cap at_ final w second M M' := by
  intro p i cap at_ final w second M M' j hj eq bad
  have h := bad.2.1 j hj
  unfold keyOf at h
  rw [eq] at h
  exact Nat.lt_irrefl _ h

#assert_std_axioms SolanaLift.LastProof.tooth_duplicate_draw

end SolanaLift.LastProof
