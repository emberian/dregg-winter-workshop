-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.QueryArith
import Dsig.Tactics.StdAxioms

/-!
# `SolanaLift.LastProof.StepsQueries` — the contract of a round's rows

`stepOk_queries`: a run of `queriesF` that goes on, from a memory where `QueriesPre` holds, ends where `QueriesPost` holds. The function
draws the places from the transcript (`draws`), reads each row in the order of its place, hashes it to its leaf and climbs it by its own
siblings (`pathF_spec`), combines it by the table (`dotBaseF_spec`, or `canonF_spec` and `dotExtF_spec`), computes its point
(`rootPowerF_spec`), in the last round compares the combination with the last table at the point (`hornerBaseF_spec`), and then climbs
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

end SolanaLift.LastProof
