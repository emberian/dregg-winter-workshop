import Dsig.Verifier.BinPcsCTwiddle
import Dsig.Verifier.BinPcsCQuerySort

/-! # The compiled Merkle climb is `BinPcsVerify.climb`

At the model instance (`BinPcsCModel.instModel`) a digest is a byte string on the token's digest
list and a level of a climb lies on the word list as pairs (a node's heap index, its digest's
handle): `Rep ds L ws` says the words `ws` hold the level `L` with handles into `ds`.

* `climbGo_model`: one level of the compiled climb does what `BinPcsVerify.climb` does on the
  level the words hold and the siblings of opening `s` from the cursor: when `climb` gives the
  next level and the siblings left, `climbGo` pushes that level's pairs (its digests pushed on the
  digest list) and then the cursor at which those siblings start; when `climb` refuses, so does
  `climbGo`, pushing `stopW` last (`ClimbOut`);
* `climbAll_model`: the compiled climb of every level (`climbAllC`) does what `climbAll` does:
  the last level's first digest handle and the cursor at which the siblings left start, or a
  refusal (`AllOut`);
* `rootCheck_model`: the compiled root check (the leaves' order, the height-`0` case, the last
  index's bound, the heap indices `pushHeap`, the climb, every sibling used, the root's digest)
  keeps the evaluation's verdict exactly when `BinPcsVerify.rootFromOpening` of the leaves is the
  expected digest. -/

namespace Dsig.Verifier.BinPcsCClimb

set_option autoImplicit false

open Dsig.Verifier.BinPcsC
open Dsig.Verifier.BinPcsCModel
open Dsig.Verifier.BinPcsCLoops
open Dsig.Verifier.BinPcsCCols (toNat_small ofNat_add ofNat_mul)
open Dsig.Verifier.BinPcsCAlgebra (one_ne_zero_E)
open Dsig.Spine.BinPcsVerify
open Dsig.BinField Dsig.Piop CommRingOps
open Dsig.Emit.Duplex (Permutation)

/-! ## Levels on the word list -/

/-- The words `ws` hold the level `L`: per entry its heap index, then a handle of its digest in
`ds`. -/
def Rep (ds : List Bytes) : List (Nat × Bytes) → List UInt64 → Prop
  | [], ws => ws = []
  | (n, d) :: L, ws => ∃ h rest, ws = UInt64.ofNat n :: h :: rest ∧ h.toNat < ds.length ∧
      ds.getD h.toNat [] = d ∧ Rep ds L rest

theorem getD_append_left {α : Type} (l l' : List α) (d : α) (n : Nat) (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]

theorem getD_append_at {α : Type} (A l B : List α) (d : α) (j : Nat) (h : j < l.length) :
    (A ++ l ++ B).getD (A.length + j) d = l.getD j d := by
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]

theorem Rep.mono {ds : List Bytes} (X : List Bytes) : ∀ {L : List (Nat × Bytes)} {ws : List UInt64},
    Rep ds L ws → Rep (ds ++ X) L ws
  | [], _, h => h
  | (_, _) :: _, _, ⟨h, rest, e, hl, hd, hr⟩ =>
    ⟨h, rest, e, by rw [List.length_append]; omega, by rw [getD_append_left _ _ _ _ hl]; exact hd, Rep.mono X hr⟩

theorem Rep.length {ds : List Bytes} : ∀ {L : List (Nat × Bytes)} {ws : List UInt64},
    Rep ds L ws → ws.length = 2 * L.length
  | [], _, h => by rw [h]; rfl
  | (_, _) :: _, _, ⟨_, _, e, _, _, hr⟩ => by
    rw [e, List.length_cons, List.length_cons, hr.length, List.length_cons]; omega

theorem ofNat_lin (a b : Nat) : UInt64.ofNat a + 2 * UInt64.ofNat b = UInt64.ofNat (a + 2 * b) := by
  rw [show (2 : UInt64) = UInt64.ofNat 2 from rfl, ofNat_mul, ofNat_add]

theorem ofNat_p1 (a : Nat) : UInt64.ofNat a + 1 = UInt64.ofNat (a + 1) := ofNat_add a 1
theorem ofNat_p2 (a : Nat) : UInt64.ofNat a + 2 = UInt64.ofNat (a + 2) := ofNat_add a 2
theorem ofNat_p3 (a : Nat) : UInt64.ofNat a + 3 = UInt64.ofNat (a + 3) := ofNat_add a 3

theorem xor_ofNat {n : Nat} (h : n < 2 ^ 64) : UInt64.ofNat n ^^^ 1 = UInt64.ofNat (n ^^^ 1) := by
  apply UInt64.toNat_inj.1
  have h1 : n ^^^ 1 < 2 ^ 64 := Nat.xor_lt_two_pow h (by decide)
  rw [UInt64.toNat_xor, toNat_small h, toNat_small h1]; rfl

theorem shr_ofNat {n : Nat} (h : n < 2 ^ 64) : UInt64.ofNat n >>> 1 = UInt64.ofNat (n / 2) := by
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_shiftRight, toNat_small h, toNat_small (by omega)]
  show n >>> (1 % 64) = n / 2
  rw [Nat.shiftRight_eq_div_pow]

theorem sub_ofNat {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    UInt64.ofNat a - UInt64.ofNat b = UInt64.ofNat (a - b) := by
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [toNat_small ha, toNat_small (by omega)]; exact hb)),
    toNat_small ha, toNat_small (by omega), toNat_small (by omega)]

theorem and_ofNat {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n &&& 1 == 0) = (n % 2 == 0) := by
  have : (UInt64.ofNat n &&& 1).toNat = n % 2 := by
    rw [UInt64.toNat_and, toNat_small h]; exact Nat.and_one_is_mod n
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj, this]; rfl

theorem beq_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (UInt64.ofNat a == UInt64.ofNat b) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj, toNat_small ha, toNat_small hb]

theorem lt_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    UInt64.ofNat a < UInt64.ofNat b ↔ a < b := by
  rw [UInt64.lt_iff_toNat_lt, toNat_small ha, toNat_small hb]

/-! ## The model's climb, one entry at a time -/

theorem climb_pair [Permutation] (ms : MerkleSuite) (tree lvl half n m : Nat) (d e : Bytes)
    (rest : List (Nat × Bytes)) (sibs : List Bytes) (hm : m = n ^^^ 1) :
    climb ms tree lvl half ((n, d) :: (m, e) :: rest) sibs =
      (climb ms tree lvl half rest sibs).map fun (l, s) => ((n / 2, hashNode ms tree lvl (n / 2 - half) d e) :: l, s) := by
  simp only [climb, hm, beq_self_eq_true, ↓reduceIte]

/-- A node without its partner next climbs with the next sibling. -/
theorem climb_lone [Permutation] (ms : MerkleSuite) (tree lvl half n : Nat) (d : Bytes)
    (tl : List (Nat × Bytes)) (sibs : List Bytes) (hnp : ∀ m e rest, tl = (m, e) :: rest → m ≠ n ^^^ 1) :
    climb ms tree lvl half ((n, d) :: tl) sibs =
      match climbOne ms tree lvl half n d sibs with
      | some (x, s) => (climb ms tree lvl half tl s).map fun (l, s) => (x :: l, s)
      | none => none := by
  match tl with
  | [] =>
    simp only [climb]
    cases climbOne ms tree lvl half n d sibs with
    | none => rfl
    | some p => obtain ⟨x, s⟩ := p; rfl
  | (m, e) :: rest =>
    have hne := hnp m e rest rfl
    have : (m == n ^^^ 1) = false := by simpa using hne
    simp only [climb, this, Bool.false_eq_true, ↓reduceIte]
    cases climbOne ms tree lvl half n d sibs with
    | none => rfl
    | some p => obtain ⟨x, s⟩ := p; rfl

/-! ## The compiled climb at the model -/

variable [Permutation] (words : List Nat) (pf : Proof) (claims : List (List E × E))

local notation "W" => V words pf claims

theorem m_lenD (tk : Tok) : Ops.lenD (H := W) tk = UInt64.ofNat tk.ds.length := rfl

theorem m_node (tk : Tok) (tree lvl idx a b : UInt64) : Ops.node (H := W) tk tree lvl idx a b =
    { tk with ds := tk.ds ++ [hashNode (suiteW words) tree.toNat lvl.toNat idx.toNat (tk.ds.getD a.toNat [])
      (tk.ds.getD b.toNat [])] } := rfl

theorem m_sib (tk : Tok) (s j : UInt64) : Ops.sib (H := W) tk s j =
    { tk with ds := tk.ds ++ [(pf.openings.getD s.toNat default).sibs.getD j.toNat []] } := rfl

theorem m_refuse (tk : Tok) : refuse (H := W) tk = { tk with ok := false } := by
  show { tk with ok := tk.ok && decide ((one : E) = zero) } = _
  rw [decide_eq_false one_ne_zero_E, Bool.and_false]

/-- Opening `s`'s siblings. -/
abbrev sibsOf (s : Nat) : List Bytes := (pf.openings.getD s default).sibs

/-- What a level of the compiled climb leaves, from `tk`, for the model's result on a level of
`sz` entries: the next level's pairs and the cursor at which the siblings left start, or a
refusal with `stopW` pushed last. -/
def ClimbOut (sibs : List Bytes) (half sz : Nat) (tk tk' : Tok) : Option (List (Nat × Bytes) × List Bytes) → Prop
  | some (L', rest) => ∃ ws' ds' sc', tk' = { tk with ws := tk.ws ++ ws' ++ [UInt64.ofNat sc'], ds := tk.ds ++ ds' } ∧
      Rep (tk.ds ++ ds') L' ws' ∧ rest = sibs.drop sc' ∧ sc' ≤ sibs.length ∧
      (∀ e ∈ L', half ≤ e.1 ∧ e.1 < 2 ^ 64) ∧ L'.length ≤ sz ∧ ds'.length ≤ 2 * sz
  | none => ∃ ws' ds', tk' = { tk with ok := false, ws := tk.ws ++ ws' ++ [stopW], ds := tk.ds ++ ds' } ∧
      ws'.length ≤ 2 * sz ∧ ds'.length ≤ 2 * sz

/-- `climbGo` at the model, its arguments numbers. -/
abbrev cg (t0 : Tok) (tree lvl half lb s i n sc : Nat) (tk : Tok) : Tok :=
  climbGo (H := W) t0 (UInt64.ofNat tree) (UInt64.ofNat lvl) (UInt64.ofNat half) (UInt64.ofNat lb)
    (UInt64.ofNat s) (UInt64.ofNat (sibsOf pf s).length) (UInt64.ofNat i) (UInt64.ofNat n) (UInt64.ofNat sc) tk

theorem getW_at (t0 : Tok) (A l B : List UInt64) (hws : t0.ws = A ++ l ++ B) (j : Nat) (hj : j < l.length)
    (hb : t0.ws.length < 2 ^ 56) : Ops.getW (H := W) t0 (UInt64.ofNat (A.length + j)) = l.getD j 0 := by
  rw [m_getW, toNat_small (by rw [hws] at hb; simp at hb; omega), hws, getD_append_at _ _ _ _ _ hj]

/-- The token after a node's step: two digests pushed, then the parent's index and the handle
of the second on the word list. -/
def stepTok (tk : Tok) (sv hv : Bytes) (P : UInt64) : Tok :=
  { tk with ds := tk.ds ++ [sv, hv], ws := tk.ws ++ [P, UInt64.ofNat (tk.ds.length + 1)] }

/-- A lone node's step at the model: the sibling and the node pushed on the digest list, the
parent's index and the node's handle on the word list. -/
theorem sibNode (tk : Tok) (hl : tk.ds.length < 2 ^ 64) (b : Bool) (S J T L I P h : UInt64) :
    Ops.pushW (H := W) (Ops.pushW (H := W)
      (if b = true then Ops.node (H := W) (Ops.sib (H := W) tk S J) T L I h (Ops.lenD (H := W) tk)
       else Ops.node (H := W) (Ops.sib (H := W) tk S J) T L I (Ops.lenD (H := W) tk) h) P)
      (Ops.lenD (H := W) (Ops.sib (H := W) tk S J)) =
    stepTok tk ((pf.openings.getD S.toNat default).sibs.getD J.toNat [])
      (if b = true then hashNode (suiteW words) T.toNat L.toNat I.toNat
          ((tk.ds ++ [(pf.openings.getD S.toNat default).sibs.getD J.toNat []]).getD h.toNat [])
          ((pf.openings.getD S.toNat default).sibs.getD J.toNat [])
        else hashNode (suiteW words) T.toNat L.toNat I.toNat ((pf.openings.getD S.toNat default).sibs.getD J.toNat [])
          ((tk.ds ++ [(pf.openings.getD S.toNat default).sibs.getD J.toNat []]).getD h.toNat [])) P := by
  cases b <;> simp [stepTok, m_pushW, m_lenD, m_node, m_sib, Nat.mod_eq_of_lt hl, List.getD_eq_getElem?_getD]

/-- **A lone node** climbs with the next sibling, or refuses when none is left. -/
theorem lone_step (t0 : Tok) (tree lvl half lb s : Nat) (htree : tree < 2 ^ 64) (hlvl : lvl < 2 ^ 64)
    (hs : s < 2 ^ 64) (hns : (sibsOf pf s).length < 2 ^ 32)
    (n0 : Nat) (d : Bytes) (tl : List (Nat × Bytes)) (i sc : Nat) (A rest B : List UInt64) (h : UInt64) (tk : Tok)
    (hws : t0.ws = A ++ (UInt64.ofNat n0 :: h :: rest) ++ B) (hA : A.length = lb + 2 * i)
    (hhl : h.toNat < tk.ds.length) (hhd : tk.ds.getD h.toNat [] = d) (hrep : Rep tk.ds tl rest)
    (hn0 : 2 * half ≤ n0 ∧ n0 < 2 ^ 64) (ht0 : t0.ws.length < 2 ^ 56)
    (hds : tk.ds.length + 2 * (tl.length + 1) < 2 ^ 56) (hsc : sc ≤ (sibsOf pf s).length)
    (hnotpair : (decide (1 < UInt64.ofNat (tl.length + 1)) &&
      Ops.getW (H := W) t0 (UInt64.ofNat (A.length + 2)) == UInt64.ofNat (n0 ^^^ 1)) = false)
    (hnp : ∀ m e r, tl = (m, e) :: r → m ≠ n0 ^^^ 1)
    (IH : ∀ tk1 : Tok, tk1.ds.length + 2 * tl.length < 2 ^ 56 → sc + 1 ≤ (sibsOf pf s).length →
      Rep tk1.ds tl rest →
      ClimbOut (sibsOf pf s) half tl.length tk1 (cg words pf claims t0 tree lvl half lb s (i + 1) tl.length (sc + 1) tk1)
        (climb (suiteW words) tree lvl half tl ((sibsOf pf s).drop (sc + 1)))) :
    ClimbOut (sibsOf pf s) half (tl.length + 1) tk (cg words pf claims t0 tree lvl half lb s i (tl.length + 1) sc tk)
      (climb (suiteW words) tree lvl half ((n0, d) :: tl) ((sibsOf pf s).drop sc)) := by
  obtain ⟨hp, hsub⟩ := toNat_ofNat_succ_pred (n := tl.length) (by omega)
  unfold cg
  rw [climbGo]
  simp only [hp, ↓reduceDIte]
  have g0 := getW_at words pf claims t0 A _ B hws 0 (by simp) ht0
  have g1 := getW_at words pf claims t0 A _ B hws 1 (by simp) ht0
  rw [Nat.add_zero] at g0
  rw [ofNat_lin, ← hA, ofNat_p1, ofNat_p2, ofNat_p3, ofNat_p1, ofNat_p1, g0, g1]
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [xor_ofNat (by omega), hnotpair, shr_ofNat (by omega), sub_ofNat (by omega) (by omega), and_ofNat (by omega)]
  simp only [Bool.false_eq_true, ↓reduceDIte]
  rw [hsub]
  by_cases hlt : sc < (sibsOf pf s).length
  · rw [if_pos ((lt_ofNat (by omega) (by omega)).2 hlt), List.drop_eq_getElem_cons hlt,
      climb_lone _ _ _ _ _ _ _ _ hnp]
    simp only [climbOne]
    rw [sibNode words pf claims tk (by omega)]
    have hsv : (pf.openings.getD (UInt64.ofNat s).toNat default).sibs.getD (UInt64.ofNat sc).toNat [] =
        (sibsOf pf s)[sc] := by
      rw [toNat_small (by omega), toNat_small (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    have hd1 : (tk.ds ++ [(sibsOf pf s)[sc]]).getD h.toNat [] = d := by rw [getD_append_left _ _ _ _ hhl, hhd]
    rw [hsv, hd1, toNat_small htree, toNat_small hlvl, toNat_small (by omega)]
    generalize hHV : (if (n0 % 2 == 0) = true then hashNode (suiteW words) tree lvl (n0 / 2 - half) d (sibsOf pf s)[sc]
      else hashNode (suiteW words) tree lvl (n0 / 2 - half) (sibsOf pf s)[sc] d) = hv
    generalize hSV : (sibsOf pf s)[sc] = sv
    have hI := IH (stepTok tk sv hv (UInt64.ofNat (n0 / 2))) (by simp [stepTok]; omega) (by omega) (hrep.mono _)
    unfold cg at hI
    cases hc : climb (suiteW words) tree lvl half tl (List.drop (sc + 1) (sibsOf pf s)) with
    | none =>
      rw [hc] at hI
      obtain ⟨ws', ds', he, hwl, hdl⟩ := hI
      exact ⟨[UInt64.ofNat (n0 / 2), UInt64.ofNat (tk.ds.length + 1)] ++ ws', [sv, hv] ++ ds', by rw [he]; simp [stepTok],
        by simp; omega, by simp; omega⟩
    | some p =>
      obtain ⟨L', r'⟩ := p
      rw [hc] at hI
      obtain ⟨ws', ds', sc', he, hrep', hr', hsc', hL', hlen', hdl'⟩ := hI
      refine ⟨[UInt64.ofNat (n0 / 2), UInt64.ofNat (tk.ds.length + 1)] ++ ws', [sv, hv] ++ ds', sc', by rw [he]; simp [stepTok],
        ⟨UInt64.ofNat (tk.ds.length + 1), ws', rfl, ?_, ?_, ?_⟩, hr', hsc', ?_, ?_, ?_⟩
      · rw [toNat_small (by omega)]; simp
      · rw [toNat_small (by omega)]; simp
      · simpa [stepTok, List.append_assoc] using hrep'
      · intro e he'
        rcases List.mem_cons.1 he' with rfl | he'
        · exact ⟨by omega, by omega⟩
        · exact hL' e he'
      · simp; omega
      · simp; omega
  · have hsc' : sc = (sibsOf pf s).length := by omega
    have hn : ¬ UInt64.ofNat sc < UInt64.ofNat (sibsOf pf s).length := fun h' => hlt ((lt_ofNat (by omega) (by omega)).1 h')
    simp only [hn, ↓reduceIte]
    rw [m_pushW, m_refuse]
    rw [hsc', List.drop_length, climb_lone _ _ _ _ _ _ _ _ hnp]
    exact ⟨[], [], by simp, by simp, by simp⟩

/-- The token after a pair's step: the parent's digest pushed, then its index and handle. -/
def pairTok (tk : Tok) (hv : Bytes) (P : UInt64) : Tok :=
  { tk with ds := tk.ds ++ [hv], ws := tk.ws ++ [P, UInt64.ofNat tk.ds.length] }

theorem pairNode (tk : Tok) (T L I P a b : UInt64) :
    Ops.pushW (H := W) (Ops.pushW (H := W) (Ops.node (H := W) tk T L I a b) P) (Ops.lenD (H := W) tk) =
      pairTok tk (hashNode (suiteW words) T.toNat L.toNat I.toNat (tk.ds.getD a.toNat []) (tk.ds.getD b.toNat [])) P := by
  simp [pairTok, m_pushW, m_node, m_lenD]

/-- **A node with its partner** climbs with it. -/
theorem pair_step (t0 : Tok) (tree lvl half lb s : Nat) (htree : tree < 2 ^ 64) (hlvl : lvl < 2 ^ 64)
    (n0 m : Nat) (d e : Bytes) (rest : List (Nat × Bytes)) (i sc : Nat) (A wr B : List UInt64) (h h' : UInt64)
    (tk : Tok) (hws : t0.ws = A ++ (UInt64.ofNat n0 :: h :: UInt64.ofNat m :: h' :: wr) ++ B)
    (hA : A.length = lb + 2 * i) (hhd : tk.ds.getD h.toNat [] = d)
    (hhd' : tk.ds.getD h'.toNat [] = e) (hrep : Rep tk.ds rest wr)
    (hn0 : 2 * half ≤ n0 ∧ n0 < 2 ^ 64) (hm : m = n0 ^^^ 1) (ht0 : t0.ws.length < 2 ^ 56)
    (hds : tk.ds.length + 2 * (rest.length + 2) < 2 ^ 56)
    (IH : ∀ tk1 : Tok, tk1.ds.length + 2 * rest.length < 2 ^ 56 → Rep tk1.ds rest wr →
      ClimbOut (sibsOf pf s) half rest.length tk1 (cg words pf claims t0 tree lvl half lb s (i + 2) rest.length sc tk1)
        (climb (suiteW words) tree lvl half rest ((sibsOf pf s).drop sc))) :
    ClimbOut (sibsOf pf s) half (rest.length + 2) tk (cg words pf claims t0 tree lvl half lb s i (rest.length + 2) sc tk)
      (climb (suiteW words) tree lvl half ((n0, d) :: (m, e) :: rest) ((sibsOf pf s).drop sc)) := by
  have hp : (0 : UInt64) < UInt64.ofNat (rest.length + 2) :=
    UInt64.lt_iff_toNat_lt.2 (by rw [toNat_small (by omega)]; simp)
  have hm64 : m < 2 ^ 64 := by rw [hm]; exact Nat.xor_lt_two_pow (by omega) (by decide)
  unfold cg
  rw [climbGo]
  simp only [hp, ↓reduceDIte]
  have g0 := getW_at words pf claims t0 A _ B hws 0 (by simp) ht0
  have g1 := getW_at words pf claims t0 A _ B hws 1 (by simp) ht0
  have g2 := getW_at words pf claims t0 A _ B hws 2 (by simp) ht0
  have g3 := getW_at words pf claims t0 A _ B hws 3 (by simp) ht0
  rw [Nat.add_zero] at g0
  rw [ofNat_lin, ← hA, ofNat_p1, ofNat_p2, ofNat_p3, g0, g1, g2, g3]
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have hc : (decide (1 < UInt64.ofNat (rest.length + 2)) && UInt64.ofNat m == UInt64.ofNat n0 ^^^ 1) = true := by
    rw [xor_ofNat (by omega), ← hm, beq_self_eq_true, Bool.and_true, decide_eq_true_eq]
    exact UInt64.lt_iff_toNat_lt.2 (by rw [toNat_small (by omega)]; simp)
  simp only [hc, ↓reduceDIte]
  have hs2 : UInt64.ofNat (rest.length + 2) - 2 = UInt64.ofNat rest.length := by
    rw [show (2 : UInt64) = UInt64.ofNat 2 from rfl, sub_ofNat (by omega) (by omega), Nat.add_sub_cancel]
  rw [shr_ofNat (by omega), sub_ofNat (by omega) (by omega), ofNat_p2, hs2, pairNode, toNat_small htree, toNat_small hlvl,
    toNat_small (by omega), hhd, hhd', climb_pair (hm := hm)]
  generalize hHV : hashNode (suiteW words) tree lvl (n0 / 2 - half) d e = hv
  have hI := IH (pairTok tk hv (UInt64.ofNat (n0 / 2))) (by simp [pairTok]; omega) (hrep.mono _)
  unfold cg at hI
  cases hc : climb (suiteW words) tree lvl half rest (List.drop sc (sibsOf pf s)) with
  | none =>
    rw [hc] at hI
    obtain ⟨ws', ds', he, hwl, hdl⟩ := hI
    exact ⟨[UInt64.ofNat (n0 / 2), UInt64.ofNat tk.ds.length] ++ ws', [hv] ++ ds', by rw [he]; simp [pairTok],
      by simp; omega, by simp; omega⟩
  | some p =>
    obtain ⟨L', r'⟩ := p
    rw [hc] at hI
    obtain ⟨ws', ds', sc', he, hrep', hr', hsc', hL', hlen', hdl'⟩ := hI
    refine ⟨[UInt64.ofNat (n0 / 2), UInt64.ofNat tk.ds.length] ++ ws', [hv] ++ ds', sc', by rw [he]; simp [pairTok],
      ⟨UInt64.ofNat tk.ds.length, ws', rfl, ?_, ?_, ?_⟩, hr', hsc', ?_, ?_, ?_⟩
    · rw [toNat_small (by omega)]; simp
    · rw [toNat_small (by omega)]; simp
    · simpa [pairTok, List.append_assoc] using hrep'
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨by omega, by omega⟩
      · exact hL' x hx
    · simp; omega
    · simp; omega

/-- **One level of the compiled climb is `BinPcsVerify.climb`**: on the level `L` that the words
`wsL` hold from pair `i` of the level at `lb`, with the siblings of opening `s` from the cursor
`sc`, `climbGo` leaves what `ClimbOut` says of `climb`'s result: the next level and the cursor
after the siblings used, or a refusal. The level's entries are heap indices of nodes at least
twice `half` (`climbAll`'s at every level of an opening `rootFromOpening` takes). -/
theorem climbGo_model (t0 : Tok) (tree lvl half lb s : Nat) (htree : tree < 2 ^ 64) (hlvl : lvl < 2 ^ 64)
    (hs : s < 2 ^ 64) (hns : (sibsOf pf s).length < 2 ^ 32) (ht0 : t0.ws.length < 2 ^ 56) :
    ∀ (L : List (Nat × Bytes)) (i sc : Nat) (A wsL B : List UInt64) (tk : Tok),
      t0.ws = A ++ wsL ++ B → A.length = lb + 2 * i → Rep tk.ds L wsL →
      (∀ e ∈ L, 2 * half ≤ e.1 ∧ e.1 < 2 ^ 64) → tk.ds.length + 2 * L.length < 2 ^ 56 →
      sc ≤ (sibsOf pf s).length →
      ClimbOut (sibsOf pf s) half L.length tk (cg words pf claims t0 tree lvl half lb s i L.length sc tk)
        (climb (suiteW words) tree lvl half L ((sibsOf pf s).drop sc))
  | [], i, sc, A, wsL, B, tk, _, _, _, _, _, hsc => by
    unfold cg
    rw [climbGo]
    simp only [List.length_nil, not_lt_zero', ↓reduceDIte, climb]
    exact ⟨[], [], sc, by simp [m_pushW], rfl, rfl, hsc, by simp, by simp, by simp⟩
  | [(n0, d)], i, sc, A, wsL, B, tk, hws, hA, hR, hL, hds, hsc => by
    obtain ⟨h, rest, he, hhl, hhd, hrep⟩ := hR
    have hr0 : rest = [] := hrep
    subst hr0 he
    have hn0 := hL (n0, d) (by simp)
    exact lone_step words pf claims t0 tree lvl half lb s htree hlvl hs hns n0 d [] i sc A [] B h tk hws hA hhl hhd
      rfl hn0 ht0 hds hsc rfl (fun _ _ _ h => nomatch h)
      (fun tk1 h1 h2 h3 => climbGo_model t0 tree lvl half lb s htree hlvl hs hns ht0 [] (i + 1) (sc + 1)
        (A ++ [UInt64.ofNat n0, h]) [] B tk1 (by rw [hws]; simp) (by simp; omega) h3 (by simp) h1 h2)
  | (n0, d) :: (m, e) :: rest, i, sc, A, wsL, B, tk, hws, hA, hR, hL, hds, hsc => by
    obtain ⟨h, wr1, he, hhl, hhd, hrep1⟩ := hR
    obtain ⟨h', wr, he', _, hhd', hrep⟩ := hrep1
    subst he he'
    have hn0 := hL (n0, d) (by simp)
    have hL' : ∀ x ∈ (m, e) :: rest, 2 * half ≤ x.1 ∧ x.1 < 2 ^ 64 := fun x hx => hL x (List.mem_cons_of_mem _ hx)
    by_cases hm : m = n0 ^^^ 1
    · exact pair_step words pf claims t0 tree lvl half lb s htree hlvl n0 m d e rest i sc A wr B h h' tk hws hA hhd
        hhd' hrep hn0 hm ht0 hds
        (fun tk1 h1 h2 => climbGo_model t0 tree lvl half lb s htree hlvl hs hns ht0 rest (i + 2) sc
          (A ++ [UInt64.ofNat n0, h, UInt64.ofNat m, h']) wr B tk1 (by rw [hws]; simp) (by simp; omega) h2
          (fun x hx => hL' x (List.mem_cons_of_mem _ hx)) h1 hsc)
    · have hm64 := (hL' (m, e) (by simp)).2
      have g2 := getW_at words pf claims t0 A _ B hws 2 (by simp) ht0
      exact lone_step words pf claims t0 tree lvl half lb s htree hlvl hs hns n0 d ((m, e) :: rest) i sc A
        (UInt64.ofNat m :: h' :: wr) B h tk hws hA hhl hhd ⟨h', wr, rfl, by assumption, hhd', hrep⟩ hn0 ht0 hds hsc
        (by
          rw [g2]
          simp only [List.getD_cons_succ, List.getD_cons_zero]
          rw [beq_ofNat (by omega) (Nat.xor_lt_two_pow (by omega) (by decide))]
          simp [hm])
        (fun m' e' r' h'' => by simp at h''; rw [← h''.1.1]; exact hm)
        (fun tk1 h1 h2 h3 => climbGo_model t0 tree lvl half lb s htree hlvl hs hns ht0 ((m, e) :: rest) (i + 1) (sc + 1)
          (A ++ [UInt64.ofNat n0, h]) (UInt64.ofNat m :: h' :: wr) B tk1 (by rw [hws]; simp) (by simp; omega) h3 hL'
          h1 h2)

/-- The model's climb of a level with an entry gives a level with an entry. -/
theorem climb_ne_nil (ms : MerkleSuite) (tree lvl half : Nat) (L : List (Nat × Bytes)) (sibs : List Bytes)
    (L' : List (Nat × Bytes)) (r : List Bytes) (hL : L ≠ []) (h : climb ms tree lvl half L sibs = some (L', r)) :
    L' ≠ [] := by
  match L, hL with
  | (n, d) :: tl, _ =>
    by_cases hp : ∃ m e rest, tl = (m, e) :: rest ∧ m = n ^^^ 1
    · obtain ⟨m, e, rest, rfl, hm⟩ := hp
      rw [climb_pair (hm := hm)] at h
      cases hc : climb ms tree lvl half rest sibs with
      | none => rw [hc] at h; cases h
      | some p => rw [hc] at h; simp at h; rw [← h.1]; simp
    · rw [climb_lone (hnp := fun m e rest he hm => hp ⟨m, e, rest, he, hm⟩)] at h
      cases hc : climbOne ms tree lvl half n d sibs with
      | none => rw [hc] at h; cases h
      | some p =>
        obtain ⟨x, s'⟩ := p
        rw [hc] at h
        cases hc' : climb ms tree lvl half tl s' with
        | none => simp [hc'] at h
        | some q => simp [hc'] at h; rw [← h.1]; simp

omit [Permutation] in
theorem shl_ofNat {r : Nat} (h : r < 64) : (1 : UInt64) <<< UInt64.ofNat r = UInt64.ofNat (2 ^ r) := by
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_shiftLeft, toNat_small (by omega), toNat_small (Nat.pow_lt_pow_right (by decide) h),
    Nat.mod_eq_of_lt h, UInt64.toNat_one, Nat.one_shiftLeft]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)

/-- What the compiled climb of every level leaves, from `tk`, for `climbAll`'s result: the last
level's first digest handle and the cursor at which the siblings left start, or a refusal with
`stopW` pushed last. -/
def AllOut (sibs : List Bytes) (bnd : Nat) (tk tk' : Tok) : Option (List (Nat × Bytes) × List Bytes) → Prop
  | some (L', rest) => ∃ (ws' : List UInt64) (ds' : List Bytes) (hd : UInt64) (sc' : Nat),
      tk' = { tk with ws := tk.ws ++ ws' ++ [hd, UInt64.ofNat sc'], ds := tk.ds ++ ds' } ∧
      (tk.ds ++ ds').getD hd.toNat [] = (L'.headD (0, [])).2 ∧ rest = sibs.drop sc' ∧ sc' ≤ sibs.length ∧
      ws'.length + 2 < bnd ∧ ds'.length < bnd
  | none => ∃ ws' ds', tk' = { tk with ok := false, ws := tk.ws ++ ws' ++ [stopW], ds := tk.ds ++ ds' } ∧
      ws'.length + 1 < bnd ∧ ds'.length < bnd

/-- **The compiled climb of `rem` levels is `BinPcsVerify.climbAll`**, from a level of up to
`2^24` entries whose heap indices are at least `2^rem` (the leaves' at height `rem`). -/
theorem climbAll_model (tree s : Nat) (htree : tree < 2 ^ 64) (hs : s < 2 ^ 64)
    (hns : (sibsOf pf s).length < 2 ^ 32) :
    ∀ (rem lvl : Nat) (L : List (Nat × Bytes)) (sc : Nat) (A wsL B : List UInt64) (tk : Tok),
      tk.ws = A ++ wsL ++ B → Rep tk.ds L wsL → L ≠ [] → L.length < 2 ^ 24 → rem < 64 → lvl + rem < 2 ^ 32 →
      (∀ e ∈ L, 2 ^ rem ≤ e.1 ∧ e.1 < 2 ^ 64) → tk.ws.length + tk.ds.length + (rem + 1) * 2 ^ 26 < 2 ^ 55 →
      sc ≤ (sibsOf pf s).length →
      AllOut (sibsOf pf s) ((rem + 1) * 2 ^ 26) tk
        (climbAllC (H := W) (UInt64.ofNat tree) (UInt64.ofNat s) (UInt64.ofNat (sibsOf pf s).length)
          (UInt64.ofNat rem) (UInt64.ofNat lvl) (UInt64.ofNat A.length) (UInt64.ofNat L.length) (UInt64.ofNat sc) tk)
        (climbAll (suiteW words) tree rem lvl L ((sibsOf pf s).drop sc))
  | 0, lvl, L, sc, A, wsL, B, tk, hws, hR, hne, _, _, _, _, hb, hsc => by
    rw [climbAllC]
    simp only [not_lt_zero', ↓reduceDIte, climbAll]
    match L, wsL, hR, hne with
    | (n0, d) :: tl, _, ⟨h, rest, he, hhl, hhd, _⟩, _ =>
      subst he
      have g1 := getW_at words pf claims tk A _ B hws 1 (by simp) (by omega)
      rw [ofNat_p1, g1]
      exact ⟨[], [], h, sc, by simp [m_pushW], by simpa using hhd, rfl, hsc, by simp, by simp⟩
  | rem + 1, lvl, L, sc, A, wsL, B, tk, hws, hR, hne, hL24, hrem, hlvl, hL, hb, hsc => by
    obtain ⟨hp, hsub⟩ := toNat_ofNat_succ_pred (n := rem) (by omega)
    rw [climbAllC]
    simp only [hp, ↓reduceDIte]
    rw [hsub, shl_ofNat (by omega), m_lenW]
    have hcg := climbGo_model words pf claims tk tree lvl (2 ^ rem) A.length s htree (by omega) hs hns
      (by omega) L 0 sc A wsL B tk hws (by simp) hR
      (fun e he => ⟨by have := (hL e he).1; rw [Nat.pow_succ] at this; omega, (hL e he).2⟩)
      (by have := hR.length; rw [hws] at hb; simp at hb; omega) hsc
    unfold cg at hcg
    rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl] at hcg
    simp only [climbAll]
    cases hc : climb (suiteW words) tree lvl (2 ^ rem) L (List.drop sc (sibsOf pf s)) with
    | none =>
      rw [hc] at hcg
      obtain ⟨ws', ds', he, hwl, hdl⟩ := hcg
      rw [he]
      simp only [m_lenW, m_getW, List.length_append, List.length_singleton]
      have hX : (UInt64.ofNat (tk.ws.length + ws'.length + 1) - 1).toNat = tk.ws.length + ws'.length := by
        rw [← ofNat_p1, show ∀ x : UInt64, x + 1 - 1 = x from fun x => by simp, toNat_small (by omega)]
      rw [hX, show (tk.ws ++ ws' ++ [stopW]).getD (tk.ws.length + ws'.length) 0 = stopW by simp]
      simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨ws', ds', rfl, by omega, by omega⟩
    | some p =>
      obtain ⟨L', r'⟩ := p
      rw [hc] at hcg
      obtain ⟨ws', ds', sc', he, hrep', hr', hsc', hL', hlen', hdl'⟩ := hcg
      have hwl := hrep'.length
      rw [he]
      simp only [m_lenW, m_getW, List.length_append, List.length_singleton]
      have h11 : ∀ x : UInt64, x + 1 - 1 = x := fun x => by simp
      have hX : (UInt64.ofNat (tk.ws.length + ws'.length + 1) - 1).toNat = tk.ws.length + ws'.length := by
        rw [← ofNat_p1, h11, toNat_small (by omega)]
      rw [hX, show (tk.ws ++ ws' ++ [UInt64.ofNat sc']).getD (tk.ws.length + ws'.length) 0 = UInt64.ofNat sc' by simp]
      have hne' : (UInt64.ofNat sc' == stopW) = false := by
        rw [Bool.eq_false_iff]; intro h'
        have := congrArg UInt64.toNat (beq_iff_eq.1 h')
        rw [toNat_small (by omega)] at this
        rw [this] at hsc'; simp [stopW] at hsc'; omega
      simp only [hne', Bool.false_eq_true, ↓reduceIte]
      have hm' : (UInt64.ofNat (tk.ws.length + ws'.length + 1) - 1 - UInt64.ofNat tk.ws.length) >>> 1 =
          UInt64.ofNat L'.length := by
        rw [← ofNat_p1, h11, sub_ofNat (by omega) (by omega), shr_ofNat (by omega), hwl]
        congr 1; omega
      rw [hm', ofNat_p1, hr']
      have hIH := climbAll_model tree s htree hs hns rem (lvl + 1) L' sc' tk.ws ws' [UInt64.ofNat sc']
        { tk with ws := tk.ws ++ ws' ++ [UInt64.ofNat sc'], ds := tk.ds ++ ds' } rfl hrep'
        (climb_ne_nil _ _ _ _ _ _ _ _ hne hc) (by omega) (by omega) (by omega) hL'
        (by simp; omega) hsc'
      cases hca : climbAll (suiteW words) tree rem (lvl + 1) L' (List.drop sc' (sibsOf pf s)) with
      | none =>
        rw [hca] at hIH
        obtain ⟨ws'', ds'', he', hw'', hd''⟩ := hIH
        exact ⟨ws' ++ [UInt64.ofNat sc'] ++ ws'', ds' ++ ds'', by rw [he']; simp, by simp; omega, by simp; omega⟩
      | some q =>
        obtain ⟨L'', r''⟩ := q
        rw [hca] at hIH
        obtain ⟨ws'', ds'', hd, sc'', he', hgd, hr'', hsc'', hw'', hd''⟩ := hIH
        exact ⟨ws' ++ [UInt64.ofNat sc'] ++ ws'', ds' ++ ds'', hd, sc'', by rw [he']; simp,
          by simpa [List.append_assoc] using hgd, hr'', hsc'', by simp; omega, by simp; omega⟩

/-! ## The root of an opening (`BinPcsVerify.rootFromOpening`) -/

omit [Permutation] in
theorem Rep.at {ds : List Bytes} : ∀ {L : List (Nat × Bytes)} {ws : List UInt64}, Rep ds L ws → ∀ j < L.length,
    ws.getD (2 * j) 0 = UInt64.ofNat (L.getD j (0, [])).1 ∧ (ws.getD (2 * j + 1) 0).toNat < ds.length ∧
      ds.getD (ws.getD (2 * j + 1) 0).toNat [] = (L.getD j (0, [])).2
  | [], _, _, j, hj => absurd hj (by simp)
  | (_, _) :: _, _, ⟨_, _, e, hl, hd, _⟩, 0, _ => by subst e; exact ⟨rfl, hl, hd⟩
  | (_, _) :: L, _, ⟨_, rest, e, _, _, hr⟩, j + 1, hj => by
    subst e
    have := hr.at j (by simp at hj; omega)
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, show 2 * j + 1 + 1 + 1 = 2 * j + 1 + 1 + 1 from rfl]
    simpa only [List.getD_cons_succ, List.getD_cons_succ] using this

/-- The compiled check that the pairs' indices increase is `BinPcsVerify.increasing`. -/
theorem incrGo_model (t0 : Tok) (lb : Nat) (ht0 : t0.ws.length < 2 ^ 56) (ds : List Bytes) :
    ∀ (x : Nat × Bytes) (tl : List (Nat × Bytes)) (i : Nat) (A wsL B : List UInt64),
      t0.ws = A ++ wsL ++ B → A.length = lb + 2 * i → Rep ds (x :: tl) wsL → (∀ e ∈ x :: tl, e.1 < 2 ^ 64) →
      incrGo (H := W) t0 (UInt64.ofNat lb) (UInt64.ofNat i) (UInt64.ofNat tl.length) =
        increasing ((x :: tl).map (·.1))
  | _, [], _, _, _, _, _, _, _, _ => by
    rw [incrGo]; simp only [List.length_nil, not_lt_zero', ↓reduceDIte, List.map_cons, List.map_nil, increasing]
  | (n, d), (m, e) :: rest, i, A, wsL, B, hws, hA, hR, hb => by
    obtain ⟨h, w1, he, _, _, hr1⟩ := hR
    obtain ⟨h', w2, he', hl', hd', hr⟩ := hr1
    subst he he'
    have hlen := congrArg List.length hws
    have := hr.length
    simp only [List.length_append, List.length_cons] at hlen
    obtain ⟨hp, hsub⟩ := toNat_ofNat_succ_pred (n := rest.length) (by omega)
    have g0 := getW_at words pf claims t0 A _ B hws 0 (by simp) ht0
    have g2 := getW_at words pf claims t0 A _ B hws 2 (by simp) ht0
    rw [Nat.add_zero] at g0
    rw [incrGo]
    simp only [List.length_cons, hp, ↓reduceDIte]
    rw [ofNat_lin, ← hA, ofNat_p2, g0, g2, hsub, ofNat_p1,
      incrGo_model t0 lb ht0 ds (m, e) rest (i + 1) (A ++ [UInt64.ofNat n, h]) (UInt64.ofNat m :: h' :: w2) B
        (by rw [hws]; simp) (by simp; omega) ⟨h', w2, rfl, hl', hd', hr⟩ (fun x hx => hb x (List.mem_cons_of_mem _ hx))]
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.map_cons, increasing]
    rw [show (decide (UInt64.ofNat n < UInt64.ofNat m)) = decide (n < m) from
      decide_eq_decide.2 (lt_ofNat (hb (n, d) (by simp)) (hb (m, e) (by simp)))]

/-- The compiled heap indices of the leaves: `2^hh` added to each index. -/
theorem pushHeap_model (t0 : Tok) (lb hh : Nat) (hhh : hh < 64) (ht0 : t0.ws.length < 2 ^ 56) (ds : List Bytes) :
    ∀ (L : List (Nat × Bytes)) (i : Nat) (A wsL B : List UInt64) (tk : Tok),
      t0.ws = A ++ wsL ++ B → A.length = lb + 2 * i → Rep ds L wsL → (∀ e ∈ L, e.1 < 2 ^ hh) →
      ∃ ws', pushHeap (H := W) t0 (UInt64.ofNat lb) (UInt64.ofNat (2 ^ hh)) (UInt64.ofNat i) (UInt64.ofNat L.length) tk =
        { tk with ws := tk.ws ++ ws' } ∧ Rep ds (L.map fun e => (2 ^ hh + e.1, e.2)) ws'
  | [], _, _, _, _, tk, _, _, hR, _ => by
    refine ⟨[], ?_, rfl⟩
    rw [pushHeap]; simp only [List.length_nil, not_lt_zero', ↓reduceDIte, List.append_nil]
  | (n, d) :: L, i, A, wsL, B, tk, hws, hA, hR, hb => by
    obtain ⟨h, rest, he, hl, hd, hr⟩ := hR
    subst he
    have hlen := congrArg List.length hws
    have := hr.length
    simp only [List.length_append, List.length_cons] at hlen
    obtain ⟨hp, hsub⟩ := toNat_ofNat_succ_pred (n := L.length) (by omega)
    have g0 := getW_at words pf claims t0 A _ B hws 0 (by simp) ht0
    have g1 := getW_at words pf claims t0 A _ B hws 1 (by simp) ht0
    rw [Nat.add_zero] at g0
    have hn : n < 2 ^ hh := hb (n, d) (by simp)
    have h2 : 2 ^ hh ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pushHeap]
    simp only [List.length_cons, hp, ↓reduceDIte]
    rw [ofNat_lin, ← hA, ofNat_p1, ofNat_p1, g0, g1, hsub]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [ofNat_add, m_pushW, m_pushW]
    obtain ⟨ws', he', hr'⟩ := pushHeap_model t0 lb hh hhh ht0 ds L (i + 1) (A ++ [UInt64.ofNat n, h]) rest B
      { tk with ws := tk.ws ++ [UInt64.ofNat (2 ^ hh + n)] ++ [h] } (by rw [hws]; simp) (by simp; omega) hr
      (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    refine ⟨[UInt64.ofNat (2 ^ hh + n), h] ++ ws', by rw [he']; simp, ⟨h, ws', rfl, hl, hd, hr'⟩⟩

theorem m_pword3 (s : Nat) (hs : s < 2 ^ 64) : Ops.pword W 3 (UInt64.ofNat s) = UInt64.ofNat (sibsOf pf s).length := by
  show pwordM pf 3 (UInt64.ofNat s) = _
  simp [pwordM, toNat_small hs, sibsOf, List.getD_eq_getElem?_getD]

theorem m_assertDigEq (tk : Tok) (a b : UInt64) : Ops.assertDigEq (H := W) tk a b =
    { tk with ok := tk.ok && decide (tk.ds.getD a.toNat [] = tk.ds.getD b.toNat []) } := rfl

omit [Permutation] in
theorem beq0_ofNat {a : Nat} (ha : a < 2 ^ 64) : (UInt64.ofNat a == 0) = (a == 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj, toNat_small ha]; rfl

omit [Permutation] in
theorem beq1_ofNat {a : Nat} (ha : a < 2 ^ 64) : (UInt64.ofNat a == 1) = (a == 1) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj, toNat_small ha]; rfl

omit [Permutation] in
/-- Every member of an increasing list is at most its last. -/
theorem increasing_le_last : ∀ (l : List Nat), increasing l = true → ∀ x ∈ l, x ≤ l.getLast?.getD 0
  | [], _, x, hx => absurd hx (by simp)
  | [a], _, x, hx => by simp at hx; simp [hx]
  | a :: b :: t, h, x, hx => by
    simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := increasing_le_last (b :: t) h.2
    rw [List.getLast?_cons_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · have := ih b (by simp); omega
    · exact ih x hx

omit [Permutation] in
theorem getLast_fst (x : Nat × Bytes) (tl : List (Nat × Bytes)) :
    ((x :: tl).getLast?.map (·.1)).getD 0 = ((x :: tl).getD tl.length (0, [])).1 := by
  rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
  simp only [List.length_cons, Nat.add_sub_cancel]
  rw [List.getElem?_eq_getElem (by simp)]; rfl

omit [Permutation] in
theorem getLast_map_fst (l : List (Nat × Bytes)) : (l.map (·.1)).getLast?.getD 0 = (l.getLast?.map (·.1)).getD 0 := by
  rw [List.getLast?_map]

theorem lastW (t : Tok) (X : List UInt64) (w : UInt64) (hws : t.ws = X ++ [w]) (hl : t.ws.length < 2 ^ 64) :
    Ops.getW (H := W) t (Ops.lenW (H := W) t - 1) = w := by
  rw [m_getW, m_lenW, hws] at *
  rw [List.length_append, List.length_singleton] at hl ⊢
  rw [← ofNat_p1, show ∀ x : UInt64, x + 1 - 1 = x from fun x => by simp, toNat_small (by omega)]
  simp

theorem prevW (t : Tok) (X : List UInt64) (v w : UInt64) (hws : t.ws = X ++ [v, w]) (hl : t.ws.length < 2 ^ 64) :
    Ops.getW (H := W) t (Ops.lenW (H := W) t - 1 - 1) = v := by
  rw [m_getW, m_lenW, hws] at *
  simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢
  rw [show X.length + (0 + 1 + 1) = X.length + 1 + 1 by omega, ← ofNat_p1, ← ofNat_p1,
    show ∀ x : UInt64, x + 1 + 1 - 1 - 1 = x from fun x => by simp, toNat_small (by omega)]
  simp

/-- **The compiled root check is `rootFromOpening`'s**: on the leaves `L` (index, digest) that the
words `wsL` hold at `A.length` of the token's word list, the evaluation keeps its verdict exactly
when `BinPcsVerify.rootFromOpening` of tree `tree` at height `hh`, over opening `tree`'s siblings,
is the digest `eh` names; it only appends to both lists. -/
theorem rootCheck_model (tree hh : Nat) (htree : tree < 2 ^ 64) (hh32 : hh < 2 ^ 32)
    (hns : (sibsOf pf tree).length < 2 ^ 32) (L : List (Nat × Bytes)) (A wsL B : List UInt64) (tk : Tok)
    (hws : tk.ws = A ++ wsL ++ B) (hR : Rep tk.ds L wsL) (hL : ∀ e ∈ L, e.1 < 2 ^ 64) (hL24 : L.length < 2 ^ 24)
    (hb : tk.ws.length + tk.ds.length + 66 * 2 ^ 26 < 2 ^ 55) (eh : UInt64) (heh : eh.toNat < tk.ds.length) :
    ∃ ws' ds', rootCheck (H := W) (UInt64.ofNat tree) (UInt64.ofNat hh) (UInt64.ofNat A.length)
        (UInt64.ofNat L.length) eh tk =
      { tk with ok := tk.ok && decide (rootFromOpening (suiteW words) tree hh L (sibsOf pf tree) =
          some (tk.ds.getD eh.toNat [])), ws := tk.ws ++ ws', ds := tk.ds ++ ds' } ∧
      ws'.length + ds'.length < 2 ^ 34 := by
  have hlen := congrArg List.length hws
  simp only [List.length_append] at hlen
  have hRl := hR.length
  unfold rootCheck
  rw [m_pword3 words pf claims tree htree]
  match L, wsL, hR, hL, hL24, hRl with
  | [], _, _, _, _, _ =>
    simp only [List.length_nil, show (UInt64.ofNat 0 == 0) = true from rfl, Bool.true_or, ↓reduceIte, m_refuse]
    exact ⟨[], [], by simp [rootFromOpening], by simp⟩
  | (n0, d) :: tl, wsL, hR, hL, hL24, hRl =>
    simp only [List.length_cons] at hL24 hRl
    have hm0 : (UInt64.ofNat (tl.length + 1) == 0) = false := by rw [beq0_ofNat (by omega)]; simp
    obtain ⟨_, hsub1⟩ := toNat_ofNat_succ_pred (n := tl.length) (by omega)
    simp only [List.length_cons, hm0, Bool.false_or, hsub1]
    have hi := incrGo_model words pf claims tk A.length (by omega) tk.ds (n0, d) tl 0 A wsL B hws (by simp) hR hL
    rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl] at hi
    rw [hi]
    by_cases hinc : increasing (((n0, d) :: tl).map (·.1)) = true
    · simp only [hinc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h, rest, he, hhl, hhd, hrest⟩ := hR
      subst he
      have g0 := getW_at words pf claims tk A _ B hws 0 (by simp) (by omega)
      have g1 := getW_at words pf claims tk A _ B hws 1 (by simp) (by omega)
      rw [Nat.add_zero] at g0
      by_cases hh0 : hh = 0
      · subst hh0
        simp only [show (UInt64.ofNat 0 == 0) = true from rfl, ↓reduceIte]
        rw [g0, ofNat_p1, g1]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [beq1_ofNat (by omega), beq0_ofNat (hL (n0, d) (by simp)), beq0_ofNat (by omega)]
        by_cases hc : tl = [] ∧ n0 = 0 ∧ (sibsOf pf tree) = []
        · obtain ⟨h1, h2, h3⟩ := hc
          subst h1 h2
          simp only [h3, List.length_nil, Nat.zero_add, beq_self_eq_true, Bool.and_self, ↓reduceIte]
          rw [m_assertDigEq]
          refine ⟨[], [], ?_, by simp⟩
          rw [List.getD_eq_getElem?_getD] at hhd
          simp [rootFromOpening, increasing, hhd]
        · have hc' : ((tl.length + 1 == 1) && (n0 == 0) && ((sibsOf pf tree).length == 0)) = false := by
            rw [Bool.eq_false_iff]; intro h'
            simp only [Bool.and_eq_true, beq_iff_eq] at h'
            exact hc ⟨List.length_eq_zero_iff.1 (by omega), h'.1.2, List.length_eq_zero_iff.1 h'.2⟩
          simp only [hc', Bool.false_eq_true, ↓reduceIte, m_refuse]
          have hmodel : rootFromOpening (suiteW words) tree 0 ((n0, d) :: tl) (sibsOf pf tree) = none := by
            simp only [rootFromOpening, List.isEmpty_cons, hinc, Bool.not_true, Bool.or_false, Bool.false_eq_true,
              ↓reduceIte]
            refine if_neg (fun hc2 => hc ⟨List.length_eq_zero_iff.1 (by simpa using hc2.1), by simpa using hc2.2.1,
              List.isEmpty_iff.1 hc2.2.2⟩)
          refine ⟨[], [], ?_, by simp⟩
          simp [hmodel]
      · have hR' : Rep tk.ds ((n0, d) :: tl) (UInt64.ofNat n0 :: h :: rest) := ⟨h, rest, rfl, hhl, hhd, hrest⟩
        have hhz : (UInt64.ofNat hh == 0) = false := by rw [beq0_ofNat (by omega)]; simpa using hh0
        simp only [hhz, Bool.false_eq_true, ↓reduceIte]
        simp only [List.length_cons] at hRl
        have gl := getW_at words pf claims tk A _ B hws (2 * tl.length) (by simp; omega) (by omega)
        rw [(hR'.at tl.length (by simp)).1] at gl
        generalize hqL : (((n0, d) :: tl).getD tl.length (0, [])).1 = qL at gl
        have hqL64 : qL < 2 ^ 64 := by
          rw [← hqL]; apply hL; simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_eq_getElem (by simp)]; exact List.getElem_mem _
        rw [ofNat_lin, gl]
        simp only [rootFromOpening, List.isEmpty_cons, hinc, Bool.not_true, Bool.or_false, Bool.false_eq_true,
          ↓reduceIte, hh0]
        rw [getLast_fst, hqL]
        by_cases hbig : 64 ≤ hh
        · have hc : decide (64 ≤ UInt64.ofNat hh) = true :=
            decide_eq_true (UInt64.le_iff_toNat_le.2 (by rw [toNat_small (by omega)]; exact hbig))
          simp only [hc, Bool.true_or, ↓reduceIte, m_refuse, hbig, true_or]
          exact ⟨[], [], by simp, by simp⟩
        have hc : decide (64 ≤ UInt64.ofNat hh) = false :=
          decide_eq_false (fun h' => hbig (by have := UInt64.le_iff_toNat_le.1 h'; rwa [toNat_small (by omega)] at this))
        have hsh : (UInt64.ofNat qL >>> UInt64.ofNat hh != 0) = (qL >>> hh != 0) := by
          rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_shiftRight, toNat_small hqL64,
            toNat_small (by omega), Nat.mod_eq_of_lt (by omega : hh < 64)]; rfl
        simp only [hc, Bool.false_or, hsh, hbig, false_or]
        by_cases hq : qL >>> hh = 0
        · have hq' : (qL >>> hh != 0) = false := by simpa using hq
          simp only [hq', Bool.false_eq_true, ↓reduceIte, hq, ne_eq, not_true_eq_false]
          have hhlt : hh < 64 := by omega
          have hlast : qL < 2 ^ hh := by
            rw [Nat.shiftRight_eq_div_pow] at hq
            have := Nat.div_add_mod qL (2 ^ hh)
            have := Nat.mod_lt qL (Nat.two_pow_pos hh)
            rw [hq] at *; omega
          have hent : ∀ e ∈ (n0, d) :: tl, e.1 < 2 ^ hh := fun e he => by
            have := increasing_le_last _ hinc e.1 (List.mem_map_of_mem he)
            rw [getLast_map_fst, getLast_fst, hqL] at this; omega
          obtain ⟨ws1, hph, hr1⟩ := pushHeap_model words pf claims tk A.length hh hhlt (by omega) tk.ds
            ((n0, d) :: tl) 0 A _ B tk hws (by simp) hR' hent
          rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl] at hph
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          simp only [List.length_cons] at hph
          rw [m_lenW words pf claims tk, shl_ofNat hhlt, hph]
          have hca := climbAll_model words pf claims tree tree htree htree hns hh 1
            (((n0, d) :: tl).map fun e => (2 ^ hh + e.1, e.2)) 0 tk.ws ws1 [] { tk with ws := tk.ws ++ ws1 }
            (by simp) hr1 (by simp) (by simp; omega) hhlt (by omega)
            (fun e he => by
              obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
              have := hent x hx
              have : 2 ^ hh ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
              exact ⟨by simp, by simp; omega⟩)
            (by have := hr1.length; simp at this ⊢; omega) (by simp)
          simp only [List.length_map, List.length_cons, List.drop_zero, List.map_cons,
            show UInt64.ofNat 1 = (1 : UInt64) from rfl, show UInt64.ofNat 0 = (0 : UInt64) from rfl] at hca
          generalize climbAllC (H := W) (UInt64.ofNat tree) (UInt64.ofNat tree) (UInt64.ofNat (sibsOf pf tree).length)
            (UInt64.ofNat hh) 1 (UInt64.ofNat tk.ws.length) (UInt64.ofNat (tl.length + 1)) 0
            { tk with ws := tk.ws ++ ws1 } = T at hca ⊢
          cases hc : climbAll (suiteW words) tree hh 1
              ((2 ^ hh + n0, d) :: List.map (fun x => (2 ^ hh + x.fst, x.snd)) tl) (sibsOf pf tree) with
          | none =>
            rw [hc] at hca
            obtain ⟨ws', ds', he, hw', hd'⟩ := hca
            have hw1 := hr1.length
            simp only [List.length_map, List.length_cons] at hw1
            subst he
            rw [lastW words pf claims _ (tk.ws ++ ws1 ++ ws') stopW (by simp) (by simp; omega)]
            simp only [beq_self_eq_true, ↓reduceIte]
            exact ⟨ws1 ++ ws' ++ [stopW], ds', by simp [hc], by simp; omega⟩
          | some p =>
            obtain ⟨level, rest'⟩ := p
            rw [hc] at hca
            obtain ⟨ws', ds', hd, sc', he, hgd, hr', hsc', hw', hd'⟩ := hca
            have hw1 := hr1.length
            simp only [List.length_map, List.length_cons] at hw1
            subst he
            rw [lastW words pf claims _ (tk.ws ++ ws1 ++ ws' ++ [hd]) (UInt64.ofNat sc') (by simp) (by simp; omega)]
            have hne' : (UInt64.ofNat sc' == stopW) = false := by
              rw [Bool.eq_false_iff]; intro h'
              have := congrArg UInt64.toNat (beq_iff_eq.1 h')
              rw [toNat_small (by omega)] at this
              rw [this] at hsc'; simp [stopW] at hsc'; omega
            simp only [hne', Bool.false_eq_true, ↓reduceIte]
            rw [beq_ofNat (by omega) (by omega)]
            by_cases hsn : sc' = (sibsOf pf tree).length
            · subst hsn
              rw [List.drop_length] at hr'
              subst hr'
              simp only [beq_self_eq_true, ↓reduceIte]
              rw [prevW words pf claims _ (tk.ws ++ ws1 ++ ws') hd (UInt64.ofNat (sibsOf pf tree).length) (by simp)
                (by simp; omega), m_assertDigEq]
              refine ⟨ws1 ++ ws' ++ [hd, UInt64.ofNat (sibsOf pf tree).length], ds', ?_, by simp; omega⟩
              simp only [List.append_assoc, List.cons_append, List.nil_append]
              rw [getD_append_left _ _ _ _ heh, hgd]
              simp [List.headD_eq_head?_getD, hc]
            · have hlt : sc' < (sibsOf pf tree).length := by omega
              obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil (show List.drop sc' (sibsOf pf tree) ≠ [] by simp; omega)
              rw [hx] at hr'
              subst hr'
              have hb' : (sc' == (sibsOf pf tree).length) = false := by simpa using hsn
              simp only [hb', Bool.false_eq_true, ↓reduceIte, m_refuse]
              exact ⟨ws1 ++ ws' ++ [hd, UInt64.ofNat sc'], ds', by simp [hc], by simp; omega⟩
        · have hq' : (qL >>> hh != 0) = true := by simpa using hq
          simp only [hq', ↓reduceIte, m_refuse, hq, not_false_eq_true]
          exact ⟨[], [], by simp [hq], by simp⟩
    · simp only [Bool.not_eq_true] at hinc
      simp only [hinc, Bool.not_false, ↓reduceIte, m_refuse]
      exact ⟨[], [], by
        simp only [rootFromOpening, List.isEmpty_cons, hinc, Bool.not_false, Bool.or_true, ↓reduceIte]; simp, by simp⟩

#assert_std_axioms climbGo_model climbAll_model climb_ne_nil incrGo_model pushHeap_model rootCheck_model

end Dsig.Verifier.BinPcsCClimb
