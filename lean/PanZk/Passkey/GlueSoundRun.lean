import PanZk.Passkey.GlueSoundSem

/-! # The glue's soundness theorem: the run of the passkey program

`run_spec`: the source semantics of `Shape.program` on a memory of `cellsUsed` cells from an
aligned base ends with `result := mismatch` evaluated in a state whose variables hold the
secret input's authData words, the clientDataJSON hash, the key commitment the program computed,
the two coprocessor answers and the clientDataJSON words of the prefix check, every public input
variable untouched. The values are stated as functions of the initial memory (`hashW`, `msgW`,
`eW`, `khW`, `okP`, `okJ`). -/

namespace PanZk.Passkey.GlueSound

open PanZk.Pancake PanZk.Compile PanZk.Zkvm

set_option autoImplicit false

/-! ## Lengths -/

theorem length_beBytes : ∀ k n : Nat, (beBytes k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [beBytes, length_beBytes k n]

theorem length_sha256 (m : List UInt8) : (sha256 m).length = 32 := by
  simp [sha256, digestBytes, length_beBytes, List.length_flatMap]
  rfl

theorem length_bytesWords (bs : List UInt8) : (bytesWords bs).length = (bs.length + 7) / 8 := by
  simp [bytesWords]

theorem length_bytesWords_sha256 (m : List UInt8) : (bytesWords (sha256 m)).length = 4 := by
  rw [length_bytesWords, length_sha256]

/-! ## The program in segments -/

/-- Word `i` of the assembled message, `i < 5`: `msgWord (4 + i)` on the values of `vA 4` and
`vH 0 .. vH 3`. -/
def msgVal (a4 h0 h1 h2 h3 : Word) : Nat → Word
  | 0 => (a4 &&& BitVec.ofNat 64 0xFFFFFFFFFF) ||| (h0 <<< 40)
  | 1 => (h0 >>> 24) ||| (h1 <<< 40)
  | 2 => (h1 >>> 24) ||| (h2 <<< 40)
  | 3 => (h2 >>> 24) ||| (h3 <<< 40)
  | _ => h3 >>> 24

theorem eval_msgWord (sh : Shape) (L : Layout) (s : MSt) (i : Nat) (hi : i < 5) :
    (sh.msgWord (4 + i)).eval L s =
      (msgVal (V s (sh.vA 4)) (V s (sh.vH 0)) (V s (sh.vH 1)) (V s (sh.vH 2)) (V s (sh.vH 3)) i, true) := by
  obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  all_goals rfl

/-- The input cells of the five calls, and their output cells. -/
def insC (sh : Shape) : List Nat := (List.range sh.cdjCells).map Shape.cC
def insAM (sh : Shape) : List Nat := (List.range 4).map Shape.cA ++ (List.range 5).map sh.cM
def insK (sh : Shape) : List Nat := (List.range 14).map sh.cK
def insKE (sh : Shape) : List Nat := (List.range 10).map sh.cK ++ (List.range 4).map sh.cE
def outsH (sh : Shape) : List Nat := (List.range 4).map sh.cH
def outsE (sh : Shape) : List Nat := (List.range 4).map sh.cE
def outsKH (sh : Shape) : List Nat := (List.range 4).map sh.cKH

theorem plan_eq (sh : Shape) : sh.plan =
    loadsPlan sh.vA Shape.cA 5 ++ (.call 0 (insC sh) (outsH sh) ::
    (loadsPlan sh.vH sh.cH 4 ++ (storesPlan sh.vM sh.cM (fun i => sh.msgWord (4 + i)) 5 ++
    (.call 1 (insAM sh) (outsE sh) :: .call 2 (insK sh) (outsKH sh) :: .call 3 (insKE sh) [sh.cOkP] ::
      .call 4 (insC sh) [sh.cOkJ] ::
    (loadsPlan sh.vKH sh.cKH 4 ++ (.load sh.vOkP sh.cOkP :: .load sh.vOkJ sh.cOkJ ::
      (loadsPlan sh.vCp Shape.cC sh.pw ++ [.load sh.vLast (Shape.cC ((sh.cdjLen - 1) / 8))]))))))) := by
  simp only [Shape.plan, loadsPlan, storesPlan, insC, insAM, insK, insKE, outsH, outsE, outsKH,
    List.append_assoc, List.cons_append, List.nil_append]

/-- The final step. -/
def finalStep (sh : Shape) : Step := .pure (.assign Shape.vResult sh.mismatch)

theorem lower_load (x c : Nat) (rest : List Ev) (q r : Nat) :
    lower (.load x c :: rest) q r = .load x q r (cellAddr c) :: lower rest (q + 1) (r + 1) := rfl

theorem execAll_nil (H : Nat → List Word → List Word) (L : Layout) (s : MSt) : execAll H L [] s = s := rfl

theorem lower_nil (q r : Nat) : lower [] q r = [] := rfl

@[simp] theorem length_insC (sh : Shape) : (insC sh).length = sh.cdjCells := by simp [insC]
@[simp] theorem length_insAM (sh : Shape) : (insAM sh).length = 9 := by simp [insAM]
@[simp] theorem length_insK (sh : Shape) : (insK sh).length = 14 := by simp [insK]
@[simp] theorem length_insKE (sh : Shape) : (insKE sh).length = 14 := by simp [insKE]
@[simp] theorem length_outsH (sh : Shape) : (outsH sh).length = 4 := by simp [outsH]
@[simp] theorem length_outsE (sh : Shape) : (outsE sh).length = 4 := by simp [outsE]
@[simp] theorem length_outsKH (sh : Shape) : (outsKH sh).length = 4 := by simp [outsKH]

theorem execAll_cons (H : Nat → List Word → List Word) (L : Layout) (st : Step) (rest : List Step)
    (s : MSt) : execAll H L (st :: rest) s = execAll H L rest (st.exec H L s) := rfl

theorem nReq_eq (sh : Shape) : sh.nReq = 72 + 2 * sh.cdjCells + sh.pw := by
  simp only [Shape.nReq, plan_eq, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
    reqs_loadsPlan, reqs_storesPlan, Ev.requests, List.map_nil, List.sum_nil, length_insC, length_insAM, length_insK,
    length_insKE, length_outsH, length_outsE, length_outsKH, List.length_singleton]
  omega

theorem nResp_eq (sh : Shape) : sh.nResp = 16 + sh.pw := by
  simp only [Shape.nResp, plan_eq, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
    resps_loadsPlan, resps_storesPlan, Ev.responses, List.map_nil, List.sum_nil]
  omega

theorem firstResp_eq (sh : Shape) : sh.firstResp = 105 + 3 * sh.pw + 2 * sh.cdjCells := by
  simp only [Shape.firstResp, Shape.firstReq, nReq_eq]
  omega

theorem nvars_eq (sh : Shape) : sh.nvars = 121 + 4 * sh.pw + 2 * sh.cdjCells := by
  simp only [Shape.nvars, firstResp_eq, nResp_eq]
  omega

/-! ## What the calls compute, from the initial memory -/

def cdjW (sh : Shape) (M : List Word) : List Word := (M.drop 5).take sh.cdjCells
def keyW (sh : Shape) (M : List Word) : List Word := (M.drop (5 + sh.cdjCells)).take 14
def cdjBytes (sh : Shape) (M : List Word) : List UInt8 := (wordsBytes (cdjW sh M)).take sh.cdjLen
def hashW (sh : Shape) (M : List Word) : List Word := bytesWords (sha256 (cdjBytes sh M))
def msgW (sh : Shape) (M : List Word) : List Word :=
  (List.range 5).map (msgVal (M.getD 4 0) ((hashW sh M).getD 0 0) ((hashW sh M).getD 1 0)
    ((hashW sh M).getD 2 0) ((hashW sh M).getD 3 0))
def eW (sh : Shape) (M : List Word) : List Word :=
  bytesWords (sha256 ((wordsBytes (M.take 4 ++ msgW sh M)).take 69))
def khW (sh : Shape) (M : List Word) : List Word := bytesWords (sha256 ((wordsBytes (keyW sh M)).take 109))
def okP (sh : Shape) (p256Ok : List UInt8 → List UInt8 → Bool) (M : List Word) : Word :=
  if p256Ok ((wordsBytes ((keyW sh M).take 10 ++ eW sh M)).take 77)
    ((wordsBytes (((keyW sh M).take 10 ++ eW sh M).drop 10)).take 32) then 1 else 0
def okJ (sh : Shape) (jsonOk : List UInt8 → Bool) (M : List Word) : Word :=
  if jsonOk (cdjBytes sh M) then 1 else 0

/-- Unfold the variable and cell numbering, then `omega`. -/
macro "idx" : tactic => `(tactic|
    first | omega | (simp only [Shape.vA, Shape.vH, Shape.vKH, Shape.vOkP, Shape.vOkJ, Shape.vCp, Shape.vM, Shape.vLast,
        Shape.cA, Shape.cC, Shape.cK, Shape.cH, Shape.cM, Shape.cE, Shape.cKH, Shape.cOkP,
        Shape.cOkJ, Shape.cellsUsed, insC, insAM, insK, insKE, outsH, outsE, outsKH,
        List.mem_append, List.mem_map, List.mem_range, List.mem_singleton, List.mem_cons,
        List.not_mem_nil] <;> omega))

theorem cells_frame (mem : List Word) (outs : List Nat) (c₀ n : Nat) (vs : List Word)
    (ho : outs = (List.range n).map (c₀ + ·)) (hl : vs.length = n) (hn : c₀ + n ≤ mem.length) (c : Nat) :
    (writeCells mem outs vs).getD c 0 =
      if c₀ ≤ c ∧ c < c₀ + n then vs.getD (c - c₀) 0 else mem.getD c 0 := by
  subst ho
  exact getD_writeCells_range n c₀ mem vs hl hn c

theorem writeCells_one (mem : List Word) (c : Nat) (v : Word) (hc : c < mem.length) (c' : Nat) :
    (writeCells mem [c] [v]).getD c' 0 = if c' = c then v else mem.getD c' 0 :=
  getD_set_eq mem c c' v 0 hc

theorem range_lt (c₀ n m : Nat) (h : c₀ + n ≤ m) : ∀ c ∈ (List.range n).map (c₀ + ·), c < m := by
  intro c hc
  simp only [List.mem_map, List.mem_range] at hc
  obtain ⟨a, ha, rfl⟩ := hc
  omega

theorem map_range_cells (m : List Word) (c₀ n : Nat) (g : Nat → Word)
    (h : ∀ i < n, m.getD (c₀ + i) 0 = g i) :
    ((List.range n).map (c₀ + ·)).map (m.getD · 0) = (List.range n).map g := by
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

theorem range_map_getD_self {α : Type} (l : List α) (d : α) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD, List.getElem?_eq_getElem h2]

theorem range_map_getD_drop (l : List Word) (c₀ n : Nat) (h : c₀ + n ≤ l.length) :
    (List.range n).map (fun i => l.getD (c₀ + i) 0) = (l.drop c₀).take n := by
  rw [← map_getD_range l c₀ n h, List.map_map]
  rfl

theorem mem_range_add {c c₀ n : Nat} (h : c ∈ (List.range n).map (c₀ + ·)) : c₀ ≤ c ∧ c < c₀ + n := by
  simp only [List.mem_map, List.mem_range] at h
  obtain ⟨a, ha, rfl⟩ := h
  omega

theorem map_cells (m : List Word) (cs : List Nat) (g : Nat → Word) (h : ∀ c ∈ cs, m.getD c 0 = g c) :
    cs.map (m.getD · 0) = cs.map g :=
  List.map_congr_left h

theorem map_cA (l : List Word) (h : 4 ≤ l.length) :
    ((List.range 4).map Shape.cA).map (l.getD · 0) = l.take 4 := by
  have := map_getD_range l 0 4 (by omega)
  rw [List.drop_zero] at this
  rw [← this]
  simp [Shape.cA]

theorem getD_msgW (sh : Shape) (M : List Word) (i : Nat) (hi : i < 5) :
    (msgW sh M).getD i 0 = msgVal (M.getD 4 0) ((hashW sh M).getD 0 0) ((hashW sh M).getD 1 0)
      ((hashW sh M).getD 2 0) ((hashW sh M).getD 3 0) i := by
  simp [msgW, List.getD, hi]

theorem length_eW (sh : Shape) (M : List Word) : (eW sh M).length = 4 := length_bytesWords_sha256 _

set_option maxHeartbeats 400000 in
/-- The run from the commitment loads on, given what the calls left in memory. -/
theorem run_back (sh : Shape) (p256Ok : List UInt8 → List UInt8 → Bool) (jsonOk : List UInt8 → Bool)
    (L : Layout) (s s8 : MSt) (Q R : Nat)
    (hN : s.vars.length = 121 + 4 * sh.pw + 2 * sh.cdjCells) (hM : s.mem.length = 38 + sh.cdjCells)
    (hpw : sh.pw ≤ sh.cdjCells) (hcl : 0 < sh.cdjLen) (alM : Aligned L.base s.mem.length)
    (hQ : sh.firstReq + 5 + sh.cdjCells + 4 + 4 + 5 + 9 + 4 + 14 + 4 + 14 + 1 + sh.cdjCells + 1 = Q)
    (hR : sh.firstResp + 5 + 4 + 0 = R)
    (h08 : V s8 0 = L.base) (lm8 : s8.mem.length = s.mem.length) (hl8 : s8.vars.length = s.vars.length)
    (ok8' : s8.ok = s.ok)
    (Lo8 : ∀ c, c < 19 + sh.cdjCells → s8.mem.getD c 0 = s.mem.getD c 0)
    (KH8 : ∀ i < 4, s8.mem.getD (sh.cKH i) 0 = (khW sh s.mem).getD i 0)
    (P8 : s8.mem.getD sh.cOkP 0 = okP sh p256Ok s.mem)
    (J8 : s8.mem.getD sh.cOkJ 0 = okJ sh jsonOk s.mem)
    (I8 : ∀ j, j < 12 + sh.pw → V s8 j = V s j)
    (I8A : ∀ i < 5, V s8 (sh.vA i) = s.mem.getD i 0)
    (I8H : ∀ i < 4, V s8 (sh.vH i) = (hashW sh s.mem).getD i 0) :
    ∃ s', execAll (calls sh p256Ok jsonOk) L []
          (Step.exec (calls sh p256Ok jsonOk) L (Step.pure (FStmt.assign Shape.vResult sh.mismatch))
            (execAll (calls sh p256Ok jsonOk) L (lower [] (Q + 4 + 1 + 1 + sh.pw + 1) (R + 4 + 1 + 1 + sh.pw + 1))
              (Step.exec (calls sh p256Ok jsonOk) L
                (Step.load sh.vLast (Q + 4 + 1 + 1 + sh.pw) (R + 4 + 1 + 1 + sh.pw)
                  (cellAddr (Shape.cC ((sh.cdjLen - 1) / 8))))
                (execAll (calls sh p256Ok jsonOk) L (lower (loadsPlan sh.vCp Shape.cC sh.pw) (Q + 4 + 1 + 1)
                    (R + 4 + 1 + 1))
                  (Step.exec (calls sh p256Ok jsonOk) L (Step.load sh.vOkJ (Q + 4 + 1) (R + 4 + 1) (cellAddr sh.cOkJ))
                    (Step.exec (calls sh p256Ok jsonOk) L (Step.load sh.vOkP (Q + 4) (R + 4) (cellAddr sh.cOkP))
                      (execAll (calls sh p256Ok jsonOk) L (lower (loadsPlan sh.vKH sh.cKH 4) Q R) s8))))))) =
        Step.exec (calls sh p256Ok jsonOk) L (.pure (.assign Shape.vResult sh.mismatch)) s' ∧
      s'.ok = s.ok ∧ s'.vars.length = s.vars.length ∧
      (∀ j, j < 12 + sh.pw → V s' j = V s j) ∧
      (∀ i < 5, V s' (sh.vA i) = s.mem.getD i 0) ∧
      (∀ i < 4, V s' (sh.vH i) = (hashW sh s.mem).getD i 0) ∧
      (∀ i < 4, V s' (sh.vKH i) = (khW sh s.mem).getD i 0) ∧
      V s' sh.vOkP = okP sh p256Ok s.mem ∧ V s' sh.vOkJ = okJ sh jsonOk s.mem ∧
      (∀ i < sh.pw, V s' (sh.vCp i) = s.mem.getD (5 + i) 0) ∧
      V s' sh.vLast = s.mem.getD (5 + (sh.cdjLen - 1) / 8) 0 := by
  have hq0 : sh.firstReq = 33 + 2 * sh.pw := rfl
  have hr0 := firstResp_eq sh
  have alM8 : Aligned L.base s8.mem.length := by rw [lm8]; exact alM
  have hQ' : Q = 98 + 2 * sh.pw + 2 * sh.cdjCells := by omega
  have hR' : R = 114 + 3 * sh.pw + 2 * sh.cdjCells := by omega
  -- 9: the commitment words
  obtain ⟨m9, ok9, l9, a9, f9⟩ := exec_loads (calls sh p256Ok jsonOk) L sh.vKH sh.cKH Q R 4 s8 alM8 h08
    (by intro i hi; rw [lm8]; idx) (by intro i hi; rw [hl8]; idx)
    (by intro i hi i' hi' h; simp only [Shape.vKH] at h; omega) (by idx) (by idx) (by rw [hl8]; idx)
    (by rw [hl8]; idx)
  generalize execAll (calls sh p256Ok jsonOk) L (lower (loadsPlan sh.vKH sh.cKH 4) Q R) s8 = s9
    at m9 ok9 l9 a9 f9 ⊢
  have F9 : ∀ j, j < sh.firstReq → (j < 21 + sh.pw ∨ 25 + sh.pw ≤ j) → V s9 j = V s8 j :=
    fun j h1 h2 => f9 j (by intro i hi; idx) (by idx) (by idx)
  have K9 : ∀ i < 4, V s9 (sh.vKH i) = (khW sh s.mem).getD i 0 := by
    intro i hi
    rw [a9 i hi, KH8 i hi]
  have h09 : V s9 0 = L.base := by rw [F9 0 (by idx) (by idx)]; exact h08
  -- 10: the two answers
  obtain ⟨m10, ok10, l10, a10, f10⟩ := exec_load_spec (calls sh p256Ok jsonOk) L s9 sh.vOkP (Q + 4)
    (R + 4) sh.cOkP (by rw [m9]; exact alM8) h09 (by rw [m9, lm8]; idx) (by rw [l9, hl8]; idx)
    (by rw [l9, hl8]; idx) (by rw [l9, hl8]; idx)
  generalize Step.exec (calls sh p256Ok jsonOk) L (Step.load sh.vOkP (Q + 4) (R + 4) (cellAddr sh.cOkP))
    s9 = s10 at m10 ok10 l10 a10 f10 ⊢
  have h010 : V s10 0 = L.base := by rw [f10 0 (by idx) (by idx) (by idx)]; exact h09
  obtain ⟨m11, ok11, l11, a11, f11⟩ := exec_load_spec (calls sh p256Ok jsonOk) L s10 sh.vOkJ (Q + 4 + 1)
    (R + 4 + 1) sh.cOkJ (by rw [m10, m9]; exact alM8) h010 (by rw [m10, m9, lm8]; idx)
    (by rw [l10, l9, hl8]; idx) (by rw [l10, l9, hl8]; idx) (by rw [l10, l9, hl8]; idx)
  generalize Step.exec (calls sh p256Ok jsonOk) L (Step.load sh.vOkJ (Q + 4 + 1) (R + 4 + 1)
    (cellAddr sh.cOkJ)) s10 = s11 at m11 ok11 l11 a11 f11 ⊢
  have h011 : V s11 0 = L.base := by rw [f11 0 (by idx) (by idx) (by idx)]; exact h010
  have mm11 : s11.mem = s8.mem := by rw [m11, m10, m9]
  -- 11: the clientDataJSON words of the prefix check
  obtain ⟨m12, ok12, l12, a12, f12⟩ := exec_loads (calls sh p256Ok jsonOk) L sh.vCp Shape.cC
    (Q + 4 + 1 + 1) (R + 4 + 1 + 1) sh.pw s11 (by rw [mm11]; exact alM8) h011
    (by intro i hi; rw [mm11, lm8]; idx) (by intro i hi; rw [l11, l10, l9, hl8]; idx)
    (by intro i hi i' hi' h; simp only [Shape.vCp] at h; omega) (by idx) (by idx)
    (by rw [l11, l10, l9, hl8]; idx) (by rw [l11, l10, l9, hl8]; idx)
  generalize execAll (calls sh p256Ok jsonOk) L (lower (loadsPlan sh.vCp Shape.cC sh.pw) (Q + 4 + 1 + 1)
    (R + 4 + 1 + 1)) s11 = s12 at m12 ok12 l12 a12 f12 ⊢
  have F12 : ∀ j, j < sh.firstReq → (j < 27 + sh.pw ∨ 27 + 2 * sh.pw ≤ j) → V s12 j = V s11 j :=
    fun j h1 h2 => f12 j (by intro i hi; idx) (by idx) (by idx)
  have h012 : V s12 0 = L.base := by rw [F12 0 (by idx) (by idx)]; exact h011
  -- 12: the clientDataJSON word holding its last byte
  have hcc : sh.cdjCells = (sh.cdjLen + 7) / 8 := rfl
  obtain ⟨m13, ok13, l13, a13, f13⟩ := exec_load_spec (calls sh p256Ok jsonOk) L s12 sh.vLast
    (Q + 4 + 1 + 1 + sh.pw) (R + 4 + 1 + 1 + sh.pw) (Shape.cC ((sh.cdjLen - 1) / 8))
    (by rw [m12, mm11]; exact alM8) h012 (by rw [m12, mm11, lm8]; simp only [Shape.cC]; omega)
    (by rw [l12, l11, l10, l9, hl8]; idx) (by rw [l12, l11, l10, l9, hl8]; idx)
    (by rw [l12, l11, l10, l9, hl8]; idx)
  generalize Step.exec (calls sh p256Ok jsonOk) L (Step.load sh.vLast (Q + 4 + 1 + 1 + sh.pw)
    (R + 4 + 1 + 1 + sh.pw) (cellAddr (Shape.cC ((sh.cdjLen - 1) / 8)))) s12 = s13
    at m13 ok13 l13 a13 f13 ⊢
  have F13 : ∀ j, j < sh.firstReq → j ≠ sh.vLast → V s13 j = V s12 j :=
    fun j h1 h2 => f13 j h2 (by idx) (by idx)
  -- the variables at the end
  have Fo : ∀ j, j < sh.firstReq → j ≠ sh.vLast → (j < 27 + sh.pw ∨ 27 + 2 * sh.pw ≤ j) →
      j ≠ sh.vOkJ → j ≠ sh.vOkP → V s13 j = V s9 j := by
    intro j h1 h2 h3 h4 h5
    rw [F13 j h1 h2, F12 j h1 h3, f11 j h4 (by idx) (by idx), f10 j h5 (by idx) (by idx)]
  rw [lower_nil, execAll_nil]
  refine ⟨s13, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ok13, ok12, ok11, ok10, ok9, ok8']
  · rw [l13, l12, l11, l10, l9, hl8]
  · intro j hj
    rw [Fo j (by idx) (by idx) (by idx) (by idx) (by idx), F9 j (by idx) (by idx), I8 j hj]
  · intro i hi
    rw [Fo _ (by idx) (by idx) (by idx) (by idx) (by idx), F9 _ (by idx) (by idx), I8A i hi]
  · intro i hi
    rw [Fo _ (by idx) (by idx) (by idx) (by idx) (by idx), F9 _ (by idx) (by idx), I8H i hi]
  · intro i hi
    rw [Fo _ (by idx) (by idx) (by idx) (by idx) (by idx), K9 i hi]
  · rw [F13 _ (by idx) (by idx), F12 _ (by idx) (by idx), f11 _ (by idx) (by idx) (by idx), a10, m9, P8]
  · rw [F13 _ (by idx) (by idx), F12 _ (by idx) (by idx), a11, m10, m9, J8]
  · intro i hi
    rw [F13 _ (by idx) (by idx), a12 i hi, mm11, Lo8 _ (by simp only [Shape.cC]; omega)]
    rfl
  · rw [a13, m12, mm11, Lo8 _ (by simp only [Shape.cC]; omega)]
    rfl

set_option maxHeartbeats 1000000 in
/-- **The run.** -/
theorem run_spec (sh : Shape) (p256Ok : List UInt8 → List UInt8 → Bool) (jsonOk : List UInt8 → Bool)
    (L : Layout) (s : MSt) (hvl : s.vars.length = sh.nvars) (hml : s.mem.length = sh.cellsUsed)
    (al : Aligned L.base sh.cellsUsed) (h0 : V s 0 = L.base) (hpw : sh.pw ≤ sh.cdjCells)
    (hcl : 0 < sh.cdjLen) :
    ∃ s' : MSt, execAll (calls sh p256Ok jsonOk) L sh.program s =
        Step.exec (calls sh p256Ok jsonOk) L (.pure (.assign Shape.vResult sh.mismatch)) s' ∧
      s'.ok = s.ok ∧ s'.vars.length = s.vars.length ∧
      (∀ j, j < 12 + sh.pw → V s' j = V s j) ∧
      (∀ i < 5, V s' (sh.vA i) = s.mem.getD i 0) ∧
      (∀ i < 4, V s' (sh.vH i) = (hashW sh s.mem).getD i 0) ∧
      (∀ i < 4, V s' (sh.vKH i) = (khW sh s.mem).getD i 0) ∧
      V s' sh.vOkP = okP sh p256Ok s.mem ∧ V s' sh.vOkJ = okJ sh jsonOk s.mem ∧
      (∀ i < sh.pw, V s' (sh.vCp i) = s.mem.getD (5 + i) 0) ∧
      V s' sh.vLast = s.mem.getD (5 + (sh.cdjLen - 1) / 8) 0 := by
  have hN : s.vars.length = 121 + 4 * sh.pw + 2 * sh.cdjCells := by rw [hvl, nvars_eq]
  have hM : s.mem.length = 38 + sh.cdjCells := hml
  have hq0 : sh.firstReq = 33 + 2 * sh.pw := rfl
  have hr0 := firstResp_eq sh
  have alM : Aligned L.base s.mem.length := by rw [hml]; exact al
  simp only [Shape.program, plan_eq, lower_append, lower_call, lower_load, reqs_loadsPlan,
    resps_loadsPlan, reqs_storesPlan, resps_storesPlan, List.append_assoc, List.cons_append,
    length_insC, length_insAM, length_insK, length_insKE, length_outsH,
    length_outsE, length_outsKH, List.length_singleton, execAll_append, execAll_cons]
  -- 1: the authData words
  obtain ⟨m1, ok1, l1, a1, f1⟩ := exec_loads (calls sh p256Ok jsonOk) L sh.vA Shape.cA sh.firstReq
    sh.firstResp 5 s alM h0 (by intro i hi; idx) (by intro i hi; idx)
    (by intro i hi i' hi' h; simp only [Shape.vA] at h; omega) (by idx) (by idx) (by idx) (by idx)
  generalize execAll (calls sh p256Ok jsonOk) L (lower (loadsPlan sh.vA Shape.cA 5) sh.firstReq
    sh.firstResp) s = s1 at m1 ok1 l1 a1 f1 ⊢
  have F1 : ∀ j, j < sh.firstReq → (j < 12 + sh.pw ∨ 17 + sh.pw ≤ j) → V s1 j = V s j :=
    fun j h1 h2 => f1 j (by intro i hi; idx) (by idx) (by idx)
  -- 2: call 0, the clientDataJSON hash
  have h01 : V s1 0 = L.base := (F1 0 (by idx) (by idx)).trans h0
  have alM1 : Aligned L.base s1.mem.length := by rw [m1]; exact alM
  have hin0 : (insC sh).map (s1.mem.getD · 0) = cdjW sh s.mem := by
    rw [m1]; exact map_getD_range s.mem 5 sh.cdjCells (by idx)
  obtain ⟨m2, ok2, l2, f2⟩ := exec_call (calls sh p256Ok jsonOk) L s1 0 (insC sh) (outsH sh)
    (sh.firstReq + 5) alM1 h01 (by idx) (by rw [l1]; simp only [length_insC, length_outsH]; idx)
    (by rw [m1]; exact range_lt 5 sh.cdjCells _ (by idx))
    (by rw [m1]; exact range_lt (19 + sh.cdjCells) 4 _ (by idx))
    (by rw [hin0]; exact length_bytesWords_sha256 _)
  rw [hin0] at m2
  generalize Step.exec (calls sh p256Ok jsonOk) L (callStep 0 (insC sh) (outsH sh) (sh.firstReq + 5))
    s1 = s2 at m2 ok2 l2 f2 ⊢
  have F2 : ∀ j, j < sh.firstReq → V s2 j = V s1 j := fun j h => f2 j (by idx)
  have lm2 : s2.mem.length = s.mem.length := by rw [m2, length_writeCells, m1]
  have M2 : ∀ c, s2.mem.getD c 0 = if 19 + sh.cdjCells ≤ c ∧ c < 19 + sh.cdjCells + 4 then
      (hashW sh s.mem).getD (c - (19 + sh.cdjCells)) 0 else s.mem.getD c 0 := by
    intro c
    rw [m2, cells_frame s1.mem (outsH sh) (19 + sh.cdjCells) 4 (calls sh p256Ok jsonOk 0 (cdjW sh s.mem)) rfl (length_bytesWords_sha256 _)
      (by rw [m1]; idx) c, m1]
    rfl
  -- 3: the hash words
  obtain ⟨m3, ok3, l3, a3, f3⟩ := exec_loads (calls sh p256Ok jsonOk) L sh.vH sh.cH
    (sh.firstReq + 5 + sh.cdjCells + 4) (sh.firstResp + 5) 4 s2 (by rw [lm2]; exact alM)
    (by rw [F2 0 (by idx)]; exact h01) (by intro i hi; rw [lm2]; idx) (by intro i hi; rw [l2, l1]; idx)
    (by intro i hi i' hi' h; simp only [Shape.vH] at h; omega) (by idx) (by idx) (by rw [l2, l1]; idx)
    (by rw [l2, l1]; idx)
  generalize execAll (calls sh p256Ok jsonOk) L (lower (loadsPlan sh.vH sh.cH 4)
    (sh.firstReq + 5 + sh.cdjCells + 4) (sh.firstResp + 5)) s2 = s3 at m3 ok3 l3 a3 f3 ⊢
  have F3 : ∀ j, j < sh.firstReq → (j < 17 + sh.pw ∨ 21 + sh.pw ≤ j) → V s3 j = V s2 j :=
    fun j h1 h2 => f3 j (by intro i hi; idx) (by idx) (by idx)
  have H3 : ∀ i < 4, V s3 (sh.vH i) = (hashW sh s.mem).getD i 0 := by
    intro i hi
    rw [a3 i hi, M2, ite_t (by idx), show sh.cH i - (19 + sh.cdjCells) = i by idx]
  have A3 : V s3 (sh.vA 4) = s.mem.getD 4 0 := by
    rw [F3 _ (by idx) (by idx), F2 _ (by idx)]; exact a1 4 (by omega)
  -- 4: the assembled message words
  have h03 : V s3 0 = L.base := by rw [F3 0 (by idx) (by idx), F2 0 (by idx)]; exact h01
  obtain ⟨ok4, l4, lm4, set4, mf4, f4⟩ := exec_stores (calls sh p256Ok jsonOk) L sh.vM sh.cM
    (fun i => sh.msgWord (4 + i)) (sh.firstReq + 5 + sh.cdjCells + 4 + 4) (sh.firstResp + 5 + 4)
    (fun j => j = sh.vA 4 ∨ j = sh.vH 0 ∨ j = sh.vH 1 ∨ j = sh.vH 2 ∨ j = sh.vH 3) s3 5 s3
    (by rw [m3, lm2]; exact alM) h03
    (by
      intro i hi s' hs'
      rw [eval_msgWord sh L s' i hi, eval_msgWord sh L s3 i hi, hs' (sh.vA 4) (Or.inl rfl),
        hs' (sh.vH 0) (Or.inr (Or.inl rfl)), hs' (sh.vH 1) (Or.inr (Or.inr (Or.inl rfl))),
        hs' (sh.vH 2) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
        hs' (sh.vH 3) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))])
    (by intro i hi; rw [eval_msgWord sh L s3 i hi])
    (fun j _ => rfl)
    (by intro i hi h; simp only [Shape.vM, Shape.vA, Shape.vH] at h; omega)
    (by intro k hk h; simp only [Shape.vA, Shape.vH] at h; omega)
    (by intro i hi; rw [m3, lm2]; idx)
    (by intro i hi i' hi' h; simp only [Shape.cM] at h; omega)
    (by intro i hi; rw [l3, l2, l1]; idx) (by idx) (by rw [l3, l2, l1]; idx)
  generalize execAll (calls sh p256Ok jsonOk) L (lower (storesPlan sh.vM sh.cM (fun i => sh.msgWord (4 + i)) 5)
    (sh.firstReq + 5 + sh.cdjCells + 4 + 4) (sh.firstResp + 5 + 4)) s3 = s4 at ok4 l4 lm4 set4 mf4 f4 ⊢
  have F4 : ∀ j, j < sh.firstReq → (j < 27 + 2 * sh.pw ∨ 32 + 2 * sh.pw ≤ j) → V s4 j = V s3 j :=
    fun j h1 h2 => f4 j (by intro i hi; idx) (by idx)
  have Lo4 : ∀ c, c < 19 + sh.cdjCells → s4.mem.getD c 0 = s.mem.getD c 0 := by
    intro c hc
    rw [mf4 c (by intro i hi; idx), m3, M2, ite_f (by omega)]
  have Mw4 : ∀ i < 5, s4.mem.getD (sh.cM i) 0 = (msgW sh s.mem).getD i 0 := by
    intro i hi
    rw [set4 i hi]
    show ((sh.msgWord (4 + i)).eval L s3).1 = _
    rw [eval_msgWord sh L s3 i hi, A3, H3 0 (by omega), H3 1 (by omega), H3 2 (by omega),
      H3 3 (by omega), getD_msgW sh s.mem i hi]
  have lm4' : s4.mem.length = s.mem.length := by rw [lm4, m3, lm2]
  -- 5: call 1, the message hash
  have h04 : V s4 0 = L.base := by rw [F4 0 (by idx) (by idx)]; exact h03
  have hin1 : (insAM sh).map (s4.mem.getD · 0) = s.mem.take 4 ++ msgW sh s.mem := by
    rw [insAM, List.map_append]
    refine congr (congrArg HAppend.hAppend ?_) ?_
    · rw [map_cells s4.mem _ (s.mem.getD · 0) (by
        intro c hc
        simp only [List.mem_map, List.mem_range, Shape.cA] at hc
        obtain ⟨a, ha, rfl⟩ := hc
        exact Lo4 _ (by omega))]
      exact map_cA s.mem (by idx)
    · refine (map_range_cells s4.mem (23 + sh.cdjCells) 5 (fun i => (msgW sh s.mem).getD i 0)
        (fun i hi => Mw4 i hi)).trans ?_
      have := range_map_getD_self (msgW sh s.mem) 0
      rwa [show (msgW sh s.mem).length = 5 by simp [msgW]] at this
  obtain ⟨m5, ok5, l5, f5⟩ := exec_call (calls sh p256Ok jsonOk) L s4 1 (insAM sh) (outsE sh)
    (sh.firstReq + 5 + sh.cdjCells + 4 + 4 + 5) (by rw [lm4']; exact alM) h04 (by idx)
    (by rw [l4, l3, l2, l1]; simp only [length_insAM, length_outsE]; idx)
    (by
      intro c hc
      rw [lm4']
      simp only [insAM, List.mem_append] at hc
      rcases hc with hc | hc
      · simp only [List.mem_map, List.mem_range, Shape.cA] at hc
        obtain ⟨a, ha, rfl⟩ := hc
        idx
      · have := mem_range_add (c₀ := 23 + sh.cdjCells) (n := 5) hc; idx)
    (by rw [lm4']; exact range_lt (28 + sh.cdjCells) 4 _ (by idx))
    (by rw [hin1]; exact length_bytesWords_sha256 _)
  rw [hin1] at m5
  generalize Step.exec (calls sh p256Ok jsonOk) L (callStep 1 (insAM sh) (outsE sh)
    (sh.firstReq + 5 + sh.cdjCells + 4 + 4 + 5)) s4 = s5 at m5 ok5 l5 f5 ⊢
  have F5 : ∀ j, j < sh.firstReq → V s5 j = V s4 j := fun j h => f5 j (by idx)
  have lm5 : s5.mem.length = s.mem.length := by rw [m5, length_writeCells, lm4']
  have M5 : ∀ c, s5.mem.getD c 0 = if 28 + sh.cdjCells ≤ c ∧ c < 28 + sh.cdjCells + 4 then
      (eW sh s.mem).getD (c - (28 + sh.cdjCells)) 0 else s4.mem.getD c 0 := by
    intro c
    rw [m5, cells_frame s4.mem (outsE sh) (28 + sh.cdjCells) 4 (calls sh p256Ok jsonOk 1 (s.mem.take 4 ++ msgW sh s.mem)) rfl (length_bytesWords_sha256 _)
      (by rw [lm4']; idx) c]
    rfl
  have Lo5 : ∀ c, c < 19 + sh.cdjCells → s5.mem.getD c 0 = s.mem.getD c 0 := by
    intro c hc; rw [M5, ite_f (by omega), Lo4 c hc]
  -- 6: call 2, the key commitment
  have h05 : V s5 0 = L.base := by rw [F5 0 (by idx)]; exact h04
  have hin2 : (insK sh).map (s5.mem.getD · 0) = keyW sh s.mem := by
    rw [map_cells s5.mem _ (s.mem.getD · 0) (by
      intro c hc
      have := mem_range_add (c₀ := 5 + sh.cdjCells) (n := 14) hc
      exact Lo5 c (by omega))]
    exact map_getD_range s.mem (5 + sh.cdjCells) 14 (by idx)
  obtain ⟨m6, ok6, l6, f6⟩ := exec_call (calls sh p256Ok jsonOk) L s5 2 (insK sh) (outsKH sh)
    (sh.firstReq + 5 + sh.cdjCells + 4 + 4 + 5 + 9 + 4) (by rw [lm5]; exact alM) h05 (by idx)
    (by rw [l5, l4, l3, l2, l1]; simp only [length_insK, length_outsKH]; idx)
    (by rw [lm5]; exact range_lt (5 + sh.cdjCells) 14 _ (by idx))
    (by rw [lm5]; exact range_lt (32 + sh.cdjCells) 4 _ (by idx))
    (by rw [hin2]; exact length_bytesWords_sha256 _)
  rw [hin2] at m6
  generalize Step.exec (calls sh p256Ok jsonOk) L (callStep 2 (insK sh) (outsKH sh)
    (sh.firstReq + 5 + sh.cdjCells + 4 + 4 + 5 + 9 + 4)) s5 = s6 at m6 ok6 l6 f6 ⊢
  have F6 : ∀ j, j < sh.firstReq → V s6 j = V s5 j := fun j h => f6 j (by idx)
  have lm6 : s6.mem.length = s.mem.length := by rw [m6, length_writeCells, lm5]
  have M6 : ∀ c, s6.mem.getD c 0 = if 32 + sh.cdjCells ≤ c ∧ c < 32 + sh.cdjCells + 4 then
      (khW sh s.mem).getD (c - (32 + sh.cdjCells)) 0 else s5.mem.getD c 0 := by
    intro c
    rw [m6, cells_frame s5.mem (outsKH sh) (32 + sh.cdjCells) 4 (calls sh p256Ok jsonOk 2 (keyW sh s.mem)) rfl (length_bytesWords_sha256 _)
      (by rw [lm5]; idx) c]
    rfl
  have Lo6 : ∀ c, c < 19 + sh.cdjCells → s6.mem.getD c 0 = s.mem.getD c 0 := by
    intro c hc; rw [M6, ite_f (by omega), Lo5 c hc]
  -- 7: call 3, P-256
  have h06 : V s6 0 = L.base := by rw [F6 0 (by idx)]; exact h05
  have hin3 : (insKE sh).map (s6.mem.getD · 0) = (keyW sh s.mem).take 10 ++ eW sh s.mem := by
    rw [insKE, List.map_append]
    refine congr (congrArg HAppend.hAppend ?_) ?_
    · rw [map_cells s6.mem _ (s.mem.getD · 0) (by
        intro c hc
        have := mem_range_add (c₀ := 5 + sh.cdjCells) (n := 10) hc
        exact Lo6 c (by omega))]
      refine (map_getD_range s.mem (5 + sh.cdjCells) 10 (by idx)).trans ?_
      rw [keyW, List.take_take]
      rfl
    · refine (map_range_cells s6.mem (28 + sh.cdjCells) 4 (fun i => (eW sh s.mem).getD i 0)
        (fun i hi => by
          rw [M6, ite_f (by omega), M5, ite_t (by omega),
            show 28 + sh.cdjCells + i - (28 + sh.cdjCells) = i by omega])).trans ?_
      have := range_map_getD_self (eW sh s.mem) 0
      rwa [length_eW] at this
  obtain ⟨m7, ok7, l7, f7⟩ := exec_call (calls sh p256Ok jsonOk) L s6 3 (insKE sh) [sh.cOkP]
    (sh.firstReq + 5 + sh.cdjCells + 4 + 4 + 5 + 9 + 4 + 14 + 4) (by rw [lm6]; exact alM) h06 (by idx)
    (by rw [l6, l5, l4, l3, l2, l1]; simp only [length_insKE, List.length_singleton]; idx)
    (by
      intro c hc
      rw [lm6]
      simp only [insKE, List.mem_append] at hc
      rcases hc with hc | hc
      · have := mem_range_add (c₀ := 5 + sh.cdjCells) (n := 10) hc; idx
      · have := mem_range_add (c₀ := 28 + sh.cdjCells) (n := 4) hc; idx)
    (by intro c hc; rw [lm6]; simp only [List.mem_singleton] at hc; subst hc; idx)
    (by rw [hin3]; rfl)
  rw [hin3] at m7
  generalize Step.exec (calls sh p256Ok jsonOk) L (callStep 3 (insKE sh) [sh.cOkP]
    (sh.firstReq + 5 + sh.cdjCells + 4 + 4 + 5 + 9 + 4 + 14 + 4)) s6 = s7 at m7 ok7 l7 f7 ⊢
  have F7 : ∀ j, j < sh.firstReq → V s7 j = V s6 j := fun j h => f7 j (by idx)
  have lm7 : s7.mem.length = s.mem.length := by rw [m7, length_writeCells, lm6]
  have M7 : ∀ c, s7.mem.getD c 0 = if c = sh.cOkP then okP sh p256Ok s.mem else s6.mem.getD c 0 := by
    intro c
    rw [m7]
    exact writeCells_one s6.mem sh.cOkP _ (by rw [lm6]; idx) c
  have Lo7 : ∀ c, c < 19 + sh.cdjCells → s7.mem.getD c 0 = s.mem.getD c 0 := by
    intro c hc; rw [M7, ite_f (by idx), Lo6 c hc]
  -- 8: call 4, the clientDataJSON automaton
  have h07 : V s7 0 = L.base := by rw [F7 0 (by idx)]; exact h06
  have hin4 : (insC sh).map (s7.mem.getD · 0) = cdjW sh s.mem := by
    rw [map_cells s7.mem _ (s.mem.getD · 0) (by
      intro c hc
      have := mem_range_add (c₀ := 5) (n := sh.cdjCells) hc
      exact Lo7 c (by omega))]
    exact map_getD_range s.mem 5 sh.cdjCells (by idx)
  obtain ⟨m8, ok8, l8, f8⟩ := exec_call (calls sh p256Ok jsonOk) L s7 4 (insC sh) [sh.cOkJ]
    (sh.firstReq + 5 + sh.cdjCells + 4 + 4 + 5 + 9 + 4 + 14 + 4 + 14 + 1) (by rw [lm7]; exact alM)
    h07 (by idx) (by rw [l7, l6, l5, l4, l3, l2, l1]; simp only [length_insC, List.length_singleton]; idx)
    (by rw [lm7]; exact range_lt 5 sh.cdjCells _ (by idx))
    (by intro c hc; rw [lm7]; simp only [List.mem_singleton] at hc; subst hc; idx)
    (by rw [hin4]; rfl)
  rw [hin4] at m8
  generalize Step.exec (calls sh p256Ok jsonOk) L (callStep 4 (insC sh) [sh.cOkJ]
    (sh.firstReq + 5 + sh.cdjCells + 4 + 4 + 5 + 9 + 4 + 14 + 4 + 14 + 1)) s7 = s8 at m8 ok8 l8 f8 ⊢
  have F8 : ∀ j, j < sh.firstReq → V s8 j = V s7 j := fun j h => f8 j (by idx)
  have lm8 : s8.mem.length = s.mem.length := by rw [m8, length_writeCells, lm7]
  have M8 : ∀ c, s8.mem.getD c 0 = if c = sh.cOkJ then okJ sh jsonOk s.mem else s7.mem.getD c 0 := by
    intro c
    rw [m8]
    exact writeCells_one s7.mem sh.cOkJ _ (by rw [lm7]; idx) c
  have Lo8 : ∀ c, c < 19 + sh.cdjCells → s8.mem.getD c 0 = s.mem.getD c 0 := by
    intro c hc; rw [M8, ite_f (by idx), Lo7 c hc]
  have hl8 : s8.vars.length = s.vars.length := by rw [l8, l7, l6, l5, l4, l3, l2, l1]
  have ok8' : s8.ok = s.ok := by rw [ok8, ok7, ok6, ok5, ok4, ok3, ok2, ok1]
  have h08 : V s8 0 = L.base := by rw [F8 0 (by idx)]; exact h07
  have alM8 : Aligned L.base s8.mem.length := by rw [lm8]; exact alM
  have I8 : ∀ j, j < 12 + sh.pw → V s8 j = V s j := by
    intro j hj
    rw [F8 j (by idx), F7 j (by idx), F6 j (by idx), F5 j (by idx), F4 j (by idx) (by idx),
      F3 j (by idx) (by idx), F2 j (by idx), F1 j (by idx) (by idx)]
  have I8A : ∀ i < 5, V s8 (sh.vA i) = s.mem.getD i 0 := by
    intro i hi
    rw [F8 _ (by idx), F7 _ (by idx), F6 _ (by idx), F5 _ (by idx), F4 _ (by idx) (by idx),
      F3 _ (by idx) (by idx), F2 _ (by idx), a1 i hi]
    rfl
  have I8H : ∀ i < 4, V s8 (sh.vH i) = (hashW sh s.mem).getD i 0 := by
    intro i hi
    rw [F8 _ (by idx), F7 _ (by idx), F6 _ (by idx), F5 _ (by idx), F4 _ (by idx) (by idx), H3 i hi]
  have KH8 : ∀ i < 4, s8.mem.getD (sh.cKH i) 0 = (khW sh s.mem).getD i 0 := by
    intro i hi
    rw [M8, ite_f (by idx), M7, ite_f (by idx), M6, ite_t (by idx),
      show sh.cKH i - (32 + sh.cdjCells) = i by idx]
  have P8 : s8.mem.getD sh.cOkP 0 = okP sh p256Ok s.mem := by rw [M8, ite_f (by idx), M7, ite_t rfl]
  have J8 : s8.mem.getD sh.cOkJ 0 = okJ sh jsonOk s.mem := by rw [M8, ite_t rfl]
  exact run_back sh p256Ok jsonOk L s s8 _ _ hN hM hpw hcl alM rfl rfl h08 lm8 hl8 ok8' Lo8 KH8 P8 J8 I8
    I8A I8H

end PanZk.Passkey.GlueSound
