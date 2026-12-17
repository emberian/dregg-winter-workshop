import PanZk.Zkvm.TransparentOpeningEntry
import PanZk.Zkvm.TransparentRunSound
import Dsig.Spine.BinPcsVerifyEval

/-! # The opening's field half: the column check from the claims region's run

`TransparentOpeningSound.Obligations` assumed the ring-switching column check of the arena's
claim and proof (`BinPcsVerify.colsOk`). The claims region (`SemVmQueryPhase.colsSrc`, its body
`colsProg`) makes it: lane `0`, called by the opening's entry on the first claim's point and lane
words (`TransparentOpeningEntry.opening_cols`), reads the claim's `bitVars` coordinates and value
and the proof's 64 lane values from the arena in five-word chunks (`tri_chunks`), folds the lanes
by the point's first six coordinates (`mleSP`, `tri_mleSP`), adds the value and traps unless the
sum is zero (`extNonZero`, `tri_extNonZero`). In characteristic two the fold is the column check's
inner product `Σ_u eq(z_lo, u) s_u` (`laneDot_eq_mleF`), so a status-`0` run of the lane has the
check (`tri_colsProg`), and `obligations_cols` proves it from the derivation of the book. The
program computes addresses in 64-bit words and the model reads word positions as natural numbers;
the emitter checks that the claim and the lane block lie below `2 ^ 64`. -/

namespace PanZk.Zkvm.TransparentOpeningField

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SpTri
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentOpeningSound (extW)
open Dsig.BinField (BinExt320)
open Dsig.Piop (CommRingOps LawfulCommRing)

set_option autoImplicit false

/-! ## Field arithmetic -/

theorem linVal_add2 (x : Nat → BinExt320) (a b : Nat) :
    linVal x 0 ([(a, 0), (b, 0)].map fun t => (t.1, t.2, (1 : BinExt320))) = x a + x b := by
  show CommRingOps.add (CommRingOps.add CommRingOps.zero (CommRingOps.mul CommRingOps.one (x a)))
    (CommRingOps.mul CommRingOps.one (x b)) = CommRingOps.add (x a) (x b)
  rw [LawfulCommRing.one_mul, LawfulCommRing.one_mul, LawfulCommRing.zero_add]

theorem tri_extAdd (E : Env) (P : Nat → Nat → Prop) (a b : Nat) :
    Tri E P (SP.extAdd a b) (fun r n e => P n r ∧ e = r + 1 ∧ (a < r → b < r → E.x r = E.x a + E.x b)) :=
  tri_conseq E (tri_extLinC E P 0 _) (fun _ _ h => h) fun r _ _ ⟨hP, he, hx⟩ => ⟨hP, he, fun ha hb => by
    rw [hx (by simp [ha, hb]), linVal_add2]⟩

/-! ## Field values from five-word chunks -/

theorem ofW_chunk (E : Env) (ws : List Nat) (f : Nat → BitVec 64) (hws : ∀ j < ws.length, E.w (ws.getD j 0) = f j)
    (o : Nat) (ho : o + 5 ≤ ws.length) : ofW (((ws.drop o).take 5).map E.w) = extW f o := by
  have g : ∀ k < 5, (((ws.drop o).take 5).map E.w).getD k 0#64 = f (o + k) := fun k hk => by
    rw [← hws (o + k) (by omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, hk, ite_true, List.getElem?_drop]
    rw [List.getElem?_eq_getElem (by omega)]
    rfl
  unfold ofW extW
  rw [g 0 (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide), g 4 (by decide), Nat.add_zero]

theorem mem_chunk {ws : List Nat} {o : Nat} {i : Nat} (h : i ∈ (ws.drop o).take 5) : i ∈ ws :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

/-- **Five-word chunks.** Field values built from the five words at `5 t` of `ws`, for `t` in `l`,
are the field values of `f` there, when `ws`'s word `j` holds `f j`. -/
theorem tri_chunks (E : Env) (ws : List Nat) (f : Nat → BitVec 64) (hws : ∀ j < ws.length, E.w (ws.getD j 0) = f j)
    (R : Nat → Nat → Prop) (hR : Mono R) : ∀ l : List Nat, (∀ t ∈ l, 5 * t + 5 ≤ ws.length) →
    Tri E (fun n e => R n e ∧ ∀ x ∈ ws, x < n) (l.mapM fun t => SP.extFromWords ((ws.drop (5 * t)).take 5))
      (fun zs n e => (R n e ∧ ∀ x ∈ ws, x < n) ∧ zs.length = l.length ∧ (∀ y ∈ zs, y < e) ∧
        ∀ k (hk : k < l.length), E.x (zs.getD k 0) = extW f (5 * l[k]))
  | [], _ => tri_ret E [] fun _ _ h => ⟨h, rfl, fun _ hy => absurd hy List.not_mem_nil,
      fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | t :: l, hl => by
    rw [List.mapM_cons]
    refine tri_bind E (tri_extFromWords E _ _) fun z => ?_
    have hmono : Mono fun _ e => z < e ∧ E.x z = extW f (5 * t) :=
      fun _ _ _ _ _ he ⟨h1, h2⟩ => ⟨by omega, h2⟩
    refine tri_bind E (tri_conseq E (tri_frame E (tri_chunks E ws f hws R hR l
      (fun t ht => hl t (List.mem_cons_of_mem _ ht))) _ hmono)
      (fun n e ⟨hP, he, hx⟩ => ⟨⟨hR n z n e (Nat.le_refl _) (by omega) hP.1, hP.2⟩, by omega,
        (hx fun i hi => hP.2 i (mem_chunk hi)).trans (ofW_chunk E ws f hws _ (hl t List.mem_cons_self))⟩)
      fun _ _ _ h => h) fun zs => ?_
    refine tri_ret E _ fun n e ⟨⟨hP, hl', hzs, hk⟩, hz, hzx⟩ => ⟨hP, by simp [hl'], fun y hy => ?_, fun k hk' => ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hz
      · exact hzs y hy
    · cases k with
      | zero => exact hzx
      | succ k => exact hk k (by simp at hk'; omega)

/-! ## A field value is zero -/

theorem limbs_getD (x : BinExt320) (k : Nat) (hk : k < 5) :
    (limbs x).getD k 0#64 = BitVec.ofNat 64 (PanZk.Zkvm.BinExtVole.limbOf x k) := by
  simp [limbs, List.getD_eq_getElem?_getD, hk]

/-- **`extNonZero`.** A clear result means the field value is zero. -/
theorem tri_extNonZero (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) (x : Nat) :
    Tri E (fun n e => R n e ∧ x < e) (extNonZero x)
      (fun b n e => R n e ∧ b < n ∧ ((E.w b).getLsbD 0 = false → E.x x = 0)) := by
  unfold extNonZero orAll
  refine tri_bind E (tri_extToWords E _ x) fun ws => ?_
  have hm : Mono fun n e => R n e ∧ ((∀ d ∈ ws, E.w d = 0#64) → E.x x = 0) :=
    fun n e n' e' h he ⟨h1, h2⟩ => ⟨hR n e n' e' h he h1, h2⟩
  refine tri_bind E (tri_bind E (tri_const E _ 0#64) fun z => tri_conseq E (tri_frame E
    (tri_orFold E (· = 0#64) (fun a b h => BitVec.or_eq_zero_iff.mp h) ws z) _ hm)
    (fun n e ⟨⟨a, ⟨hRa, hx⟩, hws, hz, hl⟩, hn, _⟩ => ⟨⟨by omega, fun d hd => by
      rw [hws] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega⟩,
      hR a e n e (by omega) (Nat.le_refl _) hRa, fun h0 => ?_⟩) fun r n e h => (⟨h.1.1, fun hr => (h.1.2 hr).2, h.2⟩ :
        r < n ∧ (E.w r = 0#64 → ∀ d ∈ ws, E.w d = 0#64) ∧ R n e ∧ ((∀ d ∈ ws, E.w d = 0#64) → E.x x = 0))) fun o => ?_
  · apply PanZk.Zkvm.TransparentRun.eq_zero_of_limbs
    intro k hk
    rw [← limbs_getD _ k hk, ← hl hx k hk]
    apply h0
    rw [hws]
    obtain rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    all_goals simp
  refine tri_conseq E (tri_neZero E _ o) (fun _ _ h => h) fun b n e ⟨⟨ho, hz, hR', hlim⟩, hn, hw⟩ =>
    ⟨hR _ _ _ _ (by omega) (Nat.le_refl _) hR', by omega, fun hb => ?_⟩
  rw [hw ho, PanZk.Zkvm.TransparentReplay.maskOf_bit, decide_eq_false_iff_not, Classical.not_not] at hb
  exact hlim (hz hb)

/-- `valBad`'s result is a value below the counter. -/
theorem tri_valBad_lt (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) (en c f : Nat) :
    Tri E R (valBad en c f) (fun b n e => R n e ∧ b < n) := by
  unfold valBad
  refine tri_seq E (SpGrows.readCells_grows ..) hR fun _ => ?_
  refine tri_seq E (SpGrows.grows_extToWords _) hR fun _ => ?_
  exact tri_conseq E (tri_frame E (tri_neqWords_lt E _ _) R hR) (fun _ _ h => ⟨trivial, h⟩)
    fun _ _ _ ⟨h1, h2⟩ => ⟨h2, h1⟩

/-! ## The multilinear extension by folds -/

/-- One fold of a table by the coordinate `r`: `s (2 j) + r (s (2 j) + s (2 j + 1))`. -/
def foldStep (r : BinExt320) (s : Nat → BinExt320) : Nat → BinExt320 := fun j =>
  CommRingOps.add (s (2 * j)) (CommRingOps.mul r (CommRingOps.add (s (2 * j)) (s (2 * j + 1))))

/-- The table after folding by each coordinate of `rs` in turn. -/
def mleF : List BinExt320 → (Nat → BinExt320) → Nat → BinExt320
  | [], s => s
  | r :: rs, s => mleF rs (foldStep r s)

theorem mleF_append (r : BinExt320) : ∀ (rs : List BinExt320) (s : Nat → BinExt320),
    mleF (rs ++ [r]) s = foldStep r (mleF rs s)
  | [], _ => rfl
  | r' :: rs, s => mleF_append r rs (foldStep r' s)

open Dsig.Spine.BinPcsVerifyEval (mle_add' mle_mul' sub_char2) in
/-- **The column check's inner product is the folded table** (characteristic two):
`Σ_u eq(z, u) s_u` is entry `0` of `s` folded by `z_0, z_1, …`. -/
theorem laneDot_eq_mleF : ∀ (rs : List BinExt320) (s : Nat → BinExt320), Dsig.Spine.laneDot rs s = mleF rs s 0
  | [], _ => rfl
  | r :: rs, s => by
    have ih := laneDot_eq_mleF rs (foldStep r s)
    unfold Dsig.Spine.laneDot at ih ⊢
    rw [mleF, ← ih]
    simp only [Dsig.Category.mle, Dsig.Spine.bitsNat, foldStep, mle_add', mle_mul', Bool.false_eq_true, ite_false,
      ite_true, Nat.zero_add, sub_char2 PanZk.Zkvm.BinExtVole.binExt_add_self]
    rw [LawfulCommRing.add_comm (Dsig.Category.mle rs fun bs => s (1 + 2 * Dsig.Spine.bitsNat bs))]
    simp only [Nat.add_comm 1]

/-! ## Folding by the program -/

theorem getD_mem {l : List Nat} {i : Nat} (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

/-- What `mleSP` has established after folding by `i` coordinates of `rs`: the table `cur`. -/
def MleInv (E : Env) (R : Nat → Nat → Prop) (vlen : Nat) (rs : List Nat) (s0 : Nat → BinExt320) (i : Nat)
    (cur : List Nat) (n e : Nat) : Prop :=
  R n e ∧ (∀ y ∈ rs, y < e) ∧ (∀ y ∈ cur, y < e) ∧ cur.length = vlen / 2 ^ i ∧
    ∀ j < cur.length, E.x (cur.getD j 0) = mleF ((rs.take i).map E.x) s0 j

theorem mleInv_mono (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) (vlen : Nat) (rs : List Nat)
    (s0 : Nat → BinExt320) (i : Nat) (cur : List Nat) : Mono (MleInv E R vlen rs s0 i cur) :=
  fun n e n' e' hn he ⟨h1, h2, h3, h4, h5⟩ =>
    ⟨hR n e n' e' hn he h1, fun y hy => by have := h2 y hy; omega, fun y hy => by have := h3 y hy; omega, h4, h5⟩

/-- **`mleSP`.** Folding the table `v` (entry `j` the field value `s0 j`) by the coordinates `rs`
gives entry `0` of `s0` folded by their values, when `v` has at least `2 ^ |rs|` entries. -/
theorem tri_mleSP (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) (v rs : List Nat) (s0 : Nat → BinExt320)
    (hv : ∀ j < v.length, E.x (v.getD j 0) = s0 j) (hlen : 2 ^ rs.length ≤ v.length) :
    Tri E (fun n e => R n e ∧ (∀ y ∈ v, y < e) ∧ ∀ y ∈ rs, y < e) (mleSP v rs)
      (fun d n e => R n e ∧ d < e ∧ E.x d = mleF (rs.map E.x) s0 0) := by
  unfold mleSP
  dsimp only
  refine tri_bind E (tri_conseq E (tri_forIn E rs _ (MleInv E R v.length rs s0) ?_ v)
    (fun n e ⟨h1, h2, h3⟩ => ⟨h1, h3, h2, by simp, fun j hj => by simpa [mleF] using hv j hj⟩)
    fun _ _ _ h => h) fun cur => ?_
  · intro i hi cur
    have hm := mleInv_mono E R hR v.length rs s0 i cur
    refine tri_bind E (tri_conseq E (tri_forIn E (List.range (cur.length / 2)) _
      (fun k nxt n e => MleInv E R v.length rs s0 i cur n e ∧ rs[i] < e ∧ nxt.length = k ∧ (∀ y ∈ nxt, y < e) ∧
        ∀ m < k, E.x (nxt.getD m 0) = foldStep (E.x rs[i]) (mleF ((rs.take i).map E.x) s0) m) ?_ [])
      (fun n e h => ⟨h, h.2.1 _ (List.getElem_mem hi), rfl, fun _ hy => absurd hy List.not_mem_nil,
        fun m hm => absurd hm (Nat.not_lt_zero _)⟩) fun _ _ _ h => h) fun nxt => ?_
    · intro k hk nxt
      simp only [List.length_range] at hk
      simp only [List.getElem_range]
      refine tri_bind E (tri_extAdd E _ _ _) fun s => ?_
      refine tri_bind E (tri_extMul E _ _ _) fun m => ?_
      refine tri_bind E (tri_extAdd E _ _ _) fun x => ?_
      refine tri_ret E _ fun n e ⟨⟨⟨⟨hI, hr, hl, hnx, hvals⟩, he1, hs⟩, he2, hmx⟩, he3, hx⟩ => ⟨_, rfl, ?_⟩
      have h2k : 2 * k + 1 < cur.length := by omega
      have ha : cur.getD (2 * k) 0 < s := hI.2.2.1 _ (getD_mem (by omega))
      have hb : cur.getD (2 * k + 1) 0 < s := hI.2.2.1 _ (getD_mem h2k)
      refine ⟨hm n s n e (Nat.le_refl _) (by omega) hI, by omega, by simp [hl], fun y hy => ?_, fun j hj => ?_⟩
      · rcases List.mem_append.mp hy with hy | hy
        · have := hnx y hy; omega
        · rw [List.mem_singleton.mp hy]; omega
      · by_cases hjk : j < k
        · rw [getD_append_lt _ _ _ _ (by omega)]
          exact hvals j hjk
        · have hj' : j = k := by omega
          subst hj'
          rw [getD_append_ge _ _ _ _ (by omega), hl, Nat.sub_self]
          show E.x x = _
          rw [hx (by omega) (by omega), hmx (by omega) (by omega), hs ha hb, hI.2.2.2.2 _ (by omega),
            hI.2.2.2.2 _ h2k]
          rfl
    · refine tri_ret E _ fun n e ⟨hI, _, hl, hnx, hvals⟩ => ⟨_, rfl, hI.1, hI.2.1, hnx, ?_, fun j hj => ?_⟩
      · rw [hl, List.length_range, hI.2.2.2.1, Nat.div_div_eq_div_mul, Nat.pow_succ]
      · rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append, List.map_singleton,
          mleF_append]
        exact hvals j (by rw [hl] at hj; exact hj)
  · refine tri_ret E _ fun n e ⟨h1, _, h3, h4, h5⟩ => ?_
    have hpos : 0 < cur.length := by
      rw [h4]
      exact Nat.div_pos hlen (Nat.two_pow_pos _)
    have hh : cur.headD 0 = cur.getD 0 0 := by
      cases cur with
      | nil => simp at hpos
      | cons a l => rfl
    refine ⟨h1, by rw [hh]; exact h3 _ (getD_mem hpos), ?_⟩
    rw [hh, h5 0 hpos, List.take_length]

/-! ## Small rules -/

theorem tri_pure_bind {α β : Type} (E : Env) {P : Nat → Nat → Prop} {a : α} {f : α → SP β}
    {Q : β → Nat → Nat → Prop} (h : Tri E P (f a) Q) : Tri E P (pure a >>= f) Q := h

/-- `addC x k` is `x + k`. -/
theorem tri_addC (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) (x k : Nat) :
    Tri E (fun n e => R n e ∧ x < n) (addC x k)
      (fun a n e => R n e ∧ a < n ∧ E.w a = E.w x + BitVec.ofNat 64 k) := by
  unfold addC
  split
  · rename_i hk
    subst hk
    exact tri_ret E _ fun n e ⟨h1, h2⟩ => ⟨h1, h2, by simp⟩
  · exact tri_conseq E (tri_addK E _ x _) (fun _ _ h => h) fun a n e ⟨⟨b, ⟨hRb, hxb⟩, hab⟩, hn, hw⟩ =>
      ⟨hR b e n e (by omega) (Nat.le_refl _) hRb, by omega, hw (by omega)⟩

theorem tri_orAll_all (E : Env) (B : List Nat) :
    Tri E (fun n _ => ∀ x ∈ B, x < n) (orAll B)
      (fun r n _ => r < n ∧ ((E.w r).getLsbD 0 = false → ∀ x ∈ B, (E.w x).getLsbD 0 = false)) := by
  have := tri_orAll E [] B
  rwa [List.nil_append] at this

theorem eq_of_add_eq_zero (a b : BinExt320) (h : a + b = 0) : a = b := by
  have e : a = CommRingOps.add (CommRingOps.add a b) b := by
    rw [LawfulCommRing.add_assoc, PanZk.Zkvm.BinExtVole.binExt_add_self, LawfulCommRing.add_zero]
  rw [e]
  show CommRingOps.add (a + b) b = b
  rw [h]
  exact LawfulCommRing.zero_add b

/-! ## The claims region's column check -/

theorem arenaWordsDyn_grows (en wa n : Nat) (par : Option Nat) : SpGrows.Grows (arenaWordsDyn en wa n par) := by
  unfold arenaWordsDyn
  grows
  all_goals first | exact SpGrows.readCells_grows ..

theorem addC_grows (x k : Nat) : SpGrows.Grows (addC x k) := by
  unfold addC; grows

theorem idx3_grows (b i : Nat) : SpGrows.Grows (idx3 b i) := by
  unfold idx3; grows

theorem readVal_grows (en c : Nat) : SpGrows.Grows (readVal en c) := by
  unfold readVal
  exact SpGrows.grows_bind (SpGrows.readCells_grows ..) fun _ => SpGrows.grows_extFromWords _

theorem valBad_grows (en c f : Nat) : SpGrows.Grows (valBad en c f) := by
  unfold valBad
  exact SpGrows.grows_bind (SpGrows.readCells_grows ..) fun _ => SpGrows.grows_bind (SpGrows.grows_extToWords _)
    fun _ => SpGrows.neqWords_grows ..

theorem streamExt_grows (en w0 : Nat) : SpGrows.Grows (streamExt en w0) := by
  unfold streamExt
  exact SpGrows.grows_bind (SpGrows.arenaWordsAt_grows ..) fun _ => SpGrows.grows_extFromWords _

theorem mleSP_grows (v rs : List Nat) : SpGrows.Grows (mleSP v rs) := by
  unfold mleSP; grows

theorem grows_callNext (c k a0 a1 : Nat) (cs : List Nat) : SpGrows.Grows (SP.callNext c k a0 a1 cs) :=
  SpGrows.grows_emit _ rfl rfl

theorem map_eq_range {α : Type} (zs : List Nat) (f : Nat → α) (g : Nat → α) (m : Nat) (hl : zs.length = m)
    (h : ∀ k < m, f (zs.getD k 0) = g k) : zs.map f = (List.range m).map g := by
  apply List.ext_getElem (by simp [hl])
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [← h k (by simpa [hl] using h1), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)]
  rfl

/-- The column check of claim `0` read from the heap's words: the claim's point (`r.bitVars`
coordinates from word `tP`), its value after it, and the 64 lane values from word `tL`. -/
def ColsAt (W : Nat → BitVec 64) (bitVars tP tL : Nat) : Prop :=
  Dsig.Spine.laneDot (((List.range bitVars).map fun k => extW W (tP + 5 * k)).take 6) (fun u => extW W (tL + 5 * u)) =
    extW W (tP + 5 * bitVars)

theorem extW_shift (W : Nat → BitVec 64) (t o : Nat) : extW (fun j => W (t + j)) o = extW W (t + o) :=
  PanZk.Zkvm.TransparentOpeningSound.extW_congr _ _ _ _ fun k _ => by rw [Nat.add_assoc]

set_option maxHeartbeats 2000000 in
/-- **The claims region checks the column check.** A run of `colsProg` whose operations hold, on
the point at word `tP` and the lanes at word `tL` (carried words `0` and `1`), the field shape's
first point, value and lane offsets those, and the reads inside the 64-bit address range, has
claim `0`'s column check (`ColsAt`). -/
theorem tri_colsProg (E : Env) (rid wId : Nat) (fd : FdShape) (la : AdvLay) (tP tL : Nat)
    (hP : tP + 5 * fd.bitVars < 2 ^ 64) (hL : tL < 2 ^ 64)
    (hpp : fd.points.headD 0 = tP) (hvv : fd.values.headD 0 = tP + 5 * fd.bitVars) (hll : fd.lanes.headD 0 = tL) :
    Tri E (fun n _ => (E.w 2 = BitVec.ofNat 64 tP ∧ E.w 3 = BitVec.ofNat 64 tL) ∧ 10 ≤ n) (colsProg rid wId fd la {})
      (fun _ _ _ => ColsAt (heapStream E.heap 0#64) fd.bitVars tP tL) := by
  generalize hW : heapStream E.heap 0#64 = W
  unfold colsProg
  refine tri_bind E (tri_const E _ 1#64) fun one => ?_
  let B : Nat → Nat → Prop := fun n _ => 10 ≤ n ∧ one < n ∧ E.w one = 1#64 ∧
    E.w 2 = BitVec.ofNat 64 tP ∧ E.w 3 = BitVec.ofNat 64 tL
  have hB : Mono B := fun _ _ _ _ h _ ⟨h1, h2, h3, h4, h5⟩ => ⟨by omega, by omega, h3, h4, h5⟩
  refine tri_conseq E (P := B) ?_ (fun n e ⟨⟨h23, h1⟩, hn, hw⟩ => ⟨by omega, by omega, hw, h23⟩) (fun _ _ _ h => h)
  have hen : ∀ n e, B n e → (E.w one).getLsbD 0 = true := fun _ _ h => by rw [h.2.2.1]; rfl
  refine tri_seq E (SpGrows.grows_const _) hB fun z => ?_
  refine tri_seq E (SpGrows.grows_const _) hB fun selfId => ?_
  refine tri_pure_bind E ?_
  refine tri_pure_bind E ?_
  refine tri_pure_bind E ?_
  refine tri_pure_bind E ?_
  refine tri_seq E (SpGrows.grows_mapM _ (fun _ => SpGrows.grows_pure _) _) hB fun epw => ?_
  refine tri_seq E (SpGrows.grows_pure _) hB fun pFC => ?_
  refine tri_seq E (SpGrows.grows_extFromWords _) hB fun ep => ?_
  refine tri_seq E (streamExt_grows ..) hB fun eta => ?_
  dsimp only
  -- the point's words
  refine tri_bind E (tri_conseq E (tri_frame E (tri_assume E ((E.w one).getLsbD 0 = true ∧ E.w 2 = BitVec.ofNat 64 tP)
    (arenaWordsDyn_grows ..) fun ⟨hen, h2⟩ => tri_arenaWordsDyn E one (2 + 0) (5 * fd.bitVars) tP _ hen h2 (by omega)
      (by split <;> simp only [hpp, or_true, true_or])) _ hB)
    (fun n e h => ⟨⟨⟨hen n e h, h.2.2.2.1⟩, h.2.1, by have := h.1; omega⟩, h⟩) fun _ _ _ h => h) fun zw => ?_
  -- the point's coordinates
  let S1 (zs : List Nat) : Nat → Nat → Prop := fun n e => B n e ∧ (∀ y ∈ zs, y < e) ∧ zs.length = fd.bitVars ∧
    ∀ k < fd.bitVars, E.x (zs.getD k 0) = extW W (tP + 5 * k)
  have hS1 : ∀ zs, Mono (S1 zs) := fun zs n e n' e' hn he ⟨h1, h2, h3, h4⟩ =>
    ⟨hB n e n' e' hn he h1, fun y hy => by have := h2 y hy; omega, h3, h4⟩
  refine tri_bind E (tri_conseq E (tri_assume E (zw.length = 5 * fd.bitVars ∧
      ∀ j < zw.length, E.w (zw.getD j 0) = (fun j => W (tP + j)) j)
    (SpGrows.grows_mapM _ (fun _ => SpGrows.grows_extFromWords _) _) fun ⟨hzl, hws⟩ =>
      tri_chunks E zw _ hws B hB (List.range fd.bitVars) fun t ht => by
        rw [hzl]; have := List.mem_range.mp ht; omega)
    (fun n e ⟨⟨hzl, hzn, hzw⟩, hBn⟩ => ⟨⟨hzl, fun j hj => by rw [← hW]; exact hzw j (by omega)⟩, hBn, hzn⟩)
    (fun zs n e ⟨⟨hBn, _⟩, hl, hzs, hk⟩ => (⟨hBn, hzs, by simpa using hl, fun k hk' => by
      rw [hk k (by simpa using hk'), List.getElem_range, extW_shift]⟩ : S1 zs n e))) fun zs => ?_
  -- the value
  refine tri_bind E (tri_conseq E (tri_addC E _ (hS1 zs) (2 + 0) (5 * fd.bitVars)) (fun n e h => ⟨h, by have := h.1.1; omega⟩)
    fun _ _ _ h => h) fun pV => ?_
  refine tri_bind E (tri_conseq E (tri_frame E (tri_assume E ((E.w one).getLsbD 0 = true ∧
      E.w pV = BitVec.ofNat 64 (tP + 5 * fd.bitVars)) (arenaWordsDyn_grows ..)
    fun ⟨hen, ht⟩ => tri_arenaWordsDyn E one pV 5 (tP + 5 * fd.bitVars) _ hen ht hP
      (by split <;> simp only [hvv, or_true, true_or])) _ (hS1 zs))
    (fun n e ⟨h, hpv, hw⟩ => ⟨⟨⟨hen n e h.1, by rw [hw, h.1.2.2.2.1, BitVec.ofNat_add_ofNat]⟩, h.1.2.1, hpv⟩, h⟩)
    fun _ _ _ h => h) fun vw => ?_
  let S2 (zs : List Nat) (v : Nat) : Nat → Nat → Prop := fun n e => S1 zs n e ∧ v < e ∧
    E.x v = extW W (tP + 5 * fd.bitVars)
  have hS2 : ∀ zs v, Mono (S2 zs v) := fun zs v n e n' e' hn he ⟨h1, h2, h3⟩ =>
    ⟨hS1 zs n e n' e' hn he h1, by omega, h3⟩
  refine tri_bind E (tri_conseq E (tri_extFromWords E _ vw) (fun _ _ h => h)
    fun v n e ⟨⟨⟨hvl, hvn, hvw⟩, hS⟩, he, hx⟩ => (⟨hS1 zs n v n e (Nat.le_refl _) (by omega) hS, by omega, by
      have := ofW_chunk E vw (fun j => W (tP + 5 * fd.bitVars + j)) (fun j hj => by
        rw [← hW]; exact hvw j (by omega)) 0 (by omega)
      rw [List.drop_zero, List.take_of_length_le (by omega)] at this
      rw [hx hvn, this, extW_shift, Nat.add_zero]⟩ : S2 zs v n e)) fun v => ?_
  -- the lanes
  refine tri_bind E (tri_conseq E (tri_frame E (tri_assume E ((E.w one).getLsbD 0 = true ∧ E.w 3 = BitVec.ofNat 64 tL)
    (arenaWordsDyn_grows ..) fun ⟨hen, h3⟩ => tri_arenaWordsDyn E one (2 + 1) 320 tL _ hen h3 hL
      (by simp only [hll, or_true])) _ (hS2 zs v))
    (fun n e h => ⟨⟨⟨hen n e h.1.1, h.1.1.2.2.2.2⟩, h.1.1.2.1, by have := h.1.1.1; omega⟩, h⟩) fun _ _ _ h => h)
    fun lw => ?_
  let S3 (zs : List Nat) (v : Nat) (le : List Nat) : Nat → Nat → Prop := fun n e => S2 zs v n e ∧
    (∀ y ∈ le, y < e) ∧ le.length = 64 ∧ ∀ u < 64, E.x (le.getD u 0) = extW W (tL + 5 * u)
  have hS3 : ∀ zs v le, Mono (S3 zs v le) := fun zs v le n e n' e' hn he ⟨h1, h2, h3, h4⟩ =>
    ⟨hS2 zs v n e n' e' hn he h1, fun y hy => by have := h2 y hy; omega, h3, h4⟩
  refine tri_bind E (tri_conseq E (tri_assume E (lw.length = 320 ∧
      ∀ j < lw.length, E.w (lw.getD j 0) = (fun j => W (tL + j)) j)
    (SpGrows.grows_mapM _ (fun _ => SpGrows.grows_extFromWords _) _) fun ⟨hll', hws⟩ =>
      tri_chunks E lw _ hws (S2 zs v) (hS2 zs v) (List.range 64) fun t ht => by
        rw [hll']; have := List.mem_range.mp ht; omega)
    (fun n e ⟨⟨hzl, hzn, hzw⟩, hS⟩ => ⟨⟨hzl, fun j hj => by rw [← hW]; exact hzw j (by omega)⟩, hS, hzn⟩)
    (fun le n e ⟨⟨hS, _⟩, hl, hzs, hk⟩ => (⟨hS, hzs, by simpa using hl, fun k hk' => by
      rw [hk k (by simpa using hk'), List.getElem_range, extW_shift]⟩ : S3 zs v le n e))) fun le => ?_
  -- the column check's inner product
  refine tri_bind E (tri_conseq E (tri_assume E (le.length = 64 ∧
      ∀ j < le.length, E.x (le.getD j 0) = (fun u => extW W (tL + 5 * u)) j) (mleSP_grows ..)
      fun ⟨hl64, hv⟩ => tri_mleSP E (S3 zs v le) (hS3 zs v le) le (zs.take 6) _ hv (by
        rw [hl64]; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (List.length_take_le 6 zs)) (by decide)))
    (fun n e h => ⟨⟨h.2.2.1, fun j hj => h.2.2.2 j (by omega)⟩, h, h.2.1,
      fun y hy => h.1.1.2.1 y (List.mem_of_mem_take hy)⟩) fun _ _ _ h => h) fun d => ?_
  refine tri_bind E (tri_extAdd E _ d v) fun dv => ?_
  let S4 (badC : Nat) : Nat → Nat → Prop := fun n e => B n e ∧ badC < n ∧
    ((E.w badC).getLsbD 0 = false → ColsAt W fd.bitVars tP tL)
  have hS4 : ∀ badC, Mono (S4 badC) := fun badC n e n' e' hn he ⟨h1, h2, h3⟩ =>
    ⟨hB n e n' e' hn he h1, by omega, h3⟩
  have hR : Mono fun n e => B n e ∧ (E.x dv = 0 → ColsAt W fd.bitVars tP tL) :=
    fun n e n' e' hn he ⟨h1, h2⟩ => ⟨hB n e n' e' hn he h1, h2⟩
  refine tri_bind E (tri_conseq E (tri_extNonZero E _ hR dv)
    (fun n e ⟨⟨⟨⟨⟨hBn, hzs, hzl, hzx⟩, hv, hvx⟩, _, _, _⟩, hd, hdx⟩, he, hdv⟩ => ⟨⟨hBn, fun h0 => ?_⟩, by omega⟩)
    fun badC n e ⟨⟨hBn, hC⟩, hb, hz⟩ => (⟨hBn, hb, fun h => hC (hz h)⟩ : S4 badC n e)) fun badC => ?_
  · rw [hdv hd hv] at h0
    have h1 := eq_of_add_eq_zero _ _ h0
    rw [hdx, hvx, List.map_take, map_eq_range zs E.x _ fd.bitVars hzl hzx, ← laneDot_eq_mleF] at h1
    exact h1
  have hS := hS4 badC
  refine tri_seq E (addC_grows ..) hS fun cb => ?_
  refine tri_seq E (SpGrows.grows_shl ..) hS fun i64 => ?_
  refine tri_seq E (idx3_grows ..) hS fun cur => ?_
  refine tri_seq E (SpGrows.grows_neZero ..) hS fun notFirst => ?_
  refine tri_seq E (SpGrows.grows_subK ..) hS fun prev => ?_
  let S5 (badP : List Nat) : Nat → Nat → Prop := fun n e => S4 badC n e ∧ ∀ y ∈ badP, y < n
  have hS5 : ∀ badP, Mono (S5 badP) := fun badP n e n' e' hn he ⟨h1, h2⟩ =>
    ⟨hS n e n' e' hn he h1, fun y hy => by have := h2 y hy; omega⟩
  refine tri_bind E (tri_conseq E (tri_forIn E (List.range 64) _ (fun _ => S5) ?_ [])
    (fun n e h => ⟨h, fun _ hy => absurd hy List.not_mem_nil⟩) fun _ _ _ h => h) fun badP => ?_
  · intro k _ badP
    have hI := hS5 badP
    refine tri_seq E (addC_grows ..) hI fun pa => ?_
    refine tri_seq E (readVal_grows ..) hI fun pc => ?_
    refine tri_ite E _ (fun _ => ?_) (fun _ => ?_)
    all_goals
      refine tri_seq E (by first | exact SpGrows.grows_pure _ | exact SpGrows.grows_extMul _ _) hI fun t => ?_
      refine tri_seq E (SpGrows.grows_extAdd ..) hI fun c => ?_
      refine tri_seq E (addC_grows ..) hI fun ca => ?_
      refine tri_bind E (tri_valBad_lt E _ hI _ _ _) fun b => ?_
      exact tri_ret E _ fun n e ⟨⟨hS', hbs⟩, hb⟩ => ⟨_, rfl, hS', fun y hy => by
        rcases List.mem_append.mp hy with hy | hy
        · exact hbs y hy
        · rw [List.mem_singleton.mp hy]; exact hb⟩
  have hS' := hS5 badP
  refine tri_seq E (SpGrows.grows_const _) hS' fun _ => ?_
  refine tri_seq E (SpGrows.grows_callC ..) hS' fun _ => ?_
  refine tri_seq E (SpGrows.grows_addK ..) hS' fun i1 => ?_
  refine tri_seq E (SpGrows.grows_ltu ..) hS' fun more => ?_
  refine tri_seq E (SpGrows.grows_extMul ..) hS' fun _ => ?_
  refine tri_seq E (SpGrows.grows_extToWords ..) hS' fun _ => ?_
  refine tri_seq E (addC_grows ..) hS' fun _ => ?_
  refine tri_seq E (addC_grows ..) hS' fun _ => ?_
  refine tri_bind E (tri_conseq E (tri_frame E (tri_orAll_all E ([badC] ++ badP)) _ hS')
    (fun n e h => ⟨fun x hx => ?_, h⟩) fun _ _ _ h => h) fun bad => ?_
  · rcases List.mem_append.mp hx with hx | hx
    · rw [List.mem_singleton.mp hx]; exact h.1.2.1
    · exact h.2 x hx
  refine tri_bind E (tri_trapIf E _ bad) fun _ => ?_
  refine tri_conseq E (tri_grows E (SpGrows.grows_bind (grows_callNext ..) fun _ => SpGrows.grows_mux ..)
    (fun _ _ => ColsAt W fd.bitVars tP tL) fun _ _ _ _ _ _ h => h) (fun n e ⟨⟨⟨hb, hclr⟩, ⟨_, _, hC⟩, _⟩, htr⟩ =>
      hC (hclr (htr hb) badC (by simp))) fun _ _ _ h => h

theorem extNonZero_grows (x : Nat) : SpGrows.Grows (extNonZero x) := by
  unfold extNonZero
  exact SpGrows.grows_bind (SpGrows.grows_extToWords _) fun _ => SpGrows.grows_bind (SpGrows.orAll_grows _)
    fun _ => SpGrows.grows_neZero _

/-! ## The open lemma `cols` from the derivation -/

open PanZk.Zkvm.TransparentOpening (openingPlan claimWord bindProg bindPairs stateWord rootWord openingBook)
open PanZk.Zkvm.TransparentEmit (Step Opening book bookChecked nRegions)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentOpeningSound (claimAt arenaProof)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

theorem laneDot_congr (z : List BinExt320) (s s' : Nat → BinExt320) (h : ∀ u < 2 ^ z.length, s u = s' u) :
    Dsig.Spine.laneDot z s = Dsig.Spine.laneDot z s' :=
  Dsig.Spine.mle_congr_len z _ _ fun bs hbs => h _ (hbs ▸ Dsig.Spine.bitsNat_lt bs)

/-- The bound opening's first claim point and value are at the claim word. -/
theorem fdShape_points (r : Row) (hne : (openingPlan r).offsets.lanes ≠ []) :
    (fdShape r (openingPlan r)).points.headD 0 = claimWord r ∧
      (fdShape r (openingPlan r)).values.headD 0 = claimWord r + 5 * r.bitVars := by
  obtain ⟨o, os, hos⟩ := List.exists_cons_of_ne_nil hne
  have hb : (openingPlan r).isBound = true := rfl
  unfold fdShape
  simp only [hb, ite_true, hos, List.length_cons, List.range_succ_eq_map, List.map_cons, List.headD_cons]
  simp only [Nat.zero_mul, Nat.add_zero]
  exact ⟨rfl, rfl⟩

/-- **The column check from the claims region's run**: `ColsAt` on the claim word and the lanes'
offset is `colsOk` on the arena's claim and proof. -/
theorem colsOk_of_colsAt (r : Row) (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (hne : (openingPlan r).offsets.lanes ≠ [])
    (h : ColsAt (heapStream heap 0#64) r.bitVars (claimWord r) ((openingPlan r).offsets.lanes.headD 0)) :
    Dsig.Spine.BinPcsVerify.colsOk [claimAt (heapStream heap 0#64) (claimWord r) 5 r.bitVars] (arenaProof r heap) =
      true := by
  obtain ⟨o, os, hos⟩ := List.exists_cons_of_ne_nil hne
  have hl : (arenaProof r heap).lanes = (openingPlan r).offsets.lanes.map fun o =>
      (List.range 64).map fun u => extW (heapStream heap 0#64) (o + 5 * u) := rfl
  simp only [Dsig.Spine.BinPcsVerify.colsOk, List.length_singleton, List.range_one, List.all_cons, List.all_nil,
    Bool.and_true, decide_eq_true_eq, List.getD_cons_zero]
  unfold ColsAt at h
  rw [hos, List.headD_cons] at h
  unfold claimAt
  dsimp only
  rw [← h]
  apply laneDot_congr
  intro u hu
  have hu64 : u < 64 := Nat.lt_of_lt_of_le hu (Nat.le_trans (Nat.pow_le_pow_right (by decide)
    (List.length_take_le 6 _)) (by decide))
  unfold Dsig.Spine.BinPcsVerify.laneEvalsOf
  rw [hl, hos]
  simp [List.getD_eq_getElem?_getD, hu64]

/-- The claims region's reads lie below `2 ^ 64`, from `openingChecked`. -/
theorem openingChecked_addr (r : Row) (p : SemVmTranscript.TxPlan) (srcs : List SemSrc) (base : Nat)
    (h : TransparentOpening.openingChecked r p srcs base = true) :
    2 * boundClaimsCell p.arena r.folds.length + 5 * r.bitVars + 5 < 2 ^ 64 ∧
      ∀ o ∈ p.offsets.lanes, o + 320 < 2 ^ 64 := by
  simp only [TransparentOpening.openingChecked, TransparentOpening.addrChecked, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true] at h
  exact h.1.2

attribute [local irreducible] SP.regionC

/-- **The open lemma `cols`, from the derivation**: the ring-switching column check holds of the
arena's claim and proof. The claims region's lane `0` derives with status `0`
(`TransparentOpeningEntry.opening_cols`); its run reads the claim's point and value and the
proof's 64 lane values from the arena, folds the lanes by the point's first six coordinates
(`mleSP`, `laneDot_eq_mleF`) and traps unless the fold is the value (`tri_colsProg`).
Hypotheses as `TransparentOpeningEntry.opening_chain`'s. -/
theorem obligations_cols (steps : List Step) (calls : List (Nat × Bool)) (op : Opening) (r : Row)
    (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r)), openingBook r desc (4 + nRegions steps), openingPlan r, r⟩)
    (hchk : bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : SRec)
    (hder : BookSem (book steps calls op) heap (realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64) :
    Dsig.Spine.BinPcsVerify.colsOk [claimAt (heapStream heap 0#64) (claimWord r) 5 r.bitVars] (arenaProof r heap) =
      true := by
  obtain ⟨-, -, -, -, -, -, -, -, hoc, -, -⟩ := TransparentDuplex.bookChecked_facts steps calls op hchk
  rw [hop] at hoc
  have haddr : claimWord r + 5 * r.bitVars + 5 < 2 ^ 64 ∧ ∀ o ∈ (openingPlan r).offsets.lanes, o + 320 < 2 ^ 64 :=
    openingChecked_addr _ _ _ _ hoc
  obtain ⟨hsrc, p, f, ret, fuel, hrec⟩ := TransparentOpeningEntry.opening_cols steps calls op r desc rootPos claimOff
    hop hchk heap r0 hder hreg hsel hstatus
  obtain ⟨-, -, hsh, -⟩ := TransparentOpeningEntry.opening_chain steps calls op r desc rootPos claimOff hop hchk heap r0
    hder hreg hsel hstatus
  have hne : (openingPlan r).offsets.lanes ≠ [] := by
    intro h
    simp [TransparentOpening.shapeChecked, h] at hsh
  obtain ⟨hpp, hvv⟩ := fdShape_points r hne
  have hL : (openingPlan r).offsets.lanes.headD 0 + 320 < 2 ^ 64 := by
    obtain ⟨o, os, hos⟩ := List.exists_cons_of_ne_nil hne
    have := haddr.2 o (by rw [hos]; exact List.mem_cons_self)
    rw [hos]
    exact this
  obtain ⟨-, E, hE, -, -, -, htri⟩ := region_tri _ heap _ _ "binpcs_claims" 1 8 _ hsrc _ hrec rfl rfl
  obtain ⟨_, _, _, hcols, -⟩ := htri _ _ (tri_colsProg E _ _ _ _ (claimWord r)
    ((openingPlan r).offsets.lanes.headD 0)
    (by have := haddr.1; show claimWord r + 5 * r.bitVars < 2 ^ 64; omega) (by omega) hpp hvv rfl)
    fun hin => ⟨⟨by rw [hin 2 (by omega), ← hpp]; rfl, by rw [hin 3 (by omega)]; rfl⟩, Nat.le_refl _⟩
  rw [hE] at hcols
  exact colsOk_of_colsAt r heap hne hcols

#assert_std_axioms linVal_add2 tri_extAdd ofW_chunk tri_chunks tri_extNonZero tri_valBad_lt mleF_append laneDot_eq_mleF
  tri_mleSP tri_addC tri_orAll_all eq_of_add_eq_zero map_eq_range tri_colsProg
  laneDot_congr fdShape_points colsOk_of_colsAt openingChecked_addr obligations_cols

end PanZk.Zkvm.TransparentOpeningField
