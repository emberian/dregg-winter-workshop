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
the emitter checks that the claim and the lane block lie below `2 ^ 64` (`fieldChecked`).

The sum-check's end (`BinPcsVerify.sumcheckOk`) is the sum-check end region's run
(`SemVmQueryPhase.finSrc`, its body `finProg`, `finSrc_eq`): from the advice `sigma` it replays each
round on the arena's message, fold term and coins, `q(a) + b e(a)` in a fold round and `q(a)` in a
tail round (`affNext_fold`, `affNext_tail`), and traps unless the claim is the advice final
evaluation times the advice `W` (`tri_finProg`). The entry passes the field half the codeword cell
the header names (`qpEntryMerged_fieldP`, `opening_fieldP`), the record of the region derives with
status `0` (`opening_fin`), the rounds' messages and coins are the arena's at the field shape's
offsets (`roundsAt_coins`, from the coin positions `coinPos_fold`, `coinPos_tail`), and
`obligations_sumcheck` proves `sumcheckOk` from the derivation and the three advice values, which
`TransparentOpeningSig.obligations_sig`, `TransparentOpeningFe.obligations_fe` and
`TransparentOpeningW.obligations_w` prove from the derivation. -/

namespace PanZk.Zkvm.TransparentOpeningField

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SpTri
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentOpeningSound (extW advVal)
open Dsig.BinField (BinExt320)
open Dsig.Piop (CommRingOps LawfulCommRing)
open PanZk.Zkvm.TransparentReplay (cellWord)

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

/-! ## Advice reads -/

open PanZk.Zkvm.BinExtVole (limbOf limbOf_ofWords_0 limbOf_ofWords_1 limbOf_ofWords_2 limbOf_ofWords_3
  limbOf_ofWords_4 coord ext_coord)

theorem limbOf_lt (x : BinExt320) (l : Nat) : limbOf x l < 2 ^ 64 := (x.1.getD l CommRingOps.zero).isLt

/-- A field value is the field value of its five limbs. -/
theorem ofWords_limbOf (x : BinExt320) :
    BinExt320.ofWords (limbOf x 0) (limbOf x 1) (limbOf x 2) (limbOf x 3) (limbOf x 4) = x := by
  apply ext_coord
  intro c hc
  unfold coord
  obtain h | h | h | h | h : c / 64 = 0 ∨ c / 64 = 1 ∨ c / 64 = 2 ∨ c / 64 = 3 ∨ c / 64 = 4 := by omega
  · rw [h, limbOf_ofWords_0, Nat.mod_eq_of_lt (limbOf_lt _ _)]
  · rw [h, limbOf_ofWords_1, Nat.mod_eq_of_lt (limbOf_lt _ _)]
  · rw [h, limbOf_ofWords_2, Nat.mod_eq_of_lt (limbOf_lt _ _)]
  · rw [h, limbOf_ofWords_3, Nat.mod_eq_of_lt (limbOf_lt _ _)]
  · rw [h, limbOf_ofWords_4, Nat.mod_eq_of_lt (limbOf_lt _ _)]

theorem limbs_getD_toNat (x : BinExt320) (k : Nat) (hk : k < 5) : ((limbs x).getD k 0#64).toNat = limbOf x k := by
  rw [PanZk.Zkvm.TransparentOpeningField.limbs_getD x k hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (limbOf_lt _ _)]

/-- An advice cell whose five words are a field value's limbs holds the field value. -/
theorem advVal_of_limbs (heap : BitVec 64 → BitVec 64 × BitVec 64) (a : BitVec 64) (x : BinExt320)
    (h : ∀ k < 5, cellWord heap a k = (limbs x).getD k 0#64) : advVal heap a = x := by
  unfold advVal
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    limbs_getD_toNat x 0 (by decide), limbs_getD_toNat x 1 (by decide), limbs_getD_toNat x 2 (by decide),
    limbs_getD_toNat x 3 (by decide), limbs_getD_toNat x 4 (by decide), ofWords_limbOf]

/-- **`valBad`**, enabled: a clear result means the advice cell at `c` holds `f`'s value. -/
theorem tri_valBad (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) (en c f : Nat) (hen : (E.w en).getLsbD 0 = true) :
    Tri E (fun n e => R n e ∧ en < n ∧ c < n ∧ f < e) (valBad en c f)
      (fun b n e => R n e ∧ b < n ∧ ((E.w b).getLsbD 0 = false → advVal E.heap (E.w c) = E.x f)) := by
  unfold valBad
  refine tri_bind E (tri_conseq E (tri_frame E (tri_readCells E en c 3 hen) (fun n e => R n e ∧ f < e)
    (fun n e n' e' hn he ⟨h1, h2⟩ => ⟨hR n e n' e' hn he h1, by omega⟩))
    (fun n e ⟨h, h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h, h3⟩) fun _ _ _ h => h) fun ws => ?_
  refine tri_bind E (tri_extToWords E _ f) fun fw => ?_
  let F : Nat → Nat → Prop := fun n e => R n e ∧ (∀ m < 6, E.w (ws.getD m 0) = cellWord E.heap (E.w c) m) ∧
    ws.length = 6 ∧ ∃ a, fw = [a, a + 1, a + 2, a + 3, a + 4] ∧ ∀ k < 5, E.w (a + k) = (limbs (E.x f)).getD k 0#64
  have hF : Mono F := fun n e n' e' hn he ⟨h1, h2⟩ => ⟨hR n e n' e' hn he h1, h2⟩
  refine tri_conseq E (tri_frame E (tri_neqWords E (ws.take 5) fw) F hF)
    (fun n e ⟨a, ⟨⟨_, _, hl, hws, hw⟩, hRn, hf⟩, hfw, hn, hlim⟩ => ⟨fun x hx => ?_,
      hR _ _ _ _ (by omega) (Nat.le_refl _) hRn, hw, hl, a, hfw, hlim hf⟩)
    fun b n e ⟨⟨hb, hcl⟩, hRn, hw, hl, a, hfw, hlim⟩ => ⟨hRn, hb, fun h0 => advVal_of_limbs _ _ _ fun k hk => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · have := hws x (List.mem_of_mem_take hx); omega
    · rw [hfw] at hx; simp at hx; omega
  · have hlen : k < ((ws.take 5).zip fw).length := by simp [hl, hfw]; omega
    have hmem := List.getElem_mem hlen
    rw [List.getElem_zip] at hmem
    have := hcl h0 _ hmem
    rw [← hw k (by omega), ← hlim k hk]
    subst hfw
    obtain rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    all_goals simpa [List.getD_eq_getElem?_getD, List.getElem_take, List.getElem?_eq_getElem, hl] using this

/-- **`readCells`, switched off**: every word read is `0`. -/
theorem tri_readCellsOff (E : Env) (en c k : Nat) (hen : (E.w en).getLsbD 0 = false) :
    Tri E (fun n _ => en < n) (readCells en c k)
      (fun ws n _ => en < n ∧ ws.length = 2 * k ∧ (∀ x ∈ ws, x < n) ∧ ∀ m < 2 * k, E.w (ws.getD m 0) = 0#64) := by
  unfold readCells
  simp only [bind_pure]
  let I : Nat → List Nat → Nat → Nat → Prop := fun i ws n _ => en < n ∧ ws.length = 2 * i ∧ (∀ x ∈ ws, x < n) ∧
    ∀ m < 2 * i, E.w (ws.getD m 0) = 0#64
  have hI : ∀ i ws, Mono (I i ws) := fun i ws n e n' e' hn _ ⟨h1, h2, h3, h4⟩ =>
    ⟨by omega, h2, fun x hx => by have := h3 x hx; omega, h4⟩
  refine tri_conseq E (tri_forIn E (List.range k) _ I ?_ [])
    (fun n _ h => ⟨h, rfl, by simp, fun m hm => absurd hm (by omega)⟩) fun ws n e h => by
      rwa [List.length_range] at h
  intro i hi ws
  simp only [List.getElem_range]
  have stepRead : ∀ ad, Tri E (I i ws) (SP.consRead en ad >>= fun x => pure (ForInStep.yield (ws ++ [x.1, x.2])))
      (fun r n e => ∃ b', r = .yield b' ∧ I (i + 1) b' n e) := by
    intro ad
    refine tri_bind E (tri_consReadOff E _ en ad) fun xy => ?_
    obtain ⟨x, y⟩ := xy
    refine tri_ret E _ fun n e ⟨⟨h1, h2, h3, h4⟩, hy, hn, hrd⟩ => ?_
    dsimp only at hy hn hrd
    subst hy hn
    obtain ⟨hx0, hx1⟩ := hrd h1 hen
    refine ⟨_, rfl, by omega, by simp [h2]; omega, fun z hz => ?_, fun m hm => ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with hz | rfl | rfl
      · have := h3 z hz; omega
      · omega
      · omega
    · by_cases hm' : m < 2 * i
      · rw [getD_append_lt _ _ _ _ (by omega)]
        exact h4 m hm'
      · rw [getD_append_ge _ _ _ _ (by omega), h2]
        rcases (show m = 2 * i ∨ m = 2 * i + 1 by omega) with rfl | rfl
        · simpa using hx0
        · simpa [show 2 * i + 1 - 2 * i = 1 by omega] using hx1
  refine tri_ite E _ (fun _ => tri_seq E (SpGrows.grows_pure _) (hI i ws) stepRead)
    fun _ => tri_seq E (SpGrows.grows_addK ..) (hI i ws) stepRead

/-- **`readVal`, switched off**: the value read is `0`. -/
theorem tri_readValOff (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) (en c : Nat)
    (hen : (E.w en).getLsbD 0 = false) :
    Tri E (fun n e => R n e ∧ en < n) (readVal en c) (fun x n e => R n e ∧ x < e ∧ E.x x = 0) := by
  unfold readVal
  refine tri_bind E (tri_conseq E (tri_frame E (tri_readCellsOff E en c 3 hen) R hR)
    (fun n e ⟨h, h1⟩ => ⟨h1, h⟩) fun _ _ _ h => h) fun ws => ?_
  refine tri_conseq E (tri_extFromWords E _ _) (fun _ _ h => h)
    fun x n e ⟨⟨⟨_, hl, hws, hw⟩, hR'⟩, he, hx⟩ => ⟨hR n x n e (Nat.le_refl _) (by omega) hR', by omega, ?_⟩
  rw [hx (fun i hi => hws i (List.mem_of_mem_take hi))]
  have g : ∀ k < 5, ((ws.take 5).map E.w).getD k 0#64 = 0#64 := fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take_of_lt hk,
      List.getElem?_eq_getElem (by omega), Option.map_some, Option.getD_some, ← hw k (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  unfold ofW
  rw [g 0 (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide), g 4 (by decide)]
  decide

/-- `idx3 b i` is `b + 3 i`, which is `b` when `i` is `0`. -/
theorem tri_idx3 (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) (b i : Nat) :
    Tri E (fun n e => R n e ∧ b < n ∧ i < n) (idx3 b i)
      (fun a n e => R n e ∧ a < n ∧ (E.w i = 0#64 → E.w a = E.w b)) := by
  unfold idx3
  refine tri_bind E (tri_shift E _ i _) fun i2 => ?_
  refine tri_bind E (tri_add E _ i2 i) fun i3 => ?_
  refine tri_conseq E (tri_add E _ b i3) (fun _ _ h => h)
    fun a n e ⟨⟨⟨⟨hR', hb, hi⟩, hn2, hw2⟩, hn3, hw3⟩, hn, hw⟩ => ⟨hR _ _ _ _ (by omega) (Nat.le_refl _) hR', by omega,
      fun h0 => ?_⟩
  rw [hw (by omega) (by omega), hw3 (by omega) (by omega), hw2 (by omega), h0]
  show E.w b + ((PanZk.Zkvm.WordCompile.ShiftOp.sll 1).eval 0#64 + 0#64) = E.w b
  rw [show (PanZk.Zkvm.WordCompile.ShiftOp.sll 1).eval 0#64 = 0#64 by decide]
  simp

#assert_std_axioms limbOf_lt ofWords_limbOf limbs_getD_toNat advVal_of_limbs tri_valBad tri_readCellsOff
  tri_readValOff tri_idx3

set_option maxHeartbeats 2000000 in
/-- The comb table of one claim, from the cell `cb`: cell `cb + 3 u` holds lane `u` of the 64 lane
values from word `tL`. -/
def CombAt (heap : BitVec 64 → BitVec 64 × BitVec 64) (cb : BitVec 64) (W : Nat → BitVec 64) (tL : Nat) : Prop :=
  ∀ u < 64, advVal heap (cb + BitVec.ofNat 64 (3 * u)) = extW W (tL + 5 * u)

/-- **The claims region checks the column check and writes the comb table.** A run of `colsProg`
whose operations hold, on the point at word `tP` and the lanes at word `tL` (carried words `0` and
`1`), the field shape's first point, value and lane offsets those, and the reads inside the 64-bit
address range, has claim `0`'s column check (`ColsAt`); with one claim, lane `0` (claim `E.w 0 =
0`) has the comb table from the codeword cell `E.w 9` plus `la.comb` hold the lanes (`CombAt`): the
read of the previous claim's table is switched off and the lane values are added to zero. -/
theorem tri_colsProg (E : Env) (rid wId : Nat) (fd : FdShape) (la : AdvLay) (tP tL : Nat)
    (hP : tP + 5 * fd.bitVars < 2 ^ 64) (hL : tL < 2 ^ 64)
    (hpp : fd.points.headD 0 = tP) (hvv : fd.values.headD 0 = tP + 5 * fd.bitVars) (hll : fd.lanes.headD 0 = tL) :
    Tri E (fun n _ => (E.w 2 = BitVec.ofNat 64 tP ∧ E.w 3 = BitVec.ofNat 64 tL) ∧ 10 ≤ n) (colsProg rid wId fd la {})
      (fun _ _ _ => ColsAt (heapStream E.heap 0#64) fd.bitVars tP tL ∧ (fd.K = 1 → E.w 0 = 0#64 →
        CombAt E.heap (E.w 9 + BitVec.ofNat 64 la.comb) (heapStream E.heap 0#64) tL)) := by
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
  refine tri_pure_bind E ?_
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
  let LE : Nat → Prop := fun e => (∀ y ∈ le, y < e) ∧ le.length = 64 ∧
    ∀ u < 64, E.x (le.getD u 0) = extW W (tL + 5 * u)
  let S4 (badC : Nat) : Nat → Nat → Prop := fun n e => (B n e ∧ LE e) ∧ badC < n ∧
    ((E.w badC).getLsbD 0 = false → ColsAt W fd.bitVars tP tL)
  have hS4 : ∀ badC, Mono (S4 badC) := fun badC n e n' e' hn he ⟨⟨h1, h1a, h1b⟩, h2, h3⟩ =>
    ⟨⟨hB n e n' e' hn he h1, fun y hy => by have := h1a y hy; omega, h1b⟩, by omega, h3⟩
  have hR : Mono fun n e => (B n e ∧ LE e) ∧ (E.x dv = 0 → ColsAt W fd.bitVars tP tL) :=
    fun n e n' e' hn he ⟨⟨h1, h1a, h1b⟩, h2⟩ => ⟨⟨hB n e n' e' hn he h1, fun y hy => by have := h1a y hy; omega, h1b⟩,
      h2⟩
  refine tri_bind E (tri_conseq E (tri_extNonZero E _ hR dv)
    (fun n e ⟨⟨⟨⟨⟨hBn, hzs, hzl, hzx⟩, hv, hvx⟩, hle1, hle2, hle3⟩, hd, hdx⟩, he, hdv⟩ =>
      ⟨⟨⟨hBn, fun y hy => by have := hle1 y hy; omega, hle2, hle3⟩, fun h0 => ?_⟩, by omega⟩)
    fun badC n e ⟨⟨hBn, hC⟩, hb, hz⟩ => (⟨hBn, hb, fun h => hC (hz h)⟩ : S4 badC n e)) fun badC => ?_
  · rw [hdv hd hv] at h0
    have h1 := eq_of_add_eq_zero _ _ h0
    rw [hdx, hvx, List.map_take, map_eq_range zs E.x _ fd.bitVars hzl hzx, ← laneDot_eq_mleF] at h1
    exact h1
  have hS := hS4 badC
  -- the comb table's cells
  refine tri_bind E (tri_conseq E (tri_addC E _ hS 9 la.comb) (fun n e h => ⟨h, by have := h.1.1.1; omega⟩)
    fun _ _ _ h => h) fun cb => ?_
  refine tri_bind E (tri_shift E _ 0 _) fun i64 => ?_
  let C1 : Nat → Nat → Prop := fun n e => S4 badC n e ∧ cb < n ∧ E.w cb = E.w 9 + BitVec.ofNat 64 la.comb ∧
    i64 < n ∧ (E.w 0 = 0#64 → E.w i64 = 0#64)
  have hC1 : Mono C1 := fun n e n' e' hn he ⟨h1, h2, h3, h4, h5⟩ => ⟨hS n e n' e' hn he h1, by omega, h3, by omega, h5⟩
  refine tri_conseq E (P := C1) ?_ (fun n e ⟨⟨hS', hcb, hcbw⟩, hn, hw⟩ => ⟨hS _ _ _ _ (by omega) (Nat.le_refl _) hS',
    by omega, hcbw, by omega, fun h0 => by
      rw [hw (by have := hS'.1.1.1; omega), h0]; decide⟩) fun _ _ _ h => h
  refine tri_bind E (tri_conseq E (tri_idx3 E C1 hC1 cb i64) (fun n e h => ⟨h, h.2.1, h.2.2.2.1⟩)
    fun _ _ _ h => h) fun cur => ?_
  refine tri_bind E (tri_neZero E _ 0) fun notFirst => ?_
  let C2 : Nat → Nat → Prop := fun n e => S4 badC n e ∧ cur < n ∧ notFirst < n ∧
    (E.w 0 = 0#64 → E.w cur = E.w 9 + BitVec.ofNat 64 la.comb ∧ (E.w notFirst).getLsbD 0 = false)
  have hC2 : Mono C2 := fun n e n' e' hn he ⟨h1, h2, h3, h4⟩ => ⟨hS n e n' e' hn he h1, by omega, by omega, h4⟩
  refine tri_conseq E (P := C2) ?_ (fun n e ⟨⟨hC1', hcur, hcurw⟩, hn, hw⟩ =>
    ⟨hS _ _ _ _ (by omega) (Nat.le_refl _) hC1'.1, by omega, by omega, fun h0 => ⟨by
      rw [hcurw (hC1'.2.2.2.2 h0), hC1'.2.2.1], by
      rw [hw (by have := hC1'.1.1.1.1; omega), h0]; rfl⟩⟩) fun _ _ _ h => h
  refine tri_seq E (SpGrows.grows_subK ..) hC2 fun prev => ?_
  let CombP (k : Nat) (badP : List Nat) : Prop := fd.K = 1 → E.w 0 = 0#64 → ∀ u < k,
    (E.w (badP.getD u 0)).getLsbD 0 = false →
      advVal E.heap (E.w 9 + BitVec.ofNat 64 la.comb + BitVec.ofNat 64 (3 * u)) = extW W (tL + 5 * u)
  let S5 (k : Nat) (badP : List Nat) : Nat → Nat → Prop := fun n e => (C2 n e ∧ ∀ y ∈ badP, y < n) ∧
    badP.length = k ∧ CombP k badP
  have hS5 : ∀ k badP, Mono (S5 k badP) := fun k badP n e n' e' hn he ⟨⟨h1, h2⟩, h3, h4⟩ =>
    ⟨⟨hC2 n e n' e' hn he h1, fun y hy => by have := h2 y hy; omega⟩, h3, h4⟩
  have hstep : ∀ (k : Nat) (badP : List Nat) (b : Nat) (n e : Nat), S5 k badP n e → b < n →
      (fd.K = 1 → E.w 0 = 0#64 → (E.w b).getLsbD 0 = false →
        advVal E.heap (E.w 9 + BitVec.ofNat 64 la.comb + BitVec.ofNat 64 (3 * k)) = extW W (tL + 5 * k)) →
      S5 (k + 1) (badP ++ [b]) n e := fun k badP b n e ⟨⟨hC2', hbs⟩, hl, hP'⟩ hb hnew =>
    ⟨⟨hC2', fun y hy => by
      rcases List.mem_append.mp hy with hy | hy
      · exact hbs y hy
      · rw [List.mem_singleton.mp hy]; exact hb⟩, by simp [hl], fun hK h0 u hu hbit => by
      by_cases huk : u < k
      · rw [getD_append_lt _ _ _ _ (by omega)] at hbit
        exact hP' hK h0 u huk hbit
      · have : u = k := by omega
        subst this
        rw [getD_append_ge _ _ _ _ (by omega), hl, Nat.sub_self] at hbit
        exact hnew hK h0 hbit⟩
  refine tri_bind E (tri_conseq E (tri_forIn E (List.range 64) _ S5 ?_ [])
    (fun n e h => ⟨⟨h, fun _ hy => absurd hy List.not_mem_nil⟩, rfl, fun _ _ _ hu => absurd hu (Nat.not_lt_zero _)⟩)
    fun _ _ _ h => h) fun badP => ?_
  · intro k hk badP
    simp only [List.length_range] at hk
    simp only [List.getElem_range]
    have hI := hS5 k badP
    by_cases hon : fd.K = 1 ∧ E.w 0 = 0#64
    · refine tri_seq E (addC_grows ..) hI fun pa => ?_
      have hnf : ∀ n e, S5 k badP n e → (E.w notFirst).getLsbD 0 = false := fun n e h => (h.1.1.2.2.2 hon.2).2
      refine tri_bind E (tri_conseq E (tri_assume E ((E.w notFirst).getLsbD 0 = false) (readVal_grows ..)
        fun hen => tri_readValOff E (S5 k badP) hI notFirst pa hen)
        (fun n e h => ⟨hnf n e h, h, h.1.1.2.2.1⟩) fun _ _ _ h => h) fun pc => ?_
      refine tri_ite E _ (fun _ => ?_) (fun hk1 => absurd hon.1 hk1)
      refine tri_pure_bind E ?_
      refine tri_bind E (tri_extAdd E _ pc _) fun c => ?_
      let T : Nat → Nat → Prop := fun n e => S5 k badP n e ∧ c < e ∧ E.x c = extW W (tL + 5 * k)
      have hT : Mono T := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hI n e n' e' hn he h1, by omega, h3⟩
      refine tri_conseq E (P := T) ?_ (fun n e ⟨⟨hS', hpc, hpcx⟩, he, hcx⟩ => ?_) fun _ _ _ h => h
      rotate_left
      · have hLE := hS'.1.1.1.1.2
        have hlk : le.getD k 0 < c := hLE.1 _ (getD_mem (by rw [hLE.2.1]; exact hk))
        refine ⟨hI _ _ _ _ (Nat.le_refl _) (by omega) hS', by omega, ?_⟩
        rw [hcx hpc hlk, hpcx, hLE.2.2 k hk]
        exact LawfulCommRing.zero_add _
      refine tri_bind E (tri_conseq E (tri_addC E T hT cur (3 * k)) (fun n e h => ⟨h, h.1.1.1.2.1⟩)
        fun _ _ _ h => h) fun ca => ?_
      let T2 : Nat → Nat → Prop := fun n e => T n e ∧ ca < n ∧ E.w ca = E.w cur + BitVec.ofNat 64 (3 * k)
      have hT2 : Mono T2 := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hT n e n' e' hn he h1, by omega, h3⟩
      have hone : ∀ n e, T2 n e → (E.w one).getLsbD 0 = true := fun n e h => by
        rw [h.1.1.1.1.1.1.1.2.2.1]; rfl
      refine tri_bind E (tri_conseq E (tri_assume E ((E.w one).getLsbD 0 = true) (valBad_grows ..)
        fun hen => tri_valBad E T2 hT2 one ca c hen)
        (fun n e h => ⟨hone n e h, h, h.1.1.1.1.1.1.1.2.1, h.2.1, h.1.2.1⟩) fun _ _ _ h => h) fun b => ?_
      exact tri_ret E _ fun n e ⟨⟨⟨hS', hc, hcx⟩, hca, hcaw⟩, hb, hval⟩ => ⟨_, rfl, hstep k badP b n e hS' hb
        (fun _ h0 hbit => by
          rw [← (hS'.1.1.2.2.2 h0).1, ← hcaw, hval hbit, hcx])⟩
    · refine tri_seq E (addC_grows ..) hI fun pa => ?_
      refine tri_seq E (readVal_grows ..) hI fun pc => ?_
      refine tri_ite E _ (fun _ => ?_) (fun _ => ?_)
      all_goals
        refine tri_seq E (by first | exact SpGrows.grows_pure _ | exact SpGrows.grows_extMul _ _) hI fun t => ?_
        refine tri_seq E (SpGrows.grows_extAdd ..) hI fun c => ?_
        refine tri_seq E (addC_grows ..) hI fun ca => ?_
        refine tri_bind E (tri_valBad_lt E _ hI _ _ _) fun b => ?_
        exact tri_ret E _ fun n e ⟨hS', hb⟩ => ⟨_, rfl, hstep k badP b n e hS' hb (fun hK h0 => absurd ⟨hK, h0⟩ hon)⟩
  have hS' := hS5 64 badP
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
    · rw [List.mem_singleton.mp hx]; exact h.1.1.1.2.1
    · exact h.1.2 x hx
  refine tri_bind E (tri_trapIf E _ bad) fun _ => ?_
  refine tri_conseq E (tri_grows E (SpGrows.grows_bind (grows_callNext ..) fun _ => SpGrows.grows_mux ..)
    (fun _ _ => ColsAt W fd.bitVars tP tL ∧ (fd.K = 1 → E.w 0 = 0#64 →
      CombAt E.heap (E.w 9 + BitVec.ofNat 64 la.comb) W tL)) fun _ _ _ _ _ _ h => h)
    (fun n e h => ?_) fun _ _ _ h => h
  obtain ⟨⟨⟨hb, hclr⟩, ⟨⟨hC2', _⟩, hl, hP'⟩⟩, htr⟩ := h
  have hC := hC2'.1.2.2
  have hall := hclr (htr hb)
  refine ⟨hC (hall badC (by simp)), fun hK h0 u hu => hP' hK h0 u hu (hall _ ?_)⟩
  exact List.mem_append_right _ (getD_mem (by omega))

theorem extNonZero_grows (x : Nat) : SpGrows.Grows (extNonZero x) := by
  unfold extNonZero
  exact SpGrows.grows_bind (SpGrows.grows_extToWords _) fun _ => SpGrows.grows_bind (SpGrows.orAll_grows _)
    fun _ => SpGrows.grows_neZero _

/-! ## The open lemma `cols` from the derivation -/

open PanZk.Zkvm.TransparentOpening (openingPlan claimWord bindProg bindPairs stateWord rootWord openingBook)
open PanZk.Zkvm.TransparentEmit (Step Opening book bookChecked nRegions)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentOpeningSound (claimAt arenaProof coinsAt)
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

/-- **What `openingChecked` gives the field half**: the claims region's reads lie below `2 ^ 64`;
the rounds are the fold rounds and the final variables, and the folds are the fold rounds; one lane
block, a sum-check message per round and a fold term per fold round. -/
theorem openingChecked_field (r : Row) (p : SemVmTranscript.TxPlan) (srcs : List SemSrc) (base : Nat)
    (h : TransparentOpening.openingChecked r p srcs base = true) :
    (2 * boundClaimsCell p.arena r.folds.length + 5 * r.bitVars + 5 < 2 ^ 64 ∧
      ∀ o ∈ p.offsets.lanes, o + 320 < 2 ^ 64) ∧
    Dsig.Spine.BinPcsVerify.totalFolds r + r.finalVars = Dsig.Spine.BinPcsVerify.wordVars r ∧
    r.folds.sum = Dsig.Spine.BinPcsVerify.totalFolds r ∧ p.offsets.lanes.length = 1 ∧
    p.offsets.sumcheck.length = Dsig.Spine.BinPcsVerify.wordVars r ∧
    p.offsets.terms.length = Dsig.Spine.BinPcsVerify.totalFolds r := by
  simp only [TransparentOpening.openingChecked, Bool.and_eq_true] at h
  have hS := h.1.1.1.2
  have hF := h.1.2
  have hQ := h.2
  simp only [TransparentOpening.shapeChecked, Bool.and_eq_true, beq_iff_eq] at hS
  simp only [TransparentOpening.fieldChecked, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at hF
  simp only [TransparentOpening.queryChecked, Bool.and_eq_true, beq_iff_eq] at hQ
  exact ⟨hF.1.1, hF.1.2, hQ.1.1.1.1.1.1.1.2, hS.1.1.1, hS.1.1.2, hS.2⟩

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
    (openingChecked_field _ _ _ _ hoc).1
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
  exact colsOk_of_colsAt r heap hne hcols.1

#assert_std_axioms linVal_add2 tri_extAdd ofW_chunk tri_chunks tri_extNonZero tri_valBad_lt mleF_append laneDot_eq_mleF
  tri_mleSP tri_addC tri_orAll_all eq_of_add_eq_zero map_eq_range tri_colsProg
  laneDot_congr fdShape_points colsOk_of_colsAt openingChecked_field obligations_cols

/-! ## The sum-check's end -/

open Dsig.Spine.BinPcsVerify (Proof claimGo qOf eOf)

theorem tri_readVal (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) (en c : Nat)
    (hen : (E.w en).getLsbD 0 = true) :
    Tri E (fun n e => R n e ∧ en < n ∧ c < n) (readVal en c)
      (fun x n e => R n e ∧ x < e ∧ E.x x = advVal E.heap (E.w c)) := by
  unfold readVal
  refine tri_bind E (tri_conseq E (tri_frame E (tri_readCells E en c 3 hen) R hR)
    (fun n e ⟨h, h1, h2⟩ => ⟨⟨h1, h2⟩, h⟩) fun _ _ _ h => h) fun ws => ?_
  refine tri_conseq E (tri_extFromWords E _ _) (fun _ _ h => h)
    fun x n e ⟨⟨⟨_, _, hl, hws, hw⟩, hR'⟩, he, hx⟩ => ⟨hR n x n e (Nat.le_refl _) (by omega) hR', by omega, ?_⟩
  rw [hx (fun i hi => hws i (List.mem_of_mem_take hi))]
  have g : ∀ k < 5, ((ws.take 5).map E.w).getD k 0#64 = cellWord E.heap (E.w c) k := fun k hk => by
    rw [← hw k (by omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, hk, ite_true]
    rw [List.getElem?_eq_getElem (by omega)]
    rfl
  unfold ofW advVal
  rw [g 0 (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide), g 4 (by decide)]

theorem tri_streamExt (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) (en w0 : Nat)
    (hen : (E.w en).getLsbD 0 = true) :
    Tri E (fun n e => R n e ∧ en < n) (streamExt en w0)
      (fun x n e => R n e ∧ x < e ∧ E.x x = extW (heapStream E.heap 0#64) w0) := by
  unfold streamExt
  refine tri_bind E (tri_conseq E (tri_frame E (tri_arenaWordsAt E en w0 5 hen) R hR)
    (fun n e ⟨h, h1⟩ => ⟨h1, h⟩) fun _ _ _ h => h) fun ws => ?_
  refine tri_conseq E (tri_extFromWords E _ _) (fun _ _ h => h)
    fun x n e ⟨⟨⟨_, hl, hws, hw⟩, hR'⟩, he, hx⟩ => ⟨hR n x n e (Nat.le_refl _) (by omega) hR', by omega, ?_⟩
  have := ofW_chunk E ws (fun j => heapStream E.heap 0#64 (w0 + j)) (fun j hj => hw j (by omega)) 0 (by omega)
  rw [List.drop_zero, List.take_of_length_le (by omega)] at this
  rw [hx hws, this, extW_shift, Nat.add_zero]

/-- A field read under the constant `1` (`one`, known in `R`). -/
theorem tri_streamExt1 (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) (one w0 : Nat)
    (hone : ∀ n e, R n e → one < n ∧ E.w one = 1#64) :
    Tri E R (streamExt one w0) (fun x n e => R n e ∧ x < e ∧ E.x x = extW (heapStream E.heap 0#64) w0) :=
  tri_conseq E (tri_assume E ((E.w one).getLsbD 0 = true) (streamExt_grows ..) fun hen =>
    tri_streamExt E R hR one w0 hen) (fun n e h => ⟨by rw [(hone n e h).2]; rfl, h, (hone n e h).1⟩) fun _ _ _ h => h

theorem tri_readVal1 (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) (one c : Nat)
    (hone : ∀ n e, R n e → one < n ∧ E.w one = 1#64) :
    Tri E (fun n e => R n e ∧ c < n) (readVal one c) (fun x n e => R n e ∧ x < e ∧ E.x x = advVal E.heap (E.w c)) :=
  tri_conseq E (tri_assume E ((E.w one).getLsbD 0 = true) (readVal_grows ..) fun hen =>
    tri_readVal E R hR one c hen) (fun n e h => ⟨by rw [(hone n e h.1).2]; rfl, h.1, (hone n e h.1).1, h.2⟩)
    fun _ _ _ h => h

theorem linVal_add3 (x : Nat → BinExt320) (a b c : Nat) :
    linVal x 0 ([(a, 0), (b, 0), (c, 0)].map fun t => (t.1, t.2, (1 : BinExt320))) = x a + x b + x c := by
  show CommRingOps.add (CommRingOps.add (CommRingOps.add CommRingOps.zero (CommRingOps.mul CommRingOps.one (x a)))
    (CommRingOps.mul CommRingOps.one (x b))) (CommRingOps.mul CommRingOps.one (x c)) =
      CommRingOps.add (CommRingOps.add (x a) (x b)) (x c)
  rw [LawfulCommRing.one_mul, LawfulCommRing.one_mul, LawfulCommRing.one_mul, LawfulCommRing.zero_add]

theorem linVal_one (x : Nat → BinExt320) (a : Nat) : linVal x 0 [(a, 0, (1 : BinExt320))] = x a := by
  show CommRingOps.add CommRingOps.zero (CommRingOps.mul CommRingOps.one (x a)) = x a
  rw [LawfulCommRing.one_mul, LawfulCommRing.zero_add]

/-- A fold round of the sum-check: `q(a) + b e(a)` with `q = c0 + (c + c2) X + c2 X^2`, `e = e0 + e1 X`. -/
theorem affNext_fold (c c0 c2 a b e0 e1 : BinExt320) :
    Dsig.Spine.affNext true (qOf c (c0, c2)) (eOf (e0, e1)) a b = c0 + (c + c2 + c2 * a) * a + b * (e0 + e1 * a) := by
  show CommRingOps.add (CommRingOps.add c0 (CommRingOps.mul a (CommRingOps.add (CommRingOps.add c c2)
      (CommRingOps.mul a (CommRingOps.add c2 (CommRingOps.mul a CommRingOps.zero))))))
    (CommRingOps.mul b (CommRingOps.add e0 (CommRingOps.mul a (CommRingOps.add e1 (CommRingOps.mul a CommRingOps.zero))))) =
    CommRingOps.add (CommRingOps.add c0 (CommRingOps.mul (CommRingOps.add (CommRingOps.add c c2) (CommRingOps.mul c2 a)) a))
      (CommRingOps.mul b (CommRingOps.add e0 (CommRingOps.mul e1 a)))
  field_alg

theorem affNext_tail (c c0 c2 a b : BinExt320) (e : Dsig.Piop.UniPoly BinExt320) :
    Dsig.Spine.affNext false (qOf c (c0, c2)) e a b = c0 + (c + c2 + c2 * a) * a := by
  show CommRingOps.add c0 (CommRingOps.mul a (CommRingOps.add (CommRingOps.add c c2)
      (CommRingOps.mul a (CommRingOps.add c2 (CommRingOps.mul a CommRingOps.zero))))) =
    CommRingOps.add c0 (CommRingOps.mul (CommRingOps.add (CommRingOps.add c c2) (CommRingOps.mul c2 a)) a)
  field_alg

theorem mono_ext {K : Nat → Nat → Prop} (hK : Mono K) (x : Nat) (F : Prop) : Mono fun n e => K n e ∧ x < e ∧ F :=
  fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hK n e n' e' hn he h1, by omega, h3⟩

/-- The advice values `readVal one (p + o i)` for `i` in `l`. -/
theorem tri_advReads (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) (one p : Nat) (o : Nat → Nat)
    (hone : ∀ n e, R n e → one < n ∧ E.w one = 1#64 ∧ p < n) : ∀ l : List Nat,
    Tri E R (l.mapM fun i => do
        let wc ← addC p (o i)
        readVal one wc)
      (fun ws n e => R n e ∧ ws.length = l.length ∧ (∀ y ∈ ws, y < e) ∧
        ∀ k (hk : k < l.length), E.x (ws.getD k 0) = advVal E.heap (E.w p + BitVec.ofNat 64 (o l[k])))
  | [] => tri_ret E [] fun _ _ h => ⟨h, rfl, fun _ hy => absurd hy List.not_mem_nil,
      fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | i :: l => by
    rw [List.mapM_cons]
    refine tri_bind E (tri_bind E (tri_conseq E (tri_addC E R hR p (o i)) (fun n e h => ⟨h, (hone n e h).2.2⟩)
      fun _ _ _ h => h) fun wc => tri_conseq E (tri_readVal1 E (fun n e => R n e ∧ wc < n ∧
        E.w wc = E.w p + BitVec.ofNat 64 (o i)) (fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hR n e n' e' hn he h1, by omega, h3⟩)
        one wc fun n e h => ⟨(hone n e h.1).1, (hone n e h.1).2.1⟩) (fun n e h => ⟨h, h.2.1⟩)
        (Q' := fun w n e => R n e ∧ w < e ∧ E.x w = advVal E.heap (E.w p + BitVec.ofNat 64 (o i)))
        fun w n e ⟨⟨h1, _, h3⟩, h4, h5⟩ => ⟨h1, h4, by rw [h5, h3]⟩) fun w => ?_
    have hm : Mono fun n e => R n e ∧ w < e ∧ E.x w = advVal E.heap (E.w p + BitVec.ofNat 64 (o i)) :=
      fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hR n e n' e' hn he h1, by omega, h3⟩
    refine tri_bind E (tri_advReads E _ hm one p o (fun n e h => hone n e h.1) l) fun ws => ?_
    refine tri_ret E _ fun n e ⟨⟨hR', hw, hwx⟩, hl, hws, hk⟩ => ⟨hR', by simp [hl], fun y hy => ?_, fun k hk' => ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hw
      · exact hws y hy
    · cases k with
      | zero => exact hwx
      | succ k => exact hk k (by simp at hk'; omega)

/-- The sum-check end region's program: `finSrc`'s body (`finSrc_eq`). -/
def finProg (fd : FdShape) (la : AdvLay) (ck : QpChecks) : SP Nat := do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let pFC ← SP.arg0
  let sc ← addC pFC la.sig
  let sig ← readVal one sc
  let mut c := sig
  for i in List.range fd.wv do
    let c0 ← streamExt one (fd.sc.getD i 0)
    let c2 ← streamExt one (fd.sc.getD i 0 + 5)
    let a ← streamExt one (fd.rp i)
    let c2a ← SP.extMul c2 a
    let s ← SP.extLin 0 [(c, 0), (c2, 0), (c2a, 0)]
    let sa ← SP.extMul s a
    if i < fd.tf then
      let b ← streamExt one (fd.bs.getD i 0)
      let e0 ← streamExt one (fd.terms.getD i 0)
      let e1 ← streamExt one (fd.terms.getD i 0 + 5)
      let e1a ← SP.extMul e1 a
      let e ← SP.extAdd e0 e1a
      let be ← SP.extMul b e
      c ← SP.extLin 0 [(c0, 0), (sa, 0), (be, 0)]
    else
      c ← SP.extAdd c0 sa
  let fc ← addC pFC la.fe
  let fe ← readVal one fc
  let ws ← (List.range fd.K).mapM fun i => do
    let wc ← addC pFC (la.w + 3 * i)
    readVal one wc
  let wsum ← SP.extLin 0 (ws.map fun x => (x, 0))
  let rhs ← SP.extMul fe wsum
  let diff ← SP.extAdd c rhs
  let badS ← extNonZero diff
  SP.trapIf (if ck.sumcheck then badS else z)
  return one

theorem finSrc_eq (rid : Nat) (fd : FdShape) (la : AdvLay) (ck : QpChecks) :
    finSrc rid fd la ck = SP.regionC rid "binpcs_sumcheck_end" 1 0 (finProg fd la ck) := rfl

/-- What the sum-check end's rounds need of the model: round `i`'s message, fold term and coins
are the arena's field values at the shape's offsets. -/
def RoundsAt (W : Nat → BitVec 64) (fd : FdShape) (pf : Proof) (rs : List (BinExt320 × BinExt320)) : Prop :=
  rs.length = fd.wv ∧ ∀ i < fd.wv,
    (rs.getD i (0, 0)).1 = extW W (fd.rp i) ∧ (i < fd.tf → (rs.getD i (0, 0)).2 = extW W (fd.bs.getD i 0)) ∧
    pf.sumcheck.getD i (CommRingOps.zero, CommRingOps.zero) = (extW W (fd.sc.getD i 0), extW W (fd.sc.getD i 0 + 5)) ∧
    (i < fd.tf → pf.terms.getD i (CommRingOps.zero, CommRingOps.zero) =
      (extW W (fd.terms.getD i 0), extW W (fd.terms.getD i 0 + 5)))

theorem claimGo_drop (pf : Proof) (tf : Nat) (rs : List (BinExt320 × BinExt320)) (i : Nat) (hi : i < rs.length)
    (c : BinExt320) :
    claimGo pf tf i c (rs.drop i) = claimGo pf tf (i + 1)
      (Dsig.Spine.affNext (decide (i < tf)) (qOf c (pf.sumcheck.getD i (CommRingOps.zero, CommRingOps.zero)))
        (eOf (pf.terms.getD i (CommRingOps.zero, CommRingOps.zero))) (rs.getD i (0, 0)).1 (rs.getD i (0, 0)).2)
      (rs.drop (i + 1)) := by
  have h : rs.getD i (0, 0) = rs[i] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [List.drop_eq_getElem_cons hi, h]
  rfl

set_option maxHeartbeats 2000000 in
/-- **The sum-check's end.** A run of `finProg` (one claim) whose operations hold, from the
advice cell `P0` (`arg0`), has the sum-check's claim after the rounds of the arena's messages and
coins (`claimGo` from the advice `sigma`) equal to the advice final evaluation times the advice
`W` value. -/
theorem tri_finProg (E : Env) (fd : FdShape) (la : AdvLay) (pf : Proof) (rs : List (BinExt320 × BinExt320))
    (P0 : BitVec 64) (hK : fd.K = 1) (hR : RoundsAt (heapStream E.heap 0#64) fd pf rs) :
    Tri E (fun n _ => E.w 0 = P0 ∧ 2 ≤ n) (finProg fd la {})
      (fun _ _ _ => claimGo pf fd.tf 0 (advVal E.heap (P0 + BitVec.ofNat 64 la.sig)) rs =
        advVal E.heap (P0 + BitVec.ofNat 64 la.fe) * advVal E.heap (P0 + BitVec.ofNat 64 la.w)) := by
  generalize hW : heapStream E.heap 0#64 = W at hR
  obtain ⟨hrl, hr⟩ := hR
  unfold finProg
  refine tri_bind E (tri_const E _ 1#64) fun one => ?_
  let B : Nat → Nat → Prop := fun n _ => 2 ≤ n ∧ one < n ∧ E.w one = 1#64 ∧ E.w 0 = P0
  have hB : Mono B := fun _ _ _ _ h _ ⟨h1, h2, h3, h4⟩ => ⟨by omega, by omega, h3, h4⟩
  refine tri_conseq E (P := B) ?_ (fun n e ⟨⟨h0, h1⟩, hn, hw⟩ => ⟨by omega, by omega, hw, h0⟩) (fun _ _ _ h => h)
  have hone : ∀ n e, B n e → one < n ∧ E.w one = 1#64 := fun _ _ h => ⟨h.2.1, h.2.2.1⟩
  refine tri_seq E (SpGrows.grows_const _) hB fun z => ?_
  refine tri_pure_bind E ?_
  refine tri_bind E (tri_conseq E (tri_addC E B hB 0 la.sig) (fun n e h => ⟨h, by have := h.1; omega⟩)
    fun _ _ _ h => h) fun sc => ?_
  refine tri_bind E (tri_conseq E (tri_readVal1 E (fun n e => B n e ∧ sc < n ∧ E.w sc = E.w 0 + BitVec.ofNat 64 la.sig)
    (fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hB n e n' e' hn he h1, by omega, h3⟩) one sc fun n e h => hone n e h.1)
    (fun n e h => ⟨h, h.2.1⟩) fun _ _ _ h => h) fun sig => ?_
  -- the rounds
  let J (i c : Nat) : Nat → Nat → Prop := fun n e => B n e ∧ c < e ∧
    claimGo pf fd.tf 0 (advVal E.heap (P0 + BitVec.ofNat 64 la.sig)) rs = claimGo pf fd.tf i (E.x c) (rs.drop i)
  have hJ : ∀ i c, Mono (J i c) := fun i c n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hB n e n' e' hn he h1, by omega, h3⟩
  refine tri_bind E (tri_conseq E (tri_forIn E (List.range fd.wv) _ J ?_ sig)
    (fun n e ⟨⟨hBn, hsc, hscw⟩, hsig, hsx⟩ => ⟨hBn, hsig, by rw [hsx, hscw, hBn.2.2.2, List.drop_zero]⟩)
    fun _ _ _ h => h) fun c => ?_
  · intro i hi c
    simp only [List.length_range] at hi
    simp only [List.getElem_range]
    have hone' : ∀ (R : Nat → Nat → Prop), (∀ n e, R n e → J i c n e) → ∀ n e, R n e → one < n ∧ E.w one = 1#64 :=
      fun R h n e hr => hone n e (h n e hr).1
    obtain ⟨hra, hrb, hrsc, hrt⟩ := hr i hi
    refine tri_bind E (tri_streamExt1 E _ (hJ i c) one _ (hone' _ fun _ _ h => h)) fun c0 => ?_
    have m1 : Mono fun n e => J i c n e ∧ c0 < e ∧ E.x c0 = extW (heapStream E.heap 0#64) (fd.sc.getD i 0) :=
      fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hJ i c n e n' e' hn he h1, by omega, h3⟩
    refine tri_bind E (tri_streamExt1 E _ m1 one _ (hone' _ fun _ _ h => h.1)) fun c2 => ?_
    have m2 : Mono fun n e => (J i c n e ∧ c0 < e ∧ E.x c0 = extW (heapStream E.heap 0#64) (fd.sc.getD i 0)) ∧
        c2 < e ∧ E.x c2 = extW (heapStream E.heap 0#64) (fd.sc.getD i 0 + 5) :=
      fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨m1 n e n' e' hn he h1, by omega, h3⟩
    refine tri_bind E (tri_streamExt1 E _ m2 one _ (hone' _ fun _ _ h => h.1.1)) fun a => ?_
    refine tri_bind E (tri_extMul E _ c2 a) fun c2a => ?_
    refine tri_bind E (tri_extLinC E _ 0 _) fun s => ?_
    refine tri_bind E (tri_extMul E _ s a) fun sa => ?_
    let c2v := extW W (fd.sc.getD i 0 + 5)
    let av := extW W (fd.rp i)
    let K : Nat → Nat → Prop := fun n e => J i c n e ∧ c0 < e ∧ a < e ∧ sa < e ∧
      E.x c0 = extW W (fd.sc.getD i 0) ∧ E.x a = av ∧ E.x sa = (E.x c + c2v + c2v * av) * av
    have hKm : Mono K := fun n e n' e' hn he ⟨h1, h2, h3, h4, h5⟩ =>
      ⟨hJ i c n e n' e' hn he h1, by omega, by omega, by omega, h5⟩
    refine tri_conseq E (P := K) ?_ (fun n e h => ?_) fun _ _ _ h => h
    rotate_left
    · obtain ⟨⟨⟨⟨⟨⟨hJ', hc0, hx0⟩, hc2, hx2⟩, ha, hxa⟩, hs, hmul⟩, hsa, hlin⟩, he, hmul2⟩ := h
      rw [hW] at hx0 hx2 hxa
      have hc : c < c2a := hJ'.2.1
      refine ⟨hJ i c n c2a n e (Nat.le_refl _) (by omega) hJ', by omega, by omega, by omega, hx0, hxa, ?_⟩
      rw [hmul2 (by omega) (by omega), hlin (by simp; omega), linVal_add3, hmul (by omega) (by omega), hx2, hxa]
    have honeK : ∀ (R : Nat → Nat → Prop), (∀ n e, R n e → K n e) → ∀ n e, R n e → one < n ∧ E.w one = 1#64 :=
      fun R h n e hr => hone n e (h n e hr).1.1
    have hstep : ∀ x : Nat, ∀ n e, J i c n e → x < e →
        E.x x = Dsig.Spine.affNext (decide (i < fd.tf)) (qOf (E.x c) (pf.sumcheck.getD i
          (CommRingOps.zero, CommRingOps.zero))) (eOf (pf.terms.getD i (CommRingOps.zero, CommRingOps.zero)))
          (rs.getD i (0, 0)).1 (rs.getD i (0, 0)).2 → J (i + 1) x n e := fun x n e hj hx hxv =>
      ⟨hj.1, hx, by rw [hj.2.2, claimGo_drop _ _ _ _ (by omega), ← hxv]⟩
    refine tri_ite E _ (fun hf => ?_) fun hf => ?_
    · refine tri_bind E (tri_streamExt1 E K hKm one _ (honeK _ fun _ _ h => h)) fun b => ?_
      refine tri_bind E (tri_streamExt1 E _ (mono_ext hKm b _) one _ (honeK _ fun _ _ h => h.1)) fun e0 => ?_
      refine tri_bind E (tri_streamExt1 E _ (mono_ext (mono_ext hKm b _) e0 _) one _
        (honeK _ fun _ _ h => h.1.1)) fun e1 => ?_
      refine tri_bind E (tri_extMul E _ e1 a) fun e1a => ?_
      refine tri_bind E (tri_extAdd E _ e0 e1a) fun ee => ?_
      refine tri_bind E (tri_extMul E _ b ee) fun be => ?_
      refine tri_bind E (tri_extLinC E _ 0 _) fun x => ?_
      refine tri_ret E _ fun n e h => ⟨x, rfl, ?_⟩
      obtain ⟨⟨⟨⟨⟨⟨⟨hKn, hb, hxb⟩, he0, hxe0⟩, he1, hxe1⟩, h1, hm1⟩, h2, hadd⟩, h3, hm2⟩, h4, hlin⟩ := h
      obtain ⟨hj, hc0, ha, hsa, hx0, hxa, hxsa⟩ := hKn
      refine hstep x n e (hJ i c n e1a n e (Nat.le_refl _) (by omega) hj) (by omega) ?_
      rw [hlin (by simp; omega), linVal_add3, hm2 (by omega) (by omega), hadd (by omega) (by omega),
        hm1 (by omega) (by omega), hxsa, hx0, hxb, hxe0, hxe1, hxa, decide_eq_true hf, (hr i hi).2.2.1,
        (hr i hi).2.2.2 hf, hra, hrb hf, hW, affNext_fold]
    · refine tri_bind E (tri_extAdd E _ c0 sa) fun x => ?_
      refine tri_ret E _ fun n e ⟨hKn, he, hadd⟩ => ⟨x, rfl, ?_⟩
      obtain ⟨hj, hc0, ha, hsa, hx0, hxa, hxsa⟩ := hKn
      refine hstep x n e (hJ i c n x n e (Nat.le_refl _) (by omega) hj) (by omega) ?_
      rw [hadd (by omega) (by omega), hxsa, hx0, decide_eq_false hf, (hr i hi).2.2.1, hra, affNext_tail]
  -- the claimed product
  simp only [List.length_range]
  have hJw := hJ fd.wv c
  refine tri_bind E (tri_conseq E (tri_addC E _ hJw 0 la.fe) (fun n e h => ⟨h, by have := h.1.1; omega⟩)
    fun _ _ _ h => h) fun fc => ?_
  refine tri_bind E (tri_conseq E (tri_readVal1 E (fun n e => J fd.wv c n e ∧ fc < n ∧ E.w fc = E.w 0 + BitVec.ofNat 64 la.fe)
    (fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hJw n e n' e' hn he h1, by omega, h3⟩) one fc fun n e h => hone n e h.1.1)
    (fun n e h => ⟨h, h.2.1⟩) fun _ _ _ h => h) fun fe => ?_
  let R1 : Nat → Nat → Prop := fun n e => (J fd.wv c n e ∧ fc < n ∧ E.w fc = E.w 0 + BitVec.ofNat 64 la.fe) ∧ fe < e ∧
    E.x fe = advVal E.heap (E.w fc)
  have hR1 : Mono R1 := fun n e n' e' hn he ⟨⟨h1, h2, h3⟩, h4, h5⟩ =>
    ⟨⟨hJw n e n' e' hn he h1, by omega, h3⟩, by omega, h5⟩
  refine tri_bind E (tri_conseq E (tri_advReads E R1 hR1 one 0 (fun i => la.w + 3 * i)
    (fun n e h => ⟨hone n e h.1.1.1 |>.1, hone n e h.1.1.1 |>.2, by have := h.1.1.1.1; omega⟩) (List.range fd.K))
    (fun _ _ h => h) fun ws n e ⟨hR, hl, hws, hk⟩ => (⟨hR, ws.getD 0 0, by
      rw [List.length_range, hK] at hl
      obtain ⟨w0, rfl⟩ := List.length_eq_one_iff.mp hl
      rfl, hws _ (getD_mem (by rw [hl, List.length_range, hK]; decide)), by
      rw [hk 0 (by rw [List.length_range, hK]; decide), hR.1.1.1.2.2.2]
      simp⟩ : R1 n e ∧ ∃ w0, ws = [w0] ∧ w0 < e ∧ E.x w0 = advVal E.heap (P0 + BitVec.ofNat 64 la.w)))
    fun ws => ?_
  refine tri_bind E (tri_extLinC E _ 0 _) fun wsum => ?_
  refine tri_bind E (tri_extMul E _ fe wsum) fun rhs => ?_
  refine tri_bind E (tri_extAdd E _ c rhs) fun diff => ?_
  refine tri_bind E (tri_conseq E (tri_extNonZero E (fun _ _ => E.x diff = 0 →
      claimGo pf fd.tf 0 (advVal E.heap (P0 + BitVec.ofNat 64 la.sig)) rs =
        advVal E.heap (P0 + BitVec.ofNat 64 la.fe) * advVal E.heap (P0 + BitVec.ofNat 64 la.w))
      (fun _ _ _ _ _ _ h => h) diff) (fun n e h => ⟨fun h0 => ?_, by have := h.2.1; omega⟩) fun _ _ _ h => h)
    fun badS => ?_
  · obtain ⟨⟨⟨⟨hR, w0, rfl, hw0, hxw0⟩, hwl, hlin⟩, hrm, hmul⟩, he, hdiff⟩ := h
    obtain ⟨⟨⟨hBn, hc, hcl⟩, hfc, hfcw⟩, hfe, hfex⟩ := hR
    rw [hdiff (by omega) (by omega)] at h0
    have h1 := eq_of_add_eq_zero _ _ h0
    rw [hmul (by omega) (by omega), hlin (by simp; omega)] at h1
    simp only [List.map_cons, List.map_nil] at h1
    rw [linVal_one, hfex, hfcw, hxw0, hBn.2.2.2] at h1
    rw [hcl, List.drop_of_length_le (by omega), h1]
    rfl
  refine tri_bind E (tri_trapIf E _ badS) fun _ => tri_ret E _ fun n e ⟨⟨hC, hb, hz⟩, htr⟩ => hC (hz (htr hb))


open PanZk.Zkvm.SemVmTranscript (TxArena TxPlan)

set_option maxHeartbeats 1000000 in
/-- **The entry runs the field half on the header's codeword cell**: `TransparentOpeningEntry.
qpEntryMerged_field`, with the cell the calls pass (`pFC`) the second word of the header cell after
the stages' headers. -/
theorem qpEntryMerged_fieldP (E : Env) (pws : List (BitVec 64)) (ar : TxArena) (sts : List QpStage)
    (fs : FcShape) (fd : FdShape) (powBits : Nat) (o : Nat) (sp : List Nat) (kk r : Nat) :
    Tri E (fun _ _ => True) (qpEntryMerged pws ar sts fs fd powBits {} o sp kk r)
      (fun _ _ _ => FieldCalls E (o + 3 + 2 * sts.length) fs fd
        (E.heap (BitVec.ofNat 64 (qpHdr ar + 4 * sts.length))).2) := by
  unfold qpEntryMerged
  refine tri_bind E (tri_const E _ 1#64) fun one => ?_
  let B : Nat → Nat → Prop := fun n _ => one < n ∧ E.w one = 1#64
  have hB : Mono B := fun _ _ _ _ h _ ⟨h1, h2⟩ => ⟨by omega, h2⟩
  refine tri_conseq E (P := B) ?_ (fun n e ⟨_, hn, hw⟩ => ⟨by omega, hw⟩) fun _ _ _ h => h
  refine tri_seq E (SpGrows.grows_const _) hB fun z => ?_
  dsimp only
  refine tri_seq E (SpGrows.grows_const _) hB fun dc => ?_
  refine tri_seq E (SpGrows.readCells_grows ..) hB fun dw => ?_
  refine tri_seq E (SpGrows.stmtWords_grows ..) hB fun sw => ?_
  refine tri_seq E (SpGrows.neqWords_grows ..) hB fun badD => ?_
  refine tri_bind E (tri_const E _ _) fun nc => ?_
  refine tri_bind E (tri_conseq E (SpTri.tri_consRead E _ _ _) (fun _ _ h => h)
    fun x n e ⟨⟨⟨h1, h2⟩, hnc, hncw⟩, hx2, hn, hrd⟩ => (show x.2 < n ∧
      E.w x.2 = (E.heap (BitVec.ofNat 64 (qpHdr ar + 4 * sts.length))).2 from
      ⟨by omega, by have := (hrd (by omega) (by omega) (by rw [h2]; rfl)).2; rwa [hncw] at this⟩)) fun x => ?_
  obtain ⟨_, pFC⟩ := x
  dsimp only
  refine tri_bind E (tri_conseq E (tri_const E _ 1#64) (fun _ _ h => h)
    fun q n e ⟨⟨hp, hpw⟩, hn, hw⟩ => (show (pFC < n ∧ q < n ∧ E.w q = 1#64) ∧
      E.w pFC = (E.heap (BitVec.ofNat 64 (qpHdr ar + 4 * sts.length))).2 from ⟨⟨by omega, by omega, hw⟩, hpw⟩))
    fun qOn => ?_
  refine tri_bind E (tri_frame E (tri_runFieldHalf E _ fs fd pFC qOn) _ fun _ _ _ _ _ _ h => h) fun _ => ?_
  have hm : Mono fun _ _ => FieldCalls E (o + 3 + 2 * sts.length) fs fd
      (E.heap (BitVec.ofNat 64 (qpHdr ar + 4 * sts.length))).2 := fun _ _ _ _ _ _ h => h
  refine tri_conseq E (tri_grows E (by
    grows
    all_goals first | exact SpGrows.readCells_grows .. | exact SpGrows.neqWords_grows .. |
      exact SpGrows.arenaWordsAt_grows .. | exact SpGrows.orAll_grows ..) _ hm)
    (fun _ _ ⟨h1, h2⟩ => by rw [← h2]; exact h1) fun _ _ _ h => h


/-- **The field half's records on the header's codeword cell, from the derivation**:
`TransparentOpeningEntry.opening_field` with the cell the entry passes the field half, the second
word of the header cell after the stages' headers. Hypotheses as `opening_chain`'s. -/
theorem opening_fieldP (steps : List Step) (calls : List (Nat × Bool)) (op : Opening) (r : Row)
    (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r)), openingBook r desc (4 + nRegions steps), openingPlan r, r⟩)
    (hchk : bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : SRec)
    (hder : BookSem (book steps calls op) heap (realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64) :
    SpTri.FieldCallsP (fun k a0 a1 cs => ∃ f ret fuel,
      BookSem (book steps calls op) heap (realSponge 12 0x1F) ⟨k, a0, a1, f, ret, fuel, 0#64, cs⟩)
      (4 + nRegions steps + 3 + 2 * r.folds.length) (fcShape r (openingPlan r)) (fdShape r (openingPlan r))
      (heap (BitVec.ofNat 64 (qpHdr (openingPlan r).arena + 4 * r.folds.length))).2 := by
  obtain ⟨hentry, re, hent, hre, hres⟩ := TransparentOpeningEntry.opening_entry steps calls op r desc rootPos claimOff
    hop hchk heap r0 hder hreg hsel hstatus
  obtain ⟨E, hE, -, -, hcalls, htri⟩ := TransparentOpeningEntry.entry_tri _ heap _ _ _ _ _ _ _ hentry re hent hre hres
  obtain ⟨_, _, _, h⟩ := htri _ (TransparentOpeningEntry.tri_txEntryTail E _ _ _ _ _ _ _ _ _ fun a b c =>
    qpEntryMerged_fieldP E _ _ _ _ _ _ _ a b c)
  rw [TransparentOpeningEntry.qpStages_length, hE] at h
  exact SpTri.FieldCallsP.mono (fun k a0 a1 cs ⟨f, rep, hmem, hst⟩ =>
    ⟨f, rep.getD 0 0#64, rep.getD 1 0#64, by have h := hcalls _ _ _ _ _ _ hmem; rw [hst] at h; exact h⟩) h

/-- The opening's source after its stage regions and seven field regions is the sum-check's end. -/
theorem openingBook_fin (r : Row) (desc : List Nat) (o : Nat) :
    (openingBook r desc o).srcs[3 + 2 * r.folds.length + 7]? = some (finSrc
      (o + 3 + 2 * r.folds.length + 7) (fdShape r (openingPlan r))
      ⟨2 ^ ((fcShape r (openingPlan r)).fv + (fcShape r (openingPlan r)).lir), (fdShape r (openingPlan r)).K⟩ {}) := by
  unfold openingBook
  show (List.set _ 0 _)[_]? = _
  rw [List.getElem?_set_ne (by omega)]
  unfold SemVmQueryPhase.vpBook
  simp only [show (openingPlan r).encoding = .merged from rfl]
  rw [List.getElem?_append_right (by
    rw [List.length_append, TransparentOpeningEntry.flatMap_two_length, List.length_zipIdx,
      TransparentOpeningEntry.qpStages_length]; simp)]
  rw [List.length_append, TransparentOpeningEntry.flatMap_two_length, List.length_zipIdx,
    TransparentOpeningEntry.qpStages_length]
  simp only [List.length_cons, List.length_nil,
    show 3 + 2 * r.folds.length + 7 - (0 + 1 + 1 + 1 + 2 * r.folds.length) = 7 by omega]
  rfl

/-- **The sum-check end's record, from the derivation**: its sources are `finSrc` of the opening's
shape, and its record on the header's codeword cell derives with status `0`. -/
theorem opening_fin (steps : List Step) (calls : List (Nat × Bool)) (op : Opening) (r : Row)
    (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r)), openingBook r desc (4 + nRegions steps), openingPlan r, r⟩)
    (hchk : bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : SRec)
    (hder : BookSem (book steps calls op) heap (realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64) :
    (∀ src ∈ (book steps calls op).srcs, BitVec.ofNat 64 src.regionId =
        BitVec.ofNat 64 (4 + nRegions steps + 3 + 2 * r.folds.length + 7) →
      src = finSrc (4 + nRegions steps + 3 + 2 * r.folds.length + 7) (fdShape r (openingPlan r))
        ⟨2 ^ ((fcShape r (openingPlan r)).fv + (fcShape r (openingPlan r)).lir), (fdShape r (openingPlan r)).K⟩ {}) ∧
    ∃ f ret fuel, BookSem (book steps calls op) heap (realSponge 12 0x1F)
      ⟨BitVec.ofNat 64 (4 + nRegions steps + 3 + 2 * r.folds.length + 7),
        (heap (BitVec.ofNat 64 (qpHdr (openingPlan r).arena + 4 * r.folds.length))).2, 0#64, f, ret, fuel, 0#64, []⟩ := by
  obtain ⟨-, -, -, -, -, -, hfin⟩ := opening_fieldP steps calls op r desc rootPos claimOff hop hchk heap r0
    hder hreg hsel hstatus
  refine ⟨fun src hs hid => ?_, hfin⟩
  obtain ⟨-, -, -, -, -, -, -, -, hoc, hsize, -⟩ := TransparentDuplex.bookChecked_facts steps calls op hchk
  rw [hop] at hoc hsize
  obtain ⟨-, -, -, hids⟩ := TransparentOpeningEntry.openingChecked_facts _ _ _ _ hoc
  have hb := TransparentOpeningEntry.book_opening_at steps calls op (by rw [hop]; exact hids) (by rw [hop]; exact hsize)
  have e := openingBook_fin r desc (4 + nRegions steps)
  rw [List.getElem?_eq_some_iff] at e
  obtain ⟨hlt, e⟩ := e
  have := hb (3 + 2 * r.folds.length + 7) (by rw [hop]; exact hlt) src hs
    (by rw [show 4 + nRegions steps + (3 + 2 * r.folds.length + 7) = 4 + nRegions steps + 3 + 2 * r.folds.length + 7
      by omega]; exact hid)
  rw [this]
  simp only [hop]
  rw [e]


/-! ## The rounds' messages and coins in the arena -/

theorem length_flatMap_range {α : Type} (f : Nat → List α) (m : Nat) (hf : ∀ i, (f i).length = m) :
    ∀ n, ((List.range n).flatMap f).length = m * n
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, length_flatMap_range f m hf n]
    simp [hf, Nat.mul_succ]

theorem getD_flatMap_range {α : Type} (f : Nat → List α) (m : Nat) (hf : ∀ i, (f i).length = m) (d : α) :
    ∀ n j k, j < n → k < m → ((List.range n).flatMap f).getD (m * j + k) d = (f j).getD k d
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, j, k, hj, hk => by
    have hl := length_flatMap_range f m hf n
    rw [List.range_succ, List.flatMap_append]
    by_cases hjn : j < n
    · have : m * (j + 1) ≤ m * n := Nat.mul_le_mul_left m hjn
      rw [Nat.mul_succ] at this
      rw [getD_append_lt _ _ _ _ (by rw [hl]; omega)]
      exact getD_flatMap_range f m hf d n j k hjn hk
    · have hjn' : j = n := by omega
      rw [hjn', getD_append_ge _ _ _ _ (by rw [hl]; omega), hl, show m * n + k - m * n = k by omega]
      simp

theorem getD_e5 (o k : Nat) (hk : k < 5) : ((List.range 5).map (o + ·)).getD k 0 = o + k :=
  PanZk.Zkvm.TransparentReplay.getD_map_range _ _ _ _ hk

theorem getD4_2 (A X Y Z : List Nat) (i : Nat) (hi : i < X.length) :
    (A ++ X ++ Y ++ Z).getD (A.length + i) 0 = X.getD i 0 := by
  rw [getD_append_lt _ _ _ _ (by simp; omega), getD_append_lt _ _ _ _ (by simp; omega),
    getD_append_ge _ _ _ _ (by omega), Nat.add_sub_cancel_left]

theorem getD4_3 (A X Y Z : List Nat) (i : Nat) (hi : i < Y.length) :
    (A ++ X ++ Y ++ Z).getD (A.length + X.length + i) 0 = Y.getD i 0 := by
  rw [getD_append_lt _ _ _ _ (by simp; omega), getD_append_ge _ _ _ _ (by simp),
    List.length_append, Nat.add_sub_cancel_left]

theorem coinPos_split (r : Row) (p : TxPlan) :
    TransparentOpening.coinPos r p = ((List.range 5).map ((fdShape r p).eta + ·) ++
      (List.range 5).map ((fdShape r p).alpha + ·)) ++
      (List.range r.folds.sum).flatMap (fun j => (List.range 5).map ((fdShape r p).as.getD j 0 + ·) ++
        (List.range 5).map ((fdShape r p).bs.getD j 0 + ·)) ++
      (List.range r.finalVars).flatMap (fun j => (List.range 5).map ((fdShape r p).rs.getD j 0 + ·)) ++
      [(chalWordPos p "pow").headD 0] := rfl

/-- The coin positions of fold round `j`: `alpha_j` from `10 + 10 j`, `beta_j` from `15 + 10 j`. -/
theorem coinPos_fold (r : Row) (p : TxPlan) (j k : Nat) (hj : j < r.folds.sum) (hk : k < 5) :
    (TransparentOpening.coinPos r p).getD (10 + 10 * j + k) 0 = (fdShape r p).as.getD j 0 + k ∧
      (TransparentOpening.coinPos r p).getD (10 + 10 * j + (5 + k)) 0 = (fdShape r p).bs.getD j 0 + k := by
  have hl := length_flatMap_range (fun j => (List.range 5).map ((fdShape r p).as.getD j 0 + ·) ++
    (List.range 5).map ((fdShape r p).bs.getD j 0 + ·)) 10 (fun _ => by simp) r.folds.sum
  have hj' : 10 * (j + 1) ≤ 10 * r.folds.sum := Nat.mul_le_mul_left 10 hj
  rw [coinPos_split]
  constructor
  · rw [show 10 + 10 * j + k = ((List.range 5).map ((fdShape r p).eta + ·) ++
      (List.range 5).map ((fdShape r p).alpha + ·)).length + (10 * j + k) by simp; omega,
      getD4_2 _ _ _ _ _ (by rw [hl]; omega), getD_flatMap_range _ 10 (fun _ => by simp) _ _ _ _ hj (by omega),
      getD_append_lt _ _ _ _ (by simp; omega), getD_e5 _ _ hk]
  · rw [show 10 + 10 * j + (5 + k) = ((List.range 5).map ((fdShape r p).eta + ·) ++
      (List.range 5).map ((fdShape r p).alpha + ·)).length + (10 * j + (5 + k)) by simp; omega,
      getD4_2 _ _ _ _ _ (by rw [hl]; omega), getD_flatMap_range _ 10 (fun _ => by simp) _ _ _ _ hj (by omega),
      getD_append_ge _ _ _ _ (by simp), List.length_map, List.length_range, Nat.add_sub_cancel_left, getD_e5 _ _ hk]

/-- The coin positions of tail round `j`: `r_j` from `10 + 10 F + 5 j`. -/
theorem coinPos_tail (r : Row) (p : TxPlan) (j k : Nat) (hj : j < r.finalVars) (hk : k < 5) :
    (TransparentOpening.coinPos r p).getD (10 + 10 * r.folds.sum + 5 * j + k) 0 = (fdShape r p).rs.getD j 0 + k := by
  have hl := length_flatMap_range (fun j => (List.range 5).map ((fdShape r p).as.getD j 0 + ·) ++
    (List.range 5).map ((fdShape r p).bs.getD j 0 + ·)) 10 (fun _ => by simp) r.folds.sum
  have hl2 := length_flatMap_range (fun j => (List.range 5).map ((fdShape r p).rs.getD j 0 + ·)) 5 (fun _ => by simp)
    r.finalVars
  have hj' : 5 * (j + 1) ≤ 5 * r.finalVars := Nat.mul_le_mul_left 5 hj
  rw [coinPos_split, show 10 + 10 * r.folds.sum + 5 * j + k = ((List.range 5).map ((fdShape r p).eta + ·) ++
      (List.range 5).map ((fdShape r p).alpha + ·)).length + ((List.range r.folds.sum).flatMap (fun j =>
        (List.range 5).map ((fdShape r p).as.getD j 0 + ·) ++ (List.range 5).map ((fdShape r p).bs.getD j 0 + ·))).length +
        (5 * j + k) by rw [hl]; simp; omega,
    getD4_3 _ _ _ _ _ (by rw [hl2]; omega), getD_flatMap_range _ 5 (fun _ => by simp) _ _ _ _ hj hk, getD_e5 _ _ hk]


theorem extN_of (W : Nat → BitVec 64) (cp : List Nat) (base k0 : Nat)
    (h : ∀ m < 5, cp.getD (k0 + m) 0 = base + m) :
    TransparentOpening.extN (fun k => (W (cp.getD k 0)).toNat) k0 = extW W base := by
  have h0 := h 0 (by decide)
  rw [Nat.add_zero, Nat.add_zero] at h0
  unfold TransparentOpening.extN extW
  dsimp only
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]

theorem getD_map_lt {α β : Type} (f : α → β) (l : List α) (i : Nat) (d : α) (d' : β) (h : i < l.length) :
    (l.map f).getD i d' = f (l.getD i d) := by
  simp [List.getD_eq_getElem?_getD, h]

/-- **The rounds' messages and coins are the arena's**: with the row's fold rounds `totalFolds r`
and the plan's message offsets, round `i`'s sum-check message and fold term in the arena's proof and
its coins (`coinsAt`) are the field values at the field shape's offsets. -/
theorem roundsAt_coins (r : Row) (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (htf : r.folds.sum = Dsig.Spine.BinPcsVerify.totalFolds r)
    (hwv : Dsig.Spine.BinPcsVerify.totalFolds r + r.finalVars = Dsig.Spine.BinPcsVerify.wordVars r)
    (hsc : (openingPlan r).offsets.sumcheck.length = Dsig.Spine.BinPcsVerify.wordVars r)
    (hte : (openingPlan r).offsets.terms.length = Dsig.Spine.BinPcsVerify.totalFolds r) :
    RoundsAt (heapStream heap 0#64) (fdShape r (openingPlan r)) (arenaProof r heap)
      (coinsAt r (heapStream heap 0#64)).rs := by
  have hsum : (arenaProof r heap).sumcheck = (openingPlan r).offsets.sumcheck.map fun o =>
      (extW (heapStream heap 0#64) o, extW (heapStream heap 0#64) (o + 5)) := rfl
  have hterm : (arenaProof r heap).terms = (openingPlan r).offsets.terms.map fun o =>
      (extW (heapStream heap 0#64) o, extW (heapStream heap 0#64) (o + 5)) := rfl
  generalize hW : heapStream heap 0#64 = W at hsum hterm
  have hrs : (coinsAt r W).rs = (List.range r.folds.sum).map (fun j =>
        (TransparentOpening.extN (fun k => (W ((TransparentOpening.coinPos r (openingPlan r)).getD k 0)).toNat)
          (10 + 10 * j),
        TransparentOpening.extN (fun k => (W ((TransparentOpening.coinPos r (openingPlan r)).getD k 0)).toNat)
          (15 + 10 * j))) ++
      (List.range r.finalVars).map (fun j =>
        (TransparentOpening.extN (fun k => (W ((TransparentOpening.coinPos r (openingPlan r)).getD k 0)).toNat)
          (10 + 10 * r.folds.sum + 5 * j), CommRingOps.zero)) := rfl
  have hfd : (fdShape r (openingPlan r)).tf = r.folds.sum := htf.symm
  have hwv' : (fdShape r (openingPlan r)).wv = r.folds.sum + r.finalVars := by rw [htf, hwv]; rfl
  refine ⟨by rw [hrs, List.length_append, List.length_map, List.length_map, List.length_range, List.length_range, hwv'],
    fun i hi => ?_⟩
  rw [hwv'] at hi
  refine ⟨?_, fun hit => ?_, ?_, fun hit => ?_⟩
  · unfold FdShape.rp
    rw [hfd, hrs]
    by_cases hiF : i < r.folds.sum
    · rw [getD_append_lt _ _ _ _ (by simpa using hiF), PanZk.Zkvm.TransparentReplay.getD_map_range _ _ _ _ hiF]
      simp only [hiF, ↓reduceIte]
      exact extN_of _ _ _ _ fun m hm => (coinPos_fold r _ i m hiF hm).1
    · rw [getD_append_ge _ _ _ _ (by simpa using hiF), List.length_map, List.length_range,
        PanZk.Zkvm.TransparentReplay.getD_map_range _ _ _ _ (by omega)]
      simp only [hiF, ↓reduceIte]
      exact extN_of _ _ _ _ fun m hm => by
        rw [← coinPos_tail r _ (i - r.folds.sum) m (by omega) hm, Nat.add_assoc]
  · rw [hfd] at hit
    rw [hrs, getD_append_lt _ _ _ _ (by simpa using hit), PanZk.Zkvm.TransparentReplay.getD_map_range _ _ _ _ hit]
    exact extN_of _ _ _ _ fun m hm => by
      rw [← (coinPos_fold r _ i m hit hm).2]
      congr 1
      omega
  · rw [hsum, getD_map_lt _ _ _ 0 _ (by rw [hsc]; exact hwv ▸ htf ▸ hi)]
    rfl
  · rw [hfd] at hit
    rw [hterm, getD_map_lt _ _ _ 0 _ (by rw [hte, ← htf]; exact hit)]
    rfl


open Dsig.Spine.BinPcsVerify (sumcheckOk sigmaOf finalEvalOf wEvalOf totalFolds wordVars)

/-- **The sum-check's end, from the derivation**: when the advice values the field half checks are
`sigma`, the final evaluation and `W` of the model (`hsig`, `hfe`, `hw`), the sum-check ends where
`sumcheckOk` says. The sum-check end region's record on the header's codeword cell derives with
status `0` (`opening_fin`); its run replays the rounds on the arena's messages and coins
(`roundsAt_coins`) from the advice `sigma` and checks the claim against the advice product
(`tri_finProg`). -/
theorem obligations_sumcheck (steps : List Step) (calls : List (Nat × Bool)) (op : Opening) (r : Row)
    (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r)), openingBook r desc (4 + nRegions steps), openingPlan r, r⟩)
    (hchk : bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : SRec)
    (hder : BookSem (book steps calls op) heap (realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64)
    (hsig : advVal heap (TransparentOpeningSound.pfcOf r heap + BitVec.ofNat 64 (TransparentOpeningSound.advLay r).sig) =
      sigmaOf (arenaProof r heap) 1 (coinsAt r (heapStream heap 0#64)).eta (coinsAt r (heapStream heap 0#64)).alpha)
    (hfe : advVal heap (TransparentOpeningSound.pfcOf r heap + BitVec.ofNat 64 (TransparentOpeningSound.advLay r).fe) =
      finalEvalOf r.finalVars (arenaProof r heap).final
        (((coinsAt r (heapStream heap 0#64)).rs.map Prod.fst).drop (totalFolds r)))
    (hw : advVal heap (TransparentOpeningSound.pfcOf r heap + BitVec.ofNat 64 (TransparentOpeningSound.advLay r).w) =
      wEvalOf [claimAt (heapStream heap 0#64) (claimWord r) 5 r.bitVars] (coinsAt r (heapStream heap 0#64)).eta
        (coinsAt r (heapStream heap 0#64)).alpha ((coinsAt r (heapStream heap 0#64)).rs.map Prod.fst)) :
    sumcheckOk r [claimAt (heapStream heap 0#64) (claimWord r) 5 r.bitVars] (arenaProof r heap)
      (coinsAt r (heapStream heap 0#64)) = true := by
  obtain ⟨-, -, -, -, -, -, -, -, hoc, -, -⟩ := TransparentDuplex.bookChecked_facts steps calls op hchk
  rw [hop] at hoc
  obtain ⟨-, hwv, htf, hK, hsc, hte⟩ := openingChecked_field _ _ _ _ hoc
  obtain ⟨hsrc, f, ret, fuel, hrec⟩ := opening_fin steps calls op r desc rootPos claimOff hop hchk heap r0 hder hreg
    hsel hstatus
  obtain ⟨-, E, hE, -, -, -, htri⟩ := region_tri _ heap _ _ "binpcs_sumcheck_end" 1 0 _
    (fun src hs hid => (hsrc src hs hid).trans (finSrc_eq _ _ _ _)) _ hrec rfl rfl
  obtain ⟨_, _, _, hend, -⟩ := htri _ _ (tri_finProg E _ _ (arenaProof r E.heap) _ _ (by exact hK)
    (roundsAt_coins r E.heap htf hwv hsc hte)) fun hin => ⟨hin 0 (by omega), Nat.le_refl _⟩
  rw [hE] at hend
  unfold sumcheckOk
  rw [decide_eq_true_eq, List.length_singleton, ← hsig, ← hfe, ← hw]
  exact hend

#assert_std_axioms obligations_sumcheck roundsAt_coins opening_fin opening_fieldP qpEntryMerged_fieldP coinPos_fold
  coinPos_tail tri_readVal tri_streamExt tri_streamExt1 tri_readVal1 linVal_add3 linVal_one affNext_fold affNext_tail
  tri_advReads finSrc_eq claimGo_drop tri_finProg openingBook_fin getD_flatMap_range length_flatMap_range extN_of

end PanZk.Zkvm.TransparentOpeningField
